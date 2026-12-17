#!/usr/bin/env python3
"""Verify the empty 6x6 Rex+ result."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import math
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
BOARD = frozenset(range(36))

# Required stones S and a cycle disjoint from the opening. The first cell
# of the cycle is z in the comparison lemma. A singleton fixes z.
RULES = (
    ("a1",       "b1 a2"),
    ("b2",       "a2 b1"),
    ("b1,a2",    "c1 b2"),
    ("c1,a3",    "a1"),
    ("e1,f2",    "f1"),
    ("f1",       "e1 f2 e2"),
    ("c1,b2,a3", "d1 c2"),
    ("b1,a2",    "a1"),
    ("b1,a2,b2", "c1"),
)


class VerificationError(RuntimeError):
    pass


def cells(text: str) -> tuple[int, ...]:
    words = text.replace(",", " ").split()
    result = []
    for word in words:
        if (len(word) != 2 or word[0] not in "abcdef"
                or word[1] not in "123456"):
            raise VerificationError(f"invalid cell: {word!r}")
        result.append(6 * (int(word[1]) - 1) + ord(word[0]) - ord("a"))
    if not result or len(result) != len(set(result)):
        raise VerificationError(f"empty or repeated cells: {text!r}")
    return tuple(result)


def names(points) -> str:
    return ",".join(chr(ord("a") + point % 6) + str(point // 6 + 1)
                    for point in points)


def neighbors(p: int) -> set[int]:
    r, c = divmod(p, 6)
    return {6 * i + j for i, j in ((r - 1, c), (r + 1, c), (r, c - 1),
                                    (r, c + 1), (r - 1, c + 1), (r + 1, c - 1))
            if 0 <= i < 6 and 0 <= j < 6}


ADJACENT = [neighbors(p) for p in range(36)]
LEFT = set(range(0, 36, 6))
RIGHT = set(range(5, 36, 6))


def connects_white(stones: set[int]) -> bool:
    seen = stones & LEFT
    frontier = list(seen)
    while frontier:
        p = frontier.pop()
        if p in RIGHT:
            return True
        for q in (ADJACENT[p] & stones) - seen:
            seen.add(q)
            frontier.append(q)
    return False


def white_paths():
    """A shortest crossing has no chord and meets each side just once."""
    def extend(p, blocked):
        if p in RIGHT:
            yield {p}
            return
        # After choosing the next cell, no other neighbor of p may occur.
        for q in ADJACENT[p] - blocked:
            for path in extend(q, blocked | ADJACENT[p]):
                yield {p} | path

    for p in LEFT:
        yield from extend(p, LEFT)


def candidates() -> set[tuple[int, ...]]:
    remaining = set(BOARD)
    batches = [set()]
    while remaining:
        p = min(remaining)
        r, c = divmod(p, 6)
        q = 6 * c + r
        orbit = {p, q, 35 - p, 35 - q}
        remaining -= orbit
        batches += [batch | orbit for batch in batches]

    # Each batch is invariant under transposition, so either crossing
    # direction gives the same test.
    return {tuple(sorted(k)) for k in batches if k and not connects_white(k)}


def apply_rules(openings: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    paths = {frozenset(path) for path in white_paths()}
    if len(paths) != 3848:
        raise VerificationError(f"expected 3,848 minimal White crossings, found {len(paths)}")
    for required, permutation in RULES:
        s = set(cells(required))
        cycle = cells(permutation)
        if not s.isdisjoint(cycle):
            raise VerificationError("cycle moves a required stone")
        z = cycle[0]
        image = dict(zip(cycle, cycle[1:] + cycle[:1]))
        for path in paths:
            if path.isdisjoint(s):
                target = s | {image.get(p, p) for p in path if p != z}
                if not connects_white(target):
                    raise VerificationError(
                        f"rule {required} ({permutation}) fails on {names(sorted(path))}")
        cycle_cells = set(cycle)
        openings = {k for k in openings
                    if not (s.issubset(k) and cycle_cells.isdisjoint(k))}
    return openings


def read_replies(path: Path, openings: set[tuple[int, ...]]) -> dict:
    replies = {}
    for line in path.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        first, reply = line.split()
        black = tuple(sorted(cells(first)))
        white = tuple(sorted(cells(reply)))
        if black not in openings or black in replies:
            raise VerificationError(f"unexpected or repeated opening {first}")
        if set(white).intersection(black) or connects_white(set(white)):
            raise VerificationError(f"illegal White reply to {first}")
        replies[black] = white
    if replies.keys() != openings:
        raise VerificationError("missing White replies")
    return replies


def run(command: list[str], timeout: float) -> str:
    try:
        completed = subprocess.run(
            command, text=True, encoding="ascii", capture_output=True,
            check=False, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise VerificationError(f"failed command: {' '.join(command)}") from error
    if completed.returncode:
        raise VerificationError(
            completed.stderr.strip() or completed.stdout.strip()
            or f"failed command: {' '.join(command)}")
    return completed.stdout


def output_value(output: str, field: str) -> str:
    values = [line.partition(" ")[2] for line in output.splitlines()
              if line.partition(" ")[0] == field]
    if len(values) != 1:
        raise VerificationError(f"missing or repeated process field: {field}")
    return values[0]


def check_reply(black, white, args) -> None:
    command = [str(args.build_dir / "rexplus_hypergraph"), "6",
               names(black), names(white), "black", "--fold-labels",
               "--time", str(args.native_seconds), "--pool-mb", str(args.native_pool_mb)]
    output = run(command, args.native_seconds + 30)
    expected = {"board_size": "6", "black": names(black), "white": names(white),
                "to_play": "black", "result": "loss"}
    for field, value in expected.items():
        if output_value(output, field) != value:
            raise VerificationError(
                f"unexpected {field} after Black {names(black)}, White {names(white)}")


def arguments() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, default=ROOT / "build")
    parser.add_argument("--certificates", type=Path, default=ROOT / "certificates")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2,
                        help="concurrent searches (default: 2)")
    parser.add_argument("--native-seconds", type=float, default=15,
                        help="search budget for each native attempt (default: 15)")
    parser.add_argument("--native-pool-mb", type=int, default=512,
                        help="completion pool budget (default: 512)")
    parser.add_argument("--inventory-only", action="store_true",
                        help="check candidate and move coverage without recomputing values")
    parser.add_argument("--report", type=Path,
                        help="also save the small final JSON report")
    args = parser.parse_args()
    if not math.isfinite(args.native_seconds) or args.native_seconds <= 0 or args.native_pool_mb <= 0:
        parser.error("search budgets must be finite and positive")
    return args


def main() -> int:
    args = arguments()
    openings = candidates()
    remaining = apply_rules(openings)
    if len(openings) != 2047 or len(remaining) != 183:
        raise VerificationError("unexpected opening counts")
    replies = read_replies(args.certificates / "six-replies.txt", remaining)
    excluded = len(openings) - len(remaining)
    print(f"checked {len(RULES)} rules, excluded {excluded} openings, "
          f"found {len(replies)} replies", flush=True)
    if args.inventory_only:
        print("Reply outcomes were not checked.")
        return 0

    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        checks = [executor.submit(check_reply, black, white, args)
                  for black, white in replies.items()]
        try:
            for check in as_completed(checks):
                check.result()
        finally:
            for check in checks:
                check.cancel()

    report = {"result": "P", "candidate_count": len(openings),
              "excluded": excluded, "replies_checked": len(replies)}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
    print(f"verified all {len(replies)} replies")
    print("6x6 Rex+ is a P-position.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (VerificationError, ValueError, OSError) as error:
        print(f"verification failed: {error}", file=sys.stderr)
        raise SystemExit(1)
