# Rex+

The empty 5×5 and 6×6 Rex+ boards are **P-positions**: the first player loses
under optimal play. The supplied code verifies both results.
The empty 2×2, 3×3, and 4×4 boards are P-positions as well.

## Rules

Rex+ is reverse Hex with set-valued turns. Each turn places a nonempty set of
stones of the player's color on empty cells. A player loses by connecting
their own opposite sides. Black connects north–south; White connects west–east.
Letters denote columns and numbers denote rows.

## Verify

Requirements: a C++20 compiler, CMake, and Python 3.10 or newer. Python uses
only the standard library.

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build -j2
python3 -B verify.py
python3 -B verify_six.py
```

On 5×5, `verify.py` checks 253 White replies and searches for winning
replies to the two remaining openings. On 6×6, `verify_six.py` rules out
1,864 openings by the comparison below and checks a White reply to each
of the remaining 183. The files in `certificates/` supply moves. The
solvers recompute the outcomes.

Both scripts accept `--jobs 1` for sequential searches. An unresolved search
fails verification. Run `ctest --test-dir build` for the small-board
equivalence audit alone.

## Proof

Suppose Black has a winning opening. Transposing the board and exchanging
colors gives White a winning opening as well. By Theorem 3.1 of Veronika
Keras's [*The Combinatorial Game Theory of Rex+*](https://arxiv.org/abs/2606.02468),
both colors have the same unique winning first set `K`.

Every board symmetry must therefore preserve `K`, including the two
reflections that exchange the colors. These symmetries partition the cells
into nine orbits on 5×5 and twelve on 6×6. Of the 512 and 4,096 unions of
orbits, exactly half connect. Each union is invariant under transposition,
so it connects north–south if and only if it connects west–east. By Hex
duality exactly one member of each complementary pair connects. Removing
the empty set leaves 255 and 2,047 candidates.

A winning White reply to Black's opening `K` rules out `K`. This settles
all 255 candidates on 5×5. On 6×6 we can also rule out many openings at
once.

### Comparison lemma

Let `π` be a permutation of the cells fixing each cell of `K`. Choose
`z` outside `K` and put `y = π(z)`. Consider two positions with Black to move.

| Position | Black | White |
| --- | --- | --- |
| A | `K` | `z` |
| B | `y` | `K` |

For each full coloring of A, give each empty cell `π(x)` of B the color
of `x` in A. If every White connection in A implies a White connection
in the corresponding coloring of B, then `K` cannot be the common
winning first set.

**Proof.** If Black wins by opening `K`, Black wins from A since White
can reply with `z` alone. Black can play the same strategy in B, mapping
each batch by `π` and each opposing batch back by its inverse. To see
this, let play continue until the board is full. A connection persists,
so this convention does not change the winner. Every White connection
forced in A gives a White connection in B by hypothesis.

Now let White open `K`. Black plays `y` together with the first batch of
the winning strategy in B, all in one turn. Thus White loses by opening
`K`, a contradiction. ∎

### Checking the comparison

Each of the nine rules in [verify_six.py](verify_six.py) gives a set `S`
and a cycle starting at `z`. The permutation `π` fixes every cell outside
the cycle. The rule applies whenever `K` contains `S` and avoids the cycle.

For example, the first rule applies to openings containing `a1` but
neither `b1` nor `a2`. It takes `z = b1` and exchanges `b1` and `a2`.

For each minimal White crossing `P` disjoint from `S`, the verifier checks
that `S ∪ π(P ∖ {z})` contains a White crossing. This suffices for every
applicable `K`. A White connection in A contains such a path `P` avoiding
all of `K`. In B, White owns `S` as part of `K` and every cell of
`π(P ∖ {z})` by the corresponding coloring.

The verifier enumerates 3,848 minimal crossings. Each meets the left and
right sides just once and has no edge between nonconsecutive cells.
Otherwise it could be shortened.

For each remaining opening the completion solver checks that the
[proposed White reply](certificates/six-replies.txt) leaves Black a
losing position. This exhausts the candidates, so the second player wins.

## Search

Both engines generate a set-valued turn one cell at a time. After a safe
placement, the mover may continue the batch or end it. For player `p`,

```
win_p(s) = OR over safe cells x of
           (win_p(s + p{x}) OR NOT win_other(s + p{x})).
```

Every safe batch has safe prefixes because connection is monotone. This
recurrence covers every nonempty legal set without enumerating all subsets
as separate moves.

`rexplus.cpp` searches board positions with exact transposition tables,
symmetry, monotone bounds, and winning-set deductions.

`completion_hypergraph.hpp` represents a position by the inclusion-minimal
sets of empty cells that would complete White's connection. White taking a
cell removes it from each set and then removes redundant supersets. Black
taking a cell deletes every set containing it. White connects when an empty
set appears; by Hex duality, Black connects when no set remains.

The completion API lives in `rexplus::completion`. `Position` owns the board
geometry and initial stones; `Solver` owns its graph pool, cached outcomes,
and query budget. Pass the position explicitly when constructing completions
or exporting proofs. Separate instances can be used in independent threads,
and the headers can be included in multiple translation units.

Cells outside the edges are dead for both players. Multiple dead cells are
equivalent to a single dead cell. If `(b,w)` records whether Black and White
can win on their turn, adding a dead cell gives `(b OR NOT w, w OR NOT b)`.
Active vertices are renumbered before interning so that equivalent edge sets
can share computed outcomes. Incidence dominance removes redundant choices.

Unfilling a stone of a color which alone wins preserves that color-only
result. The search reuses this deduction once both child outcomes are known;
the proof records the cofactor and both outcomes explicitly.

For a White completion family, `Phi = sum(2^-|E|)` below one half proves
White wins in either move order. This is the unbiased case of the monotone
Avoider criterion in Hefetz, Krivelevich, Stojaković and Szabó,
[*Avoider–Enforcer: The Rules of the Game*, Theorem 1.4](https://www.cs.tau.ac.il/~krivelev/Avoi-new.pdf).

To see why, retain the original completion terms even when they become
redundant. White takes a physical cell of minimum incident weight `d`.
This increases `Phi` by `d <= Phi`, leaving it below one, so the move is
safe. The first cell in Black's next batch had incident weight at least `d`
before White's move; its weight cannot have decreased. Deleting its terms
therefore restores the previous bound on `Phi`. Further Black placements
only lower it. This gives White a safe strategy throughout the finite game.
Dead cells have weight zero and obey the same argument. If Black starts,
his first batch only lowers the initial potential.

The search also applies this criterion after each possible first Black
placement. If every such cofactor has potential below one half, Black loses
on the active domain. A legal White placement whose every Black reply
meets the same bound proves White wins. Existing dead cells can be included
in White's batch before ending the turn. A Black loss with dead cells also
requires an active White win, by the dead-cell formula above.

Small structural certificates retain at most five physical cells. Their
complement must be a winning batch for one color and a losing or illegal
batch for the other. The unique-winning-set theorem then proves that only
the first color wins. The checker verifies both residual games by literal
full-batch minimax, including every retained physical cell.

## Independent proof checking for individual positions

`generate_proof.cpp` emits completion families, turn outcomes, cofactor maps,
and their derivations. `check_proof.cpp` independently reconstructs cofactors
and checks each inference, including potential inequalities, dominance,
physical dead options, and strict decrease in support. An independent
connectivity BDD binds each claimed result to its physical board.

The checker contains neither the producer's continuation search nor its
completion constructor. Its only whole-game enumeration is the bounded,
cached minimax on at most five cells used for structural certificates.

The Python audit compares the quotient with literal full-batch minimax
for both players to move on every nonterminal 3×3 board. The 5×5 verifier
also compares the C++ engines on fixed positions.

## Individual positions and proofs

```sh
build/rexplus_solver 6 --black b2 --white c3 --to-play black
build/rexplus_hypergraph 6 a1,b1,a2,f5,e6,f6 a4,a5,d6 black --fold-labels
build/rexplus_proof_generator 3 b1 c1 white - 30 512 | build/rexplus_proof_checker -
```

Use `-` for an empty stone set. The direct solver accepts `--tt-mb` and
`--time`. The hypergraph engine accepts `--pool-mb`, `--time`, and
`--fold-labels`; it requires at most 32 physical empty cells. Reaching a
search limit reports `unknown`.
