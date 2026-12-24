# From strong 2-designs to `k`-designs

Library `StrongKDesign` (srcDir `Designs/Lift`; paths below are relative to `Designs/Lift/StrongKDesign/`). It proves that a circuit which
is a strong 2-design after some count of gates is a strong `k`-design after about `k` times that count plus `k − 2` middle blocks. The
statements for specific architectures are in `Designs/Architectures/`; the results are listed in
[docs/theorems/strong_k_designs.tex](../../docs/theorems/strong_k_designs.tex).

## The argument

Notation: a strong `k`-design error bounds every adaptive experiment with at most `k` queries to `U`, `Uᵀ`, `U†`, `Ū`. A *sector*
`(p, p')` is the parallel application of `p` copies of `U` and `p'` copies of `Ū`. `θ` is the accuracy asked of a middle block.

1. **2-design blocks.** `Bridge2` turns the measurable-error bounds of `StrongDesign` into the error notions of `Defs` at `k = 2`.
2. **Middle blocks.** After a sufficiently accurate 2-design block, further gates bring every sector with `p + p' ≤ k` within `θ` of
   Haar. The quantity followed is the relative entropy to the Haar-twirled state.
   - *Entropy production.* A stretch of gates lowers the entropy by at least a constant times the sum of the defects of its gates
     (`Tools/SweepProduction`, `Tools/SweepProductionJS`).
   - *Ordinary sectors* (`p = 0` or `p' = 0`). The path gap bounds the entropy of a block of sites by the gate defects in it
     (`Middle/PathBlock`), and blocks are joined with the gluing inequality (`Middle/Gluing`).
   - *Mixed sectors.* The part of the state in which some forward copy and some conjugate copy are maximally entangled reduces to the
     sector `(p − 1, p' − 1)`; the rest is handled like the ordinary sectors, using that the 2-design block made the weight of
     such pairs small (`Tools/MixedPairing`, `Middle/QSector`, `Middle/Pinch`, `Middle/SectorInduction`).
3. **One more query.** If a circuit starts and ends with a middle block of accuracy `η`, and the rest has strong
   `(k − 1)`-error `δ`, its strong `k`-error is at most `η + 2δ + 4√(2δ)` (`Recursion`). The input that turns parallel
   sectors into adaptive experiments is `OneSidedSandwich` (`Hyp`), proved in `Sandwich/`.
4. **Layout.** `Interval` arranges the circuit as 2-design and middle blocks in alternation, `k − 1` and `k − 2` of them, so that
   step 3 can be applied `k − 2` times.

The path gap (`Middle/PathGap`) enters only in step 2. It is positive for all `q ≥ 2`, `k ≥ 1` (`Middle/PathGapPos`) and
equals `(q − 1)²/(q² + 1)` for `q ≥ 2`, `k ≥ 2` (`Middle/PathGapValue`), so it does not depend on `k`. The theorems with cost `k log(2k)` use this value. The theorems with constants explicit in `pathGap q k` take positivity as a hypothesis; `Architectures/PathGapFree` states them without it.

## Which middle count is where

The blocks of sites in step 2 have about `log n` sites in the simplest version, which costs a second factor `log n`.

| Setting | Files | Count of a middle block, fixed `q`, `k`, `ε` |
|---|---|---|
| Brickwork | `MiddleConst*`, `Brickwork/`, `Middle/SectorInduction` | `O(log² n)` sweeps |
| Any circuit with enough connected blocks | `MiddleArb*`, `ArbGapPinch*`, `Middle/Arb*` | `O(log² n)` blocks |
| Random edges of any connected graph with minimum cut `c` | `RandomEdge/MatchedLog/` (theorem `randomEdgeMatchedLog`), `Tools/SetChain/`, `Tools/BellDefect/`, `RandomEdge/{SingleStatement, CutStatement, TreePacking}` | `O((E/c) log n)` gates, plus a constant times the 2-design count |
| Random edges of any connected graph | `RandomEdge/LogLog/` (theorem `randomEdgeMatchedLogLog`), `Tools/ScaleChain/`, `Tools/SetChain/SignChain` | `O(1 + log(1 + log n))` times the 2-design count |
| Sweeps of a bounded-degree expander | `Graph/` | `O(log n)` sweeps for large `n` |
| Tree of blocks on an expander or the complete graph | `BlockMiddle/`, `Cells/`, `Graph/Expander/` | depth `O(log n)`; error measured in total variation, not entropy |

Several files come in two or three versions of the same statement (`MiddleArb`, `MiddleArbRoute`, `MiddleArbPinch`). `Pinch` has the
best dependence on `k` and is the one `arbWindowsKGapP` uses; the others hold definitions or lemmas that later files need.

The gate counts for random edges have one proof route. `randomEdgeMatchedLog` turns a strong 2-design count `T₂` into a strong `k`-design
count `C(q, k) (T₂ + (E/c) log n)` with the same error on both sides, using the lower bounds on `T₂` in `RandomEdge/Matched/`. The gate counts for
all-to-all circuits, stars, expanders and bounded-degree graphs insert a known `T₂` (`Architectures/RandomEdges/Depth`). The constants
are defined in `RandomEdge/MatchedLog/ConstStatement`; the theorems with the suffix `Const` state them. Older routes are in `Misc/`.

`randomEdgeMatchedErrDivN` (`RandomEdge/MatchedLog/ErrDivN`) is the case of 2-design error `ε/n`, where the lower bound on `T₂` absorbs the
term `(E/c) log n`: `C(q, k) T₂(ε/n)` gates on any connected graph, without a path-gap hypothesis.

`randomEdgeMatchedLogLog` is a second reduction: `C(q, k) (1 + log(1 + log n)) T₂` gates on any connected graph, with the same strong
additive error on both sides, no term `(E/c) log n` and no path-gap hypothesis. The proof runs through the cut levels `κ = 2^j c` from large to small
(`Tools/ScaleChain/`), and `T₂` pays for each level through a lower bound from many disjoint cuts (`RandomEdge/LogLog/ManyCuts`). The
constant is existential.

## Weak relative-error designs

`RelDesignStatement`, `RelDesignRandomStatement` and `RelDesign/` are a separate argument: any fixed circuit with `C(q, k) log(n/ε)` disjoint
connected windows (`relKDesign`), and any circuit of `(C(q, k)/c) log(n/ε)` random gates whose cuts all have weight at least `c`
(`relRandomEdge`), is a weak `k`-design with relative error `ε`. It uses the path gap but no 2-design count, no entropy and no strong-design result.

`relRandomEdgeMatched` (`RelDesignMatchedStatement`) is the matched form for uniformly random edges of a connected graph: `T₂` gates with
relative (or only additive) 2-error `ε` give relative `k`-error `ε` after `C(q, k) (1 + log(1 + log n)) T₂` gates. It takes the bounds on the
edge cuts from the proof of `randomEdgeMatchedLogLog` (`X_of_design`, `Tools/ScaleChain/Classes`) and the iteration below with one scale for
each cut level `2^l c` (`RelDesign/CutClasses`, `RelDesign/MatchedProof`).

1. Read the circuit backwards from single sites and follow a partition of the sites into Haar-twirled blocks. A gate between two blocks
   merges them with some weight `p` and otherwise splits off its two end sites (`Merge`). `p` is at least the path gap (`PathPair`), and at
   least `59/100` if one block is large (`CellAverage`, `OneGate`, `CopyPerm`, `LargePair`).
2. A potential comparable to the number of blocks falls on average at every such gate (`Potential`). One iteration (`Iterate`, `exists_step_count_scales`) uses
   only this gain, in proportion to the number of blocks, and the bound of step 3 after every number of gates. In a connected window every block meets such a gate, for every order of
   its gates; a random gate meets on average at least `c` times the number of blocks (`RandomStep`).
3. The initial cost is at most `κ(q, k)^(blocks − 1)` (`Index`).
4. The two halves of the circuit together give the two-sided bound on the Choi matrix (`RelSandwich`, `ChoiBridge`, `Proof`; `RandomChoi`, `RandomProof`).
5. Random gates can miss a site. Each missed site costs a constant factor, and `(C(q, k)/c) log(n/ε)` further gates remove this cost (`RandomTouch`).

The merging inequality and the iteration are due to Li (arXiv:2612.28380), who treats all-to-all and 1D brickwork circuits.

## Other parts

`WeakLower/` (depth of order `log n` is necessary for weak designs), `LargeQ*` (large local dimension, conditional on `LargeQSandwich`; proof in `Misc/StrongKDesign/`), `Rows/`
(definitions for blocks with a given expansion).

## Cost `k log(2k)`: sweeps, designed schedules, random matchings

These theorems have middle parts of count `O(k log(2k) log(2nk/θ))`, linear in `log n`, with constants that do not depend on `k` once
the path gap has a lower bound.

- **Lift.** `Cascade/` builds the circuit from two halves. If each half (one of them inverted) has small error on parallel sectors, the
  product has small strong `k`-error. Each half is a 2-design seed followed by a middle part, so there is no recursion over `k` and only
  two middle parts (`SweepSharp/HeadlineSplit`). The error of the lift is of the order of the square root of the parallel error.
- **Harmonic sectors.** A sector `(p, r)` splits into harmonic sectors `(p − j, r − j)`, the parts killed by every pair projector
  (`SweepSharp/Filtration`). It is enough to bring each of them close to Haar (`SweepSharp/Reassemble`, `harmonicReassembly`).
- **Block estimates.** The cost of a connected block is linear in `k` times its size (`SweepSharp/Local*`), and blocks of
  `O(log(2k))` sites are glued with a constant factor 2 (`SweepSharp/Glue*`). This handles the ordinary sectors
  (`SweepSharp/Ordinary`) and, given that the weight of maximally entangled pairs is small, the mixed ones (`SweepSharp/QDecay`).
- **Seed of constant accuracy.** Colouring the sites turns the two-copy marginals left by the seed into bounds on the weight of
  entangled pairs on all regions at once (`SweepSharp/Colour*`, `SweepSharp/SeedSum*`). `middleSweepSeed` needs seed error `θ²/(64k²)`,
  independent of `n`, and gives the strong-design bound `sweepSharpDesign`; `middleSweepSharp` needs a seed error that is a power of
  `θ/(nk)`, and gives `sweepSharpDesignPoly`. Both handle small `n` by Hilbert–Schmidt contraction alone (`SweepSharp/Small`).
- **Random matchings** (`Matching/`). The same plan with averages over the matching layers: the seed is `matchingSeed`
  (`Architectures/Matchings/Complete/SeedLaw`), the middle theorem `middleMatching`, the design
  `matchingDesign` (`Architectures/Matchings/Complete/MatchingDesign`).
- **Designed schedules** (`Chosen/`). The connected graph is covered by overlapping connected blocks of `O(log(nk/θ))` sites that are
  coloured with `4Δ + 2` colours. Sweeps inside the blocks, colour by colour, approximate the block twirls, and their composition is
  compared with Haar. The assembly is `Architectures/Sweeps/ChosenDesign*`.
- **Weak designs in relative error** (`IntervalProj/`) use the Choi matrix on two copies of the sites and do not use a 2-design seed.
- **Depth lower bound** (`OrderLower/`): a rank count, independent of the path gap.

## Sources

The middle argument follows unpublished notes by Eisert, cited in docstrings as `Notes/strong_designs_lattice_rewrite.pdf` (not in the
repository), and `Notes/02_12_strong_designs_brickwork_arbitrary.tex`. The one-logarithm count on graphs follows
`Notes/13_12_single_log_middle_any_graph.tex`.

## Architecture-specific definitions that stay here or in `K2`

General files import them, so they cannot move to `Designs/Architectures/` without splitting Statement files.

| Definitions | File |
|---|---|
| expander conditions `MaxDegLe`, `EdgeExpansionGe` | `Graph/ExpanderDefs` |
| `GraphWin` and the constants `sle*` | `Graph/ExpanderSingleLogStatement`, `Graph/ExpanderSingleLogConst` |
| uniform edge weight `reW`, 2-design count `reT2` | `RandomEdge/ExpanderStatement` |
| all-to-all gate law `unifW`, `iidLaw` | `RandomEdge/AllToAllStatement` |
| brickwork constants `Nmid`, `etaMid` | `MiddleConst{,Statement}` |
| `D`-dimensional grid and brickwork | `Designs/K2/StrongDesign/Brickwork/` |
