# From strong 2-designs to `k`-designs

Library `StrongKDesign` (srcDir `Designs/Lift`; paths below are relative to `Designs/Lift/StrongKDesign/`). It proves that a circuit made
of a strong 2-design, two middle parts and another strong 2-design is a strong `k`-design, and it counts the gates of the middle parts. The
statements for specific architectures are in `Designs/Architectures/`; the results are listed in
[docs/theorems/strong_k_designs.tex](../../docs/theorems/strong_k_designs.tex).

## Definitions and intermediate errors

The headline statements use the operational definitions of `Designs/K2/ApproxDesign/`: `IsStrongDesign`, `IsWeakDesign`, `IsRelativeDesign`
and `IsStrongRelativeDesign`, applied to the law of a fixed circuit (`circuitLaw`), of random edges (`randomEdgeLaw`) or of a random
schedule (`scheduleLaw`). The proofs use error bounds for expectation functionals (`Avg n q`, `Defs`), which are stated for each word of queries or
each sector. `Operational/` connects the two:

| Definition | Error in the proofs | File |
|---|---|---|
| `IsStrongDesign _ k ε` | equivalent to `SErrLe _ k ε` | `Operational/Strong`, `Operational/Graph` (random edges of a graph) |
| `IsWeakDesign _ k ε` | implies `WeakErrLe _ k ε` (parallel queries) | `Operational/Strong` |
| `IsRelativeDesign _ k ε` | equivalent to `WeakRelLe _ k ε` | `Operational/Relative` |
| `IsStrongRelativeDesign _ k ε` | equivalent to `StrongRelLe _ k ε` | `Operational/Relative` |

The middle theorems, the seeds, the lift and the lower bounds in one sector are stated with the errors of the second column.

## The argument

Notation: a strong `k`-design error bounds every adaptive experiment with at most `k` queries to `U`, `Uᵀ`, `U†`, `Ū`. A *sector*
`(p, p')` is the parallel application of `p` copies of `U` and `p'` copies of `Ū`. `θ` is the accuracy asked of a middle part.

1. **2-design blocks.** `Bridge2` turns the measurable-error bounds of `StrongDesign` into the error notions of `Defs` at `k = 2`.
   `RandomSchedule/TwoQuery`: for every random schedule, `SErrLe _ 2 ε` holds if and only if every two-query experiment has advantage at
   most `ε`.
2. **Middle parts.** After a sufficiently accurate 2-design block, further gates bring every sector with `p + p' ≤ k` within `θ` of
   Haar. The quantity followed is the relative entropy to the Haar-twirled state.
   - *Entropy production.* A stretch of gates lowers the entropy by at least a constant times the sum of the defects of its gates
     (`Tools/SweepProduction`, `Tools/SweepProductionJS`).
   - *Ordinary sectors* (`p = 0` or `p' = 0`). The path gap bounds the entropy of a block of sites by the gate defects in it
     (`Middle/PathFactor`, `Middle/ArbBlock`), and blocks are joined with a gluing inequality (`Middle/ArbGluing`, `SweepSharp/Glue`).
   - *Mixed sectors.* The part of the state in which some forward copy and some conjugate copy are maximally entangled reduces to the
     sector `(p − 1, p' − 1)`; the rest is handled like the ordinary sectors, using that the 2-design block made the weight of
     such pairs small (`RqcLean/Haar/Mixed/Pairing`, `Middle/ArbQSector`, `Middle/Pinch`, `Middle/ArbLevels`).
3. **Lift.** `cascadeLift` (`Cascade/Statement`, `Cascade/Proof`): if a circuit `S` has error at most `η₁` in every sector with
   `p + p' ≤ k`, and the inverse of a circuit `T` has error at most `η₂` there, then `S` followed by `T` has strong `k`-error at most
   `(2k + 1)(√(2η₁) + √(2η₂))`. There is no condition on `n`, `q` or `k`. `sErrLe_of_measure` is the same statement for two independent
   random circuits.
4. **Layout.** `S` is a 2-design block followed by a middle part, and `T` is a middle part followed by a 2-design block, so its inverse has
   the form of step 2. A target `ε` needs middle parts of accuracy `θ = ε²/(8(2k + 1)²)` (`SweepSharp/HeadlineSplit`). For random edges
   the two halves have the same law (`RandomEdge/CascadeProof`).

An older layout, a recursion over the number of queries with `k − 1` strong 2-design blocks and `k − 2` middle parts, is in
`Misc/Designs/StrongKDesign/` (`Recursion`, `Sandwich/`, `RandomEdge/Exp/IntervalW`).

The path gap enters only in step 2. The middle theorems take a number `Δ > 0` and the hypothesis `PathGapGe q k Δ` that `Δ` is a
lower bound on the gap (`Middle/PathGap`). The final theorems insert `Δ = (q − 1)²/(q² + 1)`, which is the exact gap for `q ≥ 2`,
`k ≥ 2` (`pathGapGe_value` in `Middle/PathGapValue`, from the library `PathGap`). It does not depend on `k`; the theorems with cost
`k log(2k)` need this. Statements with explicit constants contain this number.

## Which middle count is where

| Setting | Files | Count of a middle part, fixed `q`, `k`, `θ` |
|---|---|---|
| Any fixed circuit with enough connected windows that are `g`-sweeps (theorem `windowsKDesign`) | `ArbGapPinch{Statement,Free}`, `MiddleArbPinch*`, `Middle/Arb*`, `Middle/Cell*` | `O(log² n)` windows (`NarbP`) |
| Sweeps of a connected graph, brickwork in any dimension (`sweepSharpDesign`, `periodicDesign`, `rowGrid`, `rowExpander`) | `SweepSharp/` | `O(log n)` sweeps |
| Independent random maximum matchings of the complete graph (`matchingDesign`) | `Matching/` | `O(log n)` layers |
| Random edges of any connected graph with minimum cut `c` (theorems with suffix `ConstCasc`) | `RandomEdge/MatchedLog/`, `Tools/SetChain/`, `Tools/BellDefect/`, `RandomEdge/{SingleStatement, CutStatement, TreePacking}` | `O((E/c) log n)` gates, plus a constant times the 2-design count |
| Random edges of any connected graph (`randomEdgeMatchedLogLog`) | `RandomEdge/LogLog/`, `Tools/ScaleChain/`, `Tools/SetChain/SignChain` | `O(1 + log(1 + log n))` times the 2-design count |

Parts that several of these proofs share have their own folders: `Constants/` (constants and their polynomial bounds), `Criteria/` (the
per-window bounds as definitions, and the accuracy asked of the 2-design), `Graphs/` and `CutBounds/` (minimum cuts), and `KCopies/`
(entropy bounds for the twirls on `k` copies, by step of the proof). `RandomEdges/Step7SetProcess/` holds the one-gate inequality for
random edges.

Designed schedules (`Chosen/`) are counted in layers, not in repetitions; see the section on cost `k log(2k)`.

**General windows.** In `windowsKDesign` the windows may be sweeps of different graphs, with arbitrary gates between them. Its middle
theorem is `middleGSweepGapP`. Blocks of about `log n` sites cost a second factor `log n`. The files `MiddleArbConst*` and
`MiddleArbRoute*` hold constants and lemmas that `MiddleArbPinch*` uses.

**Random edges.** `randomEdgeMatchedLogConstCasc` (`RandomEdge/MatchedLog/CascStatement`) turns a 2-design count `T₂` into a strong
`k`-design count `C(q, k) (T₂ + (E/c) log n)` with the same error on both sides; the proof needs only the parallel error of two copies for `T₂` (`matchedLog_of_aFwdLe`). It uses the
lower bounds on `T₂` in `RandomEdge/Matched/`. At maximum degree `D` the second term is absorbed, at the price of a constant that depends on
`D` (`randomEdgeMatchedDegAnyConstCasc`). The gate counts for all-to-all circuits, stars, expanders and graphs of degree at most `q²`
(`Architectures/RandomEdges/DepthCasc{Statement,Proof}`) combine a known 2-design count with the same middle part (`matchedLog_middleK`,
`RandomEdge/MatchedLog/MiddleAt`). All these constants are explicit.

`randomEdgeMatchedErrDivNConst` (`RandomEdge/MatchedLog/ErrDivN`) is the case of 2-design error `θ/n`, where the lower bound on `T₂` absorbs the
term `(E/c) log n`: `C(q, k) T₂(θ/n)` gates on any connected graph.

`randomEdgeMatchedLogLog` gives `C(q, k) (1 + log(1 + log n)) T₂` gates on any connected graph, with the same
additive error on both sides and no term `(E/c) log n`. Its proof, too, needs only the parallel error of two copies for `T₂` (`matchedLogLog_of_aFwdLe`). The proof runs through the cut levels `κ = 2^j c` from large to small
(`Tools/ScaleChain/`), and `T₂` pays for each level through a lower bound from many disjoint cuts (`RandomEdge/LogLog/ManyCuts`). The
constant is existential.

## Strong relative-error designs

`RelErrorStatement` defines two-sided relative error in every sector `p + p' ≤ k` (`StrongRelLe`). It is equivalent to
`IsStrongRelativeDesign` (`Operational/Relative`, with the lemmas on adaptive experiments in `StrongRelAdaptive`). A Hilbert–Schmidt contraction by `δ` gives
relative error `δ q^(2nk)` (`relSandwich_of_contraction` in `RqcLean/Channel/HSToRelativeError`). For random matchings one layer contracts by
`(q + 1)²/(2(q² + 1))` (`matchLayer_norm` in `Matching/LayerNorm`, from the brickwork norm on the path), which gives `matchingRelDesign`
(`Architectures/Matchings/Complete/MatchingRelDesign`) in depth `O(nk + log(1/ε))` with explicit constants. No 2-design seed is used.

For a fixed circuit only the contraction is needed: `strongRelLe_of_chanList_contraction` in `StrongRelChannel` turns a contraction by `δ`
in every sector into relative error `δ q^(2nk)`. For brickwork on the open chain every layer after the first contracts by
`2q/(q² + 1)` (`Brickwork/RelNorm`), which gives `brickworkRelDesign` (`Architectures/Brickwork/BrickworkRelDesign`).

Depth of order `n` is necessary for every `k ≥ 2`: `matchingRelOrder` and `brickworkRelOrder` in `Designs/LowerBounds/RelativeDepth/`.

## Weak relative-error designs

Relative error of any ensemble is defined in `RelErrorStatement`: `WeakRelLe μ k ε` (copies of `U` only) and `StrongRelLe μ k ε` (copies of
`U` and `Ū`), both through the Choi matrices `secChoi`. The theorems on designs are stated with the equivalent `IsRelativeDesign` and
`IsStrongRelativeDesign`, the lower bounds that need only the upper half in one sector with `SecRelUpper`. The proofs use the `t`-fold Choi matrices (`RelDesignLe`, `RelIidDesignLe`,
in `RelDesign/ChoiForms`), and the criteria in `Designs/K2` the two-copy forms `MomentLe`, `MomentGe`, `RelErr` and `MomentBetween`;
`RelDesign/ErrorForms` proves that all of them are the same condition.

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
4. The two halves of the circuit together give the two-sided bound on the Choi matrix (`RqcLean/Channel/HSToRelativeError`, `ChoiBridge`, `Proof`; `RandomChoi`, `RandomProof`).
5. Random gates can miss a site. Each missed site costs a constant factor, and `(C(q, k)/c) log(n/ε)` further gates remove this cost (`RandomTouch`).

The merging inequality and the iteration are due to Li (arXiv:2612.28380), who treats all-to-all and 1D brickwork circuits.

## Other parts

`WeakLower/` (depth of order `log n` is necessary for weak designs), `LargeQ*` (Choi matrices of `t`-fold twirls and the
step from a bound on them to adaptive experiments; the theorems for large local dimension, conditional on
`LargeQSandwich`, are in `Misc/Designs/StrongKDesign/LargeQ*`), `Rows/` (definitions for blocks with a given expansion).

## Cost `k log(2k)`: sweeps, designed schedules, random matchings

These theorems have middle parts of count `O(k log(2k) log(2nk/θ))`, linear in `log n`, with constants that do not depend on `k`, because
the path gap does not.

- **Lift.** The two halves of step 4 above, so only two middle parts (`SweepSharp/HeadlineSplit`). The error of the lift is of the order of the
  square root of the parallel error.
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
- **Lower bounds** that no proof here uses are in `Designs/LowerBounds/`.

## Sources

The middle argument follows unpublished notes by Eisert, cited in docstrings as `Notes/strong_designs_lattice_rewrite.pdf` (not in the
repository), and `Notes/02_12_strong_designs_brickwork_arbitrary.tex`. The one-logarithm count on graphs follows
`Notes/13_12_single_log_middle_any_graph.tex`.

## Architecture-specific definitions that stay here or in `K2`

General files import them, so they cannot move to `Designs/Architectures/` without splitting Statement files.

| Definitions | File |
|---|---|
| expander conditions `MaxDegLe`, `EdgeExpansionGe` | `StrongDesign/ExpanderDefs` in `K2` |
| `GraphWin`, a window in which every edge of a graph fires | `Graph/ExpanderSingleLogStatement` |
| uniform edge weight `reW`, 2-design count `reT2` | `RandomEdge/ExpanderStatement` |
| all-to-all gate law `unifW`, `iidLaw` | `RandomEdge/AllToAllStatement` |
| constants `midEll`, `midKblk`, `midLam`, `etaMid` on a grid of `L^D` sites | `MiddleConst{,Statement}` |
| `D`-dimensional grid and brickwork | `Designs/K2/StrongDesign/Brickwork/` |
