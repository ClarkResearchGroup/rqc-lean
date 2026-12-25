# From strong 2-designs to `k`-designs

Library `StrongKDesign` (srcDir `Designs/Lift`; paths below are relative to `Designs/Lift/StrongKDesign/`). It proves that a circuit made
of a strong 2-design, two middle parts and another strong 2-design is a strong `k`-design, and it counts the gates of the middle parts. The
statements for specific architectures are in `Designs/Architectures/`; the results are listed in
[docs/theorems/strong_k_designs.tex](../../docs/theorems/strong_k_designs.tex).

## The argument

Notation: a strong `k`-design error bounds every adaptive experiment with at most `k` queries to `U`, `Uᵀ`, `U†`, `Ū`. A *sector*
`(p, p')` is the parallel application of `p` copies of `U` and `p'` copies of `Ū`. `θ` is the accuracy asked of a middle part.

1. **2-design blocks.** `Bridge2` turns the measurable-error bounds of `StrongDesign` into the error notions of `Defs` at `k = 2`.
2. **Middle parts.** After a sufficiently accurate 2-design block, further gates bring every sector with `p + p' ≤ k` within `θ` of
   Haar. The quantity followed is the relative entropy to the Haar-twirled state.
   - *Entropy production.* A stretch of gates lowers the entropy by at least a constant times the sum of the defects of its gates
     (`Tools/SweepProduction`, `Tools/SweepProductionJS`).
   - *Ordinary sectors* (`p = 0` or `p' = 0`). The path gap bounds the entropy of a block of sites by the gate defects in it
     (`Middle/PathFactor`, `Middle/ArbBlock`), and blocks are joined with a gluing inequality (`Middle/ArbGluing`, `SweepSharp/Glue`).
   - *Mixed sectors.* The part of the state in which some forward copy and some conjugate copy are maximally entangled reduces to the
     sector `(p − 1, p' − 1)`; the rest is handled like the ordinary sectors, using that the 2-design block made the weight of
     such pairs small (`Tools/MixedPairing`, `Middle/ArbQSector`, `Middle/Pinch`, `Middle/ArbLevels`).
3. **Lift.** `cascadeLift` (`Cascade/Statement`, `Cascade/Proof`): if a circuit `S` has error at most `η₁` in every sector with
   `p + p' ≤ k`, and the inverse of a circuit `T` has error at most `η₂` there, then `S` followed by `T` has strong `k`-error at most
   `(2k + 1)(√(2η₁) + √(2η₂))`. There is no condition on `n`, `q` or `k`. `sErrLe_of_measure` is the same statement for two independent
   random circuits.
4. **Layout.** `S` is a 2-design block followed by a middle part, and `T` is a middle part followed by a 2-design block, so its inverse has
   the form of step 2. A target `ε` needs middle parts of accuracy `θ = ε²/(8(2k + 1)²)` (`SweepSharp/HeadlineSplit`). For random edges
   the two halves have the same law (`RandomEdge/CascadeProof`).

Two theorems, `randomEdgeMatchedLogLog` and `randomEdgeMatchedErrDivN` (with its explicit form `randomEdgeMatchedErrDivNConst`), use a
recursion over the number of queries in place of steps 3 and 4. If a circuit starts and ends with a part of parallel error `η`, and
what is left after removing either of these parts has strong `(k − 1)`-error `δ`, then its strong `k`-error is at most `η + 2δ + 4√(2δ)`
(`iidLevelW`, `RandomEdge/Exp/SandwichW`, from the bounds in `Sandwich/`). The layout has `k − 1` strong 2-design blocks and `k − 2` middle parts in
alternation (`sErrLe_iidLawW_of_blocks`, `RandomEdge/Exp/IntervalW`). The same recursion for fixed circuits, with the theorems that use
it, is in `Misc/StrongKDesign/`.

The path gap (`Middle/PathGap`) enters only in step 2. It is positive for all `q ≥ 2`, `k ≥ 1` (`Middle/PathGapPos`) and
equals `(q − 1)²/(q² + 1)` for `q ≥ 2`, `k ≥ 2` (`Middle/PathGapValue`), so it does not depend on `k`. The theorems with cost `k log(2k)` use this value. The theorems with explicit constants write them in terms of `pathGap q k`, with no hypothesis on it.

## Which middle count is where

| Setting | Files | Count of a middle part, fixed `q`, `k`, `θ` |
|---|---|---|
| Any fixed circuit with enough connected windows that are `g`-sweeps (theorem `windowsKDesign`) | `ArbGapPinch{Statement,Free}`, `MiddleArbPinch*`, `Middle/Arb*`, `Middle/Cell*` | `O(log² n)` windows (`NarbP`) |
| Sweeps of a connected graph, brickwork in any dimension (`sweepSharpDesign`, `periodicDesign`, `rowGrid`, `rowExpander`) | `SweepSharp/` | `O(log n)` sweeps |
| Independent random maximum matchings of the complete graph (`matchingDesign`) | `Matching/` | `O(log n)` layers |
| Random edges of any connected graph with minimum cut `c` (theorems with suffix `ConstCasc`) | `RandomEdge/MatchedLog/`, `Tools/SetChain/`, `Tools/BellDefect/`, `RandomEdge/{SingleStatement, CutStatement, TreePacking}` | `O((E/c) log n)` gates, plus a constant times the 2-design count |
| Random edges of any connected graph (`randomEdgeMatchedLogLog`) | `RandomEdge/LogLog/`, `Tools/ScaleChain/`, `Tools/SetChain/SignChain` | `O(1 + log(1 + log n))` times the 2-design count |

Designed schedules (`Chosen/`) are counted in layers, not in repetitions; see the section on cost `k log(2k)`.

**General windows.** In `windowsKDesign` the windows may be sweeps of different graphs, with arbitrary gates between them. Its middle
theorem is `middleGSweepGapP`. Blocks of about `log n` sites cost a second factor `log n`. The files `MiddleArbConst*` and
`MiddleArbRoute*` hold constants and lemmas that `MiddleArbPinch*` uses.

**Random edges.** `randomEdgeMatchedLogConstCasc` (`RandomEdge/MatchedLog/CascStatement`) turns a 2-design count `T₂` into a strong
`k`-design count `C(q, k) (T₂ + (E/c) log n)` with the same error on both sides; for `T₂` it needs only the parallel error of two copies. The proof uses the
lower bounds on `T₂` in `RandomEdge/Matched/`. At maximum degree `D` the second term is absorbed, at the price of a constant that depends on
`D` (`randomEdgeMatchedDegAnyConstCasc`). The gate counts for all-to-all circuits, stars, expanders and graphs of degree at most `q²`
(`Architectures/RandomEdges/DepthCasc{Statement,Proof}`) combine a known 2-design count with the same middle part (`matchedLog_middleK`,
`RandomEdge/MatchedLog/MiddleAt`). All these constants are explicit.

`randomEdgeMatchedErrDivNConst` (`RandomEdge/MatchedLog/ErrDivN`) is the case of 2-design error `θ/n`, where the lower bound on `T₂` absorbs the
term `(E/c) log n`: `C(q, k) T₂(θ/n)` gates on any connected graph, for `k ≥ 3`. It is derived from `randomEdgeMatchedLogConst`
(`RandomEdge/MatchedLog/Main`), the version of the matched theorem with the recursion over queries.

`randomEdgeMatchedLogLog` gives `C(q, k) (1 + log(1 + log n)) T₂` gates on any connected graph for `k ≥ 3`, with the same strong
additive error on both sides and no term `(E/c) log n`. The proof runs through the cut levels `κ = 2^j c` from large to small
(`Tools/ScaleChain/`), and `T₂` pays for each level through a lower bound from many disjoint cuts (`RandomEdge/LogLog/ManyCuts`). The
constant is existential.

## Strong relative-error designs

`StrongRelStatement` defines two-sided relative error in every sector `p + p' ≤ k` (`StrongRelLe`) and its form for adaptive experiments
(`StrongRelProbLe`); `StrongRelAdaptive` derives the second from the first for any ensemble. A Hilbert–Schmidt contraction by `δ` gives
relative error `δ q^(2nk)` (`relSandwich_of_contraction` in `RelDesign/RelSandwich`). For random matchings one layer contracts by
`(q + 1)²/(2(q² + 1))` (`matchLayer_norm` in `Matching/LayerNorm`, from the brickwork norm on the path), which gives `matchingRelDesign`
(`Architectures/Matchings/Complete/MatchingRelDesign`) in depth `O(nk + log(1/ε))` with explicit constants. No 2-design seed is used.

Depth `n/2` is necessary for `ε ≤ 1` and every `k ≥ 2`, for random circuits in layers on any geometry (`strongRelDepthHalf` in
`StrongRelLower`). The test is the weight of an operator on single sites (`StrongDesign/Core/SiteWeight`): one layer keeps at least the
fraction `2/(q² + 1)` of it, while a Haar unitary leaves `n(q² − 1)/(q^(2n) − 1)`. `matchingRelOrder` puts both bounds together.

For a fixed circuit only the contraction is needed: `strongRelLe_of_chanList_contraction` in `StrongRelChannel` turns a contraction by `δ`
in every sector into relative error `δ q^(2nk)`. For brickwork on the open chain every layer after the first contracts by
`2q/(q² + 1)` (`Brickwork/RelNorm`), which gives `brickworkRelDesign` and, with the lower bound, `brickworkRelOrder`
(`Architectures/Brickwork/BrickworkRelDesign`).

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

`WeakLower/` (depth of order `log n` is necessary for weak designs), `LargeQ*` (Choi matrices of `t`-fold twirls and the
step from a bound on them to adaptive experiments; the theorems for large local dimension, conditional on
`LargeQSandwich`, are in `Misc/StrongKDesign/LargeQ*`), `Rows/` (definitions for blocks with a given expansion).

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
- **Depth lower bound** (`OrderLower/`): a rank count, independent of the path gap.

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
