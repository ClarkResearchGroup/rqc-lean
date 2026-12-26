# Misc

Results that are proved and still compile but are not on the main line of the repository. Most were superseded
by an asymptotically better result elsewhere in the repository; the rest are side projects, special cases, or general theory that the main line does not use.
Rule used for the sort (owner, 2026-12-13): a result with better constants but worse asymptotics than another
result goes here; constants alone do not keep a result in the main line.

## Layout and build

- `<Lib>` below is the library of the original file before 25 Dec 2026; the folders of `Misc/Designs/` keep those names although the main line
  is now one library `Designs` with other folders. A file that was `<Group>/<Lib>/<Path>.lean` (module `<Lib>.<Path>`) is now `Misc/<Lib>/<Path>.lean`, module
  `Misc.<Lib>.<Path>`; for the design libraries (`StrongDesign`, `StrongKDesign`, `BlockEquilibration`, `Architectures`, `Trees`) and
  `Sharpenings` it is `Misc/Designs/<Lib>/<Path>.lean`, module `Misc.Designs.<Lib>.<Path>`. Namespaces and declaration names
  did not change.
- `lake build Misc` builds everything here (not a default target). `lake build MiscAudit` prints the axioms of the
  results here; those `#print axioms` lines were moved out of `Audit.lean`, `HeadlineAudit.lean` and
  `Designs/TwoCopies/ConnectedBlocksAudit.lean`.
- Files here may import the main line; nothing outside `Misc/` imports `Misc`.
- Statement files that moved here are no longer part of the audit surface of the main line.

## Contents

| Group | Folders |
|---|---|
| Unitary designs | `Designs/` |
| Adaptive tests | `AdaptiveTests/` |
| Core library | `RqcLean/` |
| Monitored circuits | `ExactEntropy/`, `EntropyRates/`, `Noisy/` |
| Higher moments | `BrauerLevels/`, `BrickworkGap/`, `NewEigenvalues/` |
| Perfect-matching ensemble | `PcgLean/` |

### Unitary designs (`Designs/`)

Paths in this table are relative to `Misc/Designs/`. It lists results, not every helper file.

| Folder / files | What it proves | Why it is here |
|---|---|---|
| `BlockEquilibration/WallCost*` | Wall-cost refinement of the relative-error window bound, explicit brickwork and hypercube ratios, counterexamples on gate order; `BrickworkCircuitStatement`, `BrickworkLowerStatement` (with `BrickworkLower/`, `Quantum/Brickwork*`): the 1D brickwork ratio for the circuit, and a lower bound on its relative error with exact finite-`n` amplitudes | Refinement nothing downstream uses |
| `Sharpenings/RandomEdge*` | Random edges with better constants (`twoDesignRandomEdgesSharp`, `twoDesignExpansionSharp`, `twoDesignAllToAllSharp`, `twoDesignStarSharp`), from the profile bound `profileAbar`, `strongDesignRandomEdgeProfile` | `twoDesignRandomEdges` and its corollaries go through the core criteria |
| `Sharpenings/BrickworkSpeed*` | One-dimensional brickwork in depth `L (q² + 1)/(q² − 1) + O(√(L log(L/ε)) + log(L/ε))`, `5L/3` for qubits (`twoDesignBrickworkLineSpeed`, `twoDesignBrickworkLineRate`) | `twoDesignBrickwork` covers one dimension and goes through the core criteria |
| `Sharpenings/Grid2D*` | Brickwork on the `L × L` grid in `9 L + 9 log(L²/ε)` periods of four layers (`twoDesignGrid2Windows`, `twoDesignGrid2Brickwork`) | `twoDesignBrickwork` holds in every dimension and goes through the core criteria |
| `Sharpenings/Connectivity*` | The connectivity criterion with advantage `n(n − 1)/2 · (1 − c γ (1 − γ/4))^R`, `γ = ((q − 1)/(q + 1))²` (`connectivityPairs`): for qubits `(9.3/c) log(n²/(2ε))` blocks instead of `(18/c) log(n/ε)` | `connectivityTheorem` has the simpler proof and the smaller `log n` term |
| `Sharpenings/ColouringRate*` | The relative-error criterion in terms of random two-colourings of the parts of a partition: `(10.5/α) log(61n/ε) + 2` blocks for qubits (`colouringCriterionQubit`), `8.5 log(17.2n/ε)` always connected blocks (`connectedCriterionQubit`), and `α/2 ≤ κ ≤ 2.4 α` for the crossing rate `κ` | `relativeCriterion` has the simpler condition; at equal rates `κ = α` it has about the same coefficient of `log(1/ε)` and twice that of `log n`, and neither bound is smaller for every block |
| `Sharpenings/PairsStar*` | `(9/2) n log(8n/ε)` random pairs (`twoDesignAllToAllHalf`), `9 (n − 1) log(5n/ε)` random edges of a star (`twoDesignStarHalf`), a sharper bound for queries in the same direction (`twoDesignSameSharp`) | `twoDesignAllToAll`, `twoDesignStar` go through the core criteria |
| `Sharpenings/Universal*` | Any architecture in `3.11 n + O(log(n/ε))` connected windows (`strongDesignUniversalSharp`), one-dimensional brickwork in depth `6.22 L + O(log(L/ε))` (`twoDesignBrickworkLineSharp`) | `strongDesignUniversal`, `twoDesignBrickwork` go through the core criteria |
| `Sharpenings/{Wall, BlockFree, Expansion, Hypercube}*` | Counts from the wall time (`strongDesignWall`), without blocks (`strongDesignBlockFree`), for expanding blocks (`strongDesignExpansion`, `strongDesignHypercube`) | Covered by `blockCriterion` and `wallBlocks` up to constants |
| `Architectures/CompleteGraph/`, `Architectures/RandomEdges/Window*`, `StrongKDesign/RandomEdge/Window/` | All-to-all with a designed schedule (`completeKDesignLogGap`); two cliques joined by few edges (`windowTwoPart`) | Special cases, not needed on the main line |
| `Architectures/RelativeWindows*` | Relative error for fixed circuits through the crossing rate: `10 log(16qn²/ε)` connected windows (`relativeDesignWindows`), `D`-dimensional brickwork (`relativeDesignBrickwork`) | `relativeDesignFixedSchedule` (from `BlockEquilibration.designCorollary`) has the smaller `log n` term and improves with `q` |
| `Architectures/Sweeps/ChosenSchedule` | A schedule chosen for the graph, with the strong 2-error and the (1,1) error bounded together (`chosenSchedule`) | `twoDesignChosen` bounds the strong 2-error, which implies the other bound (`mErrLe_of_sErrLe_two`) |
| `StrongKDesign/{StrongRelStatement, StrongRelAdaptive, Matching/RelStatement, Brickwork/RelStatement}`, `Architectures/Matchings/Complete/MatchingRelDesign`, `Architectures/Brickwork/BrickworkRelDesign` | `StrongRelProbLe`: strong relative error for adaptive experiments, for expectation functionals, with `matchingRelDesignAdaptive` and `brickworkRelDesignAdaptive` | `matchingRelDesign_all`, `brickworkRelDesign_all` say the same with `ApproxDesign.IsStrongRelativeDesign` |
| `StrongKDesign/IntervalProj/{SmoothingProof, Numerics, DblBound, Doubling, ChoiFloor, SweepSmoothing, Smoothing, FourthMoment, RegionBounds, Operator, SweepContraction, DoubledWeight, Weight, WeightPow, Matching, LightCone}` | An independent proof of `WeakRelSweep` that smooths the Choi matrix by sweeps on two copies of the sites (`weakRelSweep_smoothing`) | `relKDesign` contains `WeakRelSweep` as a special case, with a constant that depends on `q` only |
| `StrongKDesign/RelDesign/{LargePair, CellAverage, CellDep, CopyPerm, OneGate}`, `Misc/RqcLean/Channel/CellDepolariser` | A gate that joins two blocks, one of them with at least `100 k! + 3` sites, has gap at least `59/100` (`pairGapAt_of_large`); `hsN_regionCE_pair_le_of_large` needs only `100 k! ≤ q^(b − 1)` for a block of `b` sites | `pairGapAt_mergeP` holds for blocks of every size |
| `StrongKDesign/RelDesignStatement`, `StrongKDesign/RelDesign/Proof` | Weak additive error of every architecture (`relKDesignWeak`) | `relKDesign`: relative error implies additive error (`ApproxDesign.IsRelativeDesign.isWeakDesign`) |
| `LowerBounds/RelErrorForms` | `IidChoiLe`, `MixedRelLe`: the earlier hypotheses of the lower bounds for relative error, and their equivalence with `SecRelUpper` | The theorems use `SecRelUpper` (`Designs/Model/RelativeErrorStatement`) |
| `Architectures/Sweeps/MatchingProfile*` | Sweeps counted by the matching profile weight `W_G` (`matchingProfileK2`, `matchingProfileSweepK`) | `profileK2` uses edge boundaries |
| `Sharpenings/InfluenceBlocks*` | `influenceBlocksSharp`: independent blocks with all pair influences at least `c`, with rates that depend on `q` and on the query directions in place of `1 − c/18` | `influenceBlocks` has a simpler statement and is a corollary of the two core criteria |
| `Sharpenings/TreeDesign*` | `strongDesignTreeSharp`: `(treeTau + 1)(5/2 log(n/ε) + 1)` random edges of a tree | `strongDesignTree` has `100 · treeTau · log(n/ε)` and goes through the core criteria |
| `Sharpenings/PoissonHit` | `annAdvantage_le_of_poisson_hit`: a hitting time in continuous time gives a strong 2-design directly | The main line uses a fixed number of gates and the influence criterion |
| `Sharpenings/LayerMoment/` | Strong relative-error `k`-designs without a burn-in, with the moment `m_k` of the trace of a two-site gate: one-dimensional brickwork in depth `1 + ((n + 2) k log q + ((n − 2)/2) log m_k + log(1/ε))/log((q² + 1)/(2q))` (`brickworkRelDesignMoment`), random matchings (`matchingRelDesignMoment`). Smaller than the main-line counts for `k = 2` and for few sites | `brickworkRelDesign` and `matchingRelDesign` have a smaller main term for `k ≥ 3`, up to a factor 2 for large `k` |
| `Sharpenings/BurnInProduct` | The burn-in criterion for any product of two independent parts: a weak relative-error design followed by a contraction is a strong relative-error design (`isStrongRelativeDesign_mulLaw`) | The designs on the main line use `isStrongRelativeDesign_of_burnIn_count` directly |
| `Sharpenings/Merge/` | A gate merges two blocks with weight at least `11/20` for qubits and `1 − 2/(q² + 1)` for `q ≥ 3`, for all block sizes and every `k` (`mergingBound`); `relKDesign` with the constant `200000 log₂ q` in place of `4 · 10¹¹ log q` (`relKDesignSharp`); one-dimensional brickwork with a coefficient of `log(n/ε)` that does not depend on `k` (`relKDesignBrickwork`), and with half the coefficient of `log n` for parallel queries (`brickworkWeakParallel`) | `relKDesign` has a shorter proof and its potential also serves random edges |
| `Sharpenings/Sharp1D/` | Weak relative-error `k`-designs from one-dimensional brickwork in depth `log(n/ε)/log((q² + 1)/(2q)) + 160 log(1 + log(n/ε)) + 10⁹ (k log(2k) log q)²` (`brickworkWeakRelSharp`): the best possible coefficient of `log(n/ε)`, for every `k` | `relKDesign` holds for every architecture; for `k = 2`, `relativeDesignBrickwork1D` has a much shorter proof |
| `Sharpenings/PairsLargeK/` | `14000 n k log(2k) (log n + 9 log(kq/ε) + 100)` gates on uniformly random pairs, for `n` at least 100 times the last bracket (`randomPairsLargeK`); the entropy of a block from any strong relative-error design (`Drel_haarCE_le_of_strongRelativeDesign`) | `randomEdgeAllToAllConstCasc` has the constant `3·10⁷ (1 + log q)²`, but holds for every `n` and has a simpler count |
| `Sharpenings/GridSpeed/` | Brickwork on the `D`-dimensional grid: strong 2-designs in depth `D L/v` plus lower-order terms in `L`, `v = (q² − 1)/(q² + 1)` (`gridSpeedTwoDesign`), and `k`-designs with leading term `2 D L/v` (`gridSpeedKDesign`); depth at least `log(n/(2(T + 1)ε))/(2 log(q + 1/q))` for weak relative error, for every circuit of `T` layers (`relativeDepthLower`, `relativeGatesLower`) | `twoDesignBrickwork` has `134 D³ L`, but goes through the core criteria and has only the first power of `log(n/ε)` |
| `Sharpenings/PairsRelative/` | Uniformly random pairs, two queries, weak relative error: `c n log(n/ε)` gates for every `c > (q² + 1)/(2(q² − 1))`, `5/6` for qubits, and `n ≥ n₀(q, c)` (`relativeDesignPairsSharp`) | `relativeDesignAllToAll` (`10 n log(16 q n²/ε)`) holds for all `n` and is a short corollary of the relative-error criterion |
| `Sharpenings/MatchingsHoles/` | Random perfect matchings, two queries: `2.67 log n + 2.13 log(1/ε) + 17.1` layers for qubits, `n ≥ (20q)⁴`; the coefficient of `log n` is that of the lower bound `twoDesignPerfectMatchingsLower` (`twoDesignPerfectMatchingsLarge`); a criterion for queries in opposite directions with the average over the schedules inside the distance (`RandomSchedule.advantage_opposite_le_osc`) | `twoDesignPerfectMatchings` holds for all even `n ≥ 10` and has a proof of half the length |
| `Sharpenings/MatchingsRelative/` | Random perfect matchings, two queries, weak relative error: `log(n/ε)/log((q² + 1)/2)` layers up to explicit lower-order terms, `1.09 log(n/ε)` for qubits, if `n ≥ 40000 q² log(n/ε)` (`relativeDesignMatchingsSharp`); the leading term is that of the lower bound `relativeDepthLowerMatchings` | `relativeDesignMatchings` (`20 log(16 q n²/ε)`) holds for all even `n` and goes through the core criteria |
| `Sharpenings/PairsStrong/` | Uniformly random pairs, two queries, strong additive error: `(q² + 1)/(2(q² − 1)) · n (3/2 log n + log(1/ε))` gates up to explicit lower-order terms, `1.25 n log n + 0.83 n log(1/ε)` for qubits, if `n ≥ (50q)²` (`twoDesignPairsSharp`); both coefficients are those of the lower bound `twoDesignPairsLower` | `twoDesignAllToAll` goes through the core criteria; `twoDesignAllToAllHalf` holds for all `n ≥ 2` |
| `ExactTwoDesigns/` | One-dimensional circuits that are exact strong 2-designs, with error 0 for two queries: `n` layers of brickwork with independent gates whose laws depend on the position, if there is a perfect tensor on two sites (`exactBrickwork`), which holds for odd `q` and `q = 4` (`perfectTensorOdd`, `perfectTensorFour`); `n − 2` layers have error at least `1 − 1/q` for every joint law of the gates (`exactBrickworkLower`); `2n + 1` layers for an even number of qubits, where the gates of a block of four sites and three layers are chosen together (`exactQubitChain`) | The gates are not Haar random, so it is not a statement about random circuits |
| `StrongDesign/{Theorem3a, Theorem3b*, Coins, StrongAssembly, WindowLists, StrongStatement, ProofStrong}`, `StrongDesign/DepthStatement` | Depth bounds from the number of connected windows (`theorem3a`) and from cut sizes (`theorem3b`, `corollary3b`, `strongDesignTheorem`) | The core criteria (`blockCriterion`, `wallBlocks`) cover them up to constants |
| `StrongDesign/Potential/`, `Architectures/Matchings/RandomMatchings` | The potential `min_o (m₀+1) D_o/((Ω_o−1)(m₀+M_o))` for the voter model: the one-conflict inequality (`lemmaA`), the isoperimetric constant (`lemmaBb`), independent random blocks (`theoremVAvg`) and random matchings (`randomMatchingsAll`) | `Moving.window_le`, `Moving.edge_le` (`Designs/TwoCopies/WeightFunction/MovingWeights`); `twoDesignMatchings` |
| `StrongDesign/{TheoremV*, WallProof}`, `Architectures/Matchings/{MatchingLayer, TheoremVMatch}` | Older block theorem for fixed blocks (`theoremV`), random perfect matchings (`randomMatchings`), the wall version of Theorem 3b | `theoremW` (sweeps of a bounded-degree graph); `twoDesignMatchings`; `wallBlocks` |
| `StrongDesign/RandomEdge/{Hit, Restart}*`, `.../FillStatement` | Random edges from a hitting time or a fill time (`strongDesignRandomEdgeHit`, `strongDesignRandomEdgeFill`) | `influenceBlocks` and `annAdvantage_le_of_hit` (`Designs/Strong/Additive/SecondMoments/RandomEdges/HittingBound`) |
| `StrongDesign/RandomEdge/{TheoremU, Statement, StrongStatement, ProofStrong, Proof}`, `StrongKDesign/RandomEdge/Exp/IidK2W` | Random edges from the sparsest cut (`strongDesignRandomEdge`, `k2_iidLawW`), and the general bound behind it (`theoremU`) | `annAdvantage_le_of_cutW_min` and `k2_iidLawW_min` (any edge weights), `twoDesignRandomEdges` (uniform edges of a graph); for `theoremU`, `theoremU_aux` and `strongDesignRandomEdgeVol` |
| `Architectures/Grid/` | Two-dimensional grid (`strongDesignGrid`, `gridBrickwork`, `lightconeGrid`); brickwork in `D` dimensions with larger constants (`gridDBrickwork`, `gridDBrickworkDepthMeas`) | `twoDesignBrickworkWindows`, `twoDesignBrickwork`, `gridDLightcone` |
| `BlockEquilibration/{RandomEdgeStatement, RandomEdge/}` | Relative error of the sign chain for independent random edges: `(18/c_G) log(17.2 n/ε)` gates for qubits, `c_G` the smallest weight of a cut (`theoremR`, `theoremRDepth`, `theoremRQubit`) | `relativeDesignEdges` is about the circuit itself and goes through the core criterion |
| `StrongDesign/{RandomEdgeStatement, PropR, CompleteK1}` | One forward and one backward query, random edges: bounds from the smallest weight of a cut (`propR1`) and from the sparsest cut (`propR4`), and sharper constants for qubits on the complete graph (`completeK1`, `completeK1Tau`) | `twoDesignRandomEdges`, `twoDesignAllToAll` cover all pairs of queries and go through the core criteria |
| `StrongDesign/{RandomStrongStatement, ProofRandomStrong}` | Random edges of a graph of bounded degree (`strongDesignRandomEdgeDeg`) | Special case of `strongDesignRandomEdgeVol` |
| `StrongDesign/{MeasurableStatement, ProofMeasurable}` | `strongDesign{RandomEdge, RandomEdgeDeg, Theorem}Meas`: theorems of this folder in measurable error | Companions of superseded theorems |
| `StrongDesign/Theorem4*` | Strong 2-design depth for g-windows (`StrongDesign.theorem4`) | Beaten by `TheoremW` / `StrongDesignBoundedDegree`.  |
| `StrongKDesign/LargeQ{Statement,Proof,Arith}` | Strong k-designs for q ≥ 8k(k−1), forward-only or backward-only queries (`largeQTheorem`, `largeQTradeoff`) | Assumes an unproved relative-design hypothesis (`LargeQSandwich`) |
| `StrongKDesign/RandomLayer/` | All-to-all strong k-design, first route (`allToAllKDesignGap`, depth ~ n log³n · Λ²) | Beaten by `randomEdgeAllToAllConstCasc` (n k log(2k) log(2nk/ε)) |
| `Architectures/AllToAll/`, `StrongKDesign/RandomEdge/{Annealed, Witness}/`, `StrongKDesign/Witness/` | All-to-all strong k-designs with explicit constants: `allToAllKDesignAnnealed` (n log² n), `allToAllKDesignWitness` (n log n for large n) | `randomEdgeAllToAllConstCasc` has n k log(2k) log(2nk/ε) gates at every n, with the explicit constant 3·10⁷ (1 + log q)² |
| `Architectures/RandomEdges/AllToAllExplicit` | All-to-all strong k-design after 700 · middleC(q, k) · n log(n/ε) gates, at every n (`randomEdgeAllToAllExplicit`) | `randomEdgeAllToAllConstCasc` depends on k only through k log(2k) and log k; here the constant grows very fast with k and is larger already at k = 2 for qubits |
| `Architectures/Star/` | Star, explicit constants, large n (`starKDesignWitness`) | `randomEdgeStarConstCasc` |
| `Architectures/Expander/RandomEdgeExp*`, `Architectures/RandomEdges/RandomEdgeExpanderFree`, `StrongKDesign/RandomEdge/Exp/` | Random edges of an expander, explicit constants (`randomEdgeExpanderKGapAll`) | `randomEdgeExpansionConstCasc` |
| `Architectures/RandomEdges/{RandomEdgeGraph*, RandomEdgeSingle*, RandomEdgeCut*, RandomEdgeExp/}` | Random edges of any connected graph, explicit constants: a 2-design count at a smaller error plus a middle term (`randomEdgeGraphKLift`, `randomEdgeGraphKLiftSingle`, `randomEdgeGraphKLiftCut`, `randomEdgeGraphKGapCut`, `randomEdgeGraphKGapDeg`) | `randomEdgeMatchedLogConstCasc` has the same error on both sides; `randomEdgeExpansionConstCasc` and `randomEdgeDiamConstCasc` replace the gate counts |
| `Architectures/RandomEdges/Matched*` | Earlier matched reductions from k to 2, with explicit constants or extra logarithms (`randomEdgeStrongMatched{,Range,Poly}`, `randomEdgeMatchedDeg`, `randomEdgeUpperDeg`, `randomEdgeMatchedExpander{,Const,Same}`, `randomEdgeMatchedComplete{,Const}`) | `randomEdgeMatchedLogConstCasc`, `randomEdgeMatchedDegAnyConstCasc`, `randomEdgeMatchedExpanderExConstCasc`, `randomEdgeMatchedAllToAllExConstCasc` |
| `StrongKDesign/ArbGap{Statement,Free,RouteStatement,RouteFree}` | General-architecture and row statements with middle counts `Narb` and `NarbR` (`ArbWindowsKGap(R)`, `PathRowKGap(R)`, `ExpanderRowKGap(R)`, `PathStairKGap(R)`, `PathBrickKGap(R)`) | The middle count `NarbP` of `windowsKDesign` is better in k on the log²n term with the same order in n, ε |
| `StrongKDesign/WeakLogRoute*`, `Architectures/Brickwork/WeakLog*`, `StrongKDesign/RandomEdge/{Assembly, WeakCut}` | Weak additive k-designs with explicit constants: O(log(n/ε)) windows or brickwork sweeps (`weakGSweepLogGapR`, `weakBrickworkSweepsLogGap`), O(log(n/ε)/c) random edges (`weakRandomEdgeCutGap`) | `relKDesign` and `relRandomEdge` have the same order in n and ε for the stronger relative error, on every architecture and without the factor g² of the first two; their constants are existential |
| `Architectures/Expander/ExpanderSweep*` | One sweep of an expander, repeated: O(log² n) repetitions, O(log n) for large n (`expanderKSweepGap`) | `rowExpander` has O(log n) sweeps at every n |
| `Architectures/Sweeps/`, `Architectures/Matchings/`, `StrongKDesign/{Chosen, IntervalProj, Matching}/` | Versions of the k log(2k) theorems whose constant may depend on k: `periodicDesignFixedK`, `row{Diam, PathCycle, Tree, DaryTree, Expander, Grid}FixedK`, `Chosen.chosenRow{Tree, Expander, Complete}FixedK`, `Chosen.chosenDesignGap`, `matchingDesignGap`, `IntervalProj.weakRelSweepGap` | They follow from the theorems without the suffix, whose constants do not depend on k |
| `Architectures/Sweeps/ChosenRows{,Statement}` | A schedule chosen for a tree, an expander or the complete graph (`Chosen.chosenRow{Tree, Expander, Complete}`) | Corollaries of `Chosen.chosenDesign`, which holds for every connected graph of bounded degree |
| `StrongKDesign/WeakProof` | Weak additive k-designs in O(log²(n/ε)) sweeps (`weakGSweepGap`, `weakBrickworkSweepsGap`) | The single-log versions (`WeakLog*`) are asymptotically better. |
| `StrongKDesign/{ArbGapPinch*, ArbStatement, ArbProof, NoOS, Interval, Recursion, Hyp, Sandwich/, Ladder*, Cells/Ladder, MiddleArbFree, MiddleArbRoute*, MiddleArbPinchConst}`, `StrongKDesign/Middle/{Arb*, OrdinaryRoute}` | Fixed circuits with enough connected windows, from `k − 1` strong 2-designs with `k − 2` middle parts between them (`arbBlocksKGapP`, `arbWindowsKGapP`, `arbWindowsK`); the recursion over the number of queries behind them (`interval_sErrLe`), with the one-sided sandwiching bound (`oneSidedSandwich`) and earlier middle counts (`middleGSweep_pathGap`, `middleGSweep_pathGapR`) | `windowsKDesign` uses the same middle count `NarbP`, with two 2-designs and two middle parts for every k |
| `Architectures/Brickwork/{Brickwork*, NoOS, Numeric}`, `StrongKDesign/{Brickwork/, MiddleConst*}`, `StrongKDesign/Middle/{SectorInduction, Recursion, QSector, Gluing, IndepGlue, Region*, Lemma52*, LocalProj, MixedDischarge, PathBlock, SweepBrickwork}`, `StrongKDesign/Sandwich/Assembly3` | Brickwork in `D` dimensions with explicit constants (`brickworkKDepthGap`, `brickworkKSweepsGap`), its middle theorem with O(log² n) sweeps (`middleBrickwork_explicit`), and the bound on adaptive experiments by parallel sectors for fixed circuits (`oneSidedSandwich`) | `rowGrid`: depth linear in L with cost `k log(2k) log(2nk/ε)`; its constant is existential |
| `Architectures/Sweeps/{Profile*, SweepRows*}`, `StrongKDesign/{SweepStatement, Rows/}`, `StrongKDesign/Middle/Sweep{Middle, Log, QSector}`, `StrongKDesign/Tools/{SweepProductionJS, BellDefect/Sweep*}`, `StrongKDesign/SweepSharp/{ColourBurn, ColourLemma, LocalSweep}` | Consecutive sweeps of any connected graph with explicit constants (`sweepDesignK`, `profileSweepK`, `sweepAnyGraphK`, `sweepExpanderK`, `sweepBrickworkK`), and the middle theorem `middleSweep` with O(log n) sweeps for fixed k (`middleSweepLog`) | `sweepSharpDesign`, `periodicProfileDesign`, `rowExpander` and `rowGrid` have a better dependence on k; their constants are existential |
| `Architectures/Expander/{ExpanderLog*, ExpanderSingleLog*, BlockSweep, BlockMiddle/, Cells/, TileTree, Quotient, WinStatement}`, `StrongKDesign/{BlockMiddle/, Graph/, Witness/}` | Bounded-degree expanders with explicit constants: O(log n) sweeps for large n (`expanderGraphKGapS`, `expanderGraphKGapAll`), and a designed schedule of depth O(log n) (`expanderKDesignLogGap`, which assumes Win's spanning-tree criterion `WinSpanningTree`) | `rowExpander` (sweeps) and `Chosen.chosenDesign` (designed schedule, no unproved hypothesis; `Chosen.chosenRowExpander` in `Architectures/Sweeps/` is the case of expanders); their constants are existential |
| `Architectures/RandomEdges/{Depth*, MatchedExpander*}`, `StrongKDesign/RandomEdge/{MatchedLog/, Exp/{IntervalW, SandwichW}, Matched/Convert}` | Random edges, from `k − 1` strong 2-designs: `randomEdgeExpansion`, `randomEdgeExpansionDeg`, `randomEdgeAllToAll`, `randomEdgeStar`, `randomEdgeDiam`, `randomEdgeMatchedLog`, `randomEdgeMatchedLogConst`, `randomEdgeMatchedDegAny`, `randomEdgeMatchedExpanderEx`, `randomEdgeMatchedAllToAllEx`, and the versions with suffix `Const` | The theorems with suffix `ConstCasc` have counts of the same form, hold for k ≥ 2, and the matched ones need only the parallel error of two copies |
| `Architectures/TwoDesign*` | Strong 2-designs in special cases: a typical sample of random pairs (`twoDesignTypicalAllToAll`), sweeps of an expander (`twoDesignExpanderSweeps`), one-dimensional brickwork (`twoDesignBrickworkLine`), random sites on a grid (`twoDesignGridRandomSites`) | Special cases of `twoDesignTypical`, `profileK2`, `twoDesignBrickwork` and `twoDesignGridRandom` up to constants |
| `StrongKDesign/Middle/{PathGap, PathGapSanity, PathGapValue, PathGapPos, PathGapPos/}`, `../RqcLean/Entropy/ProjectionGap` | The path gap as a symbol `pathGap q k`, its value (`pathGap_eq`), and a proof that it is positive that does not use the value (`pathGap_pos`) | `pathGapGe_value`: the main line writes the value `(q − 1)²/(q² + 1)`. Statements in `Misc/` with explicit constants still use the symbol |
| `BlockEquilibration/RandomEdge/{Labels, Algebra}` | Moves and cut counts of signed labellings, scalar inequalities | Used only by `BlockEquilibration/RandomEdge/Main` and `Sharpenings/ColouringRate` |
| `StrongKDesign/Tools/SweepProduction` | Entropy produced by a sweep, relative-entropy form through the BKM metric (`sum_Drel_sweep_le_vnEntropy_of_overlap`) | `sum_qjs_sweep_le_vnEntropy_of_overlap` (Jensen–Shannon form) has no index constant |
| `StrongKDesign/Tools/SetChain/` | Weighted count and decay with the number of edges as time scale (`weighted_count`, `setChain_decay`) | Special case of `weighted_count_cut`, `setChain_decay_cut` |
| `StrongKDesign/RandomEdge/Chan` | Decay of the averaged channel and parallel error from a static inequality (`parErrLe_iidLawW_of_static`) | Used only by `StrongKDesign/RandomEdge/Assembly` |
| `StrongKDesign/RandomEdge/Matched/{UntouchedSites, CouponLower}` | Lower bound for random edges from the sites that no gate has touched, one copy: `T ≥ (E/(8d)) (log m − 6)` if `m` sites have degree at most `d` (`Coupon.couponLower`), `T ≥ (n/32) (log n − 7)` on every graph with an edge (`Coupon.couponLower_all`) | `lowDegree_lower` (`Designs/CutBounds/ManyCuts.lean`): `T ≥ (E/(4d)) (log m − 9)` for `k ≥ 2`. The one-copy bounds also hold for `k = 1` |
| `Trees/CrossingBound` | Crossing a path with quiet side branches, voter chain on a general graph with weights (`crossing_seed_hit`) | No user: `treeVoterLower` needs only that the branches along the path are quiet |
| `Trees/Star/Est` | Weakly good sites with a relaxed threshold (`IsDaryTree.riseEv_half_le`, `IsDaryTree.wkAt_of_not_riseEv`) | No user |
| `StrongKDesign/StrongRel{Lower*, Test}`, `StrongDesign/Core/SiteWeight` | Strong relative error `ε` at order `k ≥ 2` for circuits of `T` layers: `(2/(q² + 1))^T ≤ (1 + ε) n(q² − 1)/(q^(2n) − 1)` (`strongRelDepthLower`), about `1.51 n` layers for qubits, and `T ≥ n/2` for `ε ≤ 1` (`strongRelDepthHalf`) | `mixedRandomBound` has the same order in `n` (`0.86 n` for qubits), bounds the gates at every site and does not need layers |

### Adaptive tests (`AdaptiveTests/`)

General theory of experiments that query a channel several times in sequence, with the outcomes of earlier queries available
later. It does not mention designs or circuits and imports only `RqcLean`. Its users are
`Sandwich/`, `BlockMiddle/Tv` and `RandomEdge/Matched/Convert` in `Misc/Designs/StrongKDesign/`.

| File | What it proves |
|---|---|
| `Strategy` | Strategies, co-strategies and testers for `r` rounds (`IsStrategy`, `IsCoStrategy`, `IsTester`) and the normalization of their pairing |
| `StrategyDuality` | Gutoski–Watrous dualities: a bound on all testers gives a dominating strategy (`exists_strategy_of_tester_le`), positive envelopes (`exists_posEnvelope`); compactness and convexity |
| `Link` | Vectorization, the link operator of a sequence of queries is a strategy (`isStrategy_linkOp`), and its form as a parallel query after a permutation of wires (`reindex_wireSwap_linkOp`) |
| `PositiveLink`, `LinkAvg` | The positive map on testers given by a positive operator (`posSemidef_linkMapL`), its form for a unitary channel (`linkMapL_vecProj`), and its exchange with integrals (`linearMap_mint`) |
| `CoStrategyConj` | Co-strategies are preserved by conjugation with local operators (`IsCoStrategy.conj_localOp`) |
| `TesterRepresent` | Every sequential experiment is given by a tester (`exists_isTester_trace_mul_seqOutput`) |
| `TesterRealize` | Every tester is realized by a sequential experiment (`IsTester.exists_seqRealization`) |
| `TesterPerturb`, `EffectFactor` | An effect dominated by `H + E` is close to one dominated by `H` (`exists_uniform_perturb`), and such an effect is an effect on a state (`exists_sqrt_factor_effect`) |

### Core library (`RqcLean/`)

Parts of the core library that no main-line result uses. Files here import only `RqcLean` and each other. The users are
`Misc/Designs/StrongKDesign/{Witness, RandomEdge/Witness, Graph/Cells}/` (explicit
constants for all-to-all circuits and for expanders) and `Misc/Designs/StrongKDesign/Middle/PathGapPos`.

| File | What it proves | Why it is here |
|---|---|---|
| `Entropy/BlockCE` | The block conditional expectation of a projection (`isCondExp_blockCE`), the compression bound `D(QρQ‖F(QρQ)) ≤ D(ρ‖Eρ)` (`Drel_compress_le`), relative entropies of blocks | Used only by the witness bounds |
| `Entropy/FamilyPinch` | Relative entropy after pinching by commuting projections, bounded by the blocks and the weight of the bad patterns (`IsProjFamily.Drel_famPinch_le_witness`) | As above |
| `Entropy/PatternCE` | The conditional expectation of a family of patterns (`PatData.isCondExp_patCE`) | Used only by the cell construction for expanders |
| `Entropy/ProjectionGap` | Spectral gap of a sum of projections, in particular of a chain in which only neighbours do not commute (`symProj_gap_chain`, `hsGap_chain`) | Used only by the proof that the path gap is positive without its value (`Middle/PathGapPos`) |
| `Entropy/Transport` | Contraction of the Jensen–Shannon divergence when a block is moved from a projection to its complement (`TransportData.qjs_transport_le`) | As above |
| `Entropy/TwoPoint` | Relative entropy of a pattern conditional expectation for one and two members (`PriorBounds.Drel_two_le`) | As above |
| `Graph/{ClusterWalk, ClusterCongestion}` | Closed walks through clusters of a graph (`exists_closedWalk_card`) and their congestion (`sum_good_le_congestion`) | As above |
| `Probability/IIDSkipCount` | Hoeffding bound for the number of successful skip blocks of i.i.d. words (`sum_skipBlock_count_le`) | No user |

### Monitored circuits

| Folder / files | What it proves | Why it is here |
|---|---|---|
| `ExactEntropy/{VarianceConditional*, VarianceUnconditional*, VarianceThetaFree*, PoincareBridge, ThetaFree/VarianceBound, Variance/Moment*}`, `ExactEntropy/Conc{,ThetaFree}Statement`, `EntropyRates/Conc{,ThetaFree}Proof` | Variance bounds Var1, Var2, Var2′ and the concentration bounds `theoremConc`, `theoremConc2` | The log-free variance bound Var3 and `theoremConc3` are asymptotically better (no log² factor) |
| `ExactEntropy/{Proof, Main, MainCleanAll}`, `EntropyRates/{Profiles/Main, Theorem3Proof}` | Theorems 1, 2, 3, 3′ of the mean entropy (rate notes 1–3) | Theorem 4 (`EntropyRates/Proof.lean`) and `theoremMeanAllTau` are asymptotically better. |
| `Noisy/SingleKrausProof` | `NoisyStatement.Ex_trace_sq_of_P`, a second proof of `Rqc.HaarStep.Ex_trace_sq` | The core proves the same formula directly |

### Higher moments

| Folder / files | What it proves | Why it is here |
|---|---|---|
| `NewEigenvalues/` (whole library) | Spectral facts about the moment operator of the 3-site, q = 2 brickwork (positivity, beta integrals, arcsine law, kernels) | Side project; the main theorems of its note are not formalized; nothing imports it |
| `BrickworkGap/Staircase/` | Parts of Section 3 of arXiv 2411.13739 (staircase eigenvalue bound) | Unfinished: Lemma 17 and Theorem 19 are not assembled |
| `BrauerLevels/SmallQ/` | Structural and no-go results for q < t (no block-adapted basis) | Side results; the main Brauer-level theorems do not use them |

### Perfect-matching ensemble

| Folder / files | What it proves | Why it is here |
|---|---|---|
| `PcgLean/` (whole library) | L^p → L² bound for the perfect-matching ensemble on a ring (`PCG.thm11`, conditional on Conjecture A; `PCG.thm11_q2`, unconditional at q = 2 by a checked certificate) | Side project from an outside line of work; not connected to the rest |

Where only part of a main-line file was superseded, the file here has the corresponding path under `Misc/` and imports the main-line one.
