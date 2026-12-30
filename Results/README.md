# Statements of the theorems on unitary designs

The files here contain definitions and statements, no proofs. Every statement is a `def ... : Prop`; the theorem that proves it
is in `Designs/`, and `HeadlineAudit.lean` checks each pair. To know what is proved, read `Definitions/`, the statement, and the
definitions of circuits and graphs that it imports from `Designs/`; all files needed for this end in `Statement.lean` (about 40 for all
statements together, most of them short) and import only Mathlib and each other. An overview of the results in ordinary language is in the [README](../README.md) of the
repository, and the rules for this folder are in [MAP.md](../MAP.md).

A circuit of two-site Haar random gates acts on `n` sites of dimension `q`. *Strong* means that the experiment may query `U`,
its transpose, its adjoint and its complex conjugate, *weak* that it queries only `U`. *Additive* error `ε` means that the experiment
tells the circuit from a Haar random unitary with probability at most `1/2 + ε/2`; *relative* error says that every outcome of every
experiment has the right probability up to a factor `1 ± ε`. The precise definitions are in `Definitions/Designs.lean` and
`Definitions/DesignVariants.lean`. In all of them the type of each query is fixed in advance; `Definitions/CoherentDesigns.lean` defines
designs against queries whose type is chosen in superposition (*coherent* designs), and states how the two notions are related. A
coherent design is a strong design with the same error. The theorems in `Strong/Additive/HigherMoments/` prove coherent designs.

`Constants.lean` has the constants that occur in the bounds; what they are made of is in `ConstantsInternal.lean`.

## Index

A dash means that there is no theorem for this case alone in this folder; the rows on general circuits, on sweeps of a graph and on random
edges of a graph still apply to it.

| Circuit | Strong, additive, k = 2 | Strong, additive, every k | Relative error | Lower bounds |
|---|---|---|---|---|
| criteria for a general circuit | `influenceUpper`, `connectivityTheorem`, `blockCriterion`, `influenceTime`, `strongDesignUniversal` | `cascadeLift`, `quadraticLift`, `windowsKDesign` | weak: `relativeCriterion` (k = 2), `relativeDesignFixedSchedule` (k = 2), `anticoncentrationRelative` (k = 2), `anticoncentrationRelativeLayers` (k = 2), `relIndependentSteps`, `relKDesign`, `relWindowsBoundary`; strong: `weakToStrongRelative`, `strongRelKDesign` | additive: `influenceLower` (k = 2), `gateCountLower`, `siteGatesErrorLower`; weak relative: `relativeConverse` (k = 2), `relCutOrderLower`, `relCutSizeOrderLower`, `relSiteOrderLower`, `relativeGatesLowerSharp`, `relativeDepthLowerSharp`; strong relative: `mixedFixedBound`, `mixedRandomBound`, `strongRelFixedOrder`, `strongRelDepthOrder` |
| sweeps of a graph | `diameterDesign`, `repeatedSweepDesign`, `profileK2` | `sweepSharpDesign`, `periodicDesign`, `rowDiam`, `periodicProfileDesign` | weak: `weakRelSweep` | every fixed schedule: `weakDepthNecessary`, `orderDepthLower` |
| schedule chosen for the graph | `twoDesignChosen` | `chosenDesign` | - | - |
| brickwork in D dimensions | `twoDesignBrickwork` | `rowGrid` | weak: `relativeDesignBrickwork1D` (D = 1, k = 2), `relBrickworkLinear` (D = 1, every k, order `k + log n`), `relGridBrickwork` (every D); strong: `brickworkRelDesign`, `brickworkRelOrder` (D = 1), `strongRelBrickworkOrder` (D = 1), `strongRelGridOrder` (every D), `gridBrickworkRelDesign` (every D) | additive: `gridDBrickworkDepthLower` (k = 2), `brickworkDepthLower` (D = 1), `brickworkWeakDepthLower` (D = 1, weak designs); weak relative: `relBrickworkOrderLower` (D = 1); strong relative: `brickworkRelOrder`, `brickworkRelDepthLower` (D = 1), `strongRelDepthOrder` (every D) |
| path, cycle, tree, expander: sweeps | - | `rowPathCycle`, `rowTree`, `rowDaryTree`, `rowExpander` | - | additive: `treeSlowDesign` (trees of qubits of large degree) |
| random edges of a graph | `twoDesignRandomEdges`, `twoDesignDiam` | `randomEdgeMatchedLogLog`, `randomEdgeSharpLogLog`, `randomEdgeSharpDesign`, `randomEdgeMatchedLogPoly`, `randomEdgeMatchedDegAnyPoly`, `randomEdgeMatchedErrDivNConst`, `randomEdgeExpansionConstCasc`, `randomEdgeExpansionDegConstCasc`, `randomEdgeDiamConstCasc` | weak: `relativeDesignEdges` (k = 2), `anticoncentrationRelativeRandomEdges` (k = 2), `relRandomEdge`, `relRandomEdgeBoundary`, `relRandomEdgeOrder` (exact order for `k ≥ log n`), `relRandomEdgeMatchedCut`, `relRandomEdgeMatchedAdd`, `relRandomEdgeMatched`; strong: `strongRelRandomEdge`, `strongRelRandomEdgeGraph` | additive: `randomEdgeLower`, `orderGraphLower`, `nestedCuts_design`; weak relative: `relRandomEdgeOrderLower`, `relRandomEdgeBoundaryLower`; strong relative: `strongRelCutOrder`, `strongRelMinCutOrder` |
| random pairs of sites | `twoDesignAllToAll` | `randomEdgeAllToAllConstCasc` | weak: `relRandomPairsLinear` (order `n (k + log n)`); strong: `randomPairsRelDesign`, `strongRelRandomPairs` (every n) | additive: `randomEdgeLowerComplete`, `twoDesignPairsLower` (strong); weak relative: `relativeDesignPairsLowerCount`; strong relative: `strongRelRandomPairsOrder` |
| star, path, grid: random edges | `twoDesignStar`, `twoDesignPath`, `twoDesignGridRandom` | `randomEdgeStarConstCasc` | weak: `relativeDesignTree` (k = 2; star and path), `relGridRandomEdge` (path and grid, every k) | additive: `randomEdgeLowerStar`, `randomEdgeLowerPath` |
| complete trees: random edges | `strongDesignTreeModerate`, `strongDesignTree` | - | weak: `relativeDesignTree` (k = 2; every tree) | additive: `treeDesignLower` (k = 2) |
| hypercube, one layer per dimension | `twoDesignHypercube` | - | - | - |
| layers of random maximum matchings (perfect if n is even) | `twoDesignMatchings`, `twoDesignPerfectMatchings` | `matchingDesign` | weak: `relMatching`, `relMatchingRate`, `relMatchingLinear` (order `k + log n`); strong: `matchingRelDesign`, `matchingRelOrder`, `strongRelMatchingOrder` | additive: `matchingDepthLower`, `orderMatchingLower`, `twoDesignPerfectMatchingsLower` (strong; n even); weak relative: `relativeDepthLowerMatchings`, `relMatchingOrderLower`; strong relative: `matchingRelOrder`, `strongRelDepthOrder` |

Not a statement about designs: `windowGap` and `windowProductGap` in `SpectralGap.lean` bound the spectral gap of every circuit that connects
all sites below by an absolute constant, for every `q`, `n` and `k`. For gates on random pairs of sites the gap is the smallest probability that
a gate crosses a cut, up to a constant that depends only on `q` (`randomGateGap`, `randomGateGapUpper`). For two copies `twoCopyWindowGap` and `twoCopyWindowProductGap` have the best
constant for each `q` and `n`, `(2q/(q² + 1)) cos(π/n)`. It is the norm for one period of one-dimensional brickwork
(`brickworkTwoCopyNorm`), so this circuit has the smallest gap among all circuits that connect `n` sites (`brickworkExtremalTwoCopies`).

Weak designs with additive error follow from relative error (`relativeImpliesWeak`). All lower bounds in `LowerBounds/GateCount.lean` and
`LowerBounds/WeakAdditiveBrickwork.lean`, and
`randomEdgeLower`, `randomEdgeLowerComplete` and `randomEdgeLowerStar` in `LowerBounds/Geometry.lean`, hold already for weak designs with
additive error. `gridDBrickworkDepthLower`, `randomEdgeLowerPath`, `nestedCuts_design`, the diameter bound in `randomEdgeLower`, and
`LowerBounds/ChainDepth.lean`, `LowerBounds/StrongRelativeOrder.lean` and `LowerBounds/TwoDesignsSharp.lean` need strong designs.

## All statements

The proof of each statement has the same name with a small first letter, except `nestedCuts_design` for `NestedCutsDesign`. Seven proofs are in a
namespace of their own: `OrderLower.orderDepthLower`, `OrderLower.orderGraphLower`, `OrderLower.orderMatchingLower`,
`RelativeOrder.relRandomEdgeOrderLower`, `RelativeOrder.relCutOrderLower`, `RelativeOrder.relBrickworkOrderLower` and `StrongDesign.TreeSlow.treeSlowDesign`.

### `SpectralGap.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `WindowGap` | The spectral gap of every circuit that connects all sites. For every list of gates on `n ≥ 2` sites with connected graph, every `q ≥ 2` and every `k`, the `k`-copy average of the circuit differs from that of a Haar random unitary by at most `√(2q/(q² + 1))` (qubits: `√(4/5)`) in the operator norm for the Hilbert–Schmidt inner product. | `Designs/Weak/Relative/HigherMoments/Merging/WindowGap.lean` |
| `WindowProductGap` | The gap of a product of different windows: with `T` disjoint blocks of gates, each of which connects all sites, the squared norm is at most `(2q/(q² + 1))^T`. | `Designs/Weak/Relative/HigherMoments/Merging/WindowGap.lean` |
| `RandomGateGap` | The spectral gap of random gates with any distribution of the pairs of sites. If every cut is crossed with probability at least `c`, then for every `k` the average over `T` gates differs from that of a Haar random unitary by at most `(1 − c (q − 1)² / (2 (q² + 1)))^T` in operator norm (qubits: `(1 − c/10)^T`). | `Designs/Strong/Relative/RandomGateGap.lean` |
| `RandomGateGapUpper` | The gap of random gates is at most the smallest cut: if the norm for one gate on two copies is at most `1 − c`, then every cut is crossed with probability at least `c`. | `Designs/Strong/Relative/RandomGateGap.lean` |
| `TwoCopyWindowGap` | The spectral gap for two copies, for every circuit that connects all sites: on two copies the difference in `WindowGap` has operator norm at most `2q/(q² + 1) · cos(π/n)`. This constant is the best possible for each `n` and `q`. | `Designs/Weak/Relative/SecondMoments/WindowGap.lean` |
| `TwoCopyWindowProductGap` | The gap for two copies of a product of different windows: with `T` disjoint windows the squared norm is at most `(2q/(q² + 1) · cos(π/n))^(2T)`. | `Designs/Weak/Relative/SecondMoments/WindowGap.lean` |
| `BrickworkTwoCopyNorm` | The norm for one period of brickwork on two copies: for either parity of the first layer it is exactly `2q/(q² + 1) · cos(π/n)`. | `Designs/Weak/Relative/SecondMoments/BrickworkExtremal.lean` |
| `BrickworkExtremalTwoCopies` | One-dimensional brickwork is extremal for two copies: every bound on the norm for one period of brickwork on an open chain of `n` sites holds for every circuit whose gates connect the `n` sites. | `Designs/Weak/Relative/SecondMoments/BrickworkExtremal.lean` |

### `Strong/Additive/SecondMoments/Criteria.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `InfluenceUpper` | Influence criterion, upper bound. With one forward and one backward query the advantage of every experiment is at most `(q² + 1)/(q² - 1)` times the sum, over all ordered pairs of sites `(u, v)` including `u = v`, of the Haar value of the influence minus the influence of `u` on `v`. | `Designs/TwoCopies/Criteria/CriteriaProof.lean` |
| `InfluenceLower` | Influence criterion, lower bound. For one forward and one backward query and every pair of sites `u, v`, some experiment has advantage at least the Haar value of the influence minus the influence of `u` on `v`. | `Designs/TwoCopies/Criteria/CriteriaProof.lean` |
| `ConnectivityTheorem` | Connectivity criterion. | `Designs/TwoCopies/Criteria/CriteriaProof.lean` |
| `BlockCriterion` | Independent random blocks. | `Designs/TwoCopies/ConflictCounts/BlockCriterionProof.lean` |
| `InfluenceTime` | The 2-design time is the time in which a local operator spreads to every site, up to a logarithm. | `Designs/TwoCopies/ConflictCounts/BlockCriterionProof.lean` |
| `StrongDesignUniversal` | Any fixed schedule. | `Designs/TwoCopies/WeightFunction/WindowDesigns.lean` |

### `Strong/Additive/SecondMoments/Sweeps/AnyGraph.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `DiameterDesign` | Sweeps of a graph, count from the diameter. | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnified.lean` |
| `RepeatedSweepDesign` | Sweeps with every edge once, count from the diameter (corollary of `DiameterDesign`). | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnified.lean` |
| `ProfileK2` | Sweeps of a graph, count from the edge boundaries. In a connected graph of maximum degree at most `Δ`, `boundaryR₂ Δ G ε = 24 Δ ∑_{s ≤ n/2} 1/b(s) + 26 log (2n/ε)` windows that each have every edge of `G` at least once give a strong `ε`-approximate 2-design; `b(s)` is the least number of edges between a set and its complement when both have at least `s` sites (`edgeProfile`). | `Designs/Strong/Additive/SecondMoments/Sweeps/Profile.lean` |
| `TwoDesignChosen` | A schedule chosen for the graph. For every connected graph of maximum degree at most `Δ` and every `ε` there is a schedule of depth at most `C (diam G + log (n/ε))` on the edges of the graph that gives a strong `ε`-approximate 2-design. | `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Proof.lean` |

### `Strong/Additive/SecondMoments/Sweeps/Architectures.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `TwoDesignBrickwork` | Brickwork on the `D`-dimensional grid of side `L`. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |

### `Strong/Additive/SecondMoments/RandomEdges/AnyGraph.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `TwoDesignRandomEdges` | Random edges of a graph, count from the edge expansion. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignDiam` | Random edges of a graph, count from the diameter. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |

### `Strong/Additive/SecondMoments/RandomEdges/Architectures.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `TwoDesignAllToAll` | All-to-all. `T ≥ 17 n log (2n/ε)` gates, each on a uniformly random pair of sites, form a strong `ε`-approximate 2-design. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignHypercube` | Hypercube on `n = 2^d` sites. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignStar` | Star. `T ≥ 34 (n - 1) log (2n/ε)` uniformly random edges of a star form a strong `ε`-approximate 2-design. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignPath` | Path. `T ≥ 8 (n - 1)² + 18 (n - 1) log (2n/ε)` uniformly random edges of the path on `n` sites form a strong `ε`-approximate 2-design. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignGridRandom` | Grid. `T ≥ 24 D² L E + 18 E log (2n/ε)` uniformly random edges of the `D`-dimensional grid of side `L` form a strong `ε`-approximate 2-design; `n = L^D` is the number of sites and `E` the number of edges. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |

### `Strong/Additive/SecondMoments/Matchings.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `TwoDesignMatchings` | Random matchings. `R ≥ 136 log (2n/ε)` layers form a strong `ε`-approximate 2-design. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignPerfectMatchings` | Random perfect matchings, `n ≥ 10` even. `(2 log n + log (2/ε)) / log (1/ρ)` layers form a strong `ε`-approximate 2-design for `ε ≤ 1`, with `ρ = 1/2 + 2u/3 - u²/6` and `u = 2/(q² + 1)`. For qubits `ρ = 0.74`, that is `6.64 log n + 3.32 log (1/ε) + 2.31` layers. | `Designs/Strong/Additive/SecondMoments/Matchings/Sharp/Design.lean` |

### `Strong/Additive/SecondMoments/Trees.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `StrongDesignTreeModerate` | Random edges of a tree of moderate degree. | `Designs/Strong/Additive/SecondMoments/Trees/Hit/Design.lean` |
| `StrongDesignTree` | Random edges of a tree of large degree. For `d ≥ 200 (q² + 1) H log d`, `T ≥ 100 · treeTau q n d H · log (n/ε)` uniformly random edges of the complete `d`-ary tree of height `H ≥ 1` form a strong `ε`-approximate 2-design. | `Designs/Strong/Additive/SecondMoments/Trees/DesignProof.lean` |
| `TreeDesignLower` | Random edges of a tree of large degree, lower bound. | `Designs/Strong/Additive/SecondMoments/Trees/DesignLower.lean` |
| `TreeSlowDesign` | Sweeps of the `b`-ary tree of qubits, `b ≥ 17`, are slow. | `Designs/Strong/Additive/SecondMoments/Trees/SlowSweeps/Proof.lean` |

### `Strong/Additive/HigherMoments/Criteria.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `CascadeLift` | Joining two halves. | `Designs/KCopies/TwoHalves/Lift.lean` |
| `QuadraticLift` | Joining two halves, with an error of second order. | `Designs/KCopies/TwoHalves/Lift.lean` |
| `WindowsKDesign` | Coherent `k`-designs for general fixed circuits. | `Designs/Strong/Additive/HigherMoments/Criteria/Design.lean` |

### `Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `SweepSharpDesign` | From 2-designs to `k`-designs, for sweeps of a graph. | `Designs/Strong/Additive/HigherMoments/Sweeps/Design.lean` |
| `PeriodicDesign` | Repeated sweep. | `Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweep.lean` |
| `RowDiam` | Repeated sweep, maximum degree at most `q² + 1`: `R ≥ C (diam G + k log(2k) log(2nk/ε))` consecutive repetitions suffice (corollary of `PeriodicDesign`). | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `PeriodicProfileDesign` | Repeated sweep, count from the edge boundaries, for a connected graph `G` of maximum degree at most `Δ`: `R ≥ 48 Δ boundarySum G + sweepC q (2Δ + 1) · k log(2k) log(2nk/ε)` repetitions suffice. | `Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweep.lean` |
| `ChosenDesign` | Coherent `k`-designs from a schedule chosen for the graph. For every connected graph of maximum degree at most `Δ`, every `k ≥ 2` and every `ε` there is a schedule of depth at most `C (diam G + k log (2nk/ε))` on the edges of the graph that gives a coherent `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Design.lean` |

### `Strong/Additive/HigherMoments/Sweeps/Architectures.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RowGrid` | Brickwork in `D` dimensions, side `L`: `2 D s` layers with `s ≥ C (L + rowA k n ε)`, `n = L^D`, form a coherent `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowPathCycle` | Paths and cycles (connected graphs of degree at most `2`): `R ≥ C (n + rowA k n ε)` repetitions. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowTree` | Trees of height `H` and maximum degree at most `Δ ≤ q² + 1`: `R ≥ C (H + rowA k n ε)` repetitions. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowDaryTree` | Complete `b`-ary trees, `2 ≤ b ≤ q²`: `R ≥ C · rowA k n ε` repetitions, because the height is at most of order `log n`. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowExpander` | Expanders: for maximum degree at most `Δ` and edge expansion at least `h > 0`, `R ≥ (96 Δ / h + sweepC q (2Δ + 1)) · rowA k n ε` repetitions. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |

### `Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RandomEdgeMatchedLogLog` | From a 2-design to a `k`-design of the same error `θ ≤ 1/4`, factor `log log n`, for any connected graph: `100 C(q) k log²(2k) (1 + log(1 + log n)) T₂` gates, `C(q) = randomEdgeLogLogC q`. | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLogPolynomialInK/Design.lean` |
| `RandomEdgeSharpLogLog` | The same with `log log n` on a 2-design of constant error only: `2 T₁ + C(q) k log(2k) ((1 + log(1 + log n)) T₂ + (E/c) log(2k/θ))` gates, `T₁` the 2-design count at error `θ⁴/(160000 k⁶)`, `T₂` at error `1/4`. | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLogPolynomialInK/Design.lean` |
| `RandomEdgeSharpDesign` | From a 2-design to a `k`-design, polynomial in `k`: `2 T₂ + C(q) (E/c) k log(2k) log(2nk/θ)` random edges of any connected graph form a coherent `θ`-approximate `k`-design, `T₂` the 2-design count at error `θ⁴/(160000 k⁶)`, `C(q) = randomEdgePolyC q`. | `Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/Design.lean` |
| `RandomEdgeMatchedLogPoly` | The same with one error `θ ≤ 1/4` on both sides: `25 C(q) k log²(2k) (T₂ + (E/c) log n)` gates. | `Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/Design.lean` |
| `RandomEdgeMatchedDegAnyPoly` | The same at maximum degree at most `D`: `25 (16 D + 226) C(q) k log²(2k) T₂` gates. | `Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/Design.lean` |
| `RandomEdgeMatchedErrDivNConst` | From a 2-design to a `k`-design of error `θ/n`, constant factor. | `Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverN.lean` |
| `RandomEdgeExpansionConstCasc` | Random edges of a graph with edge expansion at least `h`: `T ≥ 4 · 10⁹ (1 + log q)² · (E/h) k log(2k) log(2nk/ε)` gates form a coherent `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |
| `RandomEdgeExpansionDegConstCasc` | Random edges of a graph with edge expansion at least `h` and maximum degree at most `d`: `T ≥ 2 · 10⁹ (1 + log q)² · (d/h) n k log(2k) log(2nk/ε)` gates form a coherent `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |
| `RandomEdgeDiamConstCasc` | Random edges of a connected graph of maximum degree at most `q²`: `T ≥ 2 (1 + q²) (mcS q + 2 · 10⁹ (1 + log q)²) · k log(2k) · E (diam G + log (2k/ε))` gates form a coherent `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |

### `Strong/Additive/HigherMoments/RandomEdges/Architectures.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RandomEdgeAllToAllConstCasc` | All-to-all random circuits: `T ≥ 4 · 10⁹ (1 + log q)² · n k log(2k) log(2nk/ε)` gates on uniformly random pairs of sites form a coherent `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |
| `RandomEdgeStarConstCasc` | Random edges of a star: `T ≥ 4 · 10⁹ (1 + log q)² · n k log(2k) log(2nk/ε)` gates form a coherent `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |

### `Strong/Additive/HigherMoments/Matchings.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `MatchingDesign` | Coherent `k`-designs from independent random matchings. `T ≥ C k log(2k) log(2nk/ε)` layers suffice, where `C` depends on `q` only. | `Designs/Strong/Additive/HigherMoments/Matchings/Design.lean` |

### `Strong/Relative.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `MatchingRelDesign` | Strong relative-error `k`-designs from independent random matchings, for every `r > 2 / (q² + 1)`, `k ≥ 1`, `ε ≤ 1` and `n ≥ n₀(q, r)`, in depth `(n k log q + log (1/ε)) / log (1/r) + 10⁷ log(q) (k min(L, n) + L log n)`, where `L = log(2k)`. | `Designs/Strong/Relative/Matchings/Design.lean` |
| `RandomPairsRelDesign` | Strong relative-error `k`-designs from uniformly random pairs of sites, for every `γ < (q² − 1) / (q² + 1)`, `k ≥ 1`, `ε ≤ 1` and `n ≥ n₀(q, γ)`: `n ((n k log q + log (1/ε)) / (2 γ) + 2 · 10⁶ log(q) (k min(L, n) + L log n))` gates. | `Designs/Strong/Relative/RandomPairsDesign.lean` |
| `BrickworkRelDesign` | Strong relative-error `k`-designs from one-dimensional brickwork, for `k ≥ 1`, `n ≥ 2` and `ε ≤ 1`, in depth `(n k log q + log (1/ε)) / log ((q² + 1) / (2 q)) + 5 · 10⁶ log(q) (k min(L, n) + L log n)`, where `L = log(2k)`. | `Designs/Strong/Relative/BrickworkDesign.lean` |
| `StrongRelBrickworkOrder` | Strong relative-error `k`-designs from one-dimensional brickwork, for `q ≥ 2`, `n ≥ 2`, `k ≥ 1` and `ε ≤ 1`, in depth `C (n k / log (1 + k) + log (1/ε))` with a constant `C` that is not explicit. | `Designs/Strong/Relative/DegreeDecay/Theorem19.lean` |
| `StrongRelMatchingOrder` | Strong relative-error `k`-designs from independent random matchings, for `q ≥ 2`, `n ≥ 2`, `k ≥ 1` and `ε ≤ 1`, in depth `C (n k / log (1 + min n k) + log (1/ε))` with a constant `C` that is not explicit. | `Designs/Strong/Relative/DegreeDecay/Matchings/Design.lean` |
| `StrongRelGridOrder` | Strong relative-error `k`-designs from brickwork on a grid with `n = L^D` sites, for `q ≥ 2`, `D ≥ 1`, `k ≥ 1`, `ε ≤ 1` and side `L ≥ C (1 + log k)`, in depth `2 D C (n k / log (1 + k) + log (1/ε))` with a constant `C` that depends on `q` and `D` and is not explicit. The two layers of a direction follow each other. | `Designs/Strong/Relative/DegreeDecay/Grid/Design.lean` |
| `WeakToStrongRelative` | Weak relative error implies strong relative error, for every ensemble of unitaries on `n` sites: a weak `k`-design with relative error `δ` is a strong `k`-design with relative error `q^(2nk) δ`. | `Designs/Strong/Relative/FromWeak.lean` |
| `StrongRelKDesign` | Strong relative-error `k`-designs on every architecture. For `q ≥ 2` and `k ≥ 1`, every fixed schedule on `n ≥ 2` sites that contains `K ≥ 2 (n k log q + log (1/ε)) / log ((q² + 1) / (2 q)) + 3 · 10⁶ log(q) (k min(L, n) + L log n)` disjoint windows, where `L = log(2k)`, is a strong `k`-design with relative error `ε ≤ 1`. For qubits the first term is less than `6.3 n k + 9 log (1/ε)`. | `Designs/Strong/Relative/EveryArchitecture.lean` |
| `StrongRelRandomEdge` | Strong relative-error `k`-designs from random edges with any distribution of the pairs: `T ≥ (1/c) (2 (q² + 1)/(q − 1)² (n k log q + log (1/ε)) + 3 · 10⁶ log(q) (k min(L, n) + L log n))` gates, where `L = log(2k)` and every cut has weight at least `c > 0`. For qubits `2 (q² + 1)/(q − 1)² = 10`. | `Designs/Strong/Relative/EveryArchitecture.lean` |
| `GridBrickworkRelDesign` | Strong relative-error `k`-designs from brickwork in `D` dimensions, side `L`, `n = L^D` sites: `2 D s` layers, where `s` is at least the number of windows in `StrongRelKDesign`. | `Designs/Strong/Relative/EveryArchitecture.lean` |
| `StrongRelRandomEdgeGraph` | Strong relative-error `k`-designs from uniformly random edges of a connected graph with `E` edges and edge connectivity at least `m ≥ 1`: the number of gates in `StrongRelRandomEdge` with `1/c = E/m`. | `Designs/Strong/Relative/EveryArchitecture.lean` |
| `StrongRelRandomPairs` | Strong relative-error `k`-designs from uniformly random pairs of sites, for all `n ≥ 2`: the number of gates in `StrongRelRandomEdge` with `1/c = n/2`. | `Designs/Strong/Relative/EveryArchitecture.lean` |
| `MatchingRelOrder` | Linear depth from both sides, random matchings. For `k ≥ 2` and `ε > 0`, `T` independent random matching layers form a strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always if `T ≥ (2 n k log q + log (1/ε)) / log (2 (q² + 1) / (q + 1)²)`. | `Designs/LowerBounds/RelativeDepth/Proof.lean` |
| `BrickworkRelOrder` | Linear depth from both sides, one-dimensional brickwork. For `k ≥ 2` and `ε > 0`, `T` layers of brickwork form a strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always if `T ≥ 1 + (2 n k log q + log (1/ε)) / log ((q² + 1) / (2 q))`. | `Designs/LowerBounds/RelativeDepth/Proof.lean` |

### `Weak/Additive.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RelativeImpliesWeak` | A design with relative error `ε` is a weak design with additive error `ε / 2`: if every outcome of every experiment that queries only `U` has the right probability up to a factor `1 ± ε`, then Bob is right with probability at most `1/2 + ε/4`. | `Designs/Operational/Strong.lean` |

### `Weak/AdditiveFromRelative.lean`

Additive error here is the diamond norm between the `t`-copy channels (`DiamondLe` in `Definitions/AdditiveError.lean`), for queries to `U`
made in parallel. `IsWeakDesign` also allows adaptive experiments, so these theorems do not give weak designs in that sense.

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `AdditiveOfRelativeRoundTrip` | Additive error from the relative error of the round trip. If the round trip has relative error `ε²`, then the diamond norm of `Φ_ν - Φ_Haar`, for `t` parallel queries to `U`, is at most `ε`. | `Designs/Operational/AdditiveFromRelative.lean` |
| `AdditiveOfRelativeCircuit` | Additive error from relative error, fixed schedules. If the circuit with schedule `S` followed by the reversed schedule, all gates being independent, has relative error `ε²`, then the circuit `S` has additive error at most `ε` for `t` parallel queries to `U`. | `Designs/Operational/AdditiveFromRelative.lean` |
| `AdditiveOfRelativeDepth` | Additive error from relative error, gates on independent random pairs of sites. If `T'` gates give relative error `ε²`, then every `T ≥ T'/2` gates give additive error at most `ε` for `t` parallel queries to `U`. | `Designs/Operational/AdditiveFromRelative.lean` |

### `Definitions/AdditiveEquivalence.lean`

Additive error is here the largest diamond norm over all choices of the types of `t` parallel queries (`AdditiveLe` in
`Definitions/AdditiveError.lean`).

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `AdditiveOfStrong` | A strong `ε`-design has additive error at most `2ε`. | `Designs/ApproxDesign/Additive.lean` |
| `StrongIffAdditive` | For two queries and an ensemble that is invariant under products of single-site unitaries, `ν` is a strong `ε`-design iff its additive error is at most `2ε`. | `Designs/ApproxDesign/Additive.lean` |
| `StrongIffAdditiveCircuit` | A circuit of Haar-random gates in which every site is touched is a strong `ε`-approximate 2-design iff its additive error is at most `2ε`. | `Designs/ApproxDesign/Additive.lean` |

### `Definitions/CoherentDesigns.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `CoherentDoubling` | Coherent and strong designs agree up to a factor `2` in the depth. | `Designs/Operational/Coherent/Doubling.lean` |
| `CoherentIffStrongTwo` | For two queries coherent and strong designs are the same, with the same error, for every random circuit in which each site is touched by at least one gate. | `Designs/Operational/Coherent/TwoQueries.lean` |
| `CoherentSeparation` | Coherent queries can be stronger. On every nonempty finite register there is a law that no experiment with prescribed query types tells from Haar, for any number of queries, but one coherent query tells it from Haar with total variation distance at least `1/(2d)`, `d` the dimension. | `Designs/Operational/Coherent/Counterexample.lean` |

### `Weak/Relative/SecondMoments.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RelativeCriterion` | Relative-error criterion, `k = 2`. | `Designs/Weak/Relative/SecondMoments/CriterionProof.lean` |
| `RelativeConverse` | Lower bound that matches `RelativeCriterion` up to a logarithm, `k = 2`. | `Designs/Weak/Relative/SecondMoments/Converse.lean` |
| `RelativeDesignFixedSchedule` | Connected windows, on every architecture. A fixed schedule that contains `R ≥ log (2n/ε) / log ((q+1)²/(4q))` disjoint blocks of consecutive gates, each of which connects all sites, is a weak 2-design with relative error `ε`. | `Designs/Weak/Relative/SecondMoments/Architectures.lean` |
| `RelativeDesignEdges` | Uniformly random edges of an `m`-edge-connected graph, `m ≥ 1`, with `E` edges: `T ≥ 20 (E/m) log(16 q n²/ε)` gates form a weak 2-design with relative error `ε ≤ 1`. | `Designs/Weak/Relative/SecondMoments/Architectures.lean` |
| `RelativeDesignTree` | Uniformly random edges of a tree, for example a path or a star: `T ≥ 20 (n − 1) log(16 q n²/ε)` gates form a weak 2-design with relative error `ε ≤ 1`. | `Designs/Weak/Relative/SecondMoments/Architectures.lean` |
| `RelativeDesignBrickwork1D` | One-dimensional brickwork on an open chain: `T ≥ (log n + log(1/ε)) / log((q² + 1)/(2q)) + 30` layers form a weak 2-design with relative error `ε ≤ 1`, for `n ≥ 2` and either choice of the first layer. | `Designs/Weak/Relative/SecondMoments/Brickwork/Proof.lean` |

### `Weak/Relative/Anticoncentration.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `MeanCollisionHaar` | The mean collision probability of a Haar random unitary is `2/(q^n + 1)`. | `Designs/Weak/Relative/SecondMoments/Collision/Converse.lean` |
| `CollisionOfRelativeDesign` | Relative error bounds the collision probability, `k = 2`. A weak 2-design with relative error `ε` has mean collision probability at most `1 + ε` times the Haar value. | `Designs/Weak/Relative/SecondMoments/Collision/Converse.lean` |
| `AnticoncentrationRelative` | Anticoncentration and the relative error, any fixed layouts, `k = 2`. If a circuit has mean collision probability at most `1 + M` times the Haar value on one computational basis input, then the circuit followed or preceded by at least `L₀(q) + log⁺(M/ε)/log((q² + 1)/(2q))` layouts, each of which connects all sites, is a weak 2-design with relative error `ε`. The layouts may all be different. | `Designs/Weak/Relative/SecondMoments/Collision/Circuit.lean` |
| `AnticoncentrationRelativeLayers` | The same for a fixed sequence of layers of which every `ℓ` consecutive ones connect all sites: `C(q) ℓ (1 + log⁺(M/ε))` further layers are enough. | `Designs/Weak/Relative/SecondMoments/Collision/Layers.lean` |
| `AnticoncentrationRelativeRandomEdges` | The same for uniformly random edges of a connected graph with `E` edges, of which `c` are in a smallest cut: `C(q) (E/c) (1 + log⁺(M/ε))` further gates are enough. Informative if `E/c` is small compared with the number of gates that anticoncentration needs. | `Designs/Weak/Relative/SecondMoments/Collision/RandomEdges/Main.lean` |

### `Weak/Relative/HigherMoments.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RelIndependentSteps` | The general theorem for circuits with independent steps; step `i` has a gate on the pair `e` with probability `w i e`. If in each of `K ≥ 2 · 10⁶ log(q) ((k + log n) / h + log(1/ε) / c)` disjoint runs of steps every set `A` is crossed with weight at least `c` and at least `h min(\|A\|, \|Aᶜ\|, log(2k))`, counting a part of the weights that may depend on `A` and is at most `1` at every site, then the circuit is a weak `k`-design with relative error `ε ≤ 1`, for `k⁸ ≤ qⁿ` or `h min(log(2k), n) ≤ c`. | `Designs/Weak/Relative/HigherMoments/Steps/Proof.lean` |
| `RelKDesign` | Weak relative-error `k`-designs on every architecture, a special case of `RelIndependentSteps`. For `q ≥ 2` and `k ≥ 1`, every fixed schedule on `n ≥ 2` sites that contains `K ≥ 2 · 10⁶ log(q) (k min(L, n) + L log n + log(1/ε))` disjoint windows, where `L = log(2k)`, is a weak `k`-design with relative error `ε ≤ 1`. | `Designs/Weak/Relative/HigherMoments/Criteria/Proof.lean` |
| `RelRandomEdge` | Weak relative-error `k`-designs from random edges with any distribution of the pairs, a special case of `RelIndependentSteps`: `T ≥ (2 · 10⁶ log(q) / c) (k min(L, n) + L log n + log(1/ε))` gates, where `L = log(2k)` and every cut has weight at least `c > 0`. | `Designs/Weak/Relative/HigherMoments/RandomEdges/Proof.lean` |
| `RelMatching` | Weak relative-error `k`-designs from independent random matchings. For `q ≥ 2`, `k ≥ 1` and `n ≥ 2`, `T ≥ 5 · 10⁶ log(q) (k min(L, n) + L log n + log(1/ε))` layers, where `L = log(2k)`, form a weak `k`-design with relative error `ε ≤ 1`. | `Designs/Weak/Relative/HigherMoments/Matchings/Proof.lean` |
| `RelMatchingRate` | The dependence on `ε` for random matchings. For every `r > 2 / (q² + 1)` and all large `n`, `5 · 10⁶ log(q) (k min(L, n) + L log n) + log(1/ε) / log(1/r)` layers, where `L = log(2k)`, form a weak `k`-design with relative error `ε ≤ 1`. | `Designs/Weak/Relative/HigherMoments/Matchings/Proof.lean` |
| `RelMatchingLinear` | Random matchings without the factor `log(2k)`: for `k⁸ ≤ qⁿ` and large `n`, `C (k + log n) + log(1/ε) / log(1/r)` layers form a weak `k`-design with relative error `ε ≤ 1`, for every `r > 2 / (q² + 1)`. | `Designs/Weak/Relative/HigherMoments/Matchings/LinearProof.lean` |
| `RelRandomEdgeMatchedAdd` | From a weak 2-design with additive error to a weak `k`-design with relative error, random edges of any connected graph. | `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof.lean` |
| `RelRandomEdgeMatched` | From a weak 2-design to a weak `k`-design, both with relative error, random edges of any connected graph. | `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof.lean` |
| `WeakRelSweep` | Weak `k`-designs with relative error from a repeated sweep, a special case of `RelKDesign`. | `Designs/Weak/Relative/HigherMoments/Criteria/Proof.lean` |

### `Weak/Relative/HigherMomentsBrickwork.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RelBrickworkLinear` | Weak relative-error `k`-designs from one-dimensional brickwork in depth of order `k + log n + log (1/ε)`, for `q ≥ 2`, `n ≥ 2`, `k ≥ 1` and `ε ≤ 1`, with a constant `C` that depends on `q` and is not explicit. | `Designs/Weak/Relative/HigherMoments/Brickwork/Proof.lean` |

### `Weak/Relative/HigherMomentsBoundary.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RelRandomEdgeBoundary` | Weak relative-error `k`-designs from random gates, in terms of the boundaries of small sets: `2 · 10⁶ log(q) ((k + log n) / h + log(1/ε) / c)` gates for `k⁸ ≤ qⁿ`, if every set `A` is crossed with probability at least `c` and at least `h min(\|A\|, \|Aᶜ\|, log(2k))`. | `Designs/Weak/Relative/HigherMoments/RandomEdges/Boundary.lean` |
| `RelRandomEdgeOrder` | Random gates: the exact order of the number of gates, for every distribution of the pairs. For `k₀ ≤ k`, `log n ≤ k` and `k⁸ ≤ qⁿ`, order `k / h + log(1/ε) / c` gates are enough and are necessary; `c` is the least probability that a gate crosses a set, `h` the least value of this probability divided by `min(\|A\|, \|Aᶜ\|, log(2k))`. | `Designs/LowerBounds/RelativeInK/ExactOrder.lean` |
| `RelRandomEdgeMatchedCut` | Random gates: from `2`-designs to `k`-designs, for every distribution of the pairs. If `T₂` gates form a weak `2`-design with additive error `ε ≤ 1/4`, then `8 · 10⁶ log(q) ((k + log n) / h + T₂)` gates form a weak `k`-design with relative error `ε`, for `k⁸ ≤ qⁿ`. | `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedCut.lean` |
| `RelRandomPairsLinear` | Uniformly random pairs of sites: if `k⁸ ≤ qⁿ`, then `T ≥ 2 · 10⁶ log(q) n (k + log n + log(1/ε))` gates form a weak `k`-design with relative error `ε ≤ 1`. | `Designs/Weak/Relative/HigherMoments/BoundaryExamples.lean` |
| `RelGridRandomEdge` | Random edges of a grid in `D` dimensions: `4 · 10⁶ D² log(q) n ((k + log n) (log 2k)^(1/D) + log(1/ε))` gates for `k⁸ ≤ qⁿ`. | `Designs/Weak/Relative/HigherMoments/BoundaryExamples.lean` |
| `RelWindowsBoundary` | Fixed circuits, in terms of the gates across the boundaries of small sets: `2 · 10⁶ log(q) ((k + log n) / h + log(1/ε))` disjoint windows for `k⁸ ≤ qⁿ`. For every set `A` the gates of a window need weights, which may depend on `A`, with sum at most `1` at every site and at least `h min(\|A\|, \|Aᶜ\|, log(2k))` across `A` (`HasBoundary`); repeated gates count separately, and the windows may be different. | `Designs/Weak/Relative/HigherMoments/Criteria/Boundary.lean` |
| `RelGridBrickwork` | Brickwork on a grid in `D` dimensions: `2 D s` layers with `s ≥ 8 · 10⁶ D² log(q) ((k + log n) (log 2k)^(1/D) + log(1/ε))`, for `k⁸ ≤ qⁿ`. | `Designs/Weak/Relative/HigherMoments/BoundaryExamples.lean` |

### `Weak/Relative/EntryMoments.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `EntryMomentsOfRelative` | Entry moments of a weak relative-error design. On a register of dimension `N`, every moment of `k` entries of `U` and `k` conjugate entries is within `2 δ min(1, k!/Nᵏ)` of its Haar value. | `Designs/Weak/Relative/HigherMoments/EntryMoments.lean` |
| `EntryMomentsCircuit` | Entry moments of every fixed circuit. Under the hypotheses of `RelKDesign` at the relative error `entryErr q k n ε = ε max(1/k!, q^(-nk)) / 2`, every moment of `k` entries and `k` conjugate entries is within `ε q^(-nk)` of its Haar value. | `Designs/Weak/Relative/HigherMoments/EntryMoments.lean` |

### `LowerBounds/ChainDepth.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `ChainDepthLower` | Depth of strong designs on the open chain, additive error. If a circuit of `T` layers of disjoint nearest-neighbour gates, with a fixed or random schedule, is a strong `k`-design with additive error `ε < 3/4`, `k ≥ 2`, then `v T ≥ (n − 1) − √(2 (n − 1) log (1/(3/4 − ε)) / v)`, where `v = (q² − 1)/(q² + 1)`. | `Designs/LowerBounds/ChainDepth/Additive.lean` |
| `BrickworkDepthLower` | One-dimensional brickwork, strong additive error `ε < 3/4`, `k ≥ 2`: the case of `ChainDepthLower` for this circuit; depth `((q² + 1)/(q² − 1)) n − O(√n)`. | `Designs/LowerBounds/ChainDepth/Additive.lean` |
| `ChainRelLower` | Relative error on the open chain, finite form with a free parameter `N`. | `Designs/LowerBounds/ChainDepth/Relative.lean` |
| `ChainRelDepthLower` | Depth of strong designs on the open chain, relative error. For every `δ > 0` and all large `n`, a strong `k`-design with relative error `ε ≤ 1`, `k ≥ 2`, has `T ≥ (1 − δ) 2 n log q / log ((q² + 1)/(2q))`. | `Designs/LowerBounds/ChainDepth/Relative.lean` |
| `BrickworkRelDepthLower` | One-dimensional brickwork, strong relative error `ε ≤ 1`, `k ≥ 2`: the case of `ChainRelDepthLower` for this circuit. | `Designs/LowerBounds/ChainDepth/Relative.lean` |

### `LowerBounds/EveryCircuit.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `StrongDepthLowerSharp` | Every circuit, strong additive error, depth. Let `η > 0` and `ε < 1`. For all large `n`, a circuit of `T` layers, with a fixed or random schedule, that is a strong `k`-design, `k ≥ 2`, with additive error `ε` has `T ≥ (1 − η) (log n / log m + log n / (2 L))`, where `m = 2 q² / (q² + 1)` and `L = log ((q² + 1)/2)`. | `Designs/LowerBounds/EveryCircuitDepth/Proof.lean` |
| `StrongRelGatesLowerSharp` | Every circuit, strong relative error, number of gates. If `m` is the expected number of gates, then `(2/(q² + 1))^(2m/n) ≤ (1 + ε) n (q² − 1)/(q^(2n) − 1)`. For fixed `ε` this is `m ≥ (1 − o(1)) n² log q / log ((q² + 1)/2)`. | `Designs/LowerBounds/EveryCircuitStrongRel/Proof.lean` |
| `StrongRelDepthLowerSharp` | Every circuit, strong relative error, depth: `T ≥ (2 (n − 1) log q − log ((1 + ε) n)) / log ((q² + 1)/2)` layers. | `Designs/LowerBounds/EveryCircuitStrongRel/Proof.lean` |
| `RandomEdgeAdditiveLowerSharp` | Random edges, weak additive error. Let `η > 0` and `ε < 1`. For all large `n` and all probabilities `w` of the pairs, `T` independent gates form a weak `k`-design, `k ≥ 2`, with additive error `ε` only if `T ≥ (1 − η) (q² + 1)/(4 (q² − 1)) n log n`. | `Designs/LowerBounds/RandomEdgeSharp/Additive.lean` |
| `RandomEdgeRelativeLowerSharp` | Random edges, weak relative error, all probabilities `w` of the pairs: if `n ≥ 8 q` and `ρ^n ≤ ε ≤ 1` with `ρ² = 1 − ((q − 1)/(q + 1))⁴`, then `((q − 1)/(q + 1)) n (1 − 2γ/n)^T ≤ 3 ε` with `γ = (q² − 1)/(q² + 1)`. | `Designs/LowerBounds/RandomEdgeSharp/Relative.lean` |
| `RandomEdgeStrongRelLowerSharp` | Random edges, strong relative error, all probabilities `w` of the pairs: `(1 − 2γ/n)^T ≤ (1 + ε) n (q² − 1)/(q^(2n) − 1)` with `γ = (q² − 1)/(q² + 1)`. For fixed `ε` this is `T ≥ (1 − o(1)) n² log q / γ`. | `Designs/LowerBounds/EveryCircuitStrongRel/Proof.lean` |

### `LowerBounds/GateCount.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `GateCountLower` | Gate count. A circuit whose schedule, fixed or random, never has more than `L` gates and that is a weak `k`-design, `k ≥ 2`, with additive error `1/4` has `L ≥ n (log n − 9) / (4 log((q² + 1)/2))`. | `Designs/LowerBounds/GateCount/Proof.lean` |
| `MatchingDepthLower` | Depth of random matchings. If `T` layers, each an independent uniformly random maximum matching of the complete graph, form a weak `k`-design, `k ≥ 2`, with additive error `1/4`, then `T ≥ (log n − 9) / (2 log((q² + 1)/2))`. | `Designs/LowerBounds/GateCount/Proof.lean` |
| `WeakDepthNecessary` | Depth needed by a fixed schedule, order `log n`. If a schedule of depth `t` on `n ≥ 1` sites is a weak `ε`-approximate `k`-design with `ε < 1`, `k ≥ 2` and `2/(1 − ε) ≤ q^n + 1`, then `log n − log(2 q² (q + 1)² (q − 1)⁻² log(4/(1 − ε))) ≤ 2 t log(q² + 1)`. | `Designs/LowerBounds/WeakDepth/Proof.lean` |
| `OrderDepthLower` | Depth needed by a fixed schedule: growth with `k`, order `k / log(2k)` for fixed `q`. | `Designs/LowerBounds/AdditiveInK/Proof.lean` |
| `OrderGraphLower` | Random edges of a graph: growth with `k`, order `n k / log(k E)` gates for fixed `q` and `ε`, where `E ≥ 1` is the number of edges. | `Designs/LowerBounds/AdditiveInK/Proof.lean` |
| `OrderMatchingLower` | Random matchings: growth with `k`, order `k / log(k n)` layers for fixed `q` and `ε`. | `Designs/LowerBounds/AdditiveInK/Proof.lean` |
| `SiteGatesErrorLower` | Gates at every site: growth with `log (1/ε)`, for every fixed or random schedule. In a weak `k`-design, `k ≥ 2`, on `n ≥ 3` sites with additive error `ε` the expected number of gates at every site is at least `log(1/(6ε)) / (2 log(q + 1/q))`, and the expected number of all gates at least `n/2` times this. | `Designs/LowerBounds/ErrorDependence/Proof.lean` |
| `SiteGatesErrorLowerFixed` | Gates at every site, fixed schedules: every site carries at least `log(1/(6ε)) / (2 log(q + 1/q))` gates. | `Designs/LowerBounds/ErrorDependence/Proof.lean` |
| `WeakDepthErrorLower` | Depth: growth with `n` and `ε`, order `log (n/ε)` layers for fixed `q`, for fixed and random layered schedules, including random matchings. | `Designs/LowerBounds/ErrorDependence/Proof.lean` |
| `GateCountErrorLower` | Gate count: growth with `n` and `ε`, order `n log (n/ε)` gates for fixed `q`, for every fixed or random schedule. | `Designs/LowerBounds/ErrorDependence/Proof.lean` |

### `LowerBounds/Geometry.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `GridDBrickworkDepthLower` | Brickwork on the `D`-dimensional grid of side `L` needs at least `D (L − 1)` layers, `k = 2`. | `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLower.lean` |
| `RandomEdgeLower` | Lower bounds for random edges of any graph. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `RandomEdgeLowerComplete` | Random pairs of sites. If `T` gates on uniformly random pairs form a weak `k`-design with additive error `ε ≤ 1/4`, `k ≥ 2`, `n ≥ 3`, then `T ≥ (n/8) log(1/ε)` and `T ≥ (n/8) (log n − 9)`. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `RandomEdgeLowerStar` | Random edges of a star with any centre `c`. If `T` of them form a weak `k`-design with additive error `ε ≤ 1/4`, `k ≥ 2`, `n ≥ 3`, then `T ≥ ((n−1)/4) log(1/ε)` and `T ≥ ((n−1)/4) (log(n−1) − 9)`. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `RandomEdgeLowerPath` | Random edges of a path. If `T` of them form a strong `k`-design with additive error `ε ≤ 1/4`, `k ≥ 2`, `n ≥ 3`, then `T ≥ (log 2 / 8) (n−1)²`. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `NestedCutsDesign` | Random edges of a graph with several small cuts in a row. | `Designs/LowerBounds/NestedCuts/Proof.lean` |
| `StarSweepsLower` | One fixed sweep of the star, repeated. If `R` repetitions form a strong `k`-design with additive error `ε`, `k ≥ 2`, then `R ≥ (1 − 1/q² − ε)(n − 1)/q²`: order `n` sweeps, although the diameter is `2`. | `Designs/LowerBounds/StarSweeps/Proof.lean` |

### `LowerBounds/RelativeError.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `MixedRandomBound` | Random schedules. If, for a circuit with random schedule `X`, the channel of one copy of `U` and one of `Ū` is at most `C` times that of Haar, then the expected number of gates at every site is at least `((n−1) log q² − log C)/log(q²+1)`, and the expected total number of gates is at least `n/2` times this. | `Designs/LowerBounds/RelativeMixed/Proof.lean` |
| `MixedFixedBound` | Fixed schedules. | `Designs/LowerBounds/RelativeMixed/Proof.lean` |
| `RelRandomEdgeOrderLower` | Random edges of a graph: the number of gates grows linearly in `k`. | `Designs/LowerBounds/RelativeInK/Proof.lean` |
| `RelRandomEdgeBoundaryLower` | Random gates: the size of the set counts. A set that is crossed with probability `p` needs `p T ≥ c k min(\|A\|, \|Aᶜ\|, log(2k))`, for `n ≥ 3`. | `Designs/LowerBounds/RelativeInK/BoundaryProof.lean` |
| `RelCutSizeOrderLower` | Every fixed or random schedule: the size of the set counts. The mean number of gates across `A` is at least of order `k min(\|A\|, \|Aᶜ\|, log(2k)) / log k` for fixed `q`, if `k ≥ k₀` and `k² ≤ qⁿ`. | `Designs/LowerBounds/RelativeInK/BoundaryProof.lean` |
| `RelCutOrderLower` | Fixed circuits: the number of gates across a cut grows linearly in `k`. | `Designs/LowerBounds/RelativeInK/CutProof.lean` |
| `RelSiteOrderLower` | Gates at every site: growth with `k`, order `k / log k` for fixed `q`, for every fixed or random schedule. | `Designs/LowerBounds/RelativeInK/SiteProof.lean` |
| `RelMatchingOrderLower` | Random matchings: growth with `k`, order `k / log(1 + min(n, k))` layers for fixed `q`. | `Designs/LowerBounds/RelativeInK/SiteProof.lean` |

### `LowerBounds/RelativeErrorBrickwork.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RelBrickworkOrderLower` | One-dimensional brickwork: the depth grows linearly in `k`, and is at least of order `k + log (n/ε)` for `n ≥ 3` and `2 ≤ k ≤ q^⌊n/2⌋`; `RelBrickworkLinear` is the upper bound of this order. | `Designs/LowerBounds/RelativeInK/CutProof.lean` |

### `LowerBounds/StrongRelativeOrder.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `StrongRelFixedOrder` | Fixed circuits. Let the circuit with the fixed schedule `S` of `L` gates be a strong `t`-design with relative error `ε`, and let `1 ≤ k`, `2k ≤ t`. Then every site carries at least `strongOrderBound n q k (1 + ε)` gates, and `L` is at least `n/2` times this number. | `Designs/LowerBounds/StrongRelativeOrder/Proof.lean` |
| `StrongRelDepthOrder` | Depth. Let every schedule that the random schedule `X` takes with nonzero probability consist of `T` layers of disjoint gates. If the circuit is a strong `t`-design with relative error `ε`, and `1 ≤ k`, `2k ≤ t`, then `T ≥ strongOrderBound n q k (1 + ε)`. | `Designs/LowerBounds/StrongRelativeOrder/Proof.lean` |
| `StrongRelRandomPairsOrder` | Random pairs of sites. If `T` gates on independent uniformly random pairs of `n ≥ 2` sites form a strong `t`-design with relative error `ε`, and `1 ≤ k`, `2k ≤ t`, then `(n − 2) (k (2 (n−1) log q − log (4k)) − log (1 + ε)) ≤ 2 T`. | `Designs/LowerBounds/StrongRelativeOrder/Proof.lean` |
| `StrongRelCutOrder` | Independent random edges with any distribution, for every cut. If `T` gates form a strong `t`-design with relative error `ε ≤ 1`, `n ≥ 3`, `t ≥ 2`, `4t² ≤ q^(n−1)`, then on average at least `(log q / 54) n t` gates cross every cut. | `Designs/LowerBounds/StrongRelativeOrder/CutProof.lean` |
| `StrongRelMinCutOrder` | Corollary of `StrongRelCutOrder`. Random edges of a connected graph with `E` edges and smallest cut `c`. If `T` uniformly random edges form a strong `t`-design with relative error `ε ≤ 1`, `n ≥ 3`, `t ≥ 2`, `4t² ≤ q^(n−1)`, then `T ≥ (log q / 54) (E/c) n t`. | `Designs/LowerBounds/StrongRelativeOrder/CutProof.lean` |

### `LowerBounds/TwoDesignsSharp.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `TwoDesignPerfectMatchingsLower` | Random perfect matchings, lower bound. | `Designs/LowerBounds/SharpTwoDesign/Matchings.lean` |
| `TwoDesignPairsLower` | Random pairs of sites, lower bound. For `q, k ≥ 2`, `ε ≤ 1/8` and `log (2/ε) ≤ n/432`, a strong `k`-design with additive error `ε` needs `(q² + 1) / (2 (q² − 1)) · n (3/2 log n + log (1/ε) − ½ log log (2/ε) − 8)` gates. | `Designs/LowerBounds/SharpTwoDesign/Pairs.lean` |

### `LowerBounds/WeakAdditiveBrickwork.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `ChainWeakDepthLower` | Depth of weak designs on the open chain, additive error `ε < 1`, `k ≥ 2`. `T` layers of disjoint nearest-neighbour gates, with a fixed or random schedule, need `T ≥ (log n − log (112/(1 − ε))) / (2 log ((q² + 1)/(2q)))`; for qubits this is `2.24 log n − O(1)`. | `Designs/LowerBounds/WeakAdditiveBrickwork/Proof.lean` |
| `BrickworkWeakDepthLower` | One-dimensional brickwork: the case of `ChainWeakDepthLower` for this circuit. | `Designs/LowerBounds/WeakAdditiveBrickwork/Proof.lean` |

### `LowerBounds/WeakRelativeError.lean`

| Statement | Beginning of its docstring | Proof in |
|---|---|---|
| `RelativeGatesLowerSharp` | Every circuit, number of gates. | `Designs/LowerBounds/WeakRelative/Proof.lean` |
| `RelativeDepthLowerSharp` | Every circuit, depth. If every site has a gate and `ρ^n ≤ ε ≤ 1`, where `ρ² = 1 − ((q − 1)/(q + 1))⁴`, then `T ≥ (log (n/ε) − log (3 (q + 1)/(q − 1))) / log ((q² + 1)/2)`; for qubits this is `1.09 log (n/ε) − 2.4`. | `Designs/LowerBounds/WeakRelative/Proof.lean` |
| `RelativeDepthLowerCircuit` | Fixed circuits. | `Designs/LowerBounds/WeakRelative/Proof.lean` |
| `RelativeDepthLowerMatchings` | Random perfect matchings. | `Designs/LowerBounds/WeakRelative/Proof.lean` |
| `RelativeDesignPairsLower` | Uniformly random pairs of sites. | `Designs/LowerBounds/WeakRelative/Pairs.lean` |
| `RelativeDesignPairsLowerCount` | Uniformly random pairs of sites, number of gates. The leading term for qubits is `(5/6) n log (n/ε)`. | `Designs/LowerBounds/WeakRelative/Pairs.lean` |
