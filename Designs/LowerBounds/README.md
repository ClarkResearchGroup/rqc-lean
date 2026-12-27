# Lower bounds for unitary designs

Lower bounds on the number of gates or layers a circuit needs to be a design. A result belongs here if no proof of an upper
bound uses it. Apart from the umbrella file `Designs.lean`, only the audit files and `Misc` import the proofs in this folder; `Results/LowerBounds/Geometry.lean` imports `NestedCuts/Statement`. Namespaces are those of the definitions (`StrongKDesign`,
`StrongDesign`). This folder has the proofs; the main theorems are stated in `Results/LowerBounds/`, and those of `RelativeDepth/` in
`Results/Strong/Relative.lean`. The `Statement.lean` files that are left have definitions and more general or intermediate bounds.

Notation: `n` sites of local dimension `q`; two-site Haar gates. *Weak* means queries to `U` only, *strong*
means queries to `U`, `Uᵀ`, `U†` and `Ū`. Bounds for designs are stated with `ApproxDesign.IsWeakDesign`, `IsStrongDesign`,
`IsRelativeDesign` and `IsStrongRelativeDesign`. Bounds that need less are stated with what they need: the upper half of the relative
error in one sector (`SecRelUpper`, in `ChainDepth/`, `RelativeInK/`, `RelativeMixed/` and `StrongRelativeOrder/`) or the parallel error in the sector `(1, 1)` (`ParErrLe`, in
`NestedCuts/`). The bounds for weak designs use only parallel queries; the proof files have versions with this hypothesis
(names ending in `_of_weakErrLe`).

| Folder | Bound | Main theorems |
|---|---|---|
| `GateCount/` | Growth with `n`, weak additive error at most 1/4: every fixed or random circuit on any geometry needs at least `n (log n − 9) / (4 log((q² + 1)/2))` gates, and random matchings need `(log n − 9) / (2 log((q² + 1)/2))` layers. `gateCount_general` is the bound for every error below 1 | `gateCountLower`, `matchingDepthLower`, `gateCount_general` |
| `ErrorDependence/` | Growth with `1/ε`, weak additive error `ε`, `n ≥ 3`: every fixed or random circuit needs at least `log(1/(6ε)) / (2 log(q + 1/q))` gates at every site (on average for random schedules); with `GateCount/` this gives depth of order `log(n/ε)` and order `n log(n/ε)` gates for `ε ≤ 1/4` | `siteGatesErrorLower`, `siteGatesErrorLowerFixed`, `weakDepthErrorLower`, `gateCountErrorLower` |
| `AdditiveInK/` | Growth with `k`, weak additive error: a rank count for any fixed or random schedule. Fixed schedules need depth of order `k / log(2k)`, random edges of a graph order `n k / log(kE)` gates, random matchings order `k / log(kn)` layers | `OrderLower.orderGateLower`, `orderDepthLower`, `orderIidLower`, `orderGraphLower`, `orderMatchingLower` |
| `ChainDepth/` | Strong error, `T` layers of nearest-neighbour gates on the open chain, `k ≥ 2`: additive error below 3/4 needs `((q² + 1)/(q² − 1)) n − O(√n)` layers, relative error at most 1 needs `(1 − o(1)) 2 n log q / log((q² + 1)/(2q))` layers | `chainDepthLower`, `brickworkDepthLower`, `chainRelLower`, `chainRelDepthLower`, `brickworkRelDepthLower` |
| `RelativeInK/` | Growth with `k`, weak relative error (upper half only): random edges of a graph with `E` edges, `m` of them across a cut, need order `(E/m) k` gates, for `k ≤ q^n`. Fixed schedules: every cut with at least `log_q k` sites on both sides is crossed by order `k` gates (on average for random schedules), so one-dimensional brickwork needs order `k` layers, for `k ≤ q^⌊n/2⌋`. Every site, for `k ≤ q^n` and every fixed or random schedule, has order `k / log k` gates, so random matchings need order `k / log k` layers | `RelativeOrder.relIidDesignOrderLower`, `relRandomEdgeOrderLower`; `relCutBound`, `relCutMean`, `relCutOrderLower`, `relBrickworkOrderLower`, `relCutGeomMean`, `relSiteOrderLower`, `relMatchingOrderLower` |
| `RelativeMixed/` | Strong relative error, one copy of `U` and one of `Ū` (upper half only): every circuit needs order `n` gates at every site, on average for random schedules | `mean_avoid_le` (one bound for every set of sites, also used in `ChainDepth/`), `mixedCutBound`, `mixedFixedBound`, `mixedRandomBound`, `mixedIidBound` |
| `RelativeDepth/` | Strong two-sided relative error, `k ≥ 2`: random matchings and one-dimensional brickwork need `((n − 1) log q² − log(1 + ε)) / log(q² + 1)` layers, stated together with the upper bounds, which are also linear in `n` | `matchingRelOrder`, `brickworkRelOrder` |
| `StrongRelativeOrder/` | Growth with `n` and `k`, strong relative error (upper half, `k` copies of `U` and `k` of `Ū`): every circuit needs `(k (2 (n−1) log q − log(4k)) − log(1 + ε)) / (2 (q⁴ − 1) log(k + 1))` gates at every site, on average for random schedules, and at least that depth, so order `n k / log k` for `4k ≤ q^(n−1)`; random pairs of sites need order `n² k` gates and random edges of a graph order `(E/c) n k`, `c` the smallest cut, without the logarithm | `strongRelFixedOrder`, `strongRelDepthOrder`, `strongRelRandomPairsOrder`, `strongRelCutOrder`, `strongRelMinCutOrder`; `StrongRelativeOrder.strongRelStayBound`, `strongRelOrderMean`, `strongRelIidOrder`, `strongRelRandomEdgeOrder` |
| `SharpTwoDesign/` | Strong additive error `ε ≤ 1/8`, `k ≥ 2`, with leading constants in `log n` and `log (1/ε)`: random perfect matchings need `log n / log m + (log n / 2 + log (1/ε)) / log ((q² + 1)/2)` layers to leading order, `m = 2q²/(q² + 1)`, and random pairs `(q² + 1) / (2 (q² − 1)) · n (3/2 log n + log (1/ε) − ½ log log (2/ε) − 8)` gates. For qubits `2.67 log n + 1.09 log (1/ε)` layers and `2.5 log n + 1.67 log (1/ε)` gates per site. Proof: the size of the support of an evolved one-site operator | `twoDesignPerfectMatchingsLower`, `twoDesignPairsLower`; `SharpLower.chain_tail`, `SharpLower.depth_lower_of_chain` |
| `RandomEdge/` | Growth with `n` for random edges of a graph, error at most 1/4: bounds from the least cut, from low-degree sites, from many disjoint cuts and, for strong error, from the diameter. All pairs and the star need order `n log n` gates, the path order `n²` (strong error) | `randomEdgeLower`, `randomEdgeLowerComplete`, `randomEdgeLowerStar`, `randomEdgeLowerPath` |
| `NestedCuts/` | Strong error, random edges of a graph with bottlenecks: `(log 2 / 3) E Σ 1/B_i` gates, where `B_i` is the number of edges between levels `i` and `i + 1` of a function that changes by at most 1 along every edge | `nestedCuts_design`, `nestedCuts_sum` |
| `StarSweeps/` | Growth with `n`, strong additive error, `k ≥ 2`: one sweep of the star must be repeated at least `(1 − 1/q² − ε)(n − 1)/q²` times | `starSweepsLower`; `StarSweeps.ex_sweep_le` |
| `WeakDepth/` | Weak additive error below 1: fixed schedules need depth of order `log n` | `weakDepthNecessary` |
| `WeakAdditiveBrickwork/` | Weak additive error below 1, nearest-neighbour gates on the open chain: depth `(log n − log(112/(1 − ε)))/(2 log((q² + 1)/(2q)))`, for qubits `2.24 log n`. Proof: Chebyshev's inequality for the sum over all cuts of the product of the signs on one side | `chainWeakDepthLower`, `brickworkWeakDepthLower`; `chainWeakDepth_of_weakErrLe`, `brickworkWeakDepth_of_weakErrLe` for parallel queries |
| `WeakRelative/` | Growth with `n` and `1/ε`, weak relative error `ε ≥ ρ^n`, `k ≥ 2`: every fixed or random circuit needs depth `log (n/ε) / log((q² + 1)/2)` up to an additive constant (`1.09 log (n/ε)` for qubits); uniformly random pairs need `(q² + 1)/(2 (q² − 1)) n log (n/ε)` gates to leading order, which is sharp for `k = 2` | `relativeGatesLowerSharp`, `relativeDepthLowerSharp`, `relativeDepthLowerCircuit`, `relativeDepthLowerMatchings`, `relativeDesignPairsLower`, `relativeDesignPairsLowerCount` |

## Lower bounds whose proofs are elsewhere

Their proofs stay with the proofs that use them or share their files.

| Bound | Statement |
|---|---|
| influence and connectivity are necessary (`k = 2`) | `Results/Strong/Additive/SecondMoments/Criteria.lean` (`influenceLower`), `Results/Weak/Relative/SecondMoments.lean` (`relativeConverse`) |
| lightcone bounds on depth | `Designs/Model/TwoQueries/LightConeStatement.lean` |
| brickwork on a `D`-dimensional grid (`gridDBrickworkDepthLower`) | `Results/LowerBounds/Geometry.lean` |
| repeating one sweep of the `b`-ary qubit tree, `b ≥ 17`, needs at least `exp(c √(log n))` sweeps (`TreeSlow.treeSlowDesign`) | `Results/Strong/Additive/SecondMoments/Trees.lean` |
| proofs behind `RandomEdge/`: least cut, low-degree sites, distance, many disjoint cuts | `Designs/CutBounds/{OneCut, LightCone, ManyCuts}.lean`; low-degree sites are the case of one-site sets of the bound from many cuts |
| random edges of the `d`-ary tree of large degree | `Results/Strong/Additive/SecondMoments/Trees.lean` |
