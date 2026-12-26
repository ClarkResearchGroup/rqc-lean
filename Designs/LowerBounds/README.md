# Lower bounds for unitary designs

Lower bounds on the number of gates or layers a circuit needs to be a design. A result belongs here if no proof of an upper
bound uses it. Apart from the umbrella file `Designs.lean`, only the audit files and `Misc` import the proofs in this folder; `Results/LowerBounds/Geometry.lean` imports `NestedCuts/Statement`. Namespaces are those of the definitions (`StrongKDesign`,
`StrongDesign`). This folder has the proofs; the main theorems are stated in `Results/LowerBounds/`, and those of `RelativeDepth/` in
`Results/Strong/Relative.lean`. The `Statement.lean` files that are left have definitions and more general or intermediate bounds.

Notation: `n` sites of local dimension `q`; two-site Haar gates. *Weak* means queries to `U` only, *strong*
means queries to `U`, `Uᵀ`, `U†` and `Ū`. Bounds for designs are stated with `ApproxDesign.IsWeakDesign`, `IsStrongDesign`,
`IsRelativeDesign` and `IsStrongRelativeDesign`. Bounds that need less are stated with what they need: the upper half of the relative
error in one sector (`SecRelUpper`, in `RelativeInK/` and `RelativeMixed/`) or the parallel error in the sector `(1, 1)` (`ParErrLe`, in
`NestedCuts/`). The bounds for weak designs use only parallel queries; the proof files have versions with this hypothesis
(names ending in `_of_weakErrLe`).

| Folder | Bound | Main theorems |
|---|---|---|
| `GateCount/` | Growth with `n`, weak additive error at most 1/4: every fixed or random circuit on any geometry needs at least `n (log n − 9) / (4 log(q² + 1))` gates, and random matchings need `(log n − 9) / (2 log(q² + 1))` layers | `gateCountLower`, `matchingDepthLower` |
| `AdditiveInK/` | Growth with `k`, weak additive error: a rank count for any fixed or random schedule. Fixed schedules need depth of order `k / log(2k)`, random edges of a graph order `n k / log(kE)` gates, random matchings order `k / log(kn)` layers | `OrderLower.orderGateLower`, `orderDepthLower`, `orderIidLower`, `orderGraphLower`, `orderMatchingLower` |
| `RelativeInK/` | Growth with `k`, weak relative error (upper half only): random edges of a graph with `E` edges, `m` of them across a cut, need order `(E/m) k` gates, for `k ≤ q^n`. Fixed schedules: every cut with at least `log_q k` sites on both sides is crossed by order `k` gates (on average for random schedules), so one-dimensional brickwork needs order `k` layers, for `k ≤ q^⌊n/2⌋` | `RelativeOrder.relIidDesignOrderLower`, `relRandomEdgeOrderLower`; `relCutBound`, `relCutMean`, `relCutOrderLower`, `relBrickworkOrderLower` |
| `RelativeMixed/` | Strong relative error, one copy of `U` and one of `Ū` (upper half only): every circuit needs order `n` gates at every site, on average for random schedules | `mixedCutBound`, `mixedFixedBound`, `mixedRandomBound`, `mixedIidBound` |
| `RelativeDepth/` | Strong two-sided relative error, `k ≥ 2`: random matchings and one-dimensional brickwork need `((n − 1) log q² − log(1 + ε)) / log(q² + 1)` layers, stated together with the upper bounds, which are also linear in `n` | `matchingRelOrder`, `brickworkRelOrder` |
| `RandomEdge/` | Growth with `n` for random edges of a graph, error at most 1/4: bounds from the least cut, from low-degree sites, from many disjoint cuts and, for strong error, from the diameter. All pairs and the star need order `n log n` gates, the path order `n²` (strong error) | `randomEdgeLower`, `randomEdgeLowerComplete`, `randomEdgeLowerStar`, `randomEdgeLowerPath` |
| `NestedCuts/` | Strong error, random edges of a graph with bottlenecks: `(E/10) Σ 1/B_i` gates, where `B_i` is the number of edges between levels `i` and `i + 1` of a function that changes by at most 1 along every edge | `nestedCuts_design`, `nestedCuts_sum` |
| `WeakDepth/` | Weak additive error below 1: fixed schedules need depth of order `log n` | `weakDepthNecessary` |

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
