# Statements of the theorems on unitary designs

The files here contain definitions and statements, no proofs. Every statement is a `def ... : Prop`; the theorem that proves it
is in `Designs/`, and `HeadlineAudit.lean` checks each pair. To know what is proved, read `Definitions/`, the statement, and the
few definitions of circuits and graphs that it imports from `Designs/`.

A circuit of two-site Haar random gates acts on `n` sites of dimension `q`. *Strong* means that the experiment may query `U`,
its transpose, its adjoint and its complex conjugate, *weak* that it queries only `U`. *Additive* error bounds the probability of telling
the circuit from a Haar random unitary; *relative* error says that every outcome of every experiment has the right probability up
to a factor `1 ± ε`.

`Constants.lean` has the constants that occur in the bounds; what they are made of is in `ConstantsInternal.lean`.

## Index

A dash means that there is no theorem for this case in this folder.

| Circuit | Strong, additive, k = 2 | Strong, additive, every k | Relative error | Lower bounds |
|---|---|---|---|---|
| criteria for a general circuit | `influenceUpper`, `connectivityTheorem`, `blockCriterion`, `strongDesignUniversal` | `cascadeLift`, `windowsKDesign` | weak: `relativeCriterion` (k = 2), `relKDesign` | `influenceLower`, `relativeConverse`, `gateCountLower`, `mixedFixedBound` |
| sweeps of a graph | `diameterDesign`, `repeatedSweepDesign`, `profileK2` | `sweepSharpDesign`, `periodicDesign`, `rowDiam`, `periodicProfileDesign` | weak: `relativeDesignFixedSchedule` (k = 2), `weakRelSweep` | `orderDepthLower`, `orderGraphLower` |
| schedule chosen for the graph | `twoDesignChosen` | `chosenDesign` | - | - |
| brickwork in D dimensions | `twoDesignBrickwork` | `rowGrid` | strong: `brickworkRelDesign`, `brickworkRelOrder` (D = 1) | `gridDBrickworkDepthLower`, `brickworkRelOrder` |
| path, cycle, tree, expander: sweeps | - | `rowPathCycle`, `rowTree`, `rowDaryTree`, `rowExpander` | - | - |
| random edges of a graph | `twoDesignRandomEdges`, `twoDesignDiam` | `randomEdgeMatchedLogLog`, `randomEdgeMatchedLogConstCasc`, `randomEdgeExpansionConstCasc`, `randomEdgeDiamConstCasc` | weak: `relativeDesignEdges` (k = 2), `relRandomEdge`, `relRandomEdgeMatched` | `randomEdgeLower`, `mixedRandomBound`, `relRandomEdgeOrderLower` |
| random pairs of sites | `twoDesignAllToAll` | `randomEdgeAllToAllConstCasc` | weak: `relRandomEdge` | `randomEdgeLowerComplete` |
| star, path, grid: random edges | `twoDesignStar`, `twoDesignPath`, `twoDesignGridRandom` | `randomEdgeStarConstCasc` | weak: `relRandomEdge` | `randomEdgeLowerStar`, `randomEdgeLowerPath` |
| hypercube | `twoDesignHypercube` | - | - | - |
| layers of random perfect matchings | `twoDesignMatchings` | `matchingDesign` | strong: `matchingRelDesign`, `matchingRelOrder` | `matchingDepthLower`, `orderMatchingLower`, `matchingRelOrder` |
| complete tree of large degree | `strongDesignTreeModerate`, `strongDesignTree` | - | weak: `relativeDesignTree` (k = 2) | `treeDesignLower`, `treeSlowDesign` |

Weak designs with additive error follow from relative error (`relativeImpliesWeak`); a lower bound for them is `weakDepthNecessary`.
A lower bound for recursively nested cuts is `nestedCuts_design`.

## All statements

The proof of each statement has the same name with a small first letter.

### `Strong/Additive/SecondMoments/Criteria.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `InfluenceUpper` | Influence criterion, upper bound. | `Designs/TwoCopies/Criteria/CriteriaProof.lean` |
| `InfluenceLower` | Influence criterion, lower bound. | `Designs/TwoCopies/Criteria/CriteriaProof.lean` |
| `ConnectivityTheorem` | Connectivity criterion. | `Designs/TwoCopies/Criteria/CriteriaProof.lean` |
| `BlockCriterion` | Independent random blocks. | `Designs/TwoCopies/ConflictCounts/BlockCriterionProof.lean` |
| `InfluenceTime` | The 2-design time is the time in which a local operator spreads to every site, up to a logarithm. | `Designs/TwoCopies/ConflictCounts/BlockCriterionProof.lean` |
| `StrongDesignUniversal` | Strong 2-design for any architecture: `R` disjoint connected windows with `R log 2 ≥ 16 ⌊n/2⌋ + 18 log(2n/ε)` (about `11.6 n + 26 log(2n/ε)`) give advantage `≤ ε` for every two-query experiment. | `Designs/TwoCopies/WeightFunction/WindowDesigns.lean` |

### `Strong/Additive/SecondMoments/Sweeps/AnyGraph.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `DiameterDesign` | The diameter bound for repeated sweeps, at every degree. | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnified.lean` |
| `RepeatedSweepDesign` | One fixed layered sweep repeated, at every degree. | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnified.lean` |
| `ProfileK2` | Sweeps of a graph, count from the edge boundaries. | `Designs/Strong/Additive/SecondMoments/Sweeps/Profile.lean` |
| `TwoDesignChosen` | Strong 2-designs from a predetermined schedule at any bounded degree: depth `O (diam G + log (n / ε))`. | `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Proof.lean` |

### `Strong/Additive/SecondMoments/Sweeps/Architectures.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `TwoDesignBrickwork` | `D`-dimensional brickwork in depth (number of layers `T`). | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |

### `Strong/Additive/SecondMoments/RandomEdges/AnyGraph.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `TwoDesignRandomEdges` | Uniformly random edges of a graph with edge expansion at least `h` and at least `c` edges across every cut. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignDiam` | Uniformly random edges of a connected graph of maximum degree at most `q²`: `O(E (diam G + log (1/ε)))` gates, with a constant that depends on `q` only. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |

### `Strong/Additive/SecondMoments/RandomEdges/Architectures.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `TwoDesignAllToAll` | All-to-all: each gate acts on a uniformly random pair of sites. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignHypercube` | Hypercube on `n = 2^d` sites: independent blocks, each one layer per dimension in some (possibly random) order. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignStar` | Uniformly random edges of a star. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignPath` | Uniformly random edges of the path on `n` sites. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |
| `TwoDesignGridRandom` | Uniformly random edges of the `D`-dimensional grid of side `L` (`n = L^D` sites, `E` grid edges). | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |

### `Strong/Additive/SecondMoments/Matchings.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `TwoDesignMatchings` | Independent uniformly random matching layers. | `Designs/Strong/Additive/SecondMoments/Architectures.lean` |

### `Strong/Additive/SecondMoments/Trees.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `StrongDesignTreeModerate` | Strong 2-design from i.i.d. uniform edges of the complete `d`-ary tree of moderate degree. | `Designs/Strong/Additive/SecondMoments/Trees/Hit/Design.lean` |
| `StrongDesignTree` | Strong 2-design from i.i.d. uniform edges of the complete `d`-ary tree: for `d ≥ 200 (q² + 1) H log d`, `T ≥ 100 · treeTau q n d H · log(n/ε)` gates give a strong `ε`-approximate 2-design. | `Designs/Strong/Additive/SecondMoments/Trees/DesignProof.lean` |
| `TreeDesignLower` | Random edges on the complete `d`-ary tree with `d ≥ 8 q⁴`: after at most `2^ℓ ⌊(n-1)/(2 p q²)⌋` gates, where `ℓ(ℓ+1)/2 + m ≤ H`, each mixed pair of query types has a two-query experiment with advantage at least `1 - 2 / q^(2m)`. | `Designs/Strong/Additive/SecondMoments/Trees/DesignLower.lean` |
| `TreeSlowDesign` | Fixed sweeps of the `b`-ary qubit tree, `b ≥ 17`, need more than `exp(c √(log n))` sweeps. | `Designs/Strong/Additive/SecondMoments/Trees/SlowSweeps/Proof.lean` |

### `Strong/Additive/HigherMoments/Criteria.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `CascadeLift` | The two-block lift. | `Designs/KCopies/TwoHalves/Proof.lean` |
| `WindowsKDesign` | Strong `k`-designs for general fixed circuits. | `Designs/Strong/Additive/HigherMoments/Criteria/Design.lean` |

### `Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `SweepSharpDesign` | Strong `k`-designs from strong 2-designs, cost `k log(2k) log(2nk/ε)`. | `Designs/Strong/Additive/HigherMoments/Sweeps/Design.lean` |
| `PeriodicDesign` | Repeated sweep. | `Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweep.lean` |
| `RowDiam` | Degree at most `q² + 1`: depth of order `diam G + A`. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `PeriodicProfileDesign` | Repeated sweep, count from the edge boundaries, with an explicit constant in front of the geometric term: `R ≥ 48 Δ boundarySum G + C k log(2k) log(2nk/ε)` repetitions suffice. | `Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweep.lean` |
| `ChosenDesign` | Strong `k`-designs from a designed schedule on any connected graph of bounded degree, in depth `O (diam G + k log (n k / ε))`. | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Design.lean` |

### `Strong/Additive/HigherMoments/Sweeps/Architectures.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `RowGrid` | Brickwork in `D` dimensions. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowPathCycle` | Paths and cycles (connected graphs of degree at most `2`). | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowTree` | Trees of height `H` and maximum degree at most `q² + 1` (more generally, any such graph of radius `≤ H`). | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowDaryTree` | Complete `b`-ary trees, `2 ≤ b ≤ q²`. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |
| `RowExpander` | Bounded-degree expanders. | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` |

### `Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `RandomEdgeMatchedLogLog` | Matched reduction with a factor `log log n`, random edges of any connected graph. | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Design.lean` |
| `RandomEdgeMatchedLogConstCasc` | From a 2-design to a `k`-design, additive `log n`. | `Designs/Strong/Additive/HigherMoments/RandomEdges/Design.lean` |
| `RandomEdgeMatchedDegAnyConstCasc` | From a 2-design to a `k`-design at bounded degree. | `Designs/Strong/Additive/HigherMoments/RandomEdges/Design.lean` |
| `RandomEdgeMatchedErrDivNConst` | From a 2-design to a `k`-design of error `θ/n`, constant factor. | `Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverN.lean` |
| `RandomEdgeExpansionConstCasc` | Random edges of a graph with edge expansion at least `h`: `T ≥ 350 · middleC q k · (E/h) log (n/ε)` gates form a strong `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |
| `RandomEdgeExpansionDegConstCasc` | Random edges of a graph with edge expansion at least `h` and maximum degree at most `d`: `T ≥ 350 · middleC q k · (d/h) n log (n/ε)` gates form a strong `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |
| `RandomEdgeDiamConstCasc` | Random edges of a connected graph of maximum degree at most `q²`: `T ≥ 6 (1 + q²) (mcS q + 1) · middleC q k · E (diam G + log (1/ε))` gates form a strong `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |

### `Strong/Additive/HigherMoments/RandomEdges/Architectures.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `RandomEdgeAllToAllConstCasc` | All-to-all random circuits: `T ≥ 700 · middleC q k · n log (n/ε)` gates on uniformly random pairs of sites form a strong `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |
| `RandomEdgeStarConstCasc` | Random edges of a star: `T ≥ 350 · middleC q k · n log (n/ε)` gates form a strong `ε`-approximate `k`-design. | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean` |

### `Strong/Additive/HigherMoments/Matchings.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `MatchingDesign` | Strong `k`-designs from independent random matchings in depth `O(k log(2k) log(nk/ε))`. | `Designs/Strong/Additive/HigherMoments/Matchings/Design.lean` |

### `Strong/Relative.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `MatchingRelDesign` | Strong relative-error `k`-designs from independent random matchings in depth `(2 n k log q + log (1/ε)) / log (2 (q² + 1) / (q + 1)²)`. | `Designs/Strong/Relative/MatchingDesign.lean` |
| `BrickworkRelDesign` | Strong relative-error `k`-designs from one-dimensional brickwork in depth `1 + (2 n k log q + log (1/ε)) / log ((q² + 1) / (2 q))`. | `Designs/Strong/Relative/BrickworkDesign.lean` |
| `MatchingRelOrder` | Linear depth from both sides, random matchings. | `Designs/LowerBounds/RelativeDepth/Proof.lean` |
| `BrickworkRelOrder` | Linear depth from both sides, one-dimensional brickwork. | `Designs/LowerBounds/RelativeDepth/Proof.lean` |

### `Weak/Additive.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `RelativeImpliesWeak` | A design with relative error `ε` is a weak design with additive error `ε / 2`: if every outcome of every experiment that queries only `U` has the right probability up to a factor `1 ± ε`, then Bob is right with probability at most `1/2 + ε/4`. | `Designs/Operational/Strong.lean` |

### `Weak/Relative/SecondMoments.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `RelativeCriterion` | Relative-error criterion. | `Designs/Weak/Relative/SecondMoments/CriterionProof.lean` |
| `RelativeConverse` | Converse. | `Designs/Weak/Relative/SecondMoments/Converse.lean` |
| `RelativeDesignFixedSchedule` | Connected windows, on every architecture. | `Designs/Weak/Relative/SecondMoments/Architectures.lean` |
| `RelativeDesignEdges` | Uniformly random edges of an `m`-edge-connected graph. | `Designs/Weak/Relative/SecondMoments/Architectures.lean` |
| `RelativeDesignTree` | Uniformly random edges of a tree, in particular of a path or a star. | `Designs/Weak/Relative/SecondMoments/Architectures.lean` |

### `Weak/Relative/HigherMoments.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `RelKDesign` | Weak relative-error `k`-designs on every architecture. | `Designs/Weak/Relative/HigherMoments/Criteria/Proof.lean` |
| `RelRandomEdge` | Weak relative-error `k`-designs from random edges. | `Designs/Weak/Relative/HigherMoments/RandomEdges/Proof.lean` |
| `RelRandomEdgeMatchedAdd` | From additive 2-error to relative `k`-error, random edges of any connected graph. | `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof.lean` |
| `RelRandomEdgeMatched` | The same with relative error in the hypothesis. | `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof.lean` |
| `WeakRelSweep` | Weak `k`-designs in relative error from a fixed sweep. | `Designs/Weak/Relative/HigherMoments/Sweeps/Proof.lean` |

### `LowerBounds/GateCount.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `GateCountLower` | Gate count. | `Designs/LowerBounds/GateCount/Proof.lean` |
| `MatchingDepthLower` | Depth of random matchings. | `Designs/LowerBounds/GateCount/Proof.lean` |
| `WeakDepthNecessary` | Depth needed by a fixed schedule, order `log n`. | `Designs/LowerBounds/WeakDepth/Proof.lean` |
| `OrderDepthLower` | Depth needed by a fixed schedule, `Ω(k / log(2k))`. | `Designs/LowerBounds/AdditiveInK/Proof.lean` |
| `OrderGraphLower` | Uniformly random edges of a graph with `E ≥ 1` edges. | `Designs/LowerBounds/AdditiveInK/Proof.lean` |
| `OrderMatchingLower` | Independent random matchings of the complete graph, order `k / log(k n)` layers. | `Designs/LowerBounds/AdditiveInK/Proof.lean` |

### `LowerBounds/Geometry.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `GridDBrickworkDepthLower` | Brickwork of depth `T < D (L − 1)`, in any order of layers, is too shallow. | `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLower.lean` |
| `RandomEdgeLower` | Lower bounds for random edges. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `RandomEdgeLowerComplete` | All pairs of sites, weak design: `T ≥ (n/48) log(1/ε)` and `T ≥ (n/16) (log n − 6)`. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `RandomEdgeLowerStar` | Star with any centre `c`, weak design: `T ≥ ((n−1)/24) log(1/ε)` and `T ≥ ((n−1)/8) (log(n−1) − 6)`. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `RandomEdgeLowerPath` | Path, strong design: `T ≥ (log 2 / 16) (n−1)²`. | `Designs/LowerBounds/RandomEdge/Proof.lean` |
| `NestedCutsDesign` | Nested cuts for strong designs. | `Designs/LowerBounds/NestedCuts/Proof.lean` |

### `LowerBounds/RelativeError.lean`

| Statement | First sentence of its docstring | Proof in |
|---|---|---|
| `MixedRandomBound` | Random circuits. | `Designs/LowerBounds/RelativeMixed/Proof.lean` |
| `MixedFixedBound` | Fixed circuits. | `Designs/LowerBounds/RelativeMixed/Proof.lean` |
| `RelRandomEdgeOrderLower` | Uniformly random edges of a graph. | `Designs/LowerBounds/RelativeInK/Proof.lean` |
