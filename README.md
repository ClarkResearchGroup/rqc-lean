# rqc-lean

This repository contains
- Lean primitives for moments of Haar-random unitary circuits, incl. Weingarten calculus and Harish-Chandra's formula (`RqcLean` library)
- Formalizations of a few results of interest

A few of the results were found by humans, but most came from Claude making substantial progress beyond the research notes I gave it. I may write up some of it eventually; you can contact me if you'd like something citable for a particular result. None of the Lean code is human-verified.

[MAP.md](MAP.md) describes the code layout and how to check which axioms a theorem uses. Results that are proved but superseded, and side projects, are in [`Misc/`](Misc/README.md).

# Noteworthy results

**Summary of the design results:** [Notes/27_12_design_summary.pdf](Notes/27_12_design_summary.pdf) has the highlights and tables of the main bounds in four pages. It includes some results that are not in Lean yet.

The Lean statements of the design theorems below are in `Results/`; [Results/README.md](Results/README.md) is the index. Statements in ordinary mathematical language are in [docs/theorems/](docs/theorems/). Below, n is the number of qudits, q their dimension and ε the error; a constant C(…) depends only on the parameters in brackets.

**Definitions of designs.** The design theorems are stated with definitions in terms of experiments ([`Results/Definitions/`](Results/Definitions/), files `Designs.lean` and `DesignVariants.lean`). The exceptions are the general criteria for two copies, `cascadeLift` and a few lower bounds; [MAP.md](MAP.md) lists them under "Definitions of approximate designs". An experimenter makes k adaptive queries to an unknown unitary, which is, with equal probability, the circuit or Haar-random.
- *Strong k-design with error ε* (`IsStrongDesign`): the queries are to U, Uᵀ, U† or Ū, and the experimenter tells the two cases apart with probability at most 1/2 + ε/2.
- *Coherent k-design with error ε* (`IsCoherentDesign`, file `CoherentDesigns.lean`): as for a strong design, but the experimenter may choose between U, Uᵀ, U†, Ū and no query in superposition. It is a strong k-design with the same error. The theorems for k ≥ 3 with additive error prove this.
- *Weak k-design with error ε* (`IsWeakDesign`): the same for queries to U only.
- *Weak k-design with relative error ε* (`IsRelativeDesign`): queries to U only, and the probability of every outcome is within a factor 1 ± ε of its value for a Haar-random unitary.
- *Strong k-design with relative error ε* (`IsStrongRelativeDesign`): the same for queries to U, Uᵀ, U† or Ū.

## 2-designs in arbitrary geometries

Most architectures form a relative-error weak 2-design in depth O(log n). A strong 2-design needs more: its depth is at least the time in which an operator on one site can spread over the whole system. This is of order log n for random pairs of sites and n^(1/D) for brickwork in D dimensions, and the bounds below reach these orders.

| Circuit | Strong 2-design after | Lean (`StrongDesign`) |
|---|---|---|
| D-dimensional brickwork | depth O(n^(1/D) + log(n/ε)); depth D(n^(1/D) − 1) is necessary | `twoDesignBrickwork`, `gridDBrickworkDepthLower` |
| Hypercube: independent blocks, each one layer per dimension in some order | O(log(n/ε)) blocks | `twoDesignHypercube` |
| Any blocks that each connect all sites | O(n + log(n/ε)) blocks | `strongDesignUniversal` |
| Random edges of any connected graph with E edges, edge expansion h and minimum cut c | 16 (E/h) (1 + log max(1, hn/(2c))) + 18 (E/c) log(2n/ε) gates | `twoDesignRandomEdges` |
| – Random pairs, all-to-all | 17 n log(2n/ε) gates | `twoDesignAllToAll` |
| – Random edges of a star | 34 (n − 1) log(2n/ε) gates | `twoDesignStar` |
| – Random edges of a path | 8 (n − 1)² + 18 (n − 1) log(2n/ε) gates | `twoDesignPath` |
| – Random edges of a D-dimensional grid of side L, with E edges | 24 D² L E + 18 E log(2n/ε) gates | `twoDesignGridRandom` |
| Random edges of a connected graph of maximum degree at most q² | O(E (diameter + log(1/ε))) gates | `twoDesignDiam` |

Most of the strong additive-error bounds go through two criteria for fixed or random schedules (`Results/Strong/Additive/SecondMoments/Criteria.lean`). For one forward and one backward query, the error is controlled above and below by how far a local operator at one site has spread to each other site (`influenceUpper`, `influenceLower`). For two queries in the same direction, it is enough that independent blocks each cross every cut with probability at least c (`connectivityTheorem`). `blockCriterion` turns both into one condition on independent blocks of gates. For repeated copies of any random block, the 2-design time equals the time in which a local operator spreads to every site, up to a factor O(log(n/ε)) (`influenceTime`). Versions with better constants and separate proofs are in `Misc/Designs/Sharpenings/`.

For relative error there is a criterion for two copies only (`Results/Weak/Relative/SecondMoments.lean`): enough independent blocks of crossing rate at least κ form a weak 2-design with relative error ε (`relativeCriterion`), and a block repeated R times with upper error at most 1/4 has κ ≥ 3/(8R) (`relativeConverse`); it says nothing about k > 2. The crossing rate, a number between 0 and 1, measures how likely a block is to have a gate across every cut.

| Circuit | Weak 2-design with relative error ε after | Lean (`StrongDesign`) |
|---|---|---|
| Any fixed circuit | (2/log((q+1)²/(4q))) log(n/ε) disjoint blocks of consecutive gates that each connect all sites | `relativeDesignFixedSchedule` |
| Random edges of a graph with E edges and minimum cut m | 20 (E/m) log(16 q n²/ε) gates | `relativeDesignEdges` |
| Random edges of a tree | 20 (n − 1) log(16 q n²/ε) gates | `relativeDesignTree` |
| One-dimensional brickwork | log(n/ε)/log((q² + 1)/(2q)) + 30 layers, ε ≤ 1; for qubits 4.48 log(n/ε) + 30 | `relativeDesignBrickwork1D` |

For a connected graph G on n sites, further strong 2-design counts are in the namespace `StrongKDesign`. A sweep applies a gate to every edge of G. The boundary sum Σ_G is the sum over 1 ≤ s ≤ n/2 of 1/b_G(s), where b_G(s) is the least number of edges between a set of sites and its complement when both have at least s sites; Σ_G ≤ n/2.

| Circuit | Strong 2-design after | Lean (`StrongKDesign`) |
|---|---|---|
| Sweeps of any connected graph, maximum degree Δ | 24 Δ Σ_G + 26 log(2n/ε) sweeps | `profileK2` |
| Sweeps, maximum degree at most Δ ≠ q² + 1 | C(q, Δ) (D^α n^(1−α) + log(n/ε)) sweeps, D = diam G, α = min(1, log q² / log(Δ − 1)); so α = 1 for Δ ≤ q² | `diameterDesign` |
| Consecutive sweeps with every edge exactly once, in any order, any maximum degree Δ | the same count; the order may differ from sweep to sweep | `repeatedSweepDesign` |
| A schedule on the edges of G chosen for G and ε, maximum degree Δ | depth C(q, Δ) (diam G + log(n/ε)) | `twoDesignChosen` |
| Independent random maximum matchings of the complete graph | 136 log(2n/ε) layers | `StrongDesign.twoDesignMatchings` |
| Independent random perfect matchings, n ≥ 10 even, ε ≤ 1 | (2 log n + log(2/ε))/log(1/ρ) layers, ρ = 1/2 + 2u/3 − u²/6 with u = 2/(q² + 1); for qubits 6.64 log n + 3.32 log(1/ε) + 2.31 | `StrongDesign.twoDesignPerfectMatchings` |

### Random edges of a complete d-ary tree

These are in a separate folder, [`Designs/Strong/Additive/SecondMoments/Trees/`](Designs/Strong/Additive/SecondMoments/Trees/README.md). H is the height of the tree. All gates are Haar-random on independent, uniformly random edges.

| Degree | Strong 2-design | Lean (`StrongDesign`) |
|---|---|---|
| Moderate: 2 ≤ d ≤ 22 for qubits, (q² + 1 + d)² < d q⁴ in general | after O(n log n · log(n/ε)) gates, up to a power of log log n | `strongDesignTreeModerate` |
| Large: d ≥ 200 (q² + 1) H log d | after 100 τ log(n/ε) gates, where τ bounds the time in which an operator at one site spreads to all others | `strongDesignTree` |
| d ≥ 8 q⁴ | not after 2^ℓ ⌊(n − 1)(q² + 1)/(2 q⁴)⌋ gates, for any ℓ with ℓ(ℓ + 1)/2 < H; so, for fixed d and growing n, more than n (log n)^b gates are needed for every fixed b and any error below 1 − 2/q² | `treeDesignLower` |

## k-designs for k ≥ 3

In the proofs of the theorems below the circuit is cut into two halves. Each half contains a 2-design and a middle part, and
`cascadeLift` joins the halves into a coherent design. For fixed circuits the 2-design cost enters twice, whatever k is; for random edges the
2-design count T₂ is multiplied by a constant that depends on q and k.

Counts are for fixed q, k and ε unless ε appears. In the table below the constants are explicit functions of q and k (and of D or g where these appear). That of `windowsKDesign` contains the number (q−1)²/(q²+1), which is 1/5 for qubits. This is the spectral gap of the k-copy Hamiltonian on a path, uniform in the length of the path, for every q ≥ 2 and k ≥ 2 (`PathGap.pathGapTheorem`, `PathGap.Qubit.qubitPathGapTheorem`; the proofs use it through `pathGapGe_value`).

| Circuit | Strong k-design after | Lean (`StrongKDesign`) |
|---|---|---|
| Random edges of any graph with E edges and edge expansion h | 2 C(q) (E/h) k log(2k) log(2nk/ε) gates | `randomEdgeExpansionConstCasc` |
| – Random edges of a star | 2 C(q) n k log(2k) log(2nk/ε) gates | `randomEdgeStarConstCasc` |
| – Random edges of a graph of maximum degree d and edge expansion h | C(q) (d/h) n k log(2k) log(2nk/ε) gates | `randomEdgeExpansionDegConstCasc` |
| Random edges of a connected graph of maximum degree at most q² | C′(q) k log(2k) E (diameter + log(2k/ε)) gates | `randomEdgeDiamConstCasc` |
| Random edges of any connected graph with E edges and minimum cut c | 2 T₂ + C(q) (E/c) k log(2k) log(2nk/ε) gates, T₂ the 2-design count at error ε⁴/(160000 k⁶), ε ≤ 1/4 | `randomEdgeSharpDesign` |
| – with the same error ε for T₂ | C(q) k log²(2k) (T₂ + (E/c) log n) gates | `randomEdgeMatchedLogPoly` |
| – at maximum degree D | C(q) (D + 1) k log²(2k) T₂ gates, T₂ at the same error ε | `randomEdgeMatchedDegAnyPoly` |
| Random edges of any connected graph | C(q) k log²(2k) (1 + log(1 + log n)) T₂ gates, T₂ the 2-design count at the same error ε ≤ 1/4 | `randomEdgeMatchedLogLog` |
| – with T₁ the 2-design count at error ε⁴/(160000 k⁶) and T₂ at error 1/4 | 2 T₁ + C(q) k log(2k) ((1 + log(1 + log n)) T₂ + (E/c) log(2k/ε)) gates | `randomEdgeSharpLogLog` |
| Random edges of any connected graph | 625 C(q) k log²(2k) T₂ gates, T₂ the 2-design count at error ε/n, ε ≤ 1/4 (the k-design error is also ε/n) | `randomEdgeMatchedErrDivNConst` |
| Any fixed circuit that contains enough disjoint connected blocks, possibly on different graphs, in which every gate shares a site with at most g earlier and at most g later gates of its block | 2 ⌈R₂⌉ + O(log² n) blocks; the constant depends on g; R₂ is the 2-design count in blocks at a smaller error that depends on n, q, k and ε | `windowsKDesign` |

In the rows for random edges C(q) = 2 · 10⁹ (1 + log q)², up to a numerical factor in the rows with T₂. In the two rows with log log n it is of order (1 + log q)⁴ instead (`randomEdgeLogLogC`). In the rows with T₂, the proofs use the 2-design only through two copies applied in parallel; the proof files have versions with this weaker hypothesis (names ending in `_of_aFwdLe`). The rows for expansion, star and diameter combine a known 2-design count with the middle part of `randomEdgeSharpDesign`. Fixed sweeps, brickwork among them, are in the next subsection. An older construction with k − 1 strong 2-designs is in `Misc/`.

### Total cost k log(2k)

Here A = k log(2k) log(2nk/ε). The constants C are shown to exist; in the rows marked "explicit" the constant is given, with C(q, g) = 2·10¹³ (1 + log q)³ (g (1 + log g))² (`sweepC`) for sweeps. They do not depend on k, n, ε or the graph; they do not depend on k because the path gap (q−1)²/(q²+1) does not (`pathGapGe_value`). Versions for one fixed k, with C depending on k and simpler counts, are in `Misc/` (`…FixedK`). A fixed sweep B fires every edge of a connected graph G once, in at most χ layers of disjoint gates (`LayeredSweep`); the circuit repeats B, and counts are repetitions of B.

| Circuit | Strong k-design after | C depends on | Lean (`StrongKDesign`) |
|---|---|---|---|
| Fixed sweep, maximum degree Δ | C (min(Σ_G, Φ) + A), Φ = diam G if Δ ≤ q² + 1 and D^α n^(1−α) above (notation of the 2-design table) | q, Δ, χ | `periodicDesign` |
| – the same, from Σ_G alone | 48 Δ Σ_G + C(q, 2Δ+1) A | explicit | `periodicProfileDesign` |
| – Δ ≤ q² + 1 | C (diam G + A) | q, Δ, χ | `rowDiam` |
| – paths and cycles | C (n + A) | q, χ | `rowPathCycle` |
| – every site within distance H of one site, Δ ≤ q² + 1 (trees of height H) | C (H + A) | q, Δ, χ | `rowTree` |
| – complete b-ary tree, 2 ≤ b ≤ q² | C A | q, b, χ | `rowDaryTree` |
| – edge expansion at least h > 0, maximum degree Δ | (96 Δ/h + C(q, 2Δ+1)) A | explicit | `rowExpander` |
| D-dimensional brickwork on L^D sites | C (L + A) periods of 2D layers | q, D | `rowGrid` |
| A schedule on the edges of G chosen for G, k and ε, maximum degree Δ | depth C (diam G + k log(2nk/ε)) | q, Δ | `Chosen.chosenDesign` |
| Independent random maximum matchings of the complete graph | C A layers | q | `matchingDesign` |
| Gates on uniformly random pairs of sites | 4·10⁹ (1 + log q)² n A gates | explicit | `randomEdgeAllToAllConstCasc` |
| Any sweeps of a connected graph, given that R₂(ε') sweeps form a 2-design | 2⌈R₂(ε⁴/(160000 k⁶))⌉ + C(q, g) A sweeps, g the sweep parameter | explicit | `sweepSharpDesign` |

Lower bounds:
- Every circuit of two-site Haar gates on n sites, with a fixed or random schedule and on any geometry, needs at least n (log n − 9)/(4 log((q² + 1)/2)) gates to be a weak k-design, k ≥ 2, with error at most 1/4 (`gateCountLower`). For a random schedule the bound is on its largest number of gates. Random maximum matchings need (log n − 9)/(2 log((q² + 1)/2)) layers (`matchingDepthLower`).
- A schedule of gates fixed in advance that is a weak k-design with error ε < 1, with k ≤ q^n and q^(−nk) ≤ (1 − ε)⁴, needs depth at least k log q / ((q⁴ − 1) log(2k)) (`OrderLower.orderDepthLower`).
- The same rank count for random circuits, with k ≤ q^n: if T uniformly random edges of a graph with E edges are a weak k-design with error ε < 1, then T ((q⁴ − 1) log(k + 1) + log(2E)) ≥ n k log q + 2 log(1 − ε) (`OrderLower.orderGraphLower`). For T random maximum matchings of the complete graph, T ((q⁴ − 1) log(k + 1) + 2 log n) ≥ 2 k log q + (4/n) log(1 − ε) (`OrderLower.orderMatchingLower`). At fixed q and ε these are of order nk/log(kE) gates and k/log(kn) layers.
- Random edges of a graph with E edges, weak or strong k-design with k ≥ 2, error at most ε ≤ 1/4 and n ≥ 3 (`randomEdgeLower`): at least (E/4c) log(1/ε) gates if some cut has c edges, and (E/4d)(log m − 9) gates if m sites have degree at most d. For strong designs on connected graphs of maximum degree D also (log 2/4)(E/D) · diameter. Hence order n log n gates for all pairs and for the star, and order n² for the path (strong), which match the upper bounds in n for every fixed k (`randomEdgeLowerComplete`, `randomEdgeLowerStar`, `randomEdgeLowerPath`).
- Graphs with bottlenecks: let f assign an integer level to each site and change by at most 1 along every edge of a graph with E edges, and let at most B_i > 0 edges join levels i and i + 1. If T uniformly random edges are a strong k-design, k ≥ 2, with error at most 1/4, then T ≥ (log 2/3) E Σ 1/B_i, summed over the levels between any two sites (`nestedCuts_design`). A chain of r cliques joined by single edges needs order rE gates.
- On the complete b-ary qubit tree with b ≥ 17, at most exp(c √(log n)) repetitions of one sweep are not a strong k-design for any k ≥ 2 and any fixed error below 1, on tall enough trees; c depends on b (`StrongDesign.TreeSlow.treeSlowDesign`).

### Strong k-designs with relative error

In the first three results the first part of the circuit serves as a burn-in: it is a weak k-design with relative error 1, and this costs a multiple of M = k min(L, n) + L log n layers, L = log(2k). For log k = o(n) this is of lower order than nk. Its constant is explicit, but far from optimal.

**One-dimensional brickwork** (`brickworkRelDesign`, `brickworkRelDesign_all`). For every q ≥ 2, k ≥ 1, n ≥ 2 and ε ≤ 1, T ≥ (nk log q + log(1/ε)) / log((q² + 1)/(2q)) + 10¹² log(q) M alternating layers on an open chain of n sites form a strong k-design with relative error ε. For qubits the main term is 3.11 nk + 4.49 log(1/ε). For all k and ε > 0, T ≥ 1 + (2nk log q + log(1/ε)) / log((q² + 1)/(2q)) layers are enough.

**Qubits, one-dimensional brickwork, large k** (`strongRelBrickworkQubits`). There is a constant C such that, for all n ≥ 2, k ≥ 1 and ε ≤ 1, T ≥ C (nk / log(1 + k) + log(1/ε)) alternating layers form a strong k-design with relative error ε. By `strongRelDepthOrder` (Lower bounds) the order nk / log k is necessary if log k is small compared with n. The proof goes through Theorem 19 of Li (arXiv 2612.28380): two layers shrink every traceless operator on j copies at least by a factor C'(1 + j)^(−c). C is not explicit and is very large, so `brickworkRelDesign` gives fewer layers for every k of practical size.

**Qubits, random matchings, large k** (`strongRelMatchingQubits`). There is a constant C such that, for all n ≥ 2, k ≥ 1 and ε ≤ 1, T ≥ C (nk / log(1 + min(n, k)) + log(1/ε)) independent random matchings form a strong k-design with relative error ε. For k ≤ n this is the order of the brickwork bound above. The proof compares two random matchings with two that form a chain through all sites, using representations of the symmetric group. C is not explicit.

**Qubits, brickwork in D dimensions, large k** (`strongRelGridQubits`). For every D there is a constant C such that, on a grid with n = L^D sites and side L ≥ C (1 + log k), for all k ≥ 1 and ε ≤ 1, C (nk / log(1 + k) + log(1/ε)) periods of 2D layers form a strong k-design with relative error ε, if the two layers of each direction follow each other. The proof combines the directions one after the other. C is not explicit.

**Independent random matchings** (`matchingRelDesign`, `matchingRelDesign_all`). Each layer is a uniformly random maximum matching of the complete graph with independent Haar gates. For every q ≥ 2 and 2/(q² + 1) < r < 1 there is n₀(q, r) such that, for all n ≥ n₀, k ≥ 1 and ε ≤ 1, T ≥ (nk log q + log(1/ε)) / log(1/r) + 10¹³ log(q) M layers form a strong k-design with relative error ε. For qubits and r close to 2/5 the main term is close to 0.76 nk + 1.1 log(1/ε). For all n ≥ 2, k and ε > 0, T ≥ (2nk log q + log(1/ε)) / log(2(q² + 1)/(q + 1)²) layers are enough; for qubits this is 13.2 nk + 9.5 log(1/ε).

**Random pairs of sites** (`randomPairsRelDesign`). Each gate acts on a uniformly random pair of the n sites. For every q ≥ 2 and 0 < γ < (q² − 1)/(q² + 1) there is n₀(q, γ) such that, for all n ≥ n₀, k ≥ 1 and ε ≤ 1, T ≥ n ((nk log q + log(1/ε)) / (2γ) + 2·10¹² log(q) M) gates form a strong k-design with relative error ε. For qubits and γ close to 3/5 the main term is close to 0.58 n²k + 0.84 n log(1/ε).

Versions of the first two without a burn-in are in `Misc/Designs/Sharpenings/LayerMoment/`; they have fewer layers for k = 2 and for few sites, and up to twice as many for large k.

**Both depths have order n for every constant k ≥ 2** (`matchingRelOrder`, `brickworkRelOrder`). For k ≥ 2 and ε > 0, T ≥ ((n − 1) log q² − log(1 + ε)) / log(q² + 1) layers are necessary, for random matchings and for brickwork; for ε ≤ 1 and n ≥ 4 this is at least n/2. It follows from `mixedRandomBound` (Lower bounds).

### Weak k-designs

A weak k-design with relative error ε is a weak k-design with (additive) error ε/2 (`relativeImpliesWeak`), so the upper bounds of this section hold for both kinds of error.

**Weak k-designs with relative error on every architecture** (`relKDesign`). Any fixed circuit of two-site Haar gates that contains 4·10¹¹ log(q) (k min(L, n) + L log n + log(1/ε)) disjoint connected blocks, L = log(2k), is a weak k-design with relative error ε, for every q ≥ 2, k ≥ 1 and 0 < ε ≤ 1. A connected block is a run of consecutive gates that connects all n sites; its size, the order of its gates, the geometry and the gates between blocks are arbitrary. The queries of the experiment may be adaptive. The constant is far from optimal; `Misc/Designs/Sharpenings/Merge/` has the constant 200000 log₂ q, with the larger count k L log(1 + n/L) + log(1/ε). Experiments with queries to both U and U† are not covered.

**The same for random edges** (`relRandomEdge`). If each gate acts on a random pair of sites, drawn independently from one fixed distribution, and every cut of the sites has probability at least c of being crossed by a gate, then for ε ≤ 1 (2·10¹² log(q)/c) (k min(L, n) + L log n + log(1/ε)) gates give relative error ε, L = log(2k). For uniformly random edges of a connected graph with E edges and edge connectivity m, c = m/E.

**Random matchings without the factor log(2k)** (`relMatchingLinear`; with the factor: `relMatching`, `relMatchingRate`). For every q ≥ 2 and 2/(q² + 1) < r < 1 there is n₀(q, r) such that, for all n ≥ n₀, k ≥ 1 with k⁸ ≤ qⁿ and ε ≤ 1, C(q) (k + log n) + log(1/ε)/log(1/r) independent random matchings form a weak k-design with relative error ε. The constant C is not explicit.

**From 2 to k with relative error** (`relRandomEdgeMatched`). If T₂ uniformly random edges of a connected graph are a weak 2-design with relative error ε ≤ 1/4, then C(q) log(2k) (k + log(1 + log n)) T₂ of them are a weak k-design with relative error ε, for every q ≥ 2 and k ≥ 1. There is no condition on the graph. A weak 2-design with additive error ε is enough (`relRandomEdgeMatchedAdd`). The constant is existential.

**Repeated sweeps** (`IntervalProj.weakRelSweep`). This is the special case of a fixed sweep of a connected graph, where every repetition is a connected block: C(q) (k min(L, n) + L log n + log(1/ε)) repetitions give a weak k-design with relative error ε. The Lean statement keeps the maximum degree Δ and the number of layers χ as parameters of the constant.

Lower bounds for relative error, which use only the upper half of the condition:
- Linear growth with k: if T uniformly random edges of a graph with E edges are a weak k-design with relative error ε, with 1 ≤ k ≤ q^n, and m edges cross some cut, then m T ≥ (E − m) ((k − 1) log(16/15) − log(1 + ε)) (`RelativeOrder.relRandomEdgeOrderLower` with C = 1 + ε).
- The same for fixed circuits: in a weak k-design with relative error ε ≤ 1, every cut with at least log_q k sites on both sides is crossed by at least (k − 1)/(2(q⁴ − 1)) gates, for k ≥ 120 (`RelativeOrder.relCutOrderLower`). One-dimensional brickwork therefore needs at least (k − 1)/(q⁴ − 1) − 1 layers, for 120 ≤ k ≤ q^⌊n/2⌋ (`RelativeOrder.relBrickworkOrderLower`).
- One query to U and one to Ū: relative error with constant C (circuit at most C times Haar) forces at least ((n − 1) log q² − log C)/log(q² + 1) gates at every site, for every fixed circuit, and on average for every random one (`mixedFixedBound`, `mixedRandomBound`). So for relative error in this sense no architecture reaches depth of order log n.
- Strong k-designs with relative error: for 1 ≤ k and 2k ≤ t, a strong t-design with relative error ε needs at least (k(2(n−1) log q − log 4k) − log(1+ε))/(2(q⁴−1) log(k+1)) gates at every site of a fixed circuit and at least that depth for any circuit of layers (`strongRelFixedOrder`, `strongRelDepthOrder`); gates on random pairs of sites need order n²k gates (`strongRelRandomPairsOrder`), and on random edges of a connected graph with E edges and smallest cut c at least (log q / 54)(E/c) n t (`strongRelMinCutOrder`; `strongRelCutOrder` for any distribution of the edges).

Depth of order log n is necessary, already for additive error (`weakDepthNecessary`, and `gateCountLower` for random schedules). Earlier theorems for the additive weak error, with the same order in n and ε and constants that are explicit functions of q, k and the path gap, are in `Misc/` (`weakBrickworkSweepsLogGap`, `weakRandomEdgeCutGap`).

## Exact spectral gap of 1D random circuits
Take n qudits of dimension q ≥ 2 on a line, with Haar-random gates on neighbouring pairs. The spectral gap of the t-th moment operator is computed exactly, for every n ≥ 2 and every t ≥ 2. Except for three qubits it does not depend on t:
- **Brickwork circuit** (`PathGap.brickworkTheorem`, `PathGap.Qubit.qubitBrickworkTheorem`). The moment operator of one period (the odd layer, then the even layer) minus that of a global Haar unitary has operator norm exactly (2q/(q²+1)) cos(π/n).
- **Path Hamiltonian** (`PathGap.gapTheorem`, `PathGap.pathGapTheorem`, `PathGap.Qubit.qubitGapTheorem`, `PathGap.Qubit.qubitPathGapTheorem`). The sum over neighbouring pairs of 1 minus the moment operator of a gate on that pair has gap exactly 1 − (2q/(q²+1)) cos(π/n). The largest constant that works for all n is (q−1)²/(q²+1).
- **Exception.** For q = 2, n = 3 and t ≥ 4 the norm and the gap are both 1/2. The constant for all n is not affected.

The result for qubits is that of arXiv:2609.40164 (Dong and Fan); the proof for q ≥ 3 extends its ideas. The statements and an outline of the proof are in [HigherMoment/PathGap/README.md](HigherMoment/PathGap/README.md).

## Moment operators

The t-th moment operator of any random circuit is block-triangular with respect to a filtration by "Brauer levels". Level k is the span of the operators on t copies that arise from an operator on t − k copies by adding k copies on which it acts as the identity, and then permuting the t copies on the left and on the right. An eigenvalue of the t-th moment operator that does not occur for fewer copies is an eigenvalue of its restriction to the orthogonal complement of level 1 (`BrauerLevels.momentNewEigenvalues`). This is just a slightly nicer version of ideas used in arXiv:2411.13739 and arXiv:2511.12700. The statements are in [docs/theorems/higher_moments.tex](docs/theorems/higher_moments.tex), the guide to the code is [HigherMoment/BrauerLevels/README.md](HigherMoment/BrauerLevels/README.md).

## Weakly monitored circuits
Consider a d-dimensional system undergoing alternate rounds of random unitary evolution and weak measurement. How fast does an initial mixed state purify? We give an explicit equation for the von Neumann entropy in a suitable limit. Other spectral properties of the resulting state also concentrate.

In the model every round applies the same fixed matrix B and then an independent Haar-random unitary: W_t = U_t B ⋯ U_1 B, with the normalization tr B†B = d. Let ε be the operator norm of B†B − 1, κ = d tr (B†B − 1)²/(d² − 1) and τ = κt. The entropy S_t of the state W_t†W_t / tr(W_t†W_t) satisfies S_t − (log d − D(τ)) → 0 in probability if d → ∞, ε → 0 and τ/d → 0, where D(τ) = γ + log τ + E₁(τ) − 1 + (1 − e^(−τ))/τ, γ is Euler's constant and E₁ the exponential integral (`theorem1Lim`). For d ≥ 16 and ε ≤ 1/33 there are explicit bounds: on the mean, to second order in 1/d (`theorem4`), on the variance (`theoremVar3_final`) and on the tails (`theoremConc3`).

These results are closely related to arXiv:2312.09216 (Bulchandani, Sondhi, Chalker), arXiv:2312.17744 (De Luca, Liu, Nahum, Zhou) and arXiv:2512.02934 (Wang, Altman, Garratt).

We also give a nice description of the evolution of spectral properties in a version of this model with noise. There B is replaced by a Kraus family close to the identity, with a monitoring rate v and a noise rate γ. For d → ∞, under a smallness condition on the Kraus family, the normalized moments d^(k−1) tr ρ_t^k converge in mean square to the solution of an explicit hierarchy of differential equations in vt and γt, uniformly for (v + γ)t ≤ T (`theoremA_a`), and uniformly in t if γ/v is bounded below (`theoremA_b`).

The statements with all hypotheses are in [docs/theorems/monitored.tex](docs/theorems/monitored.tex); the code is in `Monitored/`, with guides in [ExactEntropy](Monitored/ExactEntropy/README.md) and [EntropyRates](Monitored/EntropyRates/README.md).

# Build

```bash
lake exe cache get      # Mathlib binaries
lake build              # all default libraries
lake build RqcLean      # one library
```

`lean-toolchain` pins Lean `v4.34.1` and `lakefile.toml` pins Mathlib `v4.34.1`. How to check which axioms a theorem uses is in [MAP.md](MAP.md).
