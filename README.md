# rqc-lean

This repository contains
- Lean primitives for moments of Haar-random unitary circuits, incl. Weingarten calculus, Harish-Chandra's formula and the Poincaré inequality on U(d) (`RqcLean` library)
- Formalizations of a few results of interest

A few of the results were found by humans, but most came from Claude making substantial progress beyond the research notes I gave it. I may write up some of it eventually; you can contact me if you'd like something citable for a particular result. None of the Lean code is human-verified.

[MAP.md](MAP.md) describes the code layout and how to check which axioms a theorem uses. Results that are proved but superseded, and side projects, are in [`Misc/`](Misc/README.md).

# Noteworthy results

Natural-language theorem statements are in [docs/theorems/](docs/theorems/). Below, n is the number of qudits, q their dimension and ε the error; constants depend on the other parameters.

## 2-designs in arbitrary geometries

Most architectures form a relative-error weak 2-design in depth O(log n). Measurable-error strong 2-design depths are controlled by lightcone size; generally nonlocal architectures need depth O(log n) and d-dimensional architectures need depth O(n^(1/d)).

| Circuit | Strong 2-design after | Lean (`StrongDesign`) |
|---|---|---|
| D-dimensional brickwork | depth O(n^(1/D) + log(n/ε)); depth D(n^(1/D) − 1) is necessary | `gridDBrickworkDepthMeas`, `gridDBrickworkDepthLower` |
| Blocks with good expansion, e.g. the hypercube | O(log(n/ε)) blocks | `strongDesignExpansion`, `strongDesignHypercube` |
| Any blocks that each connect all sites | O(n + log(n/ε)) blocks | `strongDesignUniversal` |
| Random edges of any graph | a bound from its sparsest cut, isoperimetric profile, or degree and diameter | `strongDesignRandomEdge`, `strongDesignRandomEdgeProfile`, `strongDesignRandomEdgeVol` |
| Random edges of a complete tree with many children | a bound from the time one site needs to influence all others | `strongDesignTree` |

Relative-error weak 2-designs need O(log(n/ε)) connected blocks on every architecture (`BlockEquilibration.designCorollary`).

## k-designs for k ≥ 3

A strong k-design is indistinguishable from Haar by any adaptive experiment with k queries, each to U, Uᵀ, U† or Ū. The circuit is cut into k − 1 blocks that are strong 2-designs, separated by k − 2 middle blocks, so a k-design costs about k times a 2-design plus the middle blocks.

Counts are for fixed q, k and ε unless ε appears. Outside the random-edge rows, the constants are explicit functions of q, k and `pathGap q k`, the spectral gap of the k-copy Hamiltonian on a path, uniform in its length. For q ≥ 3 and k ≥ 2 it is exactly (q−1)²/(q²+1) (`pathGap_eq_of_three_le`). For qubits it is proved to be positive (`pathGap_pos`, all q ≥ 2 and k ≥ 1), without a numerical lower bound. The theorems named here take its positivity as a hypothesis, except the first five random-edge rows and `randomEdgeMatchedLogLog`, which do not need it; versions without that hypothesis are named `<name>Pos` (`Designs/Architectures/PathGapFree.lean`), except for `expanderKSweepGap`, which has none yet.

| Circuit | Strong k-design after | Lean (`StrongKDesign`) |
|---|---|---|
| D-dimensional brickwork | depth O(n^(1/D) + log² n) | `brickworkKDepthGap` |
| Random edges of any graph with E edges and edge expansion h | O((E/h) log(n/ε)) gates | `randomEdgeExpansion` |
| – Random pairs, all-to-all | O(n log(n/ε)) gates | `randomEdgeAllToAll` |
| – Random edges of a star | O(n log(n/ε)) gates | `randomEdgeStar` |
| – Random edges of a graph of maximum degree d and edge expansion h | O((d/h) n log(n/ε)) gates | `randomEdgeExpansionDeg` |
| Random edges of a connected graph of maximum degree at most q² | O(E (diameter + log(1/ε))) gates | `randomEdgeDiam` |
| Random edges of any connected graph with E edges and minimum cut c | C(q, k) (T₂ + (E/c) log n) gates, T₂ the 2-design count at the same error ε ≤ 1/4 | `randomEdgeMatchedLog` |
| Random edges of any connected graph | C(q, k) (1 + log(1 + log n)) T₂ gates, T₂ the 2-design count at the same error ε ≤ 1/4 | `randomEdgeMatchedLogLog` |
| Random edges of a connected graph of maximum degree D | C(q, k, D) T₂ gates, T₂ the 2-design count at the same error ε ≤ 1/4 | `randomEdgeMatchedDegAny` |
| One sweep of a bounded-degree expander, repeated | O(log² n) repetitions; O(log n) for large n | `expanderKSweepGap` |
| Some circuit on the complete graph | depth O(log n) | `completeKDesignLogGap` |
| Any circuit cut into connected blocks | (k − 1) R₂ + O(log² n) blocks, R₂ the 2-design count | `arbWindowsKGapP` |

The constants of the random-edge rows depend on q and k (and D where shown). Except for `randomEdgeMatchedLogLog`, whose constant is only shown to exist, each theorem has a version with the suffix `Const` whose constant is an explicit function of q, k (and D) and `pathGap q k`, for example `randomEdgeC q k` in `randomEdgeExpansionConst`; it grows doubly exponentially in k², and `pathGap q k` is known to be positive but has no proved numerical lower bound. The other random-edge rows follow from `randomEdgeMatchedLog` and a 2-design count; older versions are in `Misc/`. The constants of the "large n" counts are so large that the other count is smaller at any realistic size.

**Weak k-designs with relative error on every architecture** (`relKDesign`). Any fixed circuit of two-site Haar gates that contains C(q, k) log(n/ε) disjoint connected blocks is a weak k-design with relative error ε, for every q ≥ 2, k ≥ 1 and 0 < ε ≤ 1. A connected block is a run of consecutive gates that connects all n sites; its size, the order of its gates, the geometry and the gates between blocks are arbitrary. The same circuits have error at most ε in every adaptive experiment with k queries that are all to U or Uᵀ, or all to U† or Ū (`relKDesignAdaptive`), hence also additive weak error at most ε (`relKDesignWeak`). The constant C(q, k) is existential, and the value from the proof is astronomically large. Mixed experiments, with queries to both U and U†, are not covered.

**The same for random edges** (`relRandomEdge`, `relRandomEdgeAdaptive`). If each gate acts on a random pair of sites, drawn independently from one fixed distribution, and every cut of the sites has probability at least c of being crossed by a gate, then for ε ≤ 1 (C(q, k)/c) log(n/ε) gates give relative error ε and the same adaptive bound. For uniformly random edges of a connected graph with E edges and edge connectivity m, c = m/E. The constant is again existential; for the additive weak error `weakRandomEdgeCutGap` has one that is an explicit function of q, k and `pathGap q k`.

With explicit constants, the additive weak error (one parallel use of k copies of U) needs O(log(n/ε)) brickwork sweeps in any dimension (`weakBrickworkSweepsLogGap`), and O(log(n/ε)/c) random edges when every cut carries weight at least c (`weakRandomEdgeCutGap`). Depth of order log n is necessary (`weakDepthNecessary`).

## Exact spectral gap of 1D random circuits
Take n qudits of dimension q ≥ 3 on a line, with Haar-random gates on neighbouring pairs. The spectral gap of the t-th moment operator is computed exactly, for every n ≥ 2 and every t ≥ 2. It does not depend on t:
- **Brickwork circuit** (`PathGap.brickworkTheorem`). The moment operator of one period (the odd layer, then the even layer) minus that of a global Haar unitary has operator norm exactly (2q/(q²+1)) cos(π/n).
- **Path Hamiltonian** (`PathGap.gapTheorem`, `PathGap.pathGapTheorem`). The sum over neighbouring pairs of 1 minus the moment operator of a gate on that pair has gap exactly 1 − (2q/(q²+1)) cos(π/n). The largest constant that works for all n is (q−1)²/(q²+1).

The statements and an outline of the proof are in [HigherMoment/PathGap/README.md](HigherMoment/PathGap/README.md). The proof does not cover qubits (q = 2).

## Moment operators

The t-th moment operator of any random circuit is block-triangular with respect to a filtration by "Brauer levels". This is just a slightly nicer version of ideas used in arXiv:2411.13739 and arXiv:2511.12700.

## Weakly monitored circuits
Consider a d-dimensional system undergoing alternate rounds of random unitary evolution and weak measurement. How fast does an initial mixed state purify? We give an explicit equation for the von Neumann entropy in a suitable limit. Other spectral properties of the resulting state also concentrate. These results are closely related to arXiv:2312.09216 (Bulchandani, Sondhi, Chalker), arXiv:2312.17744 (De Luca, Liu, Nahum, Zhou) and arXiv:2512.02934 (Wang, Altman, Garratt). 

We also give a nice description of the evolution of spectral properties in a version of this model with noise. 

# Build

```bash
lake exe cache get      # Mathlib binaries
lake build              # all default libraries
lake build RqcLean      # one library
```

`lean-toolchain` pins Lean `v4.34.1` and `lakefile.toml` pins Mathlib `v4.34.1`. How to check which axioms a theorem uses is in [MAP.md](MAP.md).
