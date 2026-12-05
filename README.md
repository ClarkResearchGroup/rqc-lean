# rqc-lean

This repository contains
- Lean primitives for moments of Haar-random unitary circuits, incl. Weingarten calculus, Harish-Chandra's formula and the Poincaré inequality on U(d) (`RqcLean` library)
- Formalizations of a few results of interest

A few of the results were found by humans, but most came from Claude making substantial progress beyond the research notes I gave it. I may write up some of it eventually; you can contact me if you'd like something citable for a particular result. None of the Lean code is human-verified. The layout of the code is described in [MAP.md](MAP.md). 

# Noteworthy results
Complete natural-language theorem statements are in [docs/theorems/](docs/theorems/), one document per section below. Here I gloss the results I find most interesting.
## 2-designs in arbitrary geometries
Most architectures form a relative-error weak 2-design in depth O(log n). Measurable-error strong 2-design depths are controlled by lightcone size; generally nonlocal architectures need depth O(log n) and d-dimensional architectures need depth O(n^(1/d)). 

These results rest only on general properties of the architectures. We also have a number of tighter bounds for specific architectures of interest. 

## Higher moments
The t-th moment operator of any random circuit is block-triangular with respect to a filtration by "Brauer levels". This is just a slightly nicer version of ideas used in arXiv:2411.13739 and arXiv:2511.12700. 

Strong k-designs (half-trace-norm error over adaptive k-query experiments with any of U, Uᵀ, U†, Ū at each query) follow from strong 2-designs (`StrongKDesign`). Cutting the circuit into k − 1 strong 2-design blocks separated by k − 2 middle blocks gives explicit depths. For D-dimensional brickwork the result is proved with explicit constants: depth T ≥ f(pathGap q k) gives an ε-approximate strong k-design (`BrickworkKDepthGap`), where `pathGap q k` is the spectral gap of the k-copy path Hamiltonian, uniform over paths of all lengths and orders r ≤ k. Its positivity is a temporary assumption, not yet proved in Lean. The entropy-per-sweep constant is 4(5 + (104/5) k ln q)(4D − 2)²; it comes from Eisert's Lemma 4.2, proved through the quantum Jensen–Shannon divergence and Virosztek's theorem that the square root of the quantum Jensen–Shannon divergence is a metric (`Rqc.sqrt_qjs_triangle`). The relative entropy is compared with the Jensen–Shannon divergence by D(ρ‖σ) ≤ (10 + (52/5) ln c) JS(ρ, σ) for positive definite ρ ≤ cσ with equal traces (`Rqc.Drel_le_log_mul_qjs`, applied with c = q^{4k}), so the constant is polynomial in k ln q rather than proportional to q^{4k}. The middle-segment bound is proved for every g-sweep schedule (any connected window of gates in which each gate overlaps at most g earlier and g later gates), again assuming only pathGap q k > 0. This gives the all-to-all headline (`AllToAllKDesignGap`): a circuit of T two-qudit gates, each Haar-random on U(q²) and acting on a uniformly random pair of distinct qudits out of n, all independent, is an ε-approximate strong k-design once T ≥ `a2aDepth`, an explicit bound of order k⁵ log²q · n log³n · (log n + 2^k log(1/ε))² / Δ², Δ = pathGap q k. A second proof of the same kind of result, which averages each gate over its random pair instead of fixing the schedule first, gives a much smaller bound (`AllToAllKDesignAnnealed`): T ≥ `annDepth` gates suffice, of order k² n (log n + 2^k log(1/ε))² / Δ for fixed q, again assuming only pathGap q k > 0. It removes a factor of order k³ log²q, a factor log³n and one factor 1/Δ. Both all-to-all theorems are proved; the second does not formally imply the first, because the two depth functions are stated differently. The general-architecture statements are also proved with the middle-segment bound supplied, again assuming only pathGap q k > 0 (`ArbGapStatement.lean`): any circuit made of enough disjoint consecutive g-sweeps (`ArbWindowsKGap`, `PathRowKGap`), staircases and brickwork on a path (`PathStairKGap`, `PathBrickKGap`), and g-sweeps on expanders (`ExpanderRowKGap`) are ε-approximate strong k-designs, with explicit window counts. On a path the count is about (k − 1) · 3.11 n plus (k − 2) times a middle-block count that depends on n only through log²n. Weak additive k-designs (forward sectors only) follow in a smaller number of sweeps, O(log²(n/ε)) for fixed q, k, g given pathGap q k > 0 (`WeakGSweepGap`, `WeakBrickworkSweepsGap`), and O(log(n/ε)) with a larger prefactor, a single logarithm instead of two (`WeakGSweepLogGap`, `WeakBrickworkSweepsLogGap`); the single-logarithm counts are smaller only for astronomically large n (from about n = 10^109 for brickwork and n = 10^167 for g-sweeps, at q = 2, k = 3, Δ = 0.1, ε = 0.01).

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
