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

Strong k-designs (half-trace-norm error over adaptive k-query experiments with any of U, Uᵀ, U†, Ū at each query) follow from strong 2-designs (`StrongKDesign`). Cutting the circuit into k − 1 strong 2-design blocks separated by k − 2 middle blocks gives explicit depths. For D-dimensional brickwork the result is proved with explicit constants: depth T ≥ f(pathGap q k) gives an ε-approximate strong k-design (`BrickworkKDepthGap`), where `pathGap q k` is the spectral gap of the k-copy path Hamiltonian, uniform over paths of all lengths and orders r ≤ k. Its positivity is a temporary assumption, not yet proved in Lean. The entropy-per-sweep constant is 16(q^{4k} + 1)(4D − 2)²; it comes from Eisert's Lemma 4.2, proved through the quantum Jensen–Shannon divergence and Virosztek's theorem that the square root of the quantum Jensen–Shannon divergence is a metric (`Rqc.sqrt_qjs_triangle`). For other architectures with a proved strong 2-design bound (e.g. paths and expanders) the result is conditional on a bound for middle segments made of g-sweeps, stated as a hypothesis.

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
