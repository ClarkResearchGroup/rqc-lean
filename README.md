# rqc-lean

This repository contains
- Lean primitives for moments of Haar-random unitary circuits, incl. Weingarten calculus, Harish-Chandra's formula and the Poincaré inequality on U(d) (`RqcLean` library)
- Formalizations of a few results of interest

A few of the results were found by humans, but most came from Claude making substantial progress beyond the research notes I gave it. I may write up some of it eventually; you can contact me if you'd like something citable for a particular result. None of the Lean code is human-verified. The layout of the code is described in [MAP.md](MAP.md). 

# Noteworthy results
Complete natural-language theorem statements are in [docs/theorems/](docs/theorems/), one document per section below (the path Hamiltonian result has its own README). Here I gloss the results I find most interesting.
## 2-designs in arbitrary geometries
Most architectures form a relative-error weak 2-design in depth O(log n). Measurable-error strong 2-design depths are controlled by lightcone size; generally nonlocal architectures need depth O(log n) and d-dimensional architectures need depth O(n^(1/d)). 

These results rest only on general properties of the architectures. We also have a number of tighter bounds for specific architectures of interest. 

## Higher moments
The t-th moment operator of any random circuit is block-triangular with respect to a filtration by "Brauer levels". This is just a slightly nicer version of ideas used in arXiv:2411.13739 and arXiv:2511.12700. 

For random two-site gates on a line of n qudits of dimension q ≥ 3, the path Hamiltonian (the sum over neighbouring pairs of 1 minus the t-th moment operator of a Haar-random gate on that pair) has spectral gap exactly 1 − (2q/(q²+1)) cos(π/n), for every t ≥ 2 and n ≥ 2. The largest constant that works for all n is (q−1)²/(q²+1). For the brickwork circuit, the moment operator of one period (the odd layer, then the even layer) minus that of a global Haar unitary has operator norm exactly (2q/(q²+1)) cos(π/n). Statements and an outline of the proof are in [HigherMoment/PathGap/README.md](HigherMoment/PathGap/README.md); in Lean they are `PathGap.gapTheorem`, `PathGap.pathGapTheorem` and `PathGap.brickworkTheorem`.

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
