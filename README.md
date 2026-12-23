# rqc-lean

This repository contains
- Lean primitives for moments of Haar-random unitary circuits, incl. Weingarten calculus, Harish-Chandra's formula and the Poincaré inequality on U(d) (`RqcLean` library)
- Formalizations of a few results of interest

A few of the results were found by humans, but most came from Claude making substantial progress beyond the research notes I gave it. I may write up some of it eventually; you can contact me if you'd like something citable for a particular result. None of the Lean code is human-verified. The layout of the code is described in [MAP.md](MAP.md). 

# Noteworthy results
Complete natural-language theorem statements are in [docs/theorems/](docs/theorems/), one document per section below (the 1D spectral gap has its own README). Here I gloss the results I find most interesting.
## 2-designs in arbitrary geometries
Most architectures form a relative-error weak 2-design in depth O(log n). Measurable-error strong 2-design depths are controlled by lightcone size; generally nonlocal architectures need depth O(log n) and d-dimensional architectures need depth O(n^(1/d)). 

These results rest only on general properties of the architectures. We also have a number of tighter bounds for specific architectures of interest. 

## Higher moments
The t-th moment operator of any random circuit is block-triangular with respect to a filtration by "Brauer levels". This is just a slightly nicer version of ideas used in arXiv:2411.13739 and arXiv:2511.12700. 

## Exact spectral gap of 1D random circuits
Take n qudits of dimension q ≥ 3 on a line, with Haar-random gates on neighbouring pairs. We compute the spectral gap of the t-th moment operator exactly, for every n ≥ 2 and every t ≥ 2. It does not depend on t:
- **Brickwork circuit.** The moment operator of one period (the odd layer, then the even layer) minus that of a global Haar unitary has operator norm exactly (2q/(q²+1)) cos(π/n).
- **Path Hamiltonian.** The sum over neighbouring pairs of 1 minus the moment operator of a gate on that pair has gap exactly 1 − (2q/(q²+1)) cos(π/n). The largest constant that works for all n is (q−1)²/(q²+1).

In Lean these are `PathGap.brickworkTheorem`, `PathGap.gapTheorem` and `PathGap.pathGapTheorem`. The statements and an outline of the proof are in [HigherMoment/PathGap/README.md](HigherMoment/PathGap/README.md). The proof does not cover qubits (q = 2), which are treated in arXiv:2609.40164 (Dong, Fan); that result is not formalized here.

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
