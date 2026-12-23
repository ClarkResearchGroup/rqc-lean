# BrickworkGap

Lean formalization of results from J. Allen, D. Belkin, B. K. Clark, *Conditional t-independent
spectral gap for random quantum circuits and implications for t-design depths*, arXiv:2411.13739v2.

- `paper/main.tex` is the arXiv source (v2). `paper/numbering.txt` maps the paper's shared
  theorem/lemma/corollary/definition counter to line ranges and labels. All line numbers in the Lean
  docstrings refer to `paper/main.tex`.

Each part has a `Statement.lean` (imports only Mathlib, the audit surface) and a `Proof.lean`.
Headline theorems are listed in `../../Audit.lean`.

## Formalized

| Paper result | Lean | Notes |
|---|---|---|
| Theorem 34 (co-deranged characterization) | `Coderanged`: `theorem34` | For any number of sites and site-dependent `q`. The Weingarten matrix is characterized by the four Penrose equations (unique; it is `G⁻¹` when `t ≤ q`). |
| Corollary 33 | `corollary33` | |
| Lemma 59, claims 1–3 | `lemma59` | Claim 4 (`X = ∑_{ℓ(ν) ≤ q} P_ν`) needs the irreps of `S_t` and is not formalized. |
| Lemma 28 | `lemma28`, `lemma28Labels` | |
| `⟨σ|τ⟩ = q^{-|σ⁻¹τ|}`; permutation states independent iff `t ≤ q` | `gramFormula`, `permStatesLinearIndependent`, `not_linearIndependent_permState` | |

`Staircase/` has partial work on Section 3 (Lemmas 12–18, Theorem 19, Theorem 56), stated for abstract
orthogonal projections satisfying the hierarchy relations of Lemma 12. It is not finished and not part of the
library build. For `q ≥ 3` the exact, unconditional spectral gap is proved by another route in
`../../HigherMoment/PathGap/`.
