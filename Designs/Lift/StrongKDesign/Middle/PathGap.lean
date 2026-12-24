import StrongDesign.Statement

/-!
# The path-gap hypothesis `PathGapGe`

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P2; author decision 2 of
`Notes/plans/FORMALIZATION_BRIEF.md`. This file imports only Mathlib (through `StrongDesign/Statement.lean`, for the
Haar measure `haar`, the register `Reg` and the gate embedding `embedGate`) and is part of the audit surface: it states
definitions only.

The open path on `b` sites `0 — 1 — ⋯ — (b − 1)` carries one qudit of dimension `q` per site. For an order `r`,
the `r`-copy twirls act on operators `X` of `r` copies of the register (`Fin r → Reg b q`) as Hilbert–Schmidt
superoperators:
* `edgeTwirlR q r (pathEdge b i) X = ∫ u^{⊗r} X (u^{⊗r})† du`, with `u` a Haar unitary on the sites `i, i + 1`
  (`E^{(r)}_{i,i+1}`);
* `globalTwirlR q r b X = ∫ U^{⊗r} X (U^{⊗r})† dU`, with `U` Haar on the whole path (`E^{(r)}_{[b]}`).
Both are orthogonal projections on Hilbert–Schmidt space, so `id − E` is positive semidefinite there.

## Main definitions

* `rCopy r V = V^{⊗r}`, `pathEdge b i = (i, i + 1)`, `edgeTwirlR`, `globalTwirlR`.
* `pathGap q k`: the path gap, the largest `Δ` with `PathGapGe q k Δ`.
* `PathGapGe q k Δ`: for every order `1 ≤ r ≤ k` and **every** path length `b ≥ 2`,
  `∑_{i < b − 1} (id − E^{(r)}_{i,i+1}) ≥ Δ (id − E^{(r)}_{[b]})` in Loewner order on Hilbert–Schmidt space, that is
  `Δ ⟨X, (id − E_{[b]}) X⟩ ≤ ∑_i ⟨X, (id − E_{i,i+1}) X⟩` for every operator `X`, with `⟨X, Y⟩ = re tr(X† Y)`.

So `Δ` is a lower bound on the spectral gap of the path Hamiltonian `∑_i (id − E_{i,i+1})` (relative to its ground
space, the range of `E_{[b]}`) for paths of ALL lengths `b ≥ 2`, short paths included, not only for long paths. At
`b = 2` the sum has the single term `id − E_{0,1} = id − E_{[2]}`, so `PathGapGe q k Δ` with `q ≥ 2` and `k ≥ 1` forces `Δ ≤ 1`.
Mixed sectors `(p, p')` with `p + p' = r` are reduced to the ordinary order `r` by a permutation of wires (milestone
P2, not in this file).

`pathGap q k = sSup {Δ | PathGapGe q k Δ}`. For `q ≥ 2`, `k ≥ 1` the set is nonempty (`Δ = 0`) and bounded above
by `1`, and the supremum is attained (`StrongKDesign/Middle/PathGapSanity.lean`), so `pathGap q k` is the largest
`Δ` for which the path inequality holds for all orders `1 ≤ r ≤ k` and all path lengths `b ≥ 2`, with
`0 ≤ pathGap q k ≤ 1`, and `PathGapGe q k Δ ↔ Δ ≤ pathGap q k`. It is positive for
`q ≥ 2`, `k ≥ 1`: `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`). For `q ≥ 3`, `k ≥ 2` it equals
`(q − 1)² / (q² + 1)`: `pathGap_eq_of_three_le` (`StrongKDesign/Middle/PathGapValue.lean`).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `V^{⊗r}` on `r` copies of the index type `ι`: `(V^{⊗r})_{x y} = ∏_c V_{x_c y_c}`. -/
def rCopy {ι : Type*} (r : ℕ) (V : Matrix ι ι ℂ) : Matrix (Fin r → ι) (Fin r → ι) ℂ :=
  Matrix.of fun x y => ∏ c, V (x c) (y c)

/-- The edge `(i, i + 1)` of the open path on `b` sites, for `i < b − 1`. -/
def pathEdge (b : ℕ) (i : Fin (b - 1)) : Edge b :=
  ⟨(⟨i.1, by have := i.2; omega⟩, ⟨i.1 + 1, by have := i.2; omega⟩), fun h => by
    simp [Fin.ext_iff] at h⟩

/-- The `r`-copy twirl over a Haar two-site gate on the edge `e`: `X ↦ ∫ u^{⊗r} X (u^{⊗r})† du` (entrywise). -/
def edgeTwirlR (q r : ℕ) {b : ℕ} (e : Edge b) (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ) :
    Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ :=
  Matrix.of fun x y => ∫ u : UG (Fin q × Fin q),
    (rCopy r (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * X *
      (rCopy r (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))ᴴ) x y ∂haar (Fin q × Fin q)

/-- The global `r`-copy twirl on `b` sites: `X ↦ ∫ U^{⊗r} X (U^{⊗r})† dU` (entrywise), `U` Haar on `U(q^b)`. -/
def globalTwirlR (q r b : ℕ) (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ) :
    Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ :=
  Matrix.of fun x y => ∫ U : UG (Reg b q),
    (rCopy r (U : Matrix (Reg b q) (Reg b q) ℂ) * X * (rCopy r (U : Matrix (Reg b q) (Reg b q) ℂ))ᴴ) x y
      ∂haar (Reg b q)

/-- The path gap is at least `Δ`, for paths of ALL lengths: for every order `1 ≤ r ≤ k` and every path length
`b ≥ 2` (short paths included), `∑_{i < b − 1} (id − E^{(r)}_{i,i+1}) ≥ Δ (id − E^{(r)}_{[b]})` in Loewner order on
Hilbert–Schmidt space, i.e. `Δ re tr(X† (X − E_{[b]} X)) ≤ ∑_i re tr(X† (X − E_{i,i+1} X))` for every `X`. -/
def PathGapGe (q k : ℕ) (Δ : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ k → ∀ b : ℕ, 2 ≤ b → ∀ X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ,
    Δ * (Xᴴ * (X - globalTwirlR q r b X)).trace.re ≤
      ∑ i : Fin (b - 1), (Xᴴ * (X - edgeTwirlR q r (pathEdge b i) X)).trace.re

/-- **The path gap** of order `k` and local dimension `q`: the largest `Δ` such that `PathGapGe q k Δ` holds, i.e.
such that `∑_{i < b − 1} (id − E^{(r)}_{i,i+1}) ≥ Δ (id − E^{(r)}_{[b]})` for ALL orders `1 ≤ r ≤ k` and ALL path
lengths `b ≥ 2` (short paths included). It is the infimum over `r` and `b` of the spectral gaps of the path
Hamiltonians above their ground spaces.

For `q ≥ 2` and `k ≥ 1` the supremum is attained and `0 ≤ pathGap q k ≤ 1` (`StrongKDesign/Middle/PathGapSanity.lean`).
For `k = 0` the condition is vacuous, the set is all of `ℝ`, and `pathGap q 0 = 0` (Mathlib's `sSup` of a set that is
not bounded above). For `q ≤ 1` the value is whatever `sSup` gives; it is nonnegative in every case, and
`PathGapGe q k (pathGap q k)` holds for all `q, k`. -/
def pathGap (q k : ℕ) : ℝ := sSup {Δ : ℝ | PathGapGe q k Δ}

end StrongKDesign
