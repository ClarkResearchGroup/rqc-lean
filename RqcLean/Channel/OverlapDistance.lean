import RqcLean.Channel.EffectDistance
import RqcLean.Matrix.Functions.PowersStormer
import RqcLean.Matrix.Positive.Factorization

/-!
# Closeness of two positive matrices in overlap

`OvlClose X Y η`: there are matrices `A`, `B` with `A Aᴴ = X`, `B Bᴴ = Y` and `‖A − B‖² ≤ 2 η` in the Hilbert–Schmidt norm.
For two states this says that suitable purifications have overlap at least `1 − η`. The definition uses the matrix `Z = A Bᴴ`
in place of `A` and `B`, so that a completely positive map can be applied to it.

An effect distance `η` gives overlap error `η` (Powers–Størmer). The converse loses a square root. So a chain of
estimates that ends in a bound for purified vectors should be carried out in this form.

## Main results

* `ovlClose_iff_exists_amp`: the form with `A` and `B`;
* `OvlClose.of_effClose`: from the effect distance, without loss;
* `OvlClose.trans`: `√η` satisfies the triangle inequality;
* `OvlClose.conj`: compression by a contraction.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- `X` and `Y` have purifications with overlap at least `(tr X + tr Y)/2 − η`. -/
def OvlClose (X Y : Matrix κ κ ℂ) (η : ℝ) : Prop :=
  ∃ Z : Matrix κ κ ℂ, (fromBlocks X Z Zᴴ Y).PosSemidef ∧ (X.trace.re + Y.trace.re) / 2 - Z.trace.re ≤ η

/-- The form with amplitudes: `X = A Aᴴ`, `Y = B Bᴴ`, `‖A − B‖² ≤ 2 η`. -/
theorem ovlClose_iff_exists_amp {X Y : Matrix κ κ ℂ} {η : ℝ} :
    OvlClose X Y η ↔ ∃ A B : Matrix κ (κ ⊕ κ) ℂ, A * Aᴴ = X ∧ B * Bᴴ = Y ∧
      ((A - B) * (A - B)ᴴ).trace.re ≤ 2 * η := by
  sorry

/-- Amplitudes with any index type suffice. -/
theorem OvlClose.of_amp {ι : Type*} [Fintype ι] {A B : Matrix κ ι ℂ} {η : ℝ}
    (h : ((A - B) * (A - B)ᴴ).trace.re ≤ 2 * η) : OvlClose (A * Aᴴ) (B * Bᴴ) η := by
  sorry

theorem OvlClose.nonneg {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η) : 0 ≤ η := by
  sorry

theorem OvlClose.mono {X Y : Matrix κ κ ℂ} {η η' : ℝ} (h : OvlClose X Y η) (hη : η ≤ η') : OvlClose X Y η' :=
  let ⟨Z, hZ, hZη⟩ := h
  ⟨Z, hZ, hZη.trans hη⟩

theorem OvlClose.symm {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η) : OvlClose Y X η := by
  sorry

/-- **From the effect distance, without loss** (Powers–Størmer). -/
theorem OvlClose.of_effClose {X Y : Matrix κ κ ℂ} {η : ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : EffClose X Y η) : OvlClose X Y η := by
  sorry

/-- **The triangle inequality** for `√η`. -/
theorem OvlClose.trans {X Y W : Matrix κ κ ℂ} {η η' : ℝ} (h : OvlClose X Y η) (h' : OvlClose Y W η') :
    OvlClose X W ((√η + √η') ^ 2) := by
  sorry

/-- Compression by a contraction does not increase the overlap error. -/
theorem OvlClose.conj {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η) {V : Matrix κ' κ ℂ}
    (hV : (1 - Vᴴ * V).PosSemidef) : OvlClose (V * X * Vᴴ) (V * Y * Vᴴ) η := by
  sorry

end StrongKDesign

end
