import StrongKDesign.RandomEdge.Matched.Convert
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SandwichW
import Misc.AdaptiveTests.CoStrategyConj

/-!
# Strong and parallel errors of random gates drawn from `w`: superseded part

The part of `Designs/Lift/StrongKDesign/RandomEdge/Matched/Convert.lean` that the main line does not use.

## Main declarations

* `sErrLe_one_iff_aFwdLe_one_iidLawW`
* `sErrLe_one_iidLawW_of_aFwdLe`
* `sErrLe_two_iidLawW_of_aFwdLe`
* `sErrLe_two_iidLawW_of_aFwdLe_at`
* `sErrLe_zero_iidLawW`
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The case `k = 1` -/

/-- Experiments without queries have error `0`. -/
theorem sErrLe_zero_iidLawW {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    SErrLe (iidLawW n q w T) 0 0 := by
  intro r hr wd α κ Ω _ _ _ _ _ c
  obtain rfl : r = 0 := by omega
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T
  have h1 : ∀ o, iidLawW n q w T (fun U => kProb wd c U o) = (c.M o * c.ρ).trace.re := by
    intro o
    refine (IidMeasW.law_eq_integral hw0 hw1 (continuous_kProb wd c continuous_id o)).trans ?_
    simp [kProb, kOutput]
  have h2 : ∀ o, haarLaw (fun U => kProb wd c U o) = (c.M o * c.ρ).trace.re := by
    intro o
    simp [haarLaw, kProb, kOutput]
  unfold wordErr tv
  simp [h1, h2]

/-- `s_1 ≤ a→_1` for `T` random gates drawn from `w`: the law is invariant under `U ↦ U†`. -/
theorem sErrLe_one_iidLawW_of_aFwdLe {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ}
    (h : AFwdLe (iidLawW n q w T) 1 ε) : SErrLe (iidLawW n q w T) 1 ε := by
  have h0 := sErrLe_zero_iidLawW (q := q) hw0 hw1 0
  simpa using iidLevelW hw0 hw1 1 le_rfl 0 ε 0 T 0 T (by omega) h0 h h0 h

/-- **At `k = 1` the strong and the parallel error agree** for `T` random gates drawn from `w`. -/
theorem sErrLe_one_iff_aFwdLe_one_iidLawW (hq : 1 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ} :
    SErrLe (iidLawW n q w T) 1 ε ↔ AFwdLe (iidLawW n q w T) 1 ε :=
  ⟨aFwdLe_iidLawW_of_sErrLe hq, sErrLe_one_iidLawW_of_aFwdLe hw0 hw1⟩

/-! ## From parallel errors to the strong error at `k = 2` -/

/-- **The amplification step.** If `a→_1 ≤ δ` for every number `m ≥ T₁` of gates and `a→_2 ≤ η` for every
`m ≥ T₂`, then `s_2 ≤ η + 2δ + 4√(2δ)` for every `m ≥ T₁ + T₂`. -/
theorem sErrLe_two_iidLawW_of_aFwdLe {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ T₂ : ℕ}
    {δ η : ℝ} (h1 : ∀ m, T₁ ≤ m → AFwdLe (iidLawW n q w m) 1 δ)
    (h2 : ∀ m, T₂ ≤ m → AFwdLe (iidLawW n q w m) 2 η) {m : ℕ} (hm : T₁ + T₂ ≤ m) :
    SErrLe (iidLawW n q w m) 2 (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  have hs := sErrLe_one_iidLawW_of_aFwdLe hw0 hw1 (h1 T₁ le_rfl)
  have hv := h2 (m - T₁) (by omega)
  have h := iidLevelW hw0 hw1 2 (by norm_num) δ η T₁ (m - T₁) T₁ (m - T₁) (by omega) hs hv hs hv
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- The amplification step from the errors at `T₁` and `T₂` gates only (appending gates does not increase them). -/
theorem sErrLe_two_iidLawW_of_aFwdLe_at {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ T₂ : ℕ}
    {δ η : ℝ} (h1 : AFwdLe (iidLawW n q w T₁) 1 δ) (h2 : AFwdLe (iidLawW n q w T₂) 2 η) {m : ℕ}
    (hm : T₁ + T₂ ≤ m) : SErrLe (iidLawW n q w m) 2 (η + 2 * δ + 4 * Real.sqrt (2 * δ)) :=
  sErrLe_two_iidLawW_of_aFwdLe hw0 hw1 (fun _ h => aFwdLe_iidLawW_of_le hw0 hw1 h1 h)
    (fun _ h => aFwdLe_iidLawW_of_le hw0 hw1 h2 h) hm

end StrongKDesign
