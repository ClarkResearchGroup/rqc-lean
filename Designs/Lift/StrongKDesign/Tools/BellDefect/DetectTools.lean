import RqcLean.Entropy.Transport
import RqcLean.Entropy.WeightedKlein

/-!
# Generic tools for the defect-detection lemma

Elementary matrix and real-number facts used in `StrongKDesign/Tools/BellDefect/Detect.lean`. The fact
`M − c·1 ⪰ 0`, `c > 0` ⇒ `M ≻ 0` used there is `Rqc.posDef_of_posSemidef_sub_smul_one`
(`RqcLean/Entropy/Transport.lean`).

## Main results

* `le_two_mul_add_of_sqrt_le`, `le_four_mul_of_sqrt_le`: squaring the triangle inequality of `√JS`;
* `two_mul_qjs_proj_mul_le`: `2 JS(P x, P y) ≤ re tr(P f(x, y))` for a projection `P` commuting with `x, y ≻ 0`
  (`f = drelDens`);
* `commute_nonsing_inv_left`, `posDef_of_mul_eq`: `A Y = X` with `A, X ≻ 0` commuting ⇒ `Y ≻ 0`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

/-- Squared triangle inequality: `√a ≤ √b + √c` ⇒ `a ≤ 2b + 2c`. -/
theorem le_two_mul_add_of_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : √a ≤ √b + √c) :
    a ≤ 2 * b + 2 * c := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have h4 := mul_self_le_mul_self (Real.sqrt_nonneg a) h
  nlinarith [sq_nonneg (√b - √c)]

/-- `√a ≤ 2 √b` ⇒ `a ≤ 4 b`. -/
theorem le_four_mul_of_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : √a ≤ 2 * √b) : a ≤ 4 * b := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h4 := mul_self_le_mul_self (Real.sqrt_nonneg a) h
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- `2 JS(P x, P y) ≤ re tr(P f(x, y))` for a projection `P` commuting with the positive definite `x, y`. -/
theorem two_mul_qjs_proj_mul_le {P x y : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hx : x.PosDef) (hy : y.PosDef)
    (hPx : Commute P x) (hPy : Commute P y) :
    2 * qjs (P * x) (P * y) ≤ (P * drelDens x y).trace.re := by
  have hy' := posDefOn_proj_mul hPh hPP hy hPy
  have h := two_mul_qjs_le_drelU_add hPh hPP (posDefOn_proj_mul hPh hPP hx hPx) hy' hy'
  have h0 : drelU (P * y) (P * y) = 0 := by unfold drelU; rw [Drel_self]; ring
  rwa [h0, add_zero, drelU_proj_mul_eq hPh hPP hx.isHermitian hy.isHermitian hPx hPy] at h

/-- The inverse of an invertible matrix commutes with everything the matrix commutes with. -/
theorem commute_nonsing_inv_left {A X : Mat} (hA : IsUnit A.det) (h : Commute A X) : Commute A⁻¹ X := by
  show A⁻¹ * X = X * A⁻¹
  calc A⁻¹ * X = A⁻¹ * (X * A) * A⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = A⁻¹ * (A * X) * A⁻¹ := by rw [h.eq]
    _ = X * A⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- `A Y = X` with commuting `A, X ≻ 0` gives `Y = A⁻¹ X ≻ 0`. -/
theorem posDef_of_mul_eq {A X Y : Mat} (hA : A.PosDef) (hX : X.PosDef) (hAX : Commute A X) (h : A * Y = X) :
    Y.PosDef := by
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hY : Y = A⁻¹ * X := by rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
  rw [hY]
  exact posDef_mul_of_commute hA.inv hX (commute_nonsing_inv_left hu hAX)

end Rqc

end
