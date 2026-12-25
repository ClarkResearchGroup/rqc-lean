import RqcLean.Entropy.JensenShannon.Corner

/-!
# Weighted Klein identities

For positive definite `x, y` and a weight `W` commuting with both, the unnormalized relative entropy and the
Jensen–Shannon divergence of the weighted pair `W x`, `W y` are traces of `W` against fixed integrands:
`D̃(W x‖W y) = re tr(W f(x, y))` with `f(x, y) = x (log x − log y) − x + y` (`drelDens`). The integrand has a
nonnegative trace against every positive semidefinite matrix commuting with `x, y`, so both divergences are monotone
in the weight. For a projection `P` commuting with the range of a conditional expectation `E` and `x, y` in that
range, the blocks `P x`, `P y` have the divergences of the weighted pair `E(P) x`, `E(P) y` (`log 0 = 0` on the
complement of `P`).

## Main results

* `drelU_mul_of_commute`, `qjs_mul_of_commute`: the weighted identities.
* `re_trace_mul_drelDens_nonneg`: `0 ≤ re tr(C f(x, y))` for `C ⪰ 0` commuting with `x, y`.
* `drelU_mul_mono`, `qjs_mul_mono`: monotonicity in the weight; `qjs_mul_le_smul`: `JS(W x, W y) ≤ c JS(x, y)` for
  `W ≤ c·1`.
* `mlog_proj_mul`, `drelU_proj_mul_eq`, `qjs_proj_mul_eq`: blocks cut out by a commuting projection.
* `IsCondExp.drelU_proj_mul`, `IsCondExp.qjs_proj_mul`: `D̃(P x‖P y) = D̃(E(P) x‖E(P) y)` and the same for `JS`.
* `posDefOn_proj_mul`: `P x` is positive definite on `P`.
* `two_mul_qjs_proj_mul_le`: `2 JS(P x, P y) ≤ re tr(P f(x, y))` for a projection `P` commuting with `x, y`.
* Small facts: `le_two_mul_add_of_sqrt_le`, `le_four_mul_of_sqrt_le`, `commute_nonsing_inv_left`, `posDef_of_mul_eq`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The integrand `f(x,y) = x (log x − log y) − x + y` of `D̃`. -/
def drelDens (x y : Mat) : Mat := x * (mlog x - mlog y) - x + y

/-! ## Preliminaries -/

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

/-- Commuting positive definite matrices have a positive definite product. -/
theorem posDef_mul_of_commute {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) (h : Commute A B) : (A * B).PosDef :=
  (posSemidef_mul_of_commute hA.posSemidef hB.posSemidef h).posDef_iff_isUnit.mpr (hA.isUnit.mul hB.isUnit)

theorem re_trace_mul_drelDens (W x y : Mat) :
    (W * drelDens x y).trace.re =
      (W * x * (mlog x - mlog y)).trace.re - (W * x).trace.re + (W * y).trace.re := by
  unfold drelDens
  rw [Matrix.mul_add, Matrix.mul_sub W (x * (mlog x - mlog y)) x, Matrix.mul_assoc W x (mlog x - mlog y),
    trace_add, trace_sub, Complex.add_re, Complex.sub_re]

/-- `JS(A, B) = ½ (D̃(A‖M) + D̃(B‖M))`, `M = ½(A + B)`. -/
theorem qjs_eq_half_drelU (A B : Mat) :
    qjs A B = (drelU A ((1 / 2 : ℂ) • (A + B)) + drelU B ((1 / 2 : ℂ) • (A + B))) / 2 := by
  rw [drelU_add_drelU_mid]
  ring

omit [DecidableEq ι] in
theorem half_smul_mul_add (W x y : Mat) : (1 / 2 : ℂ) • (W * x + W * y) = W * ((1 / 2 : ℂ) • (x + y)) := by
  rw [Matrix.mul_smul, Matrix.mul_add]

/-! ## The weighted identities -/

/-- **Weighted Klein identity**: `D̃(W x‖W y) = re tr(W f(x, y))` for commuting positive definite `W, x` and `W, y`. -/
theorem drelU_mul_of_commute {W x y : Mat} (hW : W.PosDef) (hx : x.PosDef) (hy : y.PosDef)
    (hWx : Commute W x) (hWy : Commute W y) : drelU (W * x) (W * y) = (W * drelDens x y).trace.re := by
  rw [re_trace_mul_drelDens]
  unfold drelU Drel
  rw [mlog_mul_of_commute hW hx hWx, mlog_mul_of_commute hW hy hWy, add_sub_add_left_eq_sub]

/-- **Weighted `JS` identity**: `JS(W x, W y) = ½ re tr(W (f(x, m) + f(y, m)))`, `m = ½(x + y)`. -/
theorem qjs_mul_of_commute {W x y : Mat} (hW : W.PosDef) (hx : x.PosDef) (hy : y.PosDef)
    (hWx : Commute W x) (hWy : Commute W y) :
    qjs (W * x) (W * y) =
      (W * (drelDens x ((1 / 2 : ℂ) • (x + y)) + drelDens y ((1 / 2 : ℂ) • (x + y)))).trace.re / 2 := by
  have hm := posDef_half_smul_add hx hy
  have hWm : Commute W ((1 / 2 : ℂ) • (x + y)) := (hWx.add_right hWy).smul_right _
  rw [qjs_eq_half_drelU, half_smul_mul_add, drelU_mul_of_commute hW hx hm hWx hWm,
    drelU_mul_of_commute hW hy hm hWy hWm, Matrix.mul_add, trace_add, Complex.add_re]

/-! ## Positivity of the integrand -/

theorem re_trace_mul_drelDens_nonneg_of_posDef {W x y : Mat} (hW : W.PosDef) (hx : x.PosDef) (hy : y.PosDef)
    (hWx : Commute W x) (hWy : Commute W y) : 0 ≤ (W * drelDens x y).trace.re := by
  rw [← drelU_mul_of_commute hW hx hy hWx hWy]
  exact drelU_nonneg (posDef_mul_of_commute hW hx hWx) (posDef_mul_of_commute hW hy hWy)

/-- `0 ≤ re tr(C f(x, y))` for `C ⪰ 0` commuting with the positive definite `x, y`. -/
theorem re_trace_mul_drelDens_nonneg {C x y : Mat} (hC : C.PosSemidef) (hx : x.PosDef) (hy : y.PosDef)
    (hCx : Commute C x) (hCy : Commute C y) : 0 ≤ (C * drelDens x y).trace.re := by
  have key : ∀ ε : ℝ, 0 < ε → 0 ≤ (C * drelDens x y).trace.re + ε * (drelDens x y).trace.re := by
    intro ε hε
    have hW : (C + ε • (1 : Mat)).PosDef := Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul hε)
    have h := re_trace_mul_drelDens_nonneg_of_posDef hW hx hy
      (hCx.add_left ((Commute.one_left x).smul_left ε)) (hCy.add_left ((Commute.one_left y).smul_left ε))
    rwa [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at h
  have hb : 0 ≤ (drelDens x y).trace.re := by
    have h := re_trace_mul_drelDens_nonneg_of_posDef PosDef.one hx hy (Commute.one_left x) (Commute.one_left y)
    rwa [Matrix.one_mul] at h
  by_contra hneg
  rw [not_le] at hneg
  set a := (C * drelDens x y).trace.re
  set b := (drelDens x y).trace.re
  have hb1 : 0 < b + 1 := by linarith
  have hε : 0 < -a / (b + 1) := div_pos (by linarith) hb1
  have hεb : -a / (b + 1) * (b + 1) = -a := div_mul_cancel₀ _ hb1.ne'
  have e : a + -a / (b + 1) * b = -(-a / (b + 1)) := by linear_combination hεb
  have h := key _ hε
  linarith

/-- `0 ≤ re tr(C (f(x, m) + f(y, m)))`, `m = ½(x + y)`, for `C ⪰ 0` commuting with `x, y`. -/
theorem re_trace_mul_drelDens_mid_nonneg {C x y : Mat} (hC : C.PosSemidef) (hx : x.PosDef) (hy : y.PosDef)
    (hCx : Commute C x) (hCy : Commute C y) :
    0 ≤ (C * (drelDens x ((1 / 2 : ℂ) • (x + y)) + drelDens y ((1 / 2 : ℂ) • (x + y)))).trace.re := by
  have hm := posDef_half_smul_add hx hy
  have hCm : Commute C ((1 / 2 : ℂ) • (x + y)) := (hCx.add_right hCy).smul_right _
  rw [Matrix.mul_add, trace_add, Complex.add_re]
  exact add_nonneg (re_trace_mul_drelDens_nonneg hC hx hm hCx hCm) (re_trace_mul_drelDens_nonneg hC hy hm hCy hCm)

/-! ## Monotonicity in the weight -/

/-- `W ≤ W'` ⇒ `D̃(W x‖W y) ≤ D̃(W' x‖W' y)` (weights commuting with `x, y`). -/
theorem drelU_mul_mono {W W' x y : Mat} (hW : W.PosDef) (hW' : W'.PosDef) (hle : (W' - W).PosSemidef)
    (hx : x.PosDef) (hy : y.PosDef) (hWx : Commute W x) (hWy : Commute W y) (hW'x : Commute W' x)
    (hW'y : Commute W' y) : drelU (W * x) (W * y) ≤ drelU (W' * x) (W' * y) := by
  rw [drelU_mul_of_commute hW hx hy hWx hWy, drelU_mul_of_commute hW' hx hy hW'x hW'y]
  have h := re_trace_mul_drelDens_nonneg hle hx hy (hW'x.sub_left hWx) (hW'y.sub_left hWy)
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  linarith

/-- `W ≤ W'` ⇒ `JS(W x, W y) ≤ JS(W' x, W' y)` (weights commuting with `x, y`). -/
theorem qjs_mul_mono {W W' x y : Mat} (hW : W.PosDef) (hW' : W'.PosDef) (hle : (W' - W).PosSemidef)
    (hx : x.PosDef) (hy : y.PosDef) (hWx : Commute W x) (hWy : Commute W y) (hW'x : Commute W' x)
    (hW'y : Commute W' y) : qjs (W * x) (W * y) ≤ qjs (W' * x) (W' * y) := by
  rw [qjs_mul_of_commute hW hx hy hWx hWy, qjs_mul_of_commute hW' hx hy hW'x hW'y]
  have h := re_trace_mul_drelDens_mid_nonneg hle hx hy (hW'x.sub_left hWx) (hW'y.sub_left hWy)
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  linarith

/-- `W ≤ c·1` ⇒ `JS(W x, W y) ≤ c JS(x, y)` (`W` commuting with `x, y`). -/
theorem qjs_mul_le_smul {W x y : Mat} {c : ℝ} (hW : W.PosDef) (hWc : ((c : ℂ) • (1 : Mat) - W).PosSemidef)
    (hx : x.PosDef) (hy : y.PosDef) (hWx : Commute W x) (hWy : Commute W y) :
    qjs (W * x) (W * y) ≤ c * qjs x y := by
  have hCx : Commute ((c : ℂ) • (1 : Mat) - W) x := ((Commute.one_left x).smul_left _).sub_left hWx
  have hCy : Commute ((c : ℂ) • (1 : Mat) - W) y := ((Commute.one_left y).smul_left _).sub_left hWy
  have h := re_trace_mul_drelDens_mid_nonneg hWc hx hy hCx hCy
  have hq1 := qjs_mul_of_commute PosDef.one hx hy (Commute.one_left x) (Commute.one_left y)
  simp only [Matrix.one_mul] at hq1
  rw [qjs_mul_of_commute hW hx hy hWx hWy, hq1]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h
  linarith

/-! ## Blocks cut out by a commuting projection -/

omit [DecidableEq ι] in
theorem isSelfAdjoint_proj_mul {P x : Mat} (hPh : Pᴴ = P) (hx : x.IsHermitian) (hPx : Commute P x) :
    IsSelfAdjoint (P * x) := by
  have h : (P * x).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, hx.eq, hPh]
    exact hPx.eq.symm
  exact h.isSelfAdjoint

/-- `log(P x) = P log x` for a projection `P` commuting with a Hermitian `x` (with `log 0 = 0`). -/
theorem mlog_proj_mul {P x : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hx : x.IsHermitian) (hPx : Commute P x) :
    mlog (P * x) = P * mlog x := by
  rw [mlog_eq_cfc_log, mlog_eq_cfc_log,
    mul_cfc_eq_cfc_mul hPP hPx hx.isSelfAdjoint (isSelfAdjoint_proj_mul hPh hx hPx) Real.log Real.log_zero]

/-- `D̃(P x‖P y) = re tr(P f(x, y))` for a projection `P` commuting with the Hermitian `x, y`. -/
theorem drelU_proj_mul_eq {P x y : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hx : x.IsHermitian)
    (hy : y.IsHermitian) (hPx : Commute P x) (hPy : Commute P y) :
    drelU (P * x) (P * y) = (P * drelDens x y).trace.re := by
  rw [re_trace_mul_drelDens]
  unfold drelU Drel
  rw [mlog_proj_mul hPh hPP hx hPx, mlog_proj_mul hPh hPP hy hPy, ← Matrix.mul_sub]
  have e : P * x * (P * (mlog x - mlog y)) = P * x * (mlog x - mlog y) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc P x P, ← hPx.eq, ← Matrix.mul_assoc, hPP]
  rw [e]

/-- `JS(P x, P y) = ½ re tr(P (f(x, m) + f(y, m)))`, `m = ½(x + y)`, for a projection `P` commuting with `x, y`. -/
theorem qjs_proj_mul_eq {P x y : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hx : x.IsHermitian)
    (hy : y.IsHermitian) (hPx : Commute P x) (hPy : Commute P y) :
    qjs (P * x) (P * y) =
      (P * (drelDens x ((1 / 2 : ℂ) • (x + y)) + drelDens y ((1 / 2 : ℂ) • (x + y)))).trace.re / 2 := by
  have hm' : IsSelfAdjoint ((1 / 2 : ℂ) • (x + y)) := by
    rw [half_smul_add_eq]
    exact ((IsSelfAdjoint.all _).smul hx.isSelfAdjoint).add ((IsSelfAdjoint.all _).smul hy.isSelfAdjoint)
  have hm : ((1 / 2 : ℂ) • (x + y)).IsHermitian := hm'
  have hPm : Commute P ((1 / 2 : ℂ) • (x + y)) := (hPx.add_right hPy).smul_right _
  rw [qjs_eq_half_drelU, half_smul_mul_add, drelU_proj_mul_eq hPh hPP hx hm hPx hPm,
    drelU_proj_mul_eq hPh hPP hy hm hPy hPm, Matrix.mul_add, trace_add, Complex.add_re]

/-- `P x` is positive definite on `P` for `x ≻ 0` commuting with the projection `P`. -/
theorem posDefOn_proj_mul {P x : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hx : x.PosDef) (hPx : Commute P x) :
    PosDefOn P (P * x) := by
  have e : P * x * P = P * x := by rw [Matrix.mul_assoc, ← hPx.eq, ← Matrix.mul_assoc, hPP]
  have h := posDefOn_one_sub_of_posDef hPh hPP hx
  rwa [e] at h

/-! ## Projections against a conditional expectation -/

/-- `E(P)` commutes with the fixed points of `E` when `P` commutes with the range of `E`. -/
theorem IsCondExp.commute_map_of_commute {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P x : Mat}
    (hPc : ∀ X, P * E X = E X * P) (hEx : E x = x) : Commute (E P) x := by
  show E P * x = x * E P
  rw [← hEx, ← hE.mul_right P x, hPc x, hE.mul_left x P]

/-- The integrand `f(x, y)` of two fixed points of `E` is a fixed point. -/
theorem IsCondExp.drelDens_mem {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {x y : Mat} (hx : E x = x)
    (hy : E y = y) : E (drelDens x y) = drelDens x y := by
  have hlx := hE.mlog_mem hx
  have hly := hE.mlog_mem hy
  have hmul : E (x * (mlog x - mlog y)) = x * (mlog x - mlog y) := by
    have h := hE.mul_left x (mlog x - mlog y)
    rw [hx, map_sub, hlx, hly] at h
    exact h
  unfold drelDens
  rw [map_add, map_sub, hmul, hx, hy]

/-- **Projection against its conditional expectation**: for `x, y ≻ 0` in `Fix E`, `P` a projection commuting with
`Fix E`, `E P ≻ 0`: the blocks `P x`, `P y` have the divergences of the weighted pair `E(P) x`, `E(P) y`. -/
theorem IsCondExp.drelU_proj_mul {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P x y : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hPc : ∀ X, P * E X = E X * P) (hEP : (E P).PosDef) (hx : x.PosDef) (hy : y.PosDef)
    (hEx : E x = x) (hEy : E y = y) : drelU (P * x) (P * y) = drelU (E P * x) (E P * y) := by
  have hPx : Commute P x := by
    show P * x = x * P
    rw [← hEx]
    exact hPc x
  have hPy : Commute P y := by
    show P * y = y * P
    rw [← hEy]
    exact hPc y
  rw [drelU_proj_mul_eq hPh hPP hx.isHermitian hy.isHermitian hPx hPy,
    drelU_mul_of_commute hEP hx hy (hE.commute_map_of_commute hPc hEx) (hE.commute_map_of_commute hPc hEy),
    hE.trace_mul, hE.drelDens_mem hEx hEy]

/-- The `JS` version of `IsCondExp.drelU_proj_mul`: `JS(P x, P y) = JS(E(P) x, E(P) y)`. -/
theorem IsCondExp.qjs_proj_mul {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P x y : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hPc : ∀ X, P * E X = E X * P) (hEP : (E P).PosDef) (hx : x.PosDef) (hy : y.PosDef)
    (hEx : E x = x) (hEy : E y = y) : qjs (P * x) (P * y) = qjs (E P * x) (E P * y) := by
  have hm := posDef_half_smul_add hx hy
  have hEm : E ((1 / 2 : ℂ) • (x + y)) = (1 / 2 : ℂ) • (x + y) := by rw [map_smul, map_add, hEx, hEy]
  rw [qjs_eq_half_drelU, qjs_eq_half_drelU, half_smul_mul_add, half_smul_mul_add,
    hE.drelU_proj_mul hPh hPP hPc hEP hx hm hEx hEm, hE.drelU_proj_mul hPh hPP hPc hEP hy hm hEy hEm]

/-! ## Blocks cut out by a projection against the integrand -/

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
