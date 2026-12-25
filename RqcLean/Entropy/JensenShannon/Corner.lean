import RqcLean.Entropy.JensenShannon.Metric
import RqcLean.Entropy.JensenShannon.Bounds
import RqcLean.Entropy.JensenShannon.LogBound
import RqcLean.Entropy.Pinching.BlockSum
import RqcLean.Entropy.DPI
import RqcLean.Entropy.Factorization.AdditiveGluing
import RqcLean.Entropy.Pinching.Binary

/-!
# Relative entropy and Jensen–Shannon divergence of blocks positive definite on a projection

Let `P` be an orthogonal projection (`Pᴴ = P`, `P P = P`). A matrix `A` is *positive definite on `P`*
(`PosDefOn P A`) if `P A = A = A P` and the padded matrix `A + (1 − P)` is positive definite. Padding does not change
the relative entropy nor the Jensen–Shannon divergence, so every inequality for positive definite matrices transfers
to such blocks. We also use the unnormalized relative entropy `D̃(A‖B) = D(A‖B) − tr A + tr B` (`drelU`), which is
nonnegative without a trace condition.

## Main results

* `drelU_nonneg`: Klein's inequality for unnormalized positive definite matrices, `0 ≤ D̃(A‖B)`.
* `drelU_add_drelU`: `D̃(A‖W) + D̃(B‖W) = 2 JS(A, B) + 2 D̃(M‖W)`, `M = ½(A + B)`; hence `drelU_add_drelU_mid`,
  `qjs_nonneg_of_posDef`, `two_mul_qjs_le_drelU_add_of_posDef`; the squared triangle inequality `qjs_le_two_mul_add`.
* `PosDefOn.posSemidef`, `PosDefOn.add`, `PosDefOn.smul`, `posDefOn_one_sub_of_posDef` (`P A P` for `A ≻ 0`),
  `IsCondExp.posDefOn`.
* Padding: `Drel_pad`, `qjs_pad`, `drelU_pad` (and `Drel_add_smul_one_sub`, `qjs_add_smul_one_sub` for the padding
  `c (1 − P)`).
* Corner versions of the positive definite inequalities: `drelU_nonneg_of_posDefOn`, `qjs_nonneg_of_posDefOn`,
  `sqrt_qjs_triangle_on`, `two_mul_qjs_le_drelU_add`, `IsCondExp.qjs_le_on`, `IsCondExp.Drel_le_on`,
  `Drel_le_log_mul_qjs_on`, `Drel_le_log_mul_trace_on` (`D(A‖B) ≤ log c · tr A` for `A ≤ c B`).
* Subadditivity and homogeneity of `JS`: `Drel_add_le_add`, `qjs_add_le`, `qjs_add_le_on`, `qjs_add_same_le_on`,
  `qjs_smul_smul`, `drelU_smul_smul`.
* `IsCondExp.drelU_chain`: `D̃(ρ‖m) = D(ρ‖Eρ) + D̃(Eρ‖m)` for `E m = m`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The unnormalized relative entropy `D̃(A‖B) = D(A‖B) − tr A + tr B`. -/
def drelU (A B : Mat) : ℝ := Drel A B - A.trace.re + B.trace.re

/-- `A` lives on the projection `P` and is positive definite there. -/
def PosDefOn (P A : Mat) : Prop := P * A = A ∧ A * P = A ∧ (A + (1 - P)).PosDef

/-! ## The complementary projection -/

omit [Fintype ι] in
theorem conjTranspose_one_sub_proj {P : Mat} (hPh : Pᴴ = P) : (1 - P)ᴴ = 1 - P := by
  rw [conjTranspose_sub, conjTranspose_one, hPh]

omit [Fintype ι] in
theorem isSelfAdjoint_one_sub {P : Mat} (hPh : Pᴴ = P) : IsSelfAdjoint (1 - P) := by
  have h : (1 - P).IsHermitian := conjTranspose_one_sub_proj hPh
  exact h.isSelfAdjoint

theorem proj_mul_one_sub {P : Mat} (hPP : P * P = P) : P * (1 - P) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]

theorem one_sub_mul_proj {P : Mat} (hPP : P * P = P) : (1 - P) * P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]

theorem one_sub_proj_mul_self {P : Mat} (hPP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.one_mul, proj_mul_one_sub hPP, sub_zero]

theorem posSemidef_one_sub_proj {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) : (1 - P).PosSemidef :=
  posSemidef_of_proj (conjTranspose_one_sub_proj hPh) (one_sub_proj_mul_self hPP)

/-! ## Blocks positive definite on a projection -/

theorem PosDefOn.proj_mul {P : Mat} {A : Mat} (h : PosDefOn P A) : P * A = A := h.1

theorem PosDefOn.mul_proj {P : Mat} {A : Mat} (h : PosDefOn P A) : A * P = A := h.2.1

theorem PosDefOn.posDef_pad {P : Mat} {A : Mat} (h : PosDefOn P A) : (A + (1 - P)).PosDef := h.2.2

theorem PosDefOn.posSemidef {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A : Mat} (h : PosDefOn P A) :
    A.PosSemidef := by
  have e : P * (A + (1 - P)) * Pᴴ = A := by
    rw [hPh, Matrix.mul_add, proj_mul_one_sub hPP, add_zero, h.proj_mul, h.mul_proj]
  rw [← e]
  exact h.posDef_pad.posSemidef.mul_mul_conjTranspose_same P

theorem PosDefOn.isSelfAdjoint {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A : Mat} (h : PosDefOn P A) :
    IsSelfAdjoint A :=
  (h.posSemidef hPh hPP).isHermitian.isSelfAdjoint

/-- `a A + b (1 − P) ≻ 0` for `A` positive definite on `P` and `a, b > 0`. -/
theorem PosDefOn.posDef_smul_add_smul {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A : Mat} (h : PosDefOn P A)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (a • A + b • (1 - P)).PosDef := by
  have hm0 : 0 < min a b := lt_min ha hb
  have e : a • A + b • (1 - P) =
      min a b • (A + (1 - P)) + ((a - min a b) • A + (b - min a b) • (1 - P)) := by module
  rw [e]
  exact (h.posDef_pad.smul hm0).add_posSemidef
    ((posSemidef_real_smul (h.posSemidef hPh hPP) (sub_nonneg.2 (min_le_left a b))).add
      (posSemidef_real_smul (posSemidef_one_sub_proj hPh hPP) (sub_nonneg.2 (min_le_right a b))))

theorem PosDefOn.add {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) :
    PosDefOn P (A + B) := by
  refine ⟨by rw [Matrix.mul_add, hA.proj_mul, hB.proj_mul], by rw [Matrix.add_mul, hA.mul_proj, hB.mul_proj], ?_⟩
  have e : A + B + (1 - P) = (A + (1 - P)) + B := by abel
  rw [e]
  exact hA.posDef_pad.add_posSemidef (hB.posSemidef hPh hPP)

theorem PosDefOn.smul {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A : Mat} (hA : PosDefOn P A) {c : ℝ}
    (hc : 0 < c) :
    PosDefOn P ((c : ℂ) • A) := by
  refine ⟨by rw [Matrix.mul_smul, hA.proj_mul], by rw [Matrix.smul_mul, hA.mul_proj], ?_⟩
  rw [Complex.coe_smul]
  simpa only [one_smul] using hA.posDef_smul_add_smul hPh hPP hc one_pos

theorem PosDefOn.real_smul {P A : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hA : PosDefOn P A) {c : ℝ}
    (hc : 0 < c) : PosDefOn P (c • A) := by
  have h := hA.smul hPh hPP hc
  rwa [Complex.coe_smul] at h

/-- The compression `P A P` of a positive definite `A` is positive definite on `P`. -/
theorem posDefOn_one_sub_of_posDef {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A : Mat} (hA : A.PosDef) :
    PosDefOn P (P * A * P) := by
  refine ⟨by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP], by rw [Matrix.mul_assoc, hPP], ?_⟩
  obtain ⟨r, hr, hAr⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hA
  have h1 : (P * (A - r • (1 : Mat)) * P).PosSemidef := by
    have h := hAr.mul_mul_conjTranspose_same P
    rwa [hPh] at h
  have e : P * A * P + (1 - P) = P * (A - r • (1 : Mat)) * P + (r • P + (1 - P)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPP]
    abel
  rw [e]
  exact Matrix.PosDef.posSemidef_add h1 (posDef_smul_proj_add hPh hPP hr)

/-- A conditional expectation fixing `P` maps blocks positive definite on `P` to such blocks. -/
theorem IsCondExp.posDefOn {P : Mat} {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hEP : E P = P) {A : Mat}
    (hA : PosDefOn P A) : PosDefOn P (E A) := by
  have hl : E (P * A) = P * E A := by
    have h := hE.mul_left P A
    rwa [hEP] at h
  have hr : E (A * P) = E A * P := by
    have h := hE.mul_right A P
    rwa [hEP] at h
  refine ⟨by rw [← hl, hA.proj_mul], by rw [← hr, hA.mul_proj], ?_⟩
  have e : E A + (1 - P) = E (A + (1 - P)) := by rw [map_add, map_sub, hE.map_one, hEP]
  rw [e]
  exact hE.posDef hA.posDef_pad

/-! ## Padding -/

/-- Adding a self-adjoint block `D` supported on `1 − P` to both arguments does not change the relative entropy. -/
theorem Drel_add_compl {P : Mat} (hPP : P * P = P) {A B D : Mat} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hD : IsSelfAdjoint D) (hPA : P * A = A) (hAP : A * P = A) (hPB : P * B = B) (hBP : B * P = B)
    (hPD : P * D = 0) (hDP : D * P = 0) : Drel (A + D) (B + D) = Drel A B := by
  rw [Drel_add_of_proj hPP hA hD hB hD hPA hAP hPB hBP hPD hDP hPD hDP, Drel_self, add_zero]

/-- Adding a self-adjoint block `D` supported on `1 − P` to both arguments does not change `JS`. -/
theorem qjs_add_compl {P : Mat} (hPP : P * P = P) {A B D : Mat} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hD : IsSelfAdjoint D) (hPA : P * A = A) (hAP : A * P = A) (hPB : P * B = B) (hBP : B * P = B)
    (hPD : P * D = 0) (hDP : D * P = 0) : qjs (A + D) (B + D) = qjs A B := by
  have hM : IsSelfAdjoint ((1 / 2 : ℂ) • (A + B)) := by
    rw [half_smul_add_eq]
    exact ((IsSelfAdjoint.all _).smul hA).add ((IsSelfAdjoint.all _).smul hB)
  have hPM : P * ((1 / 2 : ℂ) • (A + B)) = (1 / 2 : ℂ) • (A + B) := by
    rw [Matrix.mul_smul, Matrix.mul_add, hPA, hPB]
  have hMP : ((1 / 2 : ℂ) • (A + B)) * P = (1 / 2 : ℂ) • (A + B) := by
    rw [Matrix.smul_mul, Matrix.add_mul, hAP, hBP]
  have e : (1 / 2 : ℂ) • (A + D + (B + D)) = (1 / 2 : ℂ) • (A + B) + D := by module
  unfold qjs
  rw [e, Drel_add_compl hPP hA hM hD hPA hAP hPM hMP hPD hDP, Drel_add_compl hPP hB hM hD hPB hBP hPM hMP hPD hDP]

theorem Drel_add_smul_one_sub {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) (c : ℝ) : Drel (A + c • (1 - P)) (B + c • (1 - P)) = Drel A B :=
  Drel_add_compl hPP (hA.isSelfAdjoint hPh hPP) (hB.isSelfAdjoint hPh hPP)
    ((IsSelfAdjoint.all c).smul (isSelfAdjoint_one_sub hPh)) hA.proj_mul hA.mul_proj hB.proj_mul hB.mul_proj
    (by rw [Matrix.mul_smul, proj_mul_one_sub hPP, smul_zero])
    (by rw [Matrix.smul_mul, one_sub_mul_proj hPP, smul_zero])

theorem qjs_add_smul_one_sub {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) (c : ℝ) : qjs (A + c • (1 - P)) (B + c • (1 - P)) = qjs A B :=
  qjs_add_compl hPP (hA.isSelfAdjoint hPh hPP) (hB.isSelfAdjoint hPh hPP)
    ((IsSelfAdjoint.all c).smul (isSelfAdjoint_one_sub hPh)) hA.proj_mul hA.mul_proj hB.proj_mul hB.mul_proj
    (by rw [Matrix.mul_smul, proj_mul_one_sub hPP, smul_zero])
    (by rw [Matrix.smul_mul, one_sub_mul_proj hPP, smul_zero])

theorem Drel_pad {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) :
    Drel (A + (1 - P)) (B + (1 - P)) = Drel A B := by
  simpa only [one_smul] using Drel_add_smul_one_sub hPh hPP hA hB 1

theorem qjs_pad {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) :
    qjs (A + (1 - P)) (B + (1 - P)) = qjs A B := by
  simpa only [one_smul] using qjs_add_smul_one_sub hPh hPP hA hB 1

theorem drelU_pad {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) :
    drelU (A + (1 - P)) (B + (1 - P)) = drelU A B := by
  unfold drelU
  rw [Drel_pad hPh hPP hA hB, trace_add, trace_add, Complex.add_re, Complex.add_re]
  ring

/-! ## Klein's inequality without normalization, and the Jensen–Shannon identity -/

/-- **Klein's inequality, unnormalized**: `0 ≤ D(A‖B) − tr A + tr B` for positive definite `A, B`. -/
theorem drelU_nonneg {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) : 0 ≤ drelU A B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [drelU, Drel, Matrix.trace]
  have ha : 0 < A.trace.re := (Complex.pos_iff.mp hA.trace_pos).1
  have hb : 0 < B.trace.re := (Complex.pos_iff.mp hB.trace_pos).1
  have ha' : A.trace.re ≠ 0 := ha.ne'
  have hb' : B.trace.re ≠ 0 := hb.ne'
  have hc : 0 < A.trace.re / B.trace.re := div_pos ha hb
  have h0 := Drel_nonneg_of_trace_re_eq hA (hB.smul hc)
    (by rw [trace_smul, Complex.smul_re, smul_eq_mul]; field_simp)
  have e : Drel A ((A.trace.re / B.trace.re) • B) =
      Drel A B - Real.log (A.trace.re / B.trace.re) * A.trace.re := by
    unfold Drel
    rw [mlog_smul hB hc]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add, trace_smul,
      Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring
  rw [e] at h0
  have hl := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hc) ha.le
  have e2 : (1 - (A.trace.re / B.trace.re)⁻¹) * A.trace.re = A.trace.re - B.trace.re := by field_simp
  rw [e2] at hl
  unfold drelU
  linarith

/-- `D̃(A‖W) + D̃(B‖W) = 2 JS(A, B) + 2 D̃(M‖W)` with `M = ½(A + B)` (no hypotheses). -/
theorem drelU_add_drelU (A B W : Mat) :
    drelU A W + drelU B W = 2 * qjs A B + 2 * drelU ((1 / 2 : ℂ) • (A + B)) W := by
  unfold drelU qjs Drel
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re, re_trace_half_smul_add_mul, re_trace_half_smul_add]
  ring

/-- `D̃(A‖M) + D̃(B‖M) = 2 JS(A, B)` for the midpoint `M = ½(A + B)`. -/
theorem drelU_add_drelU_mid (A B : Mat) :
    drelU A ((1 / 2 : ℂ) • (A + B)) + drelU B ((1 / 2 : ℂ) • (A + B)) = 2 * qjs A B := by
  rw [drelU_add_drelU]
  unfold drelU
  rw [Drel_self]
  ring

theorem two_mul_qjs_le_drelU_add_of_posDef {A B W : Mat} (hA : A.PosDef) (hB : B.PosDef) (hW : W.PosDef) :
    2 * qjs A B ≤ drelU A W + drelU B W := by
  rw [drelU_add_drelU]
  have := drelU_nonneg (posDef_half_smul_add hA hB) hW
  linarith

theorem qjs_nonneg_of_posDef {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) : 0 ≤ qjs A B := by
  have hM := posDef_half_smul_add hA hB
  have h := drelU_add_drelU_mid A B
  have h1 := drelU_nonneg hA hM
  have h2 := drelU_nonneg hB hM
  linarith

/-- **Squared triangle inequality**: `JS(A, C) ≤ 2 JS(A, B) + 2 JS(B, C)` for positive definite `A, B, C`. -/
theorem qjs_le_two_mul_add {A B C : Mat} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    qjs A C ≤ 2 * qjs A B + 2 * qjs B C := by
  have h := sqrt_qjs_triangle hA hB hC
  have h1 := Real.sq_sqrt (qjs_nonneg_of_posDef hA hB)
  have h2 := Real.sq_sqrt (qjs_nonneg_of_posDef hB hC)
  have h3 := Real.sq_sqrt (qjs_nonneg_of_posDef hA hC)
  have n1 := Real.sqrt_nonneg (qjs A B)
  have n2 := Real.sqrt_nonneg (qjs B C)
  have n3 := Real.sqrt_nonneg (qjs A C)
  nlinarith [sq_nonneg (√(qjs A B) - √(qjs B C)), mul_le_mul h h n3 (add_nonneg n1 n2)]

/-! ## Corner versions -/

theorem drelU_nonneg_of_posDefOn {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) : 0 ≤ drelU A B := by
  rw [← drelU_pad hPh hPP hA hB]
  exact drelU_nonneg hA.posDef_pad hB.posDef_pad

theorem qjs_nonneg_of_posDefOn {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) : 0 ≤ qjs A B := by
  rw [← qjs_pad hPh hPP hA hB]
  exact qjs_nonneg_of_posDef hA.posDef_pad hB.posDef_pad

/-- **Triangle inequality of `√JS`** for blocks positive definite on `P`. -/
theorem sqrt_qjs_triangle_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B C : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) (hC : PosDefOn P C) : √(qjs A C) ≤ √(qjs A B) + √(qjs B C) := by
  rw [← qjs_pad hPh hPP hA hC, ← qjs_pad hPh hPP hA hB, ← qjs_pad hPh hPP hB hC]
  exact sqrt_qjs_triangle hA.posDef_pad hB.posDef_pad hC.posDef_pad

theorem two_mul_qjs_le_drelU_add {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B W : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) (hW : PosDefOn P W) : 2 * qjs A B ≤ drelU A W + drelU B W := by
  rw [← qjs_pad hPh hPP hA hB, ← drelU_pad hPh hPP hA hW, ← drelU_pad hPh hPP hB hW]
  exact two_mul_qjs_le_drelU_add_of_posDef hA.posDef_pad hB.posDef_pad hW.posDef_pad

/-- **Data processing of `JS`** under a conditional expectation fixing `P`, for blocks positive definite on `P`. -/
theorem IsCondExp.qjs_le_on {P : Mat} {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hEP : E P = P) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) : qjs (E A) (E B) ≤ qjs A B := by
  have e : ∀ X, E (X + (1 - P)) = E X + (1 - P) := fun X => by rw [map_add, map_sub, hE.map_one, hEP]
  rw [← qjs_pad hPh hPP hA hB, ← qjs_pad hPh hPP (hE.posDefOn hEP hA) (hE.posDefOn hEP hB), ← e A, ← e B]
  exact qjs_map_le_of_unital E hE.posSemidef hE.trace hE.map_one hA.posDef_pad hB.posDef_pad

/-- **Data processing of `D`** under a conditional expectation fixing `P`, for blocks positive definite on `P`. -/
theorem IsCondExp.Drel_le_on {P : Mat} {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hEP : E P = P) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) : Drel (E A) (E B) ≤ Drel A B := by
  have e : ∀ X, E (X + (1 - P)) = E X + (1 - P) := fun X => by rw [map_add, map_sub, hE.map_one, hEP]
  rw [← Drel_pad hPh hPP hA hB, ← Drel_pad hPh hPP (hE.posDefOn hEP hA) (hE.posDefOn hEP hB), ← e A, ← e B]
  exact hE.Drel_le hA.posDef_pad hB.posDef_pad

/-- `D(A‖B) ≤ (10 + (52/5) log c) JS(A, B)` for blocks positive definite on `P` with equal traces and `A ≤ c B`. -/
theorem Drel_le_log_mul_qjs_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) (htr : A.trace.re = B.trace.re) {c : ℝ} (hc : 1 ≤ c)
    (hle : ((c : ℂ) • B - A).PosSemidef) : Drel A B ≤ (10 + 52 / 5 * Real.log c) * qjs A B := by
  rw [← Drel_pad hPh hPP hA hB, ← qjs_pad hPh hPP hA hB]
  refine Drel_le_log_mul_qjs hA.posDef_pad hB.posDef_pad ?_ hc ?_
  · rw [trace_add, trace_add, Complex.add_re, Complex.add_re, htr]
  · have e : c • (B + (1 - P)) - (A + (1 - P)) = ((c : ℂ) • B - A) + (c - 1) • (1 - P) := by
      rw [Complex.coe_smul]
      module
    rw [e]
    exact hle.add (posSemidef_real_smul (posSemidef_one_sub_proj hPh hPP) (by linarith))

/-- `D(A‖B) ≤ log c · tr A` for blocks positive definite on `P` with `A ≤ c B`, `c ≥ 1`. -/
theorem Drel_le_log_mul_trace_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) {c : ℝ} (hc : 1 ≤ c) (hle : ((c : ℂ) • B - A).PosSemidef) :
    Drel A B ≤ Real.log c * A.trace.re := by
  have hc0 : 0 < c := by linarith
  have l0 : Real.log 0 = 0 := Real.log_zero
  have hQs := isSelfAdjoint_one_sub hPh
  have hAs := hA.isSelfAdjoint hPh hPP
  have hBs := hB.isSelfAdjoint hPh hPP
  have e1 : A * cfc Real.log (1 - P) = 0 := by
    rw [← hA.mul_proj, Matrix.mul_assoc,
      mul_cfc_of_proj_zero hPP hQs (proj_mul_one_sub hPP) (one_sub_mul_proj hPP) _ l0, Matrix.mul_zero]
  have eA : A * mlog (A + (1 - P)) = A * mlog A := by
    rw [mlog_eq_cfc_log, mlog_eq_cfc_log,
      cfc_add_of_proj hPP hAs hQs hA.proj_mul hA.mul_proj (proj_mul_one_sub hPP) (one_sub_mul_proj hPP) _ l0,
      Matrix.mul_add, e1, add_zero]
  have eB : A * mlog (B + (1 - P)) = A * mlog B := by
    rw [mlog_eq_cfc_log, mlog_eq_cfc_log,
      cfc_add_of_proj hPP hBs hQs hB.proj_mul hB.mul_proj (proj_mul_one_sub hPP) (one_sub_mul_proj hPP) _ l0,
      Matrix.mul_add, e1, add_zero]
  have hle' : (B + (1 - P) - c⁻¹ • (A + (1 - P))).PosSemidef := by
    have h1 := posSemidef_real_smul
      (hle.add (posSemidef_real_smul (posSemidef_one_sub_proj hPh hPP) (sub_nonneg.2 hc))) (inv_nonneg.2 hc0.le)
    have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0.ne'
    have e : c⁻¹ • ((c : ℂ) • B - A + (c - 1) • (1 - P)) = B + (1 - P) - c⁻¹ • (A + (1 - P)) := by
      rw [Complex.coe_smul]
      calc c⁻¹ • (c • B - A + (c - 1) • (1 - P))
          = (c⁻¹ * c) • B - c⁻¹ • A + (c⁻¹ * c - c⁻¹) • (1 - P) := by module
        _ = B + (1 - P) - c⁻¹ • (A + (1 - P)) := by rw [hcc]; module
    rwa [e] at h1
  have h := re_trace_mul_mlog_ge_of_le (hA.posSemidef hPh hPP) hA.posDef_pad (inv_pos.2 hc0) hle'
  rw [Real.log_inv, neg_mul, eA, eB] at h
  unfold Drel
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

/-! ## Subadditivity and homogeneity -/

/-- **Subadditivity of `D`** (joint convexity and homogeneity): `D(A₁ + A₂‖B₁ + B₂) ≤ D(A₁‖B₁) + D(A₂‖B₂)`. -/
theorem Drel_add_le_add {A₁ A₂ B₁ B₂ : Mat} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef)
    (hB₂ : B₂.PosDef) : Drel (A₁ + A₂) (B₁ + B₂) ≤ Drel A₁ B₁ + Drel A₂ B₂ := by
  have h := Drel_convex_comb_le hA₁ hA₂ hB₁ hB₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← smul_add, ← smul_add,
    Drel_smul_smul_eq (hA₁.add_posSemidef hA₂.posSemidef) (hB₁.add_posSemidef hB₂.posSemidef) (by norm_num)] at h
  linarith

/-- **Subadditivity of `JS`**: `JS(A₁ + A₂, B₁ + B₂) ≤ JS(A₁, B₁) + JS(A₂, B₂)` for positive definite matrices. -/
theorem qjs_add_le {A₁ A₂ B₁ B₂ : Mat} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef)
    (hB₂ : B₂.PosDef) : qjs (A₁ + A₂) (B₁ + B₂) ≤ qjs A₁ B₁ + qjs A₂ B₂ := by
  have hM₁ := posDef_half_smul_add hA₁ hB₁
  have hM₂ := posDef_half_smul_add hA₂ hB₂
  have e : (1 / 2 : ℂ) • (A₁ + A₂ + (B₁ + B₂)) = (1 / 2 : ℂ) • (A₁ + B₁) + (1 / 2 : ℂ) • (A₂ + B₂) := by module
  have h1 := Drel_add_le_add hA₁ hA₂ hM₁ hM₂
  have h2 := Drel_add_le_add hB₁ hB₂ hM₁ hM₂
  unfold qjs
  rw [e]
  linarith

/-- **Subadditivity of `JS`** for blocks positive definite on `P`. -/
theorem qjs_add_le_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A₁ A₂ B₁ B₂ : Mat} (hA₁ : PosDefOn P A₁)
    (hA₂ : PosDefOn P A₂) (hB₁ : PosDefOn P B₁) (hB₂ : PosDefOn P B₂) :
    qjs (A₁ + A₂) (B₁ + B₂) ≤ qjs A₁ B₁ + qjs A₂ B₂ := by
  have hpd : ∀ {X : Mat}, PosDefOn P X → (X + (1 / 2 : ℝ) • (1 - P)).PosDef := fun h => by
    simpa only [one_smul] using h.posDef_smul_add_smul hPh hPP one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have e : ∀ X Y : Mat, X + Y + (1 - P) = (X + (1 / 2 : ℝ) • (1 - P)) + (Y + (1 / 2 : ℝ) • (1 - P)) :=
    fun X Y => by module
  rw [← qjs_pad hPh hPP (hA₁.add hPh hPP hA₂) (hB₁.add hPh hPP hB₂), e A₁ A₂, e B₁ B₂,
    ← qjs_add_smul_one_sub hPh hPP hA₁ hB₁ (1 / 2), ← qjs_add_smul_one_sub hPh hPP hA₂ hB₂ (1 / 2)]
  exact qjs_add_le (hpd hA₁) (hpd hA₂) (hpd hB₁) (hpd hB₂)

/-- A common block does not increase `JS`: `JS(A + C, B + C) ≤ JS(A, B)`. -/
theorem qjs_add_same_le_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A B C : Mat} (hA : PosDefOn P A)
    (hB : PosDefOn P B) (hC : PosDefOn P C) : qjs (A + C) (B + C) ≤ qjs A B := by
  have h := qjs_add_le_on hPh hPP hA hC hB hC
  rwa [qjs_self_eq_zero, add_zero] at h

/-- **Homogeneity of `JS`**: `JS(c A, c B) = c JS(A, B)` for `c > 0`. -/
theorem qjs_smul_smul {A B : Mat} {c : ℝ} (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef) :
    qjs ((c : ℂ) • A) ((c : ℂ) • B) = c * qjs A B := by
  have hM := posDef_half_smul_add hA hB
  have e : (1 / 2 : ℂ) • ((c : ℂ) • A + (c : ℂ) • B) = (c : ℂ) • ((1 / 2 : ℂ) • (A + B)) := by module
  unfold qjs
  rw [e]
  simp only [Complex.coe_smul]
  rw [Drel_smul_smul_eq hA hM hc, Drel_smul_smul_eq hB hM hc]
  ring

/-- **Homogeneity of `D̃`** for positive definite matrices. -/
theorem drelU_smul_smul {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    drelU (c • A) (c • B) = c * drelU A B := by
  unfold drelU
  rw [Drel_smul_smul_eq hA hB hc, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul,
    smul_eq_mul]
  ring

/-! ## Chain rule for the unnormalized relative entropy -/

/-- `D̃(ρ‖m) = D(ρ‖Eρ) + D̃(Eρ‖m)` for a conditional expectation `E` and `m` fixed by `E`. -/
theorem IsCondExp.drelU_chain {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (ρ : Mat) {m : Mat} (hm : E m = m) :
    drelU ρ m = Drel ρ (E ρ) + drelU (E ρ) m := by
  have h := hE.Drel_chain' ρ m
  rw [hm] at h
  unfold drelU
  rw [h, hE.trace]
  ring

end Rqc

end
