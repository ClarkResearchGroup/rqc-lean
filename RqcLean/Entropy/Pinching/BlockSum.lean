import RqcLean.Entropy.Sector.PositiveLift

/-!
# Relative entropy of a block sum, and its scaling under a conditional expectation

Let `P` be an orthogonal projection. For self-adjoint `A`, `C` supported on `P` (`P A = A = A P`) and `B`, `D`
supported on `1 − P` (`P B = 0 = B P`):

* `cfc_add_of_proj`: `f(A + B) = f(A) + f(B)` whenever `f 0 = 0` (in particular `log(A + B) = log A + log B`);
* **`Drel_add_of_proj`**: `D(A + B ‖ C + D) = D(A‖C) + D(B‖D)` (the relative entropy of a direct sum).

For a conditional expectation `E` (`Rqc.IsCondExp`):

* `mul_cfc_log_smul`: `A log(c A) = (log c) A + A log A` for self-adjoint `A` and `c > 0` (no support condition);
* **`IsCondExp.Drel_smul`**: `D(c X ‖ E(c X)) = c D(X ‖ E X)` for Hermitian `X` and `c > 0`;
* **`IsCondExp.Drel_add_of_proj`**: if `E P = P`, then `D(X + Y ‖ E(X + Y)) = D(X‖E X) + D(Y‖E Y)` for Hermitian
  `X` supported on `P` and `Y` supported on `1 − P`.

These are the "relative entropy of a direct sum with block weights" used in Eisert's proof of Theorem 2.2, Step 1
(`Notes/strong_designs_lattice_rewrite.pdf`, eq. (6.9)): the pinched state `Zρ = PρP + QρQ` is a mixture of a
`P`-supported and a `Q`-supported state, and its distance to `E Zρ` is the weighted sum of the two distances.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- `mlog = cfc Real.log`. -/
theorem mlog_eq_cfc_log (X : Mat) : mlog X = cfc Real.log X := by
  rw [mlog_eq_log]
  rfl

/-- `P f(A) = f(A)` for a self-adjoint `A` supported on an idempotent `P` (`P A = A = A P`), `f 0 = 0`. -/
theorem mul_cfc_of_proj_supp {P A : Mat} (hPP : P * P = P) (hA : IsSelfAdjoint A) (hPA : P * A = A)
    (hAP : A * P = A) (f : ℝ → ℝ) (hf0 : f 0 = 0) : P * cfc f A = cfc f A := by
  have hc : Commute P A := by show P * A = A * P; rw [hPA, hAP]
  rw [mul_cfc_eq_cfc_mul hPP hc hA (by rw [hPA]; exact hA) f hf0, hPA]

/-- `P f(B) = 0` for a self-adjoint `B` with `P B = 0 = B P`, `f 0 = 0`. -/
theorem mul_cfc_of_proj_zero {P B : Mat} (hPP : P * P = P) (hB : IsSelfAdjoint B) (hPB : P * B = 0)
    (hBP : B * P = 0) (f : ℝ → ℝ) (hf0 : f 0 = 0) : P * cfc f B = 0 := by
  have hc : Commute P B := by show P * B = B * P; rw [hPB, hBP]
  rw [mul_cfc_eq_cfc_mul hPP hc hB (by rw [hPB]; exact IsSelfAdjoint.zero _) f hf0, hPB, cfc_apply_zero, hf0,
    map_zero]

/-- **Functional calculus of a block sum**: for an idempotent `P`, self-adjoint `A` with `P A = A = A P` and `B` with
`P B = 0 = B P`, and `f 0 = 0`: `f(A + B) = f(A) + f(B)`. -/
theorem cfc_add_of_proj {P A B : Mat} (hPP : P * P = P) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hPA : P * A = A) (hAP : A * P = A) (hPB : P * B = 0) (hBP : B * P = 0) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f (A + B) = cfc f A + cfc f B := by
  have hAB : IsSelfAdjoint (A + B) := hA.add hB
  have hc : Commute P (A + B) := by
    show P * (A + B) = (A + B) * P
    rw [Matrix.mul_add, Matrix.add_mul, hPA, hAP, hPB, hBP]
  have h1 : P * cfc f (A + B) = cfc f A := by
    rw [mul_cfc_eq_cfc_mul hPP hc hAB (by rw [Matrix.mul_add, hPA, hPB, add_zero]; exact hA) f hf0,
      Matrix.mul_add, hPA, hPB, add_zero]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hQA : (1 - P) * A = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPA, sub_self]
  have hQB : (1 - P) * B = B := by rw [Matrix.sub_mul, Matrix.one_mul, hPB, sub_zero]
  have hc' : Commute (1 - P) (A + B) := (Commute.one_left _).sub_left hc
  have h2 : (1 - P) * cfc f (A + B) = cfc f B := by
    rw [mul_cfc_eq_cfc_mul hQQ hc' hAB (by rw [Matrix.mul_add, hQA, hQB, zero_add]; exact hB) f hf0,
      Matrix.mul_add, hQA, hQB, zero_add]
  calc cfc f (A + B) = P * cfc f (A + B) + (1 - P) * cfc f (A + B) := by
        rw [Matrix.sub_mul, Matrix.one_mul]; abel
    _ = cfc f A + cfc f B := by rw [h1, h2]

/-- **Relative entropy of a block sum**: for an idempotent `P`, self-adjoint `A`, `C` supported on `P` and `B`, `D`
supported on `1 − P` (`P B = 0 = B P`, `P D = 0 = D P`): `D(A + B ‖ C + D) = D(A‖C) + D(B‖D)`. -/
theorem Drel_add_of_proj {P A B C D : Mat} (hPP : P * P = P) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hPA : P * A = A) (hAP : A * P = A) (hPC : P * C = C)
    (hCP : C * P = C) (hPB : P * B = 0) (hBP : B * P = 0) (hPD : P * D = 0) (hDP : D * P = 0) :
    Drel (A + B) (C + D) = Drel A C + Drel B D := by
  have l0 : Real.log 0 = 0 := Real.log_zero
  have e1 : A * cfc Real.log B = 0 := by
    rw [← hAP, Matrix.mul_assoc, mul_cfc_of_proj_zero hPP hB hPB hBP _ l0, Matrix.mul_zero]
  have e2 : A * cfc Real.log D = 0 := by
    rw [← hAP, Matrix.mul_assoc, mul_cfc_of_proj_zero hPP hD hPD hDP _ l0, Matrix.mul_zero]
  have e3 : B * cfc Real.log A = 0 := by
    rw [← mul_cfc_of_proj_supp hPP hA hPA hAP _ l0, ← Matrix.mul_assoc, hBP, Matrix.zero_mul]
  have e4 : B * cfc Real.log C = 0 := by
    rw [← mul_cfc_of_proj_supp hPP hC hPC hCP _ l0, ← Matrix.mul_assoc, hBP, Matrix.zero_mul]
  unfold Drel
  rw [mlog_eq_cfc_log, mlog_eq_cfc_log, mlog_eq_cfc_log, mlog_eq_cfc_log, mlog_eq_cfc_log, mlog_eq_cfc_log,
    cfc_add_of_proj hPP hA hB hPA hAP hPB hBP _ l0, cfc_add_of_proj hPP hC hD hPC hCP hPD hDP _ l0]
  have key : (A + B) * (cfc Real.log A + cfc Real.log B - (cfc Real.log C + cfc Real.log D)) =
      A * (cfc Real.log A - cfc Real.log C) + B * (cfc Real.log B - cfc Real.log D) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, e1, e2, e3, e4]
    abel
  rw [key, trace_add, Complex.add_re]

/-- `A log(c A) = (log c) A + A log A` for a self-adjoint `A` and `c > 0` (`log 0 = 0`, no support condition). -/
theorem mul_cfc_log_smul {A : Mat} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c) :
    A * cfc Real.log (c • A) = Real.log c • A + A * cfc Real.log A := by
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  have hct : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f => hfin.continuousOn f
  have hid : cfc (fun x : ℝ => x) A = A := cfc_id' (R := ℝ) (a := A) hA
  have e1 : cfc Real.log (c • A) = cfc (fun x => Real.log (c • x)) A :=
    (cfc_comp_smul c Real.log A ((hfin.image _).continuousOn _) hA).symm
  have e2 : cfc (fun x => x * Real.log (c • x)) A = cfc (fun x : ℝ => x) A * cfc (fun x => Real.log (c • x)) A :=
    cfc_mul _ _ A (hct _) (hct _)
  have e3 : cfc (fun x => Real.log c * x + x * Real.log x) A =
      cfc (fun x => Real.log c * x) A + cfc (fun x => x * Real.log x) A :=
    cfc_add (a := A) (fun x => Real.log c * x) (fun x => x * Real.log x) (hf := hct _) (hg := hct _)
  have e4 : cfc (fun x => Real.log c * x) A = Real.log c • A := cfc_const_mul_id (Real.log c) A hA
  have e5 : cfc (fun x => x * Real.log x) A = cfc (fun x : ℝ => x) A * cfc Real.log A :=
    cfc_mul _ _ A (hct _) (hct _)
  rw [hid] at e2 e5
  rw [e1, ← e2, ← e4, ← e5, ← e3]
  refine cfc_congr fun x _ => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [smul_eq_mul]
    rw [Real.log_mul hc.ne' hx]
    ring

/-- **Scaling under a conditional expectation**: `D(c X ‖ E(c X)) = c D(X ‖ E X)` for Hermitian `X` and `c > 0`
(no support or trace condition). -/
theorem IsCondExp.Drel_smul {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {X : Mat} (hX : X.IsHermitian) {c : ℝ}
    (hc : 0 < c) : Drel (c • X) (E (c • X)) = c * Drel X (E X) := by
  have hEX : (E X).IsHermitian := by
    show (E X)ᴴ = E X
    rw [← hE.map_conjTranspose, hX.eq]
  have hsm : E (c • X) = c • E X := LinearMap.map_smul_of_tower E c X
  have hfix : ∀ Y : Mat, E Y = Y → ∀ Z : Mat, (Z * Y).trace = (E Z * Y).trace := fun Y hY Z => by
    rw [hE.trace_mul, hY]
  have hEcEX : E (c • E X) = c • E X := by rw [LinearMap.map_smul_of_tower, hE.idem]
  have hf1 : E (cfc Real.log (c • E X)) = cfc Real.log (c • E X) := hE.cfc_mem_fixed hEcEX _
  have hf2 : E (cfc Real.log (E X)) = cfc Real.log (E X) := hE.cfc_mem_fixed (hE.idem X) _
  have k1 := mul_cfc_log_smul (A := X) hX.isSelfAdjoint hc
  have k2 := mul_cfc_log_smul (A := E X) hEX.isSelfAdjoint hc
  have t1 : (X * cfc Real.log (c • E X)).trace = (E X * cfc Real.log (c • E X)).trace := hfix _ hf1 X
  have t2 : (X * cfc Real.log (E X)).trace = (E X * cfc Real.log (E X)).trace := hfix _ hf2 X
  have t3 : (E X).trace = X.trace := hE.trace X
  have a1 : (X * cfc Real.log (c • X)).trace.re = Real.log c * X.trace.re + (X * cfc Real.log X).trace.re := by
    rw [k1, trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  have a2 : (X * cfc Real.log (c • E X)).trace.re =
      Real.log c * X.trace.re + (X * cfc Real.log (E X)).trace.re := by
    rw [t1, k2, trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, t3, ← t2]
  unfold Drel
  rw [hsm, mlog_eq_cfc_log, mlog_eq_cfc_log, mlog_eq_cfc_log, mlog_eq_cfc_log, Matrix.smul_mul, trace_smul,
    Complex.smul_re, smul_eq_mul, Matrix.mul_sub, trace_sub, Complex.sub_re, a1, a2, Matrix.mul_sub, trace_sub,
    Complex.sub_re]
  ring

/-- **Block sum under a conditional expectation**: if `E P = P` for an idempotent `P`, then for Hermitian `X`
supported on `P` (`P X = X = X P`) and `Y` supported on `1 − P` (`P Y = 0 = Y P`),
`D(X + Y ‖ E(X + Y)) = D(X‖E X) + D(Y‖E Y)`. -/
theorem IsCondExp.Drel_add_of_proj {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P : Mat} (hPP : P * P = P)
    (hEP : E P = P) {X Y : Mat} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hPX : P * X = X) (hXP : X * P = X)
    (hPY : P * Y = 0) (hYP : Y * P = 0) : Drel (X + Y) (E (X + Y)) = Drel X (E X) + Drel Y (E Y) := by
  have herm : ∀ Z : Mat, Z.IsHermitian → (E Z).IsHermitian := fun Z hZ => by
    show (E Z)ᴴ = E Z
    rw [← hE.map_conjTranspose, hZ.eq]
  have hl : ∀ Z : Mat, E (P * Z) = P * E Z := fun Z => by
    have := hE.mul_left P Z
    rwa [hEP] at this
  have hr : ∀ Z : Mat, E (Z * P) = E Z * P := fun Z => by
    have := hE.mul_right Z P
    rwa [hEP] at this
  have hPEX : P * E X = E X := by rw [← hl, hPX]
  have hEXP : E X * P = E X := by rw [← hr, hXP]
  have hPEY : P * E Y = 0 := by rw [← hl, hPY, map_zero]
  have hEYP : E Y * P = 0 := by rw [← hr, hYP, map_zero]
  rw [map_add]
  exact Rqc.Drel_add_of_proj hPP hX.isSelfAdjoint hY.isSelfAdjoint (herm X hX).isSelfAdjoint
    (herm Y hY).isSelfAdjoint hPX hXP hPEX hEXP hPY hYP hPEY hEYP

end Rqc

end
