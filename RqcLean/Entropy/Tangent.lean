import RqcLean.Entropy.Klein
import RqcLean.Matrix.Functions.Log
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The tangent inequality for the matrix logarithm and the BKM inner product

All statements are for `Matrix ι ι ℂ` with `ι` any finite index type. `R_ω(u) = (ω + u)⁻¹` is `resolventAt ω u`.

* **Resolvent identities** for invertible `A`, `B`: `inv_sub_inv_eq : A⁻¹ − B⁻¹ = A⁻¹ (B − A) B⁻¹` and the second-order
  form `inv_sub_inv_eq_second : A⁻¹ − B⁻¹ = A⁻¹ Y A⁻¹ − A⁻¹ Y B⁻¹ Y A⁻¹` with `Y = B − A`;
  `resolventAt_sub_resolventAt` is the latter for `A = ω + u`, `B = τ + u`, and `posSemidef_resolvent_remainder` says
  that the remainder `R_ω Y R_τ Y R_ω` is positive semidefinite.
* The eigen-sum formula `re_trace_mul_res_sandwich` for `re tr(P R_ω Q R_ω)` and its integrability on `(0, ∞)`
  (`integrableOn_re_trace_res_sandwich`).
* `re_trace_mul_mlog_sub_eq_integral : re tr(P(log τ − log ω)) = ∫₀^∞ re tr(P(R_ω − R_τ)) du`.
* **Exact second-order identity** `re_trace_mul_mlog_sub_eq`: for positive definite `ω`, `τ` and any `P`,
  `re tr(P(log τ − log ω)) = ∫₀^∞ re tr(P R_ω (τ−ω) R_ω) du − ∫₀^∞ re tr(P R_ω (τ−ω) R_τ (τ−ω) R_ω) du`.
* **Tangent inequality** `re_trace_mul_mlog_sub_le`: for `ρ ⪰ 0`,
  `re tr(ρ(log τ − log ω)) ≤ ∫₀^∞ re tr(ρ R_ω (τ−ω) R_ω) du = ⟨ρ, Γ_ω⁻¹(τ − ω)⟩`, where
  `Γ_ω⁻¹ X = ∫₀^∞ (ω+u)⁻¹ X (ω+u)⁻¹ du`.
* The **BKM inner product** `bkmInner ω X Y = ∫₀^∞ re tr(Xᴴ R_ω Y R_ω) du` (for Hermitian `X` this is
  `⟨X, Γ_ω⁻¹ Y⟩`), the squared **BKM norm** `bkm ω X = bkmInner ω X X`, `bkm_nonneg`,
  `re_trace_mul_mlog_sub_le_bkmInner`, and the relative-entropy form
  `Drel_sub_Drel_le : D(ρ‖ω) − D(ρ‖τ) ≤ bkmInner ω ρ (τ − ω)`.
* **Inverse is operator antitone**: `posSemidef_inv_sub_inv : 0 ≺ A ≤ B → B⁻¹ ≤ A⁻¹`, and the trace monotonicity
  `re_trace_mul_mul_le_of_le : P ≤ P', Q ⪰ 0 → re tr(Xᴴ P X Q) ≤ re tr(Xᴴ P' X Q)`.
* **BKM API** (`ω ≻ 0`): symmetry `bkmInner_comm`; real bilinearity (`bkmInner_add_right`, `bkmInner_add_left`,
  `bkmInner_sub_right`, `bkmInner_sub_left`, `bkmInner_smul_right`, `bkmInner_smul_left`); `bkm_add_smul`;
  **Cauchy–Schwarz** `bkmInner_sq_le : ⟨X,Y⟩_ω² ≤ ‖X‖²_ω ‖Y‖²_ω` and `abs_bkmInner_le`; the triangle inequality
  `sqrt_bkm_add_le` and `bkm_add_le : ‖X+Y‖²_ω ≤ 2‖X‖²_ω + 2‖Y‖²_ω`.
* **Comparison of weights**: `bkm_le_of_le : ω ≤ ω' → ‖X‖²_{ω'} ≤ ‖X‖²_ω`, the scaling
  `bkm_smul_left : ‖X‖²_{cω} = c⁻¹ ‖X‖²_ω`, and (Gao–Rouzé Lemma 2.1) `bkm_le_mul_of_le : ω ≤ c ω' →
  ‖X‖²_{ω'} ≤ c ‖X‖²_ω`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory Set
open scoped ComplexOrder

section Resolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **Resolvent identity** `A⁻¹ − B⁻¹ = A⁻¹ (B − A) B⁻¹`. -/
theorem inv_sub_inv_eq {A B : Mat} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ B B⁻¹, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]

/-- **Second-order resolvent identity** `A⁻¹ − B⁻¹ = A⁻¹ Y A⁻¹ − A⁻¹ Y B⁻¹ Y A⁻¹`, `Y = B − A`. -/
theorem inv_sub_inv_eq_second {A B : Mat} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * A⁻¹ - A⁻¹ * (B - A) * B⁻¹ * (B - A) * A⁻¹ := by
  have h1 : B⁻¹ * (B - A) * A⁻¹ = A⁻¹ - B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul, Matrix.mul_assoc B⁻¹ A A⁻¹,
      Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
  have h2 : A⁻¹ * (B - A) * B⁻¹ * (B - A) * A⁻¹ = A⁻¹ * (B - A) * (A⁻¹ - B⁻¹) := by
    rw [← h1]; simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_sub (A⁻¹ * (B - A)) A⁻¹ B⁻¹, sub_sub_cancel]
  exact inv_sub_inv_eq hA hB

omit [Fintype ι] in
/-- `A + u` is positive definite for `A ≻ 0`, `u ≥ 0`. -/
theorem posDef_add_smul_one {A : Mat} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (A + u • (1 : Mat)).PosDef :=
  hA.add_posSemidef (PosSemidef.one.smul hu)

theorem isUnit_det_add_smul_one {A : Mat} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    IsUnit (A + u • (1 : Mat)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_smul_one hA hu).isUnit

/-- the resolvent `(A + u)⁻¹` of `A ≻ 0` is positive definite for `u ≥ 0` -/
theorem posDef_resolventAt {A : Mat} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (resolventAt A u).PosDef :=
  (posDef_add_smul_one hA hu).inv

/-- **Second-order resolvent identity** for `R_ω(u) − R_τ(u)`. -/
theorem resolventAt_sub_resolventAt {ω τ : Mat} (hω : ω.PosDef) (hτ : τ.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    resolventAt ω u - resolventAt τ u
      = resolventAt ω u * (τ - ω) * resolventAt ω u
        - resolventAt ω u * (τ - ω) * resolventAt τ u * (τ - ω) * resolventAt ω u := by
  have e : τ + u • (1 : Mat) - (ω + u • (1 : Mat)) = τ - ω := add_sub_add_right_eq_sub _ _ _
  unfold Rqc.resolventAt
  rw [inv_sub_inv_eq_second (isUnit_det_add_smul_one hω hu) (isUnit_det_add_smul_one hτ hu), e]

/-- The remainder `R_ω (τ−ω) R_τ (τ−ω) R_ω` of the second-order identity is positive semidefinite. -/
theorem posSemidef_resolvent_remainder {ω τ : Mat} (hω : ω.PosDef) (hτ : τ.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (resolventAt ω u * (τ - ω) * resolventAt τ u * (τ - ω) * resolventAt ω u).PosSemidef := by
  have hR : (resolventAt ω u)ᴴ = resolventAt ω u := (posDef_resolventAt hω hu).isHermitian.eq
  have hY : (τ - ω)ᴴ = τ - ω := (hτ.isHermitian.sub hω.isHermitian).eq
  have h := (posDef_resolventAt hτ hu).posSemidef.conjTranspose_mul_mul_same ((τ - ω) * resolventAt ω u)
  rw [conjTranspose_mul, hR, hY] at h
  simpa only [Matrix.mul_assoc] using h

/-- **The inverse is operator antitone**: `0 ≺ A`, `A ≤ B` imply `B⁻¹ ≤ A⁻¹`. It follows from the identity
`A⁻¹ − B⁻¹ = (B⁻¹ − A⁻¹)ᴴ A (B⁻¹ − A⁻¹) + B⁻¹ (B − A) B⁻¹`. -/
theorem posSemidef_inv_sub_inv {A B : Mat} (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef hAB
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hAi : (A⁻¹)ᴴ = A⁻¹ := hA.inv.isHermitian.eq
  have hBi : (B⁻¹)ᴴ = B⁻¹ := hB.inv.isHermitian.eq
  have key : (B⁻¹ - A⁻¹)ᴴ * A * (B⁻¹ - A⁻¹) + (B⁻¹)ᴴ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    rw [conjTranspose_sub, hAi, hBi]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu,
      Matrix.nonsing_inv_mul _ hAu, Matrix.nonsing_inv_mul _ hBu, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [← key]
  exact (hA.posSemidef.conjTranspose_mul_mul_same _).add (hAB.conjTranspose_mul_mul_same _)

/-- `re tr(Xᴴ P X Q)` is monotone in `P` for `Q ⪰ 0`: `P ≤ P'` gives `re tr(Xᴴ P X Q) ≤ re tr(Xᴴ P' X Q)`. -/
theorem re_trace_mul_mul_le_of_le {P P' Q : Mat} (h : (P' - P).PosSemidef) (hQ : Q.PosSemidef) (X : Mat) :
    (Xᴴ * (P * X * Q)).trace.re ≤ (Xᴴ * (P' * X * Q)).trace.re := by
  have h0 := re_trace_mul_nonneg h (hQ.mul_mul_conjTranspose_same X)
  have e : ((P' - P) * (X * Q * Xᴴ)).trace = (Xᴴ * (P' * X * Q)).trace - (Xᴴ * (P * X * Q)).trace := by
    simp only [Matrix.sub_mul, trace_sub]
    rw [Matrix.trace_mul_comm Xᴴ (P' * X * Q), Matrix.trace_mul_comm Xᴴ (P * X * Q)]
    simp only [Matrix.mul_assoc]
  rw [e, Complex.sub_re] at h0
  linarith

omit [DecidableEq ι] in
/-- the cyclic rotation `tr(A (B C D)) = tr(C (D A B))` -/
theorem trace_mul4_rot (A B C D : Mat) : (A * (B * C * D)).trace = (C * (D * A * B)).trace := by
  rw [show A * (B * C * D) = (A * B) * (C * D) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Resolvent

section Integrals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- `u ↦ (a+u)⁻¹(b+u)⁻¹` is integrable on `(0, ∞)` for `a, b > 0`. -/
theorem integrableOn_inv_mul_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => (a + u)⁻¹ * (b + u)⁻¹) (Ioi 0) := by
  have hm : 0 < min a b := lt_min ha hb
  have hc : ContinuousOn (fun u : ℝ => (a + u)⁻¹ * (b + u)⁻¹) (Ioi 0) := by
    intro u hu
    have hu : (0:ℝ) < u := hu
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact (continuous_const.add continuous_id).continuousAt.inv₀ (ne_of_gt (show (0:ℝ) < a + u by linarith))
    · exact (continuous_const.add continuous_id).continuousAt.inv₀ (ne_of_gt (show (0:ℝ) < b + u by linarith))
  refine Integrable.mono' (integrableOn_inv_sq hm) (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
  have hu : (0:ℝ) < u := hu
  show ‖(a + u)⁻¹ * (b + u)⁻¹‖ ≤ ((min a b + u) ^ 2)⁻¹
  have hau : 0 < a + u := by linarith
  have hbu : 0 < b + u := by linarith
  have hmu : 0 < min a b + u := by linarith
  have h1 : (a + u)⁻¹ ≤ (min a b + u)⁻¹ := inv_anti₀ hmu (by linarith [min_le_left a b])
  have h2 : (b + u)⁻¹ ≤ (min a b + u)⁻¹ := inv_anti₀ hmu (by linarith [min_le_right a b])
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.2 hau) (inv_pos.2 hbu)), sq, mul_inv]
  exact mul_le_mul h1 h2 (inv_pos.2 hbu).le (inv_pos.2 hmu).le

/-- `re tr(P D Q D) = Σᵢⱼ re(Pᵢⱼ Qⱼᵢ) xⱼ xᵢ` for `D = diag x`, `x` real. -/
theorem re_trace_diag_sandwich (P Q : Mat) (x : ι → ℝ) :
    (P * diagonal (fun k => (x k : ℂ)) * Q * diagonal (fun k => (x k : ℂ))).trace.re
      = ∑ i, ∑ j, (P i j * Q j i).re * (x j * x i) := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  have e : P i j * (x j : ℂ) * Q j i * (x i : ℂ) = P i j * Q j i * ((x j * x i : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.re_mul_ofReal]

/-- `re tr(P (V D V*) Q (V D V*)) = Σᵢⱼ re((V*PV)ᵢⱼ (V*QV)ⱼᵢ) xⱼ xᵢ` for `D = diag x`, `x` real (any `V`). -/
theorem re_trace_conj_diag_sandwich (P Q V : Mat) (x : ι → ℝ) :
    (P * (V * diagonal (fun k => (x k : ℂ)) * Vᴴ * Q * (V * diagonal (fun k => (x k : ℂ)) * Vᴴ))).trace.re
      = ∑ i, ∑ j, ((Vᴴ * P * V) i j * (Vᴴ * Q * V) j i).re * (x j * x i) := by
  have e : (P * (V * diagonal (fun k => (x k : ℂ)) * Vᴴ * Q * (V * diagonal (fun k => (x k : ℂ)) * Vᴴ))).trace
      = (Vᴴ * P * V * diagonal (fun k => (x k : ℂ)) * (Vᴴ * Q * V) * diagonal (fun k => (x k : ℂ))).trace := by
    have h := Matrix.trace_mul_comm
      (P * V * diagonal (fun k => (x k : ℂ)) * Vᴴ * Q * V * diagonal (fun k => (x k : ℂ))) Vᴴ
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  rw [e]
  exact re_trace_diag_sandwich _ _ x

/-- eigen-sum form of `re tr(P R_A(u) Q R_A(u))` in the eigenbasis of `A ≻ 0` -/
theorem re_trace_mul_res_sandwich (P Q : Mat) {A : Mat} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (P * (resolventAt A u * Q * resolventAt A u)).trace.re
      = ∑ i, ∑ j, (((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * P *
          (hA.isHermitian.eigenvectorUnitary : Mat)) i j *
          ((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * Q * (hA.isHermitian.eigenvectorUnitary : Mat)) j i).re *
          ((hA.isHermitian.eigenvalues j + u)⁻¹ * (hA.isHermitian.eigenvalues i + u)⁻¹) := by
  have hpos : ∀ k, 0 < hA.isHermitian.eigenvalues k + u := fun k => by linarith [hA.eigenvalues_pos k]
  rw [res_eig hA.isHermitian u (fun k => (hpos k).ne')]
  exact re_trace_conj_diag_sandwich P Q _ (fun k => (hA.isHermitian.eigenvalues k + u)⁻¹)

/-- `u ↦ re tr(P R_A(u) Q R_A(u))` is integrable on `(0, ∞)` for `A ≻ 0`. -/
theorem integrableOn_re_trace_res_sandwich (P Q : Mat) {A : Mat} (hA : A.PosDef) :
    IntegrableOn (fun u : ℝ => (P * (resolventAt A u * Q * resolventAt A u)).trace.re) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      (integrableOn_inv_mul_inv (hA.eigenvalues_pos j) (hA.eigenvalues_pos i)).const_mul
        (((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * P * (hA.isHermitian.eigenvectorUnitary : Mat)) i j *
          ((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * Q *
            (hA.isHermitian.eigenvectorUnitary : Mat)) j i).re)
    (fun u hu => ?_) measurableSet_Ioi
  exact (re_trace_mul_res_sandwich P Q hA (le_of_lt hu)).symm

/-- `re tr(P(log τ − log ω)) = ∫₀^∞ re tr(P(R_ω − R_τ)) du` for `ω, τ ≻ 0` -/
theorem re_trace_mul_mlog_sub_eq_integral (P : Mat) {ω τ : Mat} (hω : ω.PosDef) (hτ : τ.PosDef) :
    (P * (mlog τ - mlog ω)).trace.re
      = ∫ u in Ioi (0:ℝ), (P * (resolventAt ω u - resolventAt τ u)).trace.re := by
  rw [Matrix.mul_sub P, trace_sub, Complex.sub_re, re_trace_mlog_eq_integral P hτ, re_trace_mlog_eq_integral P hω,
    ← integral_sub (integrableOn_re_trace_logres P hτ) (integrableOn_re_trace_logres P hω)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

/-- `u ↦ re tr(P(R_ω − R_τ))` is integrable on `(0, ∞)` for `ω, τ ≻ 0`. -/
theorem integrableOn_re_trace_res_sub (P : Mat) {ω τ : Mat} (hω : ω.PosDef) (hτ : τ.PosDef) :
    IntegrableOn (fun u : ℝ => (P * (resolventAt ω u - resolventAt τ u)).trace.re) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Integrable.sub (integrableOn_re_trace_logres P hτ)
    (integrableOn_re_trace_logres P hω)) (fun u _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

/-- the remainder integrand `u ↦ re tr(P R_ω (τ−ω) R_τ (τ−ω) R_ω)` is integrable on `(0, ∞)` -/
theorem integrableOn_re_trace_resolvent_remainder (P : Mat) {ω τ : Mat} (hω : ω.PosDef) (hτ : τ.PosDef) :
    IntegrableOn (fun u : ℝ =>
      (P * (resolventAt ω u * (τ - ω) * resolventAt τ u * (τ - ω) * resolventAt ω u)).trace.re) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Integrable.sub (integrableOn_re_trace_res_sandwich P (τ - ω) hω)
    (integrableOn_re_trace_res_sub P hω hτ)) (fun u hu => ?_) measurableSet_Ioi
  have hu : (0:ℝ) ≤ u := le_of_lt hu
  simp only [Pi.sub_apply]
  rw [resolventAt_sub_resolventAt hω hτ hu, Matrix.mul_sub P, trace_sub, Complex.sub_re]
  ring

/-- **Exact second-order identity.** For `ω, τ ≻ 0` and any `P`,
`re tr(P(log τ − log ω)) = ∫₀^∞ re tr(P R_ω (τ−ω) R_ω) − ∫₀^∞ re tr(P R_ω (τ−ω) R_τ (τ−ω) R_ω)`. -/
theorem re_trace_mul_mlog_sub_eq (P : Mat) {ω τ : Mat} (hω : ω.PosDef) (hτ : τ.PosDef) :
    (P * (mlog τ - mlog ω)).trace.re
      = (∫ u in Ioi (0:ℝ), (P * (resolventAt ω u * (τ - ω) * resolventAt ω u)).trace.re)
        - ∫ u in Ioi (0:ℝ),
            (P * (resolventAt ω u * (τ - ω) * resolventAt τ u * (τ - ω) * resolventAt ω u)).trace.re := by
  rw [re_trace_mul_mlog_sub_eq_integral P hω hτ,
    ← integral_sub (integrableOn_re_trace_res_sandwich P (τ - ω) hω)
      (integrableOn_re_trace_resolvent_remainder P hω hτ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [resolventAt_sub_resolventAt hω hτ (le_of_lt hu), Matrix.mul_sub P, trace_sub, Complex.sub_re]

/-- **Tangent inequality.** For `ρ ⪰ 0` and `ω, τ ≻ 0`,
`re tr(ρ(log τ − log ω)) ≤ ∫₀^∞ re tr(ρ (ω+u)⁻¹ (τ−ω) (ω+u)⁻¹) du = ⟨ρ, Γ_ω⁻¹(τ−ω)⟩`. -/
theorem re_trace_mul_mlog_sub_le {ρ ω τ : Mat} (hρ : ρ.PosSemidef) (hω : ω.PosDef) (hτ : τ.PosDef) :
    (ρ * (mlog τ - mlog ω)).trace.re
      ≤ ∫ u in Ioi (0:ℝ), (ρ * (resolventAt ω u * (τ - ω) * resolventAt ω u)).trace.re := by
  rw [re_trace_mul_mlog_sub_eq ρ hω hτ]
  have h : 0 ≤ ∫ u in Ioi (0:ℝ),
      (ρ * (resolventAt ω u * (τ - ω) * resolventAt τ u * (τ - ω) * resolventAt ω u)).trace.re :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      re_trace_mul_nonneg hρ (posSemidef_resolvent_remainder hω hτ (le_of_lt hu))
  linarith

end Integrals

section BKM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **BKM inner product** `⟨X, Y⟩_ω = ∫₀^∞ re tr(Xᴴ (ω+u)⁻¹ Y (ω+u)⁻¹) du`. For Hermitian `X` this is
`⟨X, Γ_ω⁻¹ Y⟩` with `Γ_ω⁻¹ Y = ∫₀^∞ (ω+u)⁻¹ Y (ω+u)⁻¹ du`. -/
def bkmInner (ω X Y : Mat) : ℝ :=
  ∫ u in Ioi (0:ℝ), (Xᴴ * (resolventAt ω u * Y * resolventAt ω u)).trace.re

/-- **squared BKM norm** `‖X‖²_ω = ∫₀^∞ re tr(Xᴴ (ω+u)⁻¹ X (ω+u)⁻¹) du` -/
def bkm (ω X : Mat) : ℝ := bkmInner ω X X

theorem bkm_nonneg {ω : Mat} (hω : ω.PosDef) (X : Mat) : 0 ≤ bkm ω X := by
  unfold bkm bkmInner
  refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
  have hR := (posDef_resolventAt hω (le_of_lt hu)).posSemidef
  have e : (Xᴴ * (resolventAt ω u * X * resolventAt ω u)).trace
      = (resolventAt ω u * (Xᴴ * resolventAt ω u * X)).trace := by
    rw [← Matrix.mul_assoc Xᴴ, Matrix.trace_mul_comm (Xᴴ * (resolventAt ω u * X)) (resolventAt ω u)]
    simp only [Matrix.mul_assoc]
  have h := re_trace_mul_nonneg hR (hR.conjTranspose_mul_mul_same X)
  rw [← e] at h
  exact h

/-- **Tangent inequality, BKM form**: `re tr(ρ(log τ − log ω)) ≤ ⟨ρ, τ − ω⟩_ω` for `ρ ⪰ 0`, `ω, τ ≻ 0`. -/
theorem re_trace_mul_mlog_sub_le_bkmInner {ρ ω τ : Mat} (hρ : ρ.PosSemidef) (hω : ω.PosDef)
    (hτ : τ.PosDef) : (ρ * (mlog τ - mlog ω)).trace.re ≤ bkmInner ω ρ (τ - ω) := by
  unfold bkmInner
  rw [hρ.isHermitian.eq]
  exact re_trace_mul_mlog_sub_le hρ hω hτ

/-- **Tangent inequality for the relative entropy**: `D(ρ‖ω) − D(ρ‖τ) ≤ ⟨ρ, τ − ω⟩_ω` for `ρ ⪰ 0`,
`ω, τ ≻ 0`. -/
theorem Drel_sub_Drel_le {ρ ω τ : Mat} (hρ : ρ.PosSemidef) (hω : ω.PosDef) (hτ : τ.PosDef) :
    Drel ρ ω - Drel ρ τ ≤ bkmInner ω ρ (τ - ω) := by
  have e : Drel ρ ω - Drel ρ τ = (ρ * (mlog τ - mlog ω)).trace.re := by
    unfold Drel
    simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]
    ring
  rw [e]
  exact re_trace_mul_mlog_sub_le_bkmInner hρ hω hτ

/-- `re tr(Yᴴ R X R) = re tr(Xᴴ R Y R)` for `R = (ω+u)⁻¹`, `ω ≻ 0`, `u ≥ 0` -/
theorem re_trace_res_sandwich_comm {ω : Mat} (hω : ω.PosDef) {u : ℝ} (hu : 0 ≤ u) (X Y : Mat) :
    (Yᴴ * (resolventAt ω u * X * resolventAt ω u)).trace.re
      = (Xᴴ * (resolventAt ω u * Y * resolventAt ω u)).trace.re := by
  have hR : (resolventAt ω u)ᴴ = resolventAt ω u := (posDef_resolventAt hω hu).isHermitian.eq
  have e : (Yᴴ * (resolventAt ω u * X * resolventAt ω u)).trace.re
      = ((Yᴴ * (resolventAt ω u * X * resolventAt ω u))ᴴ).trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [e]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hR, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (resolventAt ω u)]
  simp only [Matrix.mul_assoc]

/-- **Symmetry** of the BKM inner product: `⟨X, Y⟩_ω = ⟨Y, X⟩_ω`. -/
theorem bkmInner_comm {ω : Mat} (hω : ω.PosDef) (X Y : Mat) : bkmInner ω X Y = bkmInner ω Y X := by
  unfold bkmInner
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => re_trace_res_sandwich_comm hω (le_of_lt hu) Y X

theorem bkmInner_add_right {ω : Mat} (hω : ω.PosDef) (X Y Z : Mat) :
    bkmInner ω X (Y + Z) = bkmInner ω X Y + bkmInner ω X Z := by
  unfold bkmInner
  rw [← integral_add (integrableOn_re_trace_res_sandwich _ _ hω) (integrableOn_re_trace_res_sandwich _ _ hω)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]

theorem bkmInner_sub_right {ω : Mat} (hω : ω.PosDef) (X Y Z : Mat) :
    bkmInner ω X (Y - Z) = bkmInner ω X Y - bkmInner ω X Z := by
  unfold bkmInner
  rw [← integral_sub (integrableOn_re_trace_res_sandwich _ _ hω) (integrableOn_re_trace_res_sandwich _ _ hω)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re]

theorem bkmInner_smul_right (ω X Y : Mat) (c : ℝ) : bkmInner ω X (c • Y) = c * bkmInner ω X Y := by
  unfold bkmInner
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

theorem bkmInner_add_left {ω : Mat} (hω : ω.PosDef) (X Y Z : Mat) :
    bkmInner ω (X + Y) Z = bkmInner ω X Z + bkmInner ω Y Z := by
  rw [bkmInner_comm hω, bkmInner_add_right hω, bkmInner_comm hω Z, bkmInner_comm hω Z]

theorem bkmInner_sub_left {ω : Mat} (hω : ω.PosDef) (X Y Z : Mat) :
    bkmInner ω (X - Y) Z = bkmInner ω X Z - bkmInner ω Y Z := by
  rw [bkmInner_comm hω, bkmInner_sub_right hω, bkmInner_comm hω Z, bkmInner_comm hω Z]

theorem bkmInner_smul_left {ω : Mat} (hω : ω.PosDef) (X Y : Mat) (c : ℝ) :
    bkmInner ω (c • X) Y = c * bkmInner ω X Y := by
  rw [bkmInner_comm hω, bkmInner_smul_right, bkmInner_comm hω]

/-- `‖X + tY‖²_ω = ‖X‖²_ω + 2t⟨X,Y⟩_ω + t²‖Y‖²_ω` -/
theorem bkm_add_smul {ω : Mat} (hω : ω.PosDef) (X Y : Mat) (t : ℝ) :
    bkm ω (X + t • Y) = bkm ω X + 2 * t * bkmInner ω X Y + t ^ 2 * bkm ω Y := by
  unfold bkm
  simp only [bkmInner_add_right hω, bkmInner_add_left hω, bkmInner_smul_right, bkmInner_smul_left hω]
  rw [bkmInner_comm hω Y X]
  ring

theorem bkm_smul {ω : Mat} (hω : ω.PosDef) (X : Mat) (t : ℝ) : bkm ω (t • X) = t ^ 2 * bkm ω X := by
  unfold bkm
  rw [bkmInner_smul_right, bkmInner_smul_left hω]
  ring

/-- **Cauchy–Schwarz** for the BKM inner product: `⟨X, Y⟩_ω² ≤ ‖X‖²_ω ‖Y‖²_ω`. -/
theorem bkmInner_sq_le {ω : Mat} (hω : ω.PosDef) (X Y : Mat) :
    bkmInner ω X Y ^ 2 ≤ bkm ω X * bkm ω Y := by
  have h := discrim_le_zero (a := bkm ω Y) (b := 2 * bkmInner ω X Y) (c := bkm ω X) fun t => by
    have e : bkm ω Y * (t * t) + 2 * bkmInner ω X Y * t + bkm ω X = bkm ω (X + t • Y) := by
      rw [bkm_add_smul hω]; ring
    rw [e]; exact bkm_nonneg hω _
  have e : discrim (bkm ω Y) (2 * bkmInner ω X Y) (bkm ω X)
      = 4 * (bkmInner ω X Y ^ 2 - bkm ω X * bkm ω Y) := by
    unfold discrim; ring
  rw [e] at h
  linarith

/-- **Cauchy–Schwarz**, absolute-value form: `|⟨X, Y⟩_ω| ≤ ‖X‖_ω ‖Y‖_ω`. -/
theorem abs_bkmInner_le {ω : Mat} (hω : ω.PosDef) (X Y : Mat) :
    |bkmInner ω X Y| ≤ √(bkm ω X) * √(bkm ω Y) := by
  rw [← Real.sqrt_mul (bkm_nonneg hω X)]
  exact Real.abs_le_sqrt (bkmInner_sq_le hω X Y)

/-- **Triangle inequality** for the BKM norm: `‖X + Y‖_ω ≤ ‖X‖_ω + ‖Y‖_ω`. -/
theorem sqrt_bkm_add_le {ω : Mat} (hω : ω.PosDef) (X Y : Mat) :
    √(bkm ω (X + Y)) ≤ √(bkm ω X) + √(bkm ω Y) := by
  have h1 := bkm_add_smul hω X Y 1
  rw [one_smul] at h1
  have h2 := abs_bkmInner_le hω X Y
  have hx := Real.sq_sqrt (bkm_nonneg hω X)
  have hy := Real.sq_sqrt (bkm_nonneg hω Y)
  have e : (√(bkm ω X) + √(bkm ω Y)) ^ 2 = bkm ω X + 2 * (√(bkm ω X) * √(bkm ω Y)) + bkm ω Y := by
    rw [add_sq, hx, hy]; ring
  calc √(bkm ω (X + Y)) ≤ √((√(bkm ω X) + √(bkm ω Y)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [h1, e]
        linarith [le_abs_self (bkmInner ω X Y)]
    _ = √(bkm ω X) + √(bkm ω Y) := Real.sqrt_sq (by positivity)

/-- `‖X + Y‖²_ω ≤ 2‖X‖²_ω + 2‖Y‖²_ω` -/
theorem bkm_add_le {ω : Mat} (hω : ω.PosDef) (X Y : Mat) :
    bkm ω (X + Y) ≤ 2 * bkm ω X + 2 * bkm ω Y := by
  have h1 := bkm_add_smul hω X Y 1
  have h2 := bkm_add_smul hω X Y (-1)
  have h3 := bkm_nonneg hω (X + (-1 : ℝ) • Y)
  rw [one_smul] at h1
  rw [h1]
  rw [h2] at h3
  nlinarith

/-- **Antitonicity in the weight**: `ω ≤ ω'` (with `ω ≻ 0`) gives `‖X‖²_{ω'} ≤ ‖X‖²_ω`. -/
theorem bkm_le_of_le {ω ω' : Mat} (hω : ω.PosDef) (hle : (ω' - ω).PosSemidef) (X : Mat) :
    bkm ω' X ≤ bkm ω X := by
  have hω' : ω'.PosDef := by simpa using hω.add_posSemidef hle
  unfold bkm bkmInner
  refine setIntegral_mono_on (integrableOn_re_trace_res_sandwich _ _ hω')
    (integrableOn_re_trace_res_sandwich _ _ hω) measurableSet_Ioi fun u hu => ?_
  have hu : (0:ℝ) ≤ u := le_of_lt hu
  have hd : (resolventAt ω u - resolventAt ω' u).PosSemidef := by
    refine posSemidef_inv_sub_inv (posDef_add_smul_one hω hu) ?_
    have e : ω' + u • (1 : Mat) - (ω + u • (1 : Mat)) = ω' - ω := add_sub_add_right_eq_sub _ _ _
    rw [e]; exact hle
  calc (Xᴴ * (resolventAt ω' u * X * resolventAt ω' u)).trace.re
      ≤ (Xᴴ * (resolventAt ω u * X * resolventAt ω' u)).trace.re :=
        re_trace_mul_mul_le_of_le hd (posDef_resolventAt hω' hu).posSemidef X
    _ = ((Xᴴ)ᴴ * (resolventAt ω' u * Xᴴ * resolventAt ω u)).trace.re := by
        rw [conjTranspose_conjTranspose, trace_mul4_rot]
    _ ≤ ((Xᴴ)ᴴ * (resolventAt ω u * Xᴴ * resolventAt ω u)).trace.re :=
        re_trace_mul_mul_le_of_le hd (posDef_resolventAt hω hu).posSemidef Xᴴ
    _ = (Xᴴ * (resolventAt ω u * X * resolventAt ω u)).trace.re := by
        rw [conjTranspose_conjTranspose, trace_mul4_rot]

/-- `(cω + u)⁻¹ = c⁻¹ (ω + c⁻¹u)⁻¹` for `c > 0` -/
theorem resolventAt_smul {ω : Mat} (hω : ω.PosDef) {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    resolventAt (c • ω) u = c⁻¹ • resolventAt ω (c⁻¹ * u) := by
  have hu' : 0 ≤ c⁻¹ * u := mul_nonneg (inv_nonneg.2 hc.le) hu
  unfold resolventAt
  have e : c • ω + u • (1 : Mat) = c • (ω + (c⁻¹ * u) • (1 : Mat)) := by
    rw [smul_add, smul_smul, mul_inv_cancel_left₀ hc.ne']
  rw [e]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
    Matrix.nonsing_inv_mul _ (isUnit_det_add_smul_one hω hu')]

/-- **Scaling of the weight**: `‖X‖²_{cω} = c⁻¹ ‖X‖²_ω` for `c > 0`. -/
theorem bkm_smul_left {ω : Mat} (hω : ω.PosDef) {c : ℝ} (hc : 0 < c) (X : Mat) :
    bkm (c • ω) X = c⁻¹ * bkm ω X := by
  unfold bkm bkmInner
  have hpt : ∀ u ∈ Ioi (0:ℝ), (Xᴴ * (resolventAt (c • ω) u * X * resolventAt (c • ω) u)).trace.re
      = c⁻¹ ^ 2 * (Xᴴ * (resolventAt ω (c⁻¹ * u) * X * resolventAt ω (c⁻¹ * u))).trace.re := by
    intro u hu
    rw [resolventAt_smul hω hc (le_of_lt hu)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
    ring
  have h := integral_comp_mul_left_Ioi
    (fun v => (Xᴴ * (resolventAt ω v * X * resolventAt ω v)).trace.re) 0 (inv_pos.2 hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, h, ← mul_assoc, sq,
    mul_assoc c⁻¹ c⁻¹ c, inv_mul_cancel₀ hc.ne', mul_one]

/-- **Comparison of weights** (Gao–Rouzé Lemma 2.1): if `ω ≤ c ω'` with `ω, ω' ≻ 0` and `c > 0`, then
`‖X‖²_{ω'} ≤ c ‖X‖²_ω`. -/
theorem bkm_le_mul_of_le {ω ω' : Mat} (hω : ω.PosDef) (hω' : ω'.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : (c • ω' - ω).PosSemidef) (X : Mat) : bkm ω' X ≤ c * bkm ω X := by
  have h := bkm_le_of_le hω hle X
  rw [bkm_smul_left hω' hc] at h
  exact (inv_mul_le_iff₀ hc).mp h

end BKM

end Rqc

end
