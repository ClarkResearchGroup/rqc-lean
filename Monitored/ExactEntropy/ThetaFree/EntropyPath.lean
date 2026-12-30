import ExactEntropy.ThetaFree.Increment
import RqcLean.Entropy.Gradient
import RqcLean.Haar.Conj
import RqcLean.Haar.Poincare.Coupling
import RqcLean.Haar.Poincare.Path
import RqcLean.Matrix.Positive.AffineInvariantForm

/-!
# The entropy along a unitary path, and the variance of its nonlinear part

Fix an invertible `F` and a Hermitian `C ⪰ −ε`, `ε < 1`, and look at `S(Fᴴ (1 + C′) F)` as a function of `u ∈ U(d)`
through `C′ = cj u C = u C uᴴ`.

* `hasDerivAt_vnEntropy`: `S` is differentiable along every differentiable path `X_θ` of positive definite matrices, with
  derivative `re tr(gradS X · Ẋ)`.  Klein's inequality in gradient form (`klein_grad`) puts the difference quotient between
  two quantities that both converge to this value.
* `remS F C u = S(Fᴴ (1 + C′) F) + re tr(Y0 F · C′)` is the entropy without the part that is linear in `C′`.  Along
  `θ ↦ u exp(iθK)` its derivative is `re tr(gradR u · K)` with `gradR u = i (C D − D C)`, `D = uᴴ (Dinc F C′) u`
  (`pathGrad_remS`), so `re tr (gradR u)² ≤ (2ε)² ‖Dinc F C′‖₂²` (`trace_gradR_sq_le`).
* `var_remS_le`: the Poincaré inequality for path gradients (`Rqc.Poincare.var_le_of_pathGrad`) gives
  `Var_u (remS F C) ≤ (8ε²/d) ∫ ‖Dinc F (u C uᴴ)‖₂² du`.
-/

open Rqc
open MeasureTheory Matrix Filter Topology
open scoped ComplexOrder

noncomputable section

namespace ThetaFree

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Conjugation of `1 + C` and `ε ± C` -/

theorem unitary_one_add (C : Mat) (u : Rqc.UG d) :
    (u : Mat) * (1 + C) * (u : Mat)ᴴ = 1 + cj u C := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup u.2
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu]

theorem conj_add_smul (C : Mat) (ε : ℝ) (u : Rqc.UG d) :
    (u : Mat) * (ε • (1 : Mat) + C) * (u : Mat)ᴴ = cj u C + ε • (1 : Mat) := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup u.2
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu]
  exact add_comm _ _

theorem conj_sub_smul (C : Mat) (ε : ℝ) (u : Rqc.UG d) :
    (u : Mat) * (ε • (1 : Mat) - C) * (u : Mat)ᴴ = ε • (1 : Mat) - cj u C := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup u.2
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu]

theorem cj_add_smul_posSemidef {C : Mat} {ε : ℝ} (hlo : (ε • (1 : Mat) + C).PosSemidef) (u : Rqc.UG d) :
    (cj u C + ε • (1 : Mat)).PosSemidef := by
  have h := hlo.mul_mul_conjTranspose_same (u : Mat)
  rwa [conj_add_smul] at h

/-! ## The derivative of the entropy along a path -/

/-- if `b ≤ x ≤ a`, then `x/t` lies between `a/t` and `b/t`, for either sign of `t` -/
theorem inv_mul_between {t x a b : ℝ} (ht : t ≠ 0) (h1 : x ≤ a) (h2 : b ≤ x) :
    min (t⁻¹ * a) (t⁻¹ * b) ≤ t⁻¹ * x ∧ t⁻¹ * x ≤ max (t⁻¹ * a) (t⁻¹ * b) := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hi : t⁻¹ ≤ 0 := (inv_lt_zero.2 h).le
    exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left h1 hi),
      (mul_le_mul_of_nonpos_left h2 hi).trans (le_max_right _ _)⟩
  · have hi : 0 ≤ t⁻¹ := (inv_pos.2 h).le
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_left h2 hi),
      (mul_le_mul_of_nonneg_left h1 hi).trans (le_max_left _ _)⟩

theorem re_trace_mul_real_smul (N M : Mat) (c : ℝ) : (N * (c • M)).trace.re = c * (N * M).trace.re := by
  rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]

theorem re_trace_mul_sub_rev (N A B : Mat) : (N * (A - B)).trace.re = -(N * (B - A)).trace.re := by
  rw [← neg_sub B A, Matrix.mul_neg, trace_neg, Complex.neg_re]

theorem continuous_re_trace_mul : Continuous fun p : Mat × Mat => (p.1 * p.2).trace.re :=
  Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)

/-- the product rule for `u exp(iθK) C exp(−iθK) uᴴ` at `θ = 0`, simplified -/
theorem path_deriv_eq (C K U : Mat) :
    U * (Complex.I • K) * C * (1 * Uᴴ) + U * C * ((-1 : ℝ) • (1 * (Complex.I • K)) * Uᴴ)
      = Complex.I • (U * (K * C - C * K) * Uᴴ) := by
  simp only [Matrix.one_mul, neg_one_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
  abel

section deriv

open scoped Matrix.Norms.Operator

/-- `S` along a differentiable path of positive definite matrices has derivative `re tr(gradS X · Ẋ)`. -/
theorem hasDerivAt_vnEntropy (hd : 0 < d) {X : ℝ → Mat} {X' : Mat} (hX : HasDerivAt X X' 0)
    (hpd : ∀ θ, (X θ).PosDef) :
    HasDerivAt (fun θ => Rqc.vnEntropy (X θ)) ((gradS (X 0) * X').trace.re) 0 := by
  have hs : Tendsto (slope X 0) (𝓝[≠] 0) (𝓝 X') := hX.tendsto_slope
  have hXt : Tendsto X (𝓝[≠] 0) (𝓝 (X 0)) := hX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgt : Tendsto (fun θ => gradS (X θ)) (𝓝[≠] 0) (𝓝 (gradS (X 0))) :=
    (continuousOn_gradS (X 0) (hpd 0)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hXt, Eventually.of_forall hpd⟩)
  have hT0 : (X 0).trace.re ≠ 0 := (Rqc.trace_re_pos hd (hpd 0)).ne'
  have hTt : Tendsto (fun θ => (X θ).trace.re) (𝓝[≠] 0) (𝓝 (X 0).trace.re) :=
    (continuous_trace_re.tendsto (X 0)).comp hXt
  -- the upper and the lower Klein bound, divided by `θ`
  have hA : Tendsto (fun θ => (gradS (X 0) * slope X 0 θ).trace.re) (𝓝[≠] 0)
      (𝓝 (gradS (X 0) * X').trace.re) := by
    have hc : Tendsto (fun _ : ℝ => gradS (X 0)) (𝓝[≠] 0) (𝓝 (gradS (X 0))) := tendsto_const_nhds
    have h := (continuous_re_trace_mul.tendsto (gradS (X 0), X')).comp (hc.prodMk_nhds hs)
    exact h
  have hB : Tendsto (fun θ => (gradS (X θ) * slope X 0 θ).trace.re) (𝓝[≠] 0)
      (𝓝 (gradS (X 0) * X').trace.re) := by
    have h := (continuous_re_trace_mul.tendsto (gradS (X 0), X')).comp (hgt.prodMk_nhds hs)
    exact h
  have hr : Tendsto (fun θ => (X 0).trace.re / (X θ).trace.re) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Tendsto (fun _ : ℝ => (X 0).trace.re) (𝓝[≠] 0) (𝓝 (X 0).trace.re) := tendsto_const_nhds
    have h := hc.div hTt hT0
    rw [div_self hT0] at h
    exact h
  have hr' : Tendsto (fun θ => (X θ).trace.re / (X 0).trace.re) (𝓝[≠] 0) (𝓝 1) := by
    have h := hTt.div_const (X 0).trace.re
    rw [div_self hT0] at h
    exact h
  have ha : Tendsto (fun θ => (X 0).trace.re / (X θ).trace.re * (gradS (X 0) * slope X 0 θ).trace.re)
      (𝓝[≠] 0) (𝓝 (gradS (X 0) * X').trace.re) := by
    have h := hr.mul hA
    rw [one_mul] at h
    exact h
  have hb : Tendsto (fun θ => (X θ).trace.re / (X 0).trace.re * (gradS (X θ) * slope X 0 θ).trace.re)
      (𝓝[≠] 0) (𝓝 (gradS (X 0) * X').trace.re) := by
    have h := hr'.mul hB
    rw [one_mul] at h
    exact h
  have hmin := ha.min hb
  have hmax := ha.max hb
  rw [min_self] at hmin
  rw [max_self] at hmax
  have key : ∀ θ : ℝ, θ ≠ 0 →
      min ((X 0).trace.re / (X θ).trace.re * (gradS (X 0) * slope X 0 θ).trace.re)
          ((X θ).trace.re / (X 0).trace.re * (gradS (X θ) * slope X 0 θ).trace.re)
        ≤ slope (fun θ => Rqc.vnEntropy (X θ)) 0 θ
      ∧ slope (fun θ => Rqc.vnEntropy (X θ)) 0 θ
        ≤ max ((X 0).trace.re / (X θ).trace.re * (gradS (X 0) * slope X 0 θ).trace.re)
          ((X θ).trace.re / (X 0).trace.re * (gradS (X θ) * slope X 0 θ).trace.re) := by
    intro θ hθ
    have h1 := klein_grad hd (hpd θ) (hpd 0)
    have h2 := klein_grad hd (hpd 0) (hpd θ)
    have hsl : slope X 0 θ = θ⁻¹ • (X θ - X 0) := by rw [slope_def_module, sub_zero]
    have e : ∀ N : Mat, (N * slope X 0 θ).trace.re = θ⁻¹ * (N * (X θ - X 0)).trace.re := fun N => by
      rw [hsl]; exact re_trace_mul_real_smul N _ _
    have e2 : (gradS (X θ) * (X 0 - X θ)).trace.re = -(gradS (X θ) * (X θ - X 0)).trace.re :=
      re_trace_mul_sub_rev _ _ _
    have es : slope (fun θ => Rqc.vnEntropy (X θ)) 0 θ
        = θ⁻¹ * (Rqc.vnEntropy (X θ) - Rqc.vnEntropy (X 0)) := by
      rw [slope_def_field, sub_zero, div_eq_inv_mul]
    rw [e2, mul_neg] at h2
    rw [e, e, es, mul_left_comm _ θ⁻¹, mul_left_comm _ θ⁻¹]
    exact inv_mul_between hθ h1 (by linarith only [h2])
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (key θ hθ).1
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (key θ hθ).2

/-- `C′ = u C uᴴ` along `u exp(iθK)`: the derivative at `0` is `i u (K C − C K) uᴴ`. -/
theorem hasDerivAt_cj_path (C : Mat) (u : Rqc.UG d) {K : Mat} (hK : K.IsHermitian) :
    HasDerivAt (fun θ => cj (Rqc.Poincare.pathUG u hK θ) C)
      (Complex.I • ((u : Mat) * (K * C - C * K) * (u : Mat)ᴴ)) 0 := by
  have h1 := Rqc.Poincare.hasDerivAt_pathU (u : Mat) K 0
  have h2 : HasDerivAt (fun t : ℝ => Rqc.Poincare.pathU (1 : Mat) K (-t))
      ((-1 : ℝ) • (Rqc.Poincare.pathU (1 : Mat) K (-0) * (Complex.I • K))) 0 :=
    (Rqc.Poincare.hasDerivAt_pathU (1 : Mat) K (-0)).scomp (0 : ℝ) (hasDerivAt_neg 0)
  have h3 : HasDerivAt (fun θ : ℝ => Rqc.Poincare.pathU (u : Mat) K θ * C
        * (Rqc.Poincare.pathU (1 : Mat) K (-θ) * (u : Mat)ᴴ))
      (Rqc.Poincare.pathU (u : Mat) K 0 * (Complex.I • K) * C * (Rqc.Poincare.pathU (1 : Mat) K (-0) * (u : Mat)ᴴ)
        + Rqc.Poincare.pathU (u : Mat) K 0 * C
          * ((-1 : ℝ) • (Rqc.Poincare.pathU (1 : Mat) K (-0) * (Complex.I • K)) * (u : Mat)ᴴ)) 0 :=
    (h1.mul_const C).mul (h2.mul_const (u : Mat)ᴴ)
  have e : (fun θ => cj (Rqc.Poincare.pathUG u hK θ) C)
      = fun θ : ℝ => Rqc.Poincare.pathU (u : Mat) K θ * C * (Rqc.Poincare.pathU (1 : Mat) K (-θ) * (u : Mat)ᴴ) := by
    funext θ
    show Rqc.Poincare.pathU (u : Mat) K θ * C * (Rqc.Poincare.pathU (u : Mat) K θ)ᴴ = _
    unfold Rqc.Poincare.pathU
    rw [conjTranspose_mul, Rqc.Poincare.conjTranspose_exp_path hK, Matrix.one_mul]
  rw [e]
  refine HasDerivAt.congr_deriv h3 ?_
  rw [neg_zero, Rqc.Poincare.pathU_zero, Rqc.Poincare.pathU_zero]
  exact path_deriv_eq C K u

end deriv

/-! ## The entropy without its linear part -/

/-- `S(Fᴴ (1 + C′) F) + re tr(Y0 F · C′)`, `C′ = u C uᴴ`: the entropy without the part that is linear in `C′` -/
def remS (F C : Mat) (u : Rqc.UG d) : ℝ :=
  Rqc.vnEntropy (Fᴴ * (1 + cj u C) * F) + (Y0 F * cj u C).trace.re

/-- the path gradient of `remS`: `i (C D − D C)` with `D = uᴴ (Dinc F C′) u` -/
def gradR (F C : Mat) (u : Rqc.UG d) : Mat :=
  Complex.I • (C * ((u : Mat)ᴴ * Dinc F (cj u C) * (u : Mat)) - (u : Mat)ᴴ * Dinc F (cj u C) * (u : Mat) * C)

/-- `re tr(D · i u (KC − CK) uᴴ) = re tr(i (C D′ − D′ C) K)`, `D′ = uᴴ D u` -/
theorem trace_mul_comm_path (D C K U : Mat) :
    (D * (Complex.I • (U * (K * C - C * K) * Uᴴ))).trace
      = (Complex.I • (C * (Uᴴ * D * U) - Uᴴ * D * U * C) * K).trace := by
  rw [Matrix.mul_smul, trace_smul, Matrix.smul_mul, trace_smul,
    show D * (U * (K * C - C * K) * Uᴴ) = D * U * (K * C - C * K) * Uᴴ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm (D * U * (K * C - C * K)) Uᴴ,
    show Uᴴ * (D * U * (K * C - C * K)) = Uᴴ * D * U * (K * C - C * K) by simp only [Matrix.mul_assoc]]
  generalize Uᴴ * D * U = D'
  have a : (D' * (K * C)).trace = (C * D' * K).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (D' * K) C, ← Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_sub, a, Matrix.mul_assoc D' C K]

/-- the derivative of `S(Fᴴ (1 + C′) F) + re tr(Y0 F · C′)` in the direction `Ċ′ = i u (K C − C K) uᴴ` -/
theorem gradR_pairing (F C K : Mat) (u : Rqc.UG d) :
    (gradS (Fᴴ * (1 + cj u C) * F) * (Fᴴ * (Complex.I • ((u : Mat) * (K * C - C * K) * (u : Mat)ᴴ)) * F)).trace.re
      + (Y0 F * (Complex.I • ((u : Mat) * (K * C - C * K) * (u : Mat)ᴴ))).trace.re = (gradR F C u * K).trace.re := by
  have e1 : ∀ g E : Mat, (g * (Fᴴ * E * F)).trace = (F * g * Fᴴ * E).trace := fun g E => by
    rw [show g * (Fᴴ * E * F) = g * Fᴴ * E * F by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : F * gradS (Fᴴ * (1 + cj u C) * F) * Fᴴ + Y0 F = Dinc F (cj u C) := by
    unfold Dinc Y0
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_add_neg]
  rw [e1, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, e2, trace_mul_comm_path]
  rfl

theorem Dinc_herm {F C' : Mat} (hC : C'ᴴ = C') : (Dinc F C')ᴴ = Dinc F C' := by
  have h1 : (Fᴴ * (1 + C') * F).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_add, conjTranspose_one, hC,
      Matrix.mul_assoc]
  unfold Dinc
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub,
    gradS_isHermitian _ h1, gradS_isHermitian _ (isHermitian_conjTranspose_mul_self F), Matrix.mul_assoc F]

section rem

variable {F C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

theorem gradR_herm (hC : Cᴴ = C) (u : Rqc.UG d) : (gradR F C u)ᴴ = gradR F C u := by
  have hD : ((u : Mat)ᴴ * Dinc F (cj u C) * (u : Mat))ᴴ = (u : Mat)ᴴ * Dinc F (cj u C) * (u : Mat) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Dinc_herm (isHermitian_cj hC u),
      Matrix.mul_assoc]
  unfold gradR
  generalize (u : Mat)ᴴ * Dinc F (cj u C) * (u : Mat) = D' at hD ⊢
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hD, hC, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- `re tr (gradR u)² ≤ (2ε)² ‖Dinc F C′‖₂²` for `−ε ⪯ C ⪯ ε` (the commutator bound) -/
theorem trace_gradR_sq_le (hC : Cᴴ = C) (hup : (ε • (1 : Mat) - C).PosSemidef)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) (u : Rqc.UG d) :
    (gradR F C u * gradR F C u).trace.re ≤ (2 * ε) ^ 2 * Rqc.frobSq (Dinc F (cj u C)) := by
  have hI : ∀ M : Mat, Rqc.frobSq (Complex.I • M) = Rqc.frobSq M := fun M => by
    unfold Rqc.frobSq
    simp [Matrix.smul_apply]
  rw [re_trace_mul_self_eq_frobSq (gradR_herm hC u)]
  unfold gradR
  rw [hI, ← Rqc.frobSq_neg, neg_sub]
  refine (frobSq_comm_le_of_bounds hC hup hlo _).trans (le_of_eq ?_)
  rw [frobSq_mul_right u.2, frobSq_mul_left (conjTranspose_mem_unitaryGroup u.2)]

theorem continuous_frame (F C : Mat) : Continuous fun u : Rqc.UG d => Fᴴ * (1 + cj u C) * F :=
  (continuous_const.matrix_mul (continuous_const.add (continuous_cj C))).matrix_mul continuous_const

theorem continuous_linS (F C : Mat) : Continuous fun u : Rqc.UG d => (Y0 F * cj u C).trace.re :=
  Complex.continuous_re.comp ((continuous_const.matrix_mul (continuous_cj C)).matrix_trace)

theorem continuous_entS (hF : IsUnit F.det) (hε1 : ε < 1) (hlo : (ε • (1 : Mat) + C).PosSemidef) :
    Continuous fun u : Rqc.UG d => Rqc.vnEntropy (Fᴴ * (1 + cj u C) * F) :=
  continuousOn_vnEntropy_posDef.comp_continuous (continuous_frame F C)
    fun u => ThetaFree.step_posDef hF hε1 (cj_add_smul_posSemidef hlo u)

theorem continuous_Dinc_cj (hF : IsUnit F.det) (hε1 : ε < 1) (hlo : (ε • (1 : Mat) + C).PosSemidef) :
    Continuous fun u : Rqc.UG d => Dinc F (cj u C) := by
  have hg : Continuous fun u : Rqc.UG d => gradS (Fᴴ * (1 + cj u C) * F) :=
    continuousOn_gradS.comp_continuous (continuous_frame F C)
      fun u => ThetaFree.step_posDef hF hε1 (cj_add_smul_posSemidef hlo u)
  unfold Dinc
  exact (continuous_const.matrix_mul (hg.sub continuous_const)).matrix_mul continuous_const

section deriv

open scoped Matrix.Norms.Operator

/-- the derivative of `remS` along `θ ↦ u exp(iθK)` -/
theorem hasDerivAt_remS (hd : 0 < d) (hF : IsUnit F.det) (hε1 : ε < 1) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (u : Rqc.UG d) {K : Mat} (hK : K.IsHermitian) :
    HasDerivAt (fun θ => remS F C (Rqc.Poincare.pathUG u hK θ)) ((gradR F C u * K).trace.re) 0 := by
  have hc := hasDerivAt_cj_path C u hK
  have hX : HasDerivAt (fun θ => Fᴴ * (1 + cj (Rqc.Poincare.pathUG u hK θ) C) * F)
      (Fᴴ * (Complex.I • ((u : Mat) * (K * C - C * K) * (u : Mat)ᴴ)) * F) 0 :=
    ((hc.const_add 1).const_mul Fᴴ).mul_const F
  have hS := hasDerivAt_vnEntropy hd hX
    fun θ => ThetaFree.step_posDef hF hε1 (cj_add_smul_posSemidef hlo (Rqc.Poincare.pathUG u hK θ))
  have hL : HasDerivAt (fun θ => (Y0 F * cj (Rqc.Poincare.pathUG u hK θ) C).trace.re)
      ((Y0 F * (Complex.I • ((u : Mat) * (K * C - C * K) * (u : Mat)ᴴ))).trace.re) 0 := by
    have h := (Rqc.Poincare.reTrCLM (ι := Fin d)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.const_mul (Y0 F))
    exact h
  show HasDerivAt (fun θ => Rqc.vnEntropy (Fᴴ * (1 + cj (Rqc.Poincare.pathUG u hK θ) C) * F)
    + (Y0 F * cj (Rqc.Poincare.pathUG u hK θ) C).trace.re) _ 0
  refine HasDerivAt.congr_deriv (hS.add hL) ?_
  have h0 : Rqc.Poincare.pathUG u hK 0 = u := Subtype.ext (Rqc.Poincare.pathU_zero _ _)
  rw [h0]
  exact gradR_pairing F C K u

end deriv

/-- `gradR` is a gradient of `remS` along all paths `θ ↦ u exp(iθK)`. -/
theorem pathGrad_remS (hd : 0 < d) (hF : IsUnit F.det) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) : Rqc.Poincare.PathGrad (remS F C) (gradR F C) where
  cont := (continuous_entS hF hε1 hlo).add (continuous_linS F C)
  contΦ := by
    have hu : Continuous fun u : Rqc.UG d => (u : Mat) := Rqc.continuous_coe
    have hD : Continuous fun u : Rqc.UG d => (u : Mat)ᴴ * Dinc F (cj u C) * (u : Mat) :=
      (hu.matrix_conjTranspose.matrix_mul (continuous_Dinc_cj hF hε1 hlo)).matrix_mul hu
    exact ((continuous_const.matrix_mul hD).sub (hD.matrix_mul continuous_const)).const_smul Complex.I
  herm := fun u => gradR_herm hC u
  trace0 := fun u => by
    unfold gradR
    rw [trace_smul, trace_sub, Matrix.trace_mul_comm C, sub_self, smul_zero]
  deriv := fun u _ hK => hasDerivAt_remS hd hF hε1 hlo u hK

/-- **Poincaré for the nonlinear part**: `Var_u (remS F C) ≤ (8ε²/d) ∫ ‖Dinc F (u C uᴴ)‖₂² du`. -/
theorem var_remS_le (hd : 2 ≤ d) (hF : IsUnit F.det) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef) :
    ∫ u, (remS F C u - ∫ w, remS F C w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU
      ≤ 8 * ε ^ 2 / d * ∫ u, Rqc.frobSq (Dinc F (cj u C)) ∂Rqc.haarU := by
  have hG := pathGrad_remS (by omega) hF hε1 hC hlo
  have hΦc : Continuous fun u => (gradR F C u * gradR F C u).trace.re :=
    Complex.continuous_re.comp ((hG.contΦ.matrix_mul hG.contΦ).matrix_trace)
  have hNc : Continuous fun u : Rqc.UG d => Rqc.frobSq (Dinc F (cj u C)) := by
    have h : Continuous fun u : Rqc.UG d => Rqc.hs (Dinc F (cj u C)) ^ 2 :=
      (continuous_hs.comp (continuous_Dinc_cj hF hε1 hlo)).pow 2
    simpa only [Rqc.hs_sq] using h
  have h0 : 0 ≤ ∫ u, (gradR F C u * gradR F C u).trace.re ∂Rqc.haarU :=
    integral_nonneg fun u => by
      show 0 ≤ (gradR F C u * gradR F C u).trace.re
      rw [re_trace_mul_self_eq_frobSq (gradR_herm hC u)]
      exact Rqc.frobSq_nonneg _
  have h1 : ∫ u, (gradR F C u * gradR F C u).trace.re ∂Rqc.haarU
      ≤ ∫ u, (2 * ε) ^ 2 * Rqc.frobSq (Dinc F (cj u C)) ∂Rqc.haarU :=
    integral_mono (integrable_haarU_of_continuous _ hΦc)
      (integrable_haarU_of_continuous _ (hNc.const_mul _)) fun u => trace_gradR_sq_le hC hup hlo u
  rw [integral_const_mul] at h1
  have h2d : (0 : ℝ) ≤ 2 / d := by positivity
  calc ∫ u, (remS F C u - ∫ w, remS F C w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU
      ≤ Rqc.Poincare.Bd d / (2 * ((d : ℝ) ^ 2 - 1)) * ∫ u, (gradR F C u * gradR F C u).trace.re ∂Rqc.haarU :=
        Rqc.Poincare.var_le_of_pathGrad hd hG
    _ ≤ 2 / (d : ℝ) * ∫ u, (gradR F C u * gradR F C u).trace.re ∂Rqc.haarU :=
        mul_le_mul_of_nonneg_right (Rqc.Poincare.Bd_le hd) h0
    _ ≤ 2 / (d : ℝ) * ((2 * ε) ^ 2 * ∫ u, Rqc.frobSq (Dinc F (cj u C)) ∂Rqc.haarU) :=
        mul_le_mul_of_nonneg_left h1 h2d
    _ = _ := by ring

end rem

end ThetaFree
