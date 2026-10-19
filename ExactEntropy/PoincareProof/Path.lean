import ExactEntropy.Variance.AffSq
import ExactEntropy.HaarTwirl
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One-parameter unitary paths `θ ↦ U exp(iθK)`
-/

open Matrix NormedSpace

namespace PoincareProof

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `U exp(θ (i K))`, for an arbitrary matrix `U`. -/
noncomputable def pathU (U K : 𝕄) (θ : ℝ) : 𝕄 :=
  U * exp ((θ : ℂ) • (Complex.I • K))

theorem exp_smul_I_mem_unitary {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    exp ((θ : ℂ) • (Complex.I • K)) ∈ unitaryGroup (Fin d) ℂ := by
  have hs : star ((θ : ℂ) • (Complex.I • K)) = -((θ : ℂ) • (Complex.I • K)) := by
    have : star K = K := hK
    simp [star_smul, this, smul_neg]
  have hst : star (exp ((θ : ℂ) • (Complex.I • K))) = exp (-((θ : ℂ) • (Complex.I • K))) := by
    rw [← hs]
    exact (Matrix.exp_conjTranspose _).symm
  have hcomm : Commute ((θ : ℂ) • (Complex.I • K)) (-((θ : ℂ) • (Complex.I • K))) :=
    (Commute.refl _).neg_right
  have h1 : exp ((θ : ℂ) • (Complex.I • K)) * exp (-((θ : ℂ) • (Complex.I • K))) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel]
    simp
  have h2 : exp (-((θ : ℂ) • (Complex.I • K))) * exp ((θ : ℂ) • (Complex.I • K)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, neg_add_cancel]
    simp
  rw [mem_unitaryGroup_iff]
  rw [star_eq_conjTranspose] at hst
  rw [star_eq_conjTranspose, hst]
  exact h1

/-- `pathU` with a Hermitian generator, as an element of `UG d`. -/
noncomputable def pathUG (U : HaarTwirl.UG d) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    HaarTwirl.UG d :=
  ⟨pathU (U : 𝕄) K θ, Submonoid.mul_mem _ U.2 (exp_smul_I_mem_unitary hK θ)⟩

theorem coe_pathUG (U : HaarTwirl.UG d) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    ((pathUG U hK θ : HaarTwirl.UG d) : 𝕄) = pathU (U : 𝕄) K θ := rfl

theorem pathU_add (U K : 𝕄) (s t : ℝ) :
    pathU (pathU U K s) K t = pathU U K (s + t) := by
  unfold pathU
  rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute]
  · rw [← add_smul]; push_cast; rfl
  · exact ((Commute.refl _).smul_left _).smul_right _

theorem pathU_zero (U K : 𝕄) : pathU U K 0 = U := by
  simp [pathU]

theorem exp_conj_unitary {Q : 𝕄} (hQ : Q ∈ unitaryGroup (Fin d) ℂ) (X : 𝕄) :
    Q * exp X * Qᴴ = exp (Q * X * Qᴴ) := by
  have h1 : Q * star Q = 1 := mem_unitaryGroup_iff.mp hQ
  have h2 : Q⁻¹ = Qᴴ := Matrix.inv_eq_right_inv h1
  have := Matrix.exp_conj Q X (Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (by simpa using (Matrix.isUnit_det_of_right_inverse h1)))
  rw [h2] at this
  exact this.symm

theorem exp_conj_unitary_I {Q : 𝕄} (hQ : Q ∈ unitaryGroup (Fin d) ℂ) (H : 𝕄) :
    Q * exp (Complex.I • H) * Qᴴ = exp (Complex.I • (Q * H * Qᴴ)) := by
  rw [exp_conj_unitary hQ]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]

section deriv

open scoped Matrix.Norms.Operator

theorem hasDerivAt_pathU (U K : 𝕄) (θ : ℝ) :
    HasDerivAt (pathU U K) (pathU U K θ * (Complex.I • K)) θ := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K) θ).const_mul U
  have e : ∀ u : ℝ, u • (Complex.I • K) = (u : ℂ) • (Complex.I • K) := fun u =>
    (Complex.coe_smul u _).symm
  have hf : pathU U K = fun y : ℝ => U * exp (y • (Complex.I • K)) := by
    funext u; simp only [pathU, e]
  have e2 : pathU U K θ * (Complex.I • K) = U * (exp (θ • (Complex.I • K)) * (Complex.I • K)) := by
    simp only [pathU, e, Matrix.mul_assoc]
  rw [e2, hf]
  exact h

theorem continuous_pathU (K : 𝕄) : Continuous fun p : ℝ × 𝕄 => pathU p.2 K p.1 := by
  unfold pathU
  have : Continuous fun θ : ℝ => exp ((θ : ℂ) • (Complex.I • K)) :=
    (differentiable_exp_smul_const ℝ (Complex.I • K)).continuous.congr
      (fun u => by simp [Complex.coe_smul]; rfl)
  fun_prop

theorem continuous_pathUG {K : 𝕄} (hK : K.IsHermitian) :
    Continuous fun p : ℝ × HaarTwirl.UG d => pathUG p.2 hK p.1 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_pathU K).comp (continuous_fst.prodMk (HaarTwirl.continuous_coe.comp continuous_snd))

end deriv

theorem frobSq_diagonal (a : Fin d → ℂ) :
    Walk.frobSq (diagonal a) = ∑ i, ‖a i‖ ^ 2 := by
  unfold Walk.frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [diagonal_apply, apply_ite, Finset.sum_ite_eq]

theorem hs_exp_sub_one_le {K : 𝕄} (hK : K.IsHermitian) (h : ℝ) :
    Variance.hs (exp ((h : ℂ) • (Complex.I • K)) - 1) ≤ |h| * Variance.hs K := by
  set V : 𝕄 := (Matrix.IsHermitian.eigenvectorUnitary hK : 𝕄) with hVdef
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (Matrix.IsHermitian.eigenvectorUnitary hK).2
  set k : Fin d → ℝ := Matrix.IsHermitian.eigenvalues hK
  have hKe : K = V * diagonal (fun i => ((k i : ℝ) : ℂ)) * star V := Variance.spec_eq hK
  set w : Fin d → ℂ := fun i => Complex.I * ((h * k i : ℝ) : ℂ) with hw
  have hX : (h : ℂ) • (Complex.I • K) = V * diagonal w * star V := by
    have hD : diagonal w = ((h : ℂ) * Complex.I) • diagonal (fun i => ((k i : ℝ) : ℂ)) := by
      rw [← diagonal_smul]
      congr 1
      funext i
      simp only [hw, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, ← hKe, smul_smul, mul_comm]
  have hM : exp ((h : ℂ) • (Complex.I • K)) - 1 =
      V * diagonal (fun i => Complex.exp (w i) - 1) * star V := by
    have h1 : V * exp (diagonal w) * star V = exp (V * diagonal w * star V) :=
      exp_conj_unitary hV _
    have h2 : exp (diagonal w) = diagonal (fun i => Complex.exp (w i)) := by
      rw [Matrix.exp_diagonal, Pi.exp_def]
      congr 1
      funext i
      rw [Complex.exp_eq_exp_ℂ]
    have h3 : V * (1 : 𝕄) * star V = 1 := by
      rw [Matrix.mul_one]; exact mem_unitaryGroup_iff.mp hV
    have h4 : diagonal (fun i => Complex.exp (w i) - 1) =
        diagonal (fun i => Complex.exp (w i)) - (1 : 𝕄) := by
      rw [← diagonal_one, ← diagonal_sub]
    rw [hX, ← h1, h2, h4, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      mem_unitaryGroup_iff.mp hV]
  have hF1 : Walk.frobSq (exp ((h : ℂ) • (Complex.I • K)) - 1) =
      ∑ i, ‖Complex.exp (w i) - 1‖ ^ 2 := by
    rw [hM, Variance.frobSq_mul_right (Variance.star_mem hV), Variance.frobSq_mul_left hV,
      frobSq_diagonal]
  have hF2 : Walk.frobSq K = ∑ i, ‖((k i : ℝ) : ℂ)‖ ^ 2 := by
    conv_lhs => rw [hKe]
    rw [Variance.frobSq_mul_right (Variance.star_mem hV), Variance.frobSq_mul_left hV,
      frobSq_diagonal]
  have hle : ∑ i, ‖Complex.exp (w i) - 1‖ ^ 2 ≤ h ^ 2 * ∑ i, ‖((k i : ℝ) : ℂ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := h * k i)
    have h0 : ‖Complex.exp (w i) - 1‖ ≤ |h| * |k i| := by
      have e : Complex.exp (w i) = Complex.exp (Complex.I * ((h * k i : ℝ) : ℂ)) := rfl
      rw [e]
      simpa [abs_mul] using this
    calc ‖Complex.exp (w i) - 1‖ ^ 2 ≤ (|h| * |k i|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h0 2
      _ = h ^ 2 * ‖((k i : ℝ) : ℂ)‖ ^ 2 := by
          rw [mul_pow, sq_abs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold Variance.hs
  rw [hF1, hF2]
  calc Real.sqrt (∑ i, ‖Complex.exp (w i) - 1‖ ^ 2)
      ≤ Real.sqrt (h ^ 2 * ∑ i, ‖((k i : ℝ) : ℂ)‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = |h| * Real.sqrt (∑ i, ‖((k i : ℝ) : ℂ)‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem hs_pathU_sub_le {U K : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (hK : K.IsHermitian)
    (θ h : ℝ) :
    Variance.hs (pathU U K (θ + h) - pathU U K θ) ≤ |h| * Variance.hs K := by
  have hQ : U * exp ((θ : ℂ) • (Complex.I • K)) ∈ unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ hU (exp_smul_I_mem_unitary hK θ)
  have e : pathU U K (θ + h) - pathU U K θ =
      (U * exp ((θ : ℂ) • (Complex.I • K))) * (exp ((h : ℂ) • (Complex.I • K)) - 1) := by
    rw [← pathU_add U K θ h, Matrix.mul_sub, Matrix.mul_one]
    rfl
  have := hs_exp_sub_one_le hK h
  unfold Variance.hs at this ⊢
  rw [e, Variance.frobSq_mul_left hQ]
  exact this

theorem hs_pathU_sub_le' {U : HaarTwirl.UG d} {K : 𝕄} (hK : K.IsHermitian) (θ h : ℝ) :
    Variance.hs (pathU (U : 𝕄) K (θ + h) - pathU (U : 𝕄) K θ) ≤ |h| * Variance.hs K :=
  hs_pathU_sub_le U.2 hK θ h

end PoincareProof

#print axioms PoincareProof.hs_pathU_sub_le
#print axioms PoincareProof.hasDerivAt_pathU
#print axioms PoincareProof.continuous_pathUG
#print axioms PoincareProof.exp_conj_unitary_I
#print axioms PoincareProof.pathU_add
