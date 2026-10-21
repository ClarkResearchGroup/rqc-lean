import RqcLean.Haar.Basic
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Frobenius
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-parameter unitary paths and upper gradients along them

* `pathU U K θ = U exp(θ·iK)` and `pathUG` (the same path inside `UG d` for Hermitian `K`): `pathU_add`, `pathU_zero`,
  `hasDerivAt_pathU`, `continuous_pathUG`, conjugation `exp_conj_unitary_I`, and the chordal bound
  `hs_pathU_sub_le : hs(pathU U K (θ+h) − pathU U K θ) ≤ |h| hs K`.
* Upper gradients along the paths: if `Γ` is an upper gradient of `g` for the chordal Hilbert–Schmidt distance (the clause
  of `Rqc.PoincareU`), then along `θ ↦ U exp(iθK)`:
  `|g (pathUG U hK s) − g U| ≤ hs K * ∫₀ˢ Γ (pathUG U hK r) dr` for `s ≥ 0` (`ug_path`, by a Dini-derivative comparison).

Part 2 of the Poincaré inequality on `U(d)`; all declarations are in the namespace `Rqc.Poincare`.
-/

section PathDefs

open Matrix NormedSpace

namespace Rqc.Poincare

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
noncomputable def pathUG (U : Rqc.UG d) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    Rqc.UG d :=
  ⟨pathU (U : 𝕄) K θ, Submonoid.mul_mem _ U.2 (exp_smul_I_mem_unitary hK θ)⟩

theorem coe_pathUG (U : Rqc.UG d) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    ((pathUG U hK θ : Rqc.UG d) : 𝕄) = pathU (U : 𝕄) K θ := rfl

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
    Continuous fun p : ℝ × Rqc.UG d => pathUG p.2 hK p.1 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_pathU K).comp (continuous_fst.prodMk (Rqc.continuous_coe.comp continuous_snd))

end deriv

theorem frobSq_diagonal (a : Fin d → ℂ) :
    Rqc.frobSq (diagonal a) = ∑ i, ‖a i‖ ^ 2 := by
  unfold Rqc.frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [diagonal_apply, apply_ite, Finset.sum_ite_eq]

theorem hs_exp_sub_one_le {K : 𝕄} (hK : K.IsHermitian) (h : ℝ) :
    Rqc.hs (exp ((h : ℂ) • (Complex.I • K)) - 1) ≤ |h| * Rqc.hs K := by
  set V : 𝕄 := (Matrix.IsHermitian.eigenvectorUnitary hK : 𝕄) with hVdef
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (Matrix.IsHermitian.eigenvectorUnitary hK).2
  set k : Fin d → ℝ := Matrix.IsHermitian.eigenvalues hK
  have hKe : K = V * diagonal (fun i => ((k i : ℝ) : ℂ)) * star V := Rqc.spec_eq hK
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
  have hF1 : Rqc.frobSq (exp ((h : ℂ) • (Complex.I • K)) - 1) =
      ∑ i, ‖Complex.exp (w i) - 1‖ ^ 2 := by
    rw [hM, Rqc.frobSq_mul_right (Unitary.star_mem hV), Rqc.frobSq_mul_left hV,
      frobSq_diagonal]
  have hF2 : Rqc.frobSq K = ∑ i, ‖((k i : ℝ) : ℂ)‖ ^ 2 := by
    conv_lhs => rw [hKe]
    rw [Rqc.frobSq_mul_right (Unitary.star_mem hV), Rqc.frobSq_mul_left hV,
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
  unfold Rqc.hs
  rw [hF1, hF2]
  calc Real.sqrt (∑ i, ‖Complex.exp (w i) - 1‖ ^ 2)
      ≤ Real.sqrt (h ^ 2 * ∑ i, ‖((k i : ℝ) : ℂ)‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = |h| * Real.sqrt (∑ i, ‖((k i : ℝ) : ℂ)‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem hs_pathU_sub_le {U K : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (hK : K.IsHermitian)
    (θ h : ℝ) :
    Rqc.hs (pathU U K (θ + h) - pathU U K θ) ≤ |h| * Rqc.hs K := by
  have hQ : U * exp ((θ : ℂ) • (Complex.I • K)) ∈ unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ hU (exp_smul_I_mem_unitary hK θ)
  have e : pathU U K (θ + h) - pathU U K θ =
      (U * exp ((θ : ℂ) • (Complex.I • K))) * (exp ((h : ℂ) • (Complex.I • K)) - 1) := by
    rw [← pathU_add U K θ h, Matrix.mul_sub, Matrix.mul_one]
    rfl
  have := hs_exp_sub_one_le hK h
  unfold Rqc.hs at this ⊢
  rw [e, Rqc.frobSq_mul_left hQ]
  exact this

theorem hs_pathU_sub_le' {U : Rqc.UG d} {K : 𝕄} (hK : K.IsHermitian) (θ h : ℝ) :
    Rqc.hs (pathU (U : 𝕄) K (θ + h) - pathU (U : 𝕄) K θ) ≤ |h| * Rqc.hs K :=
  hs_pathU_sub_le U.2 hK θ h

end Rqc.Poincare

end PathDefs

section UGPath

open Matrix Set Filter Topology

namespace Rqc.Poincare

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem hs_pathU_mul_IK {U K : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (hK : K.IsHermitian)
    (θ : ℝ) : Rqc.hs (pathU U K θ * (Complex.I • K)) = Rqc.hs K := by
  have hQ : pathU U K θ ∈ unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ hU (exp_smul_I_mem_unitary hK θ)
  unfold Rqc.hs
  rw [Rqc.frobSq_mul_left hQ]
  congr 1
  unfold Rqc.frobSq
  simp [Matrix.smul_apply]

section main

open scoped Matrix.Norms.Operator

variable {g Γ : Rqc.UG d → ℝ}

/-- Right Dini bound: `liminf_{z↓x} slope ≤ hs K · Γ(path x)` for `|φ(·) − φ 0|`. -/
theorem ug_path_slope (hug : ∀ u : Rqc.UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Rqc.hs ((v : 𝕄) - (u : 𝕄)))
    (U : Rqc.UG d) {K : 𝕄} (hK : K.IsHermitian) (x r : ℝ)
    (hr : Rqc.hs K * Γ (pathUG U hK x) < r) :
    ∀ᶠ z in 𝓝[>] x, slope (fun θ => |g (pathUG U hK θ) - g U|) x z < r := by
  set k := Rqc.hs K with hk
  have hk0 : 0 ≤ k := Rqc.hs_nonneg _
  set γ := Γ (pathUG U hK x)
  set δ := (r - k * γ) / (k + 1) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδk : (γ + δ) * k < r := by
    have : δ * k < r - k * γ := by
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- continuity of the path in `UG d`
  have hcont : Continuous fun θ : ℝ => pathUG U hK θ :=
    (continuous_pathUG hK).comp (continuous_id.prodMk continuous_const)
  have h1 : ∀ᶠ z in 𝓝 x, |g (pathUG U hK z) - g (pathUG U hK x)| ≤
      (γ + δ) * Rqc.hs (pathU (U : 𝕄) K z - pathU (U : 𝕄) K x) :=
    (hcont.tendsto x).eventually (hug _ δ hδ0)
  -- slope of the path tends to the derivative, whose `hs` is `k`
  have hder := (hasDerivAt_pathU (U : 𝕄) K x).tendsto_slope
  have hq : Tendsto (fun z => Rqc.hs (slope (pathU (U : 𝕄) K) x z)) (𝓝[≠] x)
      (𝓝 k) := by
    have := (Rqc.continuous_hs.tendsto _).comp hder
    rwa [hs_pathU_mul_IK U.2 hK] at this
  have hq' : Tendsto (fun z => Rqc.hs (slope (pathU (U : 𝕄) K) x z)) (𝓝[>] x) (𝓝 k) :=
    hq.mono_left (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  have h2 : ∀ᶠ z in 𝓝[>] x, (γ + δ) * Rqc.hs (slope (pathU (U : 𝕄) K) x z) < r :=
    ((continuous_const.mul continuous_id).tendsto k |>.comp hq').eventually
      (gt_mem_nhds hδk)
  filter_upwards [nhdsWithin_le_nhds h1, h2, self_mem_nhdsWithin] with z hz1 hz2 hz3
  have hzx : 0 < z - x := sub_pos.mpr hz3
  have hsl : Rqc.hs (pathU (U : 𝕄) K z - pathU (U : 𝕄) K x) =
      (z - x) * Rqc.hs (slope (pathU (U : 𝕄) K) x z) := by
    rw [slope_def_module, Rqc.hs_real_smul, abs_inv, abs_of_pos hzx, ← mul_assoc,
      mul_inv_cancel₀ hzx.ne', one_mul]
  rw [slope_def_field, div_lt_iff₀ hzx]
  have h3 : |g (pathUG U hK z) - g U| - |g (pathUG U hK x) - g U| ≤
      |g (pathUG U hK z) - g (pathUG U hK x)| := by
    have := abs_sub_abs_le_abs_sub (g (pathUG U hK z) - g U) (g (pathUG U hK x) - g U)
    simpa using this
  calc _ ≤ _ := h3
    _ ≤ _ := hz1
    _ = (z - x) * ((γ + δ) * Rqc.hs (slope (pathU (U : 𝕄) K) x z)) := by
        rw [hsl]; ring
    _ < (z - x) * r := mul_lt_mul_of_pos_left hz2 hzx
    _ = r * (z - x) := mul_comm _ _

theorem ug_path (hg : Continuous g) (hΓ : Continuous Γ)
    (hug : ∀ u : Rqc.UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Rqc.hs ((v : 𝕄) - (u : 𝕄)))
    (U : Rqc.UG d) (K : 𝕄) (hK : K.IsHermitian) (s : ℝ) (hs : 0 ≤ s) :
    |g (pathUG U hK s) - g U| ≤
      Rqc.hs K * ∫ r in (0 : ℝ)..s, Γ (pathUG U hK r) := by
  have hcont : Continuous fun θ : ℝ => pathUG U hK θ :=
    (continuous_pathUG hK).comp (continuous_id.prodMk continuous_const)
  have hΓp : Continuous fun r => Γ (pathUG U hK r) := hΓ.comp hcont
  have hB : ∀ x, HasDerivAt (fun θ => Rqc.hs K * ∫ r in (0 : ℝ)..θ, Γ (pathUG U hK r))
      (Rqc.hs K * Γ (pathUG U hK x)) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hΓp.intervalIntegrable _ _)
      (hΓp.stronglyMeasurableAtFilter _ _) hΓp.continuousAt).const_mul _
  have h0 : pathUG U hK 0 = U := Subtype.ext (pathU_zero _ _)
  have := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun θ => |g (pathUG U hK θ) - g U|) (a := 0) (b := s)
    ((continuous_abs.comp ((hg.comp hcont).sub continuous_const)).continuousOn)
    (B := fun θ => Rqc.hs K * ∫ r in (0 : ℝ)..θ, Γ (pathUG U hK r))
    (B' := fun x => Rqc.hs K * Γ (pathUG U hK x))
    (by simp [h0])
    (fun x _ => (hB x).continuousAt.continuousWithinAt)
    (fun x _ => (hB x).hasDerivWithinAt)
    (fun x _ r hr => (ug_path_slope hug U hK x r hr).frequently)
  exact this ⟨hs, le_rfl⟩

end main

end Rqc.Poincare

end UGPath
