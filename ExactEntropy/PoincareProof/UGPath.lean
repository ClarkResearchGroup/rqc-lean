import ExactEntropy.PoincareProof.Path
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper gradients along one-parameter unitary paths (P2b)

If `Γ` is an upper gradient of `g` for the chordal HS distance (the clause of
`Variance.PoincareU`), then along `θ ↦ U exp(iθK)`:
`|g (pathUG U hK s) − g U| ≤ hs K * ∫₀ˢ Γ (pathUG U hK r) dr` for `s ≥ 0`.
-/

open Matrix Set Filter Topology

namespace PoincareProof

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem hs_real_smul (c : ℝ) (M : 𝕄) : Variance.hs (c • M) = |c| * Variance.hs M := by
  unfold Variance.hs Walk.frobSq
  have : ∑ i, ∑ j, ‖(c • M) i j‖ ^ 2 = c ^ 2 * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem continuous_hs : Continuous (Variance.hs : 𝕄 → ℝ) := by
  unfold Variance.hs Walk.frobSq
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))).pow 2

theorem hs_pathU_mul_IK {U K : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (hK : K.IsHermitian)
    (θ : ℝ) : Variance.hs (pathU U K θ * (Complex.I • K)) = Variance.hs K := by
  have hQ : pathU U K θ ∈ unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ hU (exp_smul_I_mem_unitary hK θ)
  unfold Variance.hs
  rw [Variance.frobSq_mul_left hQ]
  congr 1
  unfold Walk.frobSq
  simp [Matrix.smul_apply]

section main

open scoped Matrix.Norms.Operator

variable {g Γ : HaarTwirl.UG d → ℝ}

/-- Right Dini bound: `liminf_{z↓x} slope ≤ hs K · Γ(path x)` for `|φ(·) − φ 0|`. -/
theorem ug_path_slope (hug : ∀ u : HaarTwirl.UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Variance.hs ((v : 𝕄) - (u : 𝕄)))
    (U : HaarTwirl.UG d) {K : 𝕄} (hK : K.IsHermitian) (x r : ℝ)
    (hr : Variance.hs K * Γ (pathUG U hK x) < r) :
    ∀ᶠ z in 𝓝[>] x, slope (fun θ => |g (pathUG U hK θ) - g U|) x z < r := by
  set k := Variance.hs K with hk
  have hk0 : 0 ≤ k := Variance.hs_nonneg _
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
      (γ + δ) * Variance.hs (pathU (U : 𝕄) K z - pathU (U : 𝕄) K x) :=
    (hcont.tendsto x).eventually (hug _ δ hδ0)
  -- slope of the path tends to the derivative, whose `hs` is `k`
  have hder := (hasDerivAt_pathU (U : 𝕄) K x).tendsto_slope
  have hq : Tendsto (fun z => Variance.hs (slope (pathU (U : 𝕄) K) x z)) (𝓝[≠] x)
      (𝓝 k) := by
    have := (continuous_hs.tendsto _).comp hder
    rwa [hs_pathU_mul_IK U.2 hK] at this
  have hq' : Tendsto (fun z => Variance.hs (slope (pathU (U : 𝕄) K) x z)) (𝓝[>] x) (𝓝 k) :=
    hq.mono_left (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  have h2 : ∀ᶠ z in 𝓝[>] x, (γ + δ) * Variance.hs (slope (pathU (U : 𝕄) K) x z) < r :=
    ((continuous_const.mul continuous_id).tendsto k |>.comp hq').eventually
      (gt_mem_nhds hδk)
  filter_upwards [nhdsWithin_le_nhds h1, h2, self_mem_nhdsWithin] with z hz1 hz2 hz3
  have hzx : 0 < z - x := sub_pos.mpr hz3
  have hsl : Variance.hs (pathU (U : 𝕄) K z - pathU (U : 𝕄) K x) =
      (z - x) * Variance.hs (slope (pathU (U : 𝕄) K) x z) := by
    rw [slope_def_module, hs_real_smul, abs_inv, abs_of_pos hzx, ← mul_assoc,
      mul_inv_cancel₀ hzx.ne', one_mul]
  rw [slope_def_field, div_lt_iff₀ hzx]
  have h3 : |g (pathUG U hK z) - g U| - |g (pathUG U hK x) - g U| ≤
      |g (pathUG U hK z) - g (pathUG U hK x)| := by
    have := abs_sub_abs_le_abs_sub (g (pathUG U hK z) - g U) (g (pathUG U hK x) - g U)
    simpa using this
  calc _ ≤ _ := h3
    _ ≤ _ := hz1
    _ = (z - x) * ((γ + δ) * Variance.hs (slope (pathU (U : 𝕄) K) x z)) := by
        rw [hsl]; ring
    _ < (z - x) * r := mul_lt_mul_of_pos_left hz2 hzx
    _ = r * (z - x) := mul_comm _ _

theorem ug_path (hg : Continuous g) (hΓ : Continuous Γ)
    (hug : ∀ u : HaarTwirl.UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Variance.hs ((v : 𝕄) - (u : 𝕄)))
    (U : HaarTwirl.UG d) (K : 𝕄) (hK : K.IsHermitian) (s : ℝ) (hs : 0 ≤ s) :
    |g (pathUG U hK s) - g U| ≤
      Variance.hs K * ∫ r in (0 : ℝ)..s, Γ (pathUG U hK r) := by
  have hcont : Continuous fun θ : ℝ => pathUG U hK θ :=
    (continuous_pathUG hK).comp (continuous_id.prodMk continuous_const)
  have hΓp : Continuous fun r => Γ (pathUG U hK r) := hΓ.comp hcont
  have hB : ∀ x, HasDerivAt (fun θ => Variance.hs K * ∫ r in (0 : ℝ)..θ, Γ (pathUG U hK r))
      (Variance.hs K * Γ (pathUG U hK x)) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hΓp.intervalIntegrable _ _)
      (hΓp.stronglyMeasurableAtFilter _ _) hΓp.continuousAt).const_mul _
  have h0 : pathUG U hK 0 = U := Subtype.ext (pathU_zero _ _)
  have := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun θ => |g (pathUG U hK θ) - g U|) (a := 0) (b := s)
    ((continuous_abs.comp ((hg.comp hcont).sub continuous_const)).continuousOn)
    (B := fun θ => Variance.hs K * ∫ r in (0 : ℝ)..θ, Γ (pathUG U hK r))
    (B' := fun x => Variance.hs K * Γ (pathUG U hK x))
    (by simp [h0])
    (fun x _ => (hB x).continuousAt.continuousWithinAt)
    (fun x _ => (hB x).hasDerivWithinAt)
    (fun x _ r hr => (ug_path_slope hug U hK x r hr).frequently)
  exact this ⟨hs, le_rfl⟩

end main

end PoincareProof

#print axioms PoincareProof.ug_path
