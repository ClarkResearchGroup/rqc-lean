import Mathlib
import Misc.NewEigenvalues.Xi.Statement

/-!
# The realignment variable `ξ` and its moments: proofs

Proves `RealignLocal`, `XiLocalInvariant`, `XiAbsLe`, `XiFromTauSum`, `XiMomentsOfTau`,
`XiHaarMoments`, `XiEigenForm`, `TauLawMoment`, `Beta22Moment` of `Xi/Statement.lean`.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace NewEigenvalues

theorem realignLocal : RealignLocal := by
  intro U u₁ u₂ v₁ v₂
  ext ⟨a, c⟩ ⟨b, d⟩
  simp [realign, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  ring

theorem xiEigenForm : XiEigenForm := by
  intro k
  have h1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  ring

theorem tauLawMoment : TauLawMoment := by
  intro m
  have h : ∀ τ : ℝ, τ ^ m * (3 / 4 * (1 - τ ^ 2)) = 3 / 4 * τ ^ m - 3 / 4 * τ ^ (m + 2) := by
    intro τ; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow, integral_pow]
  split_ifs with he
  · have : (-1 : ℝ) ^ (m + 1) = -1 := by rw [he.add_one.neg_one_pow]
    have h3 : (-1 : ℝ) ^ (m + 2 + 1) = -1 := by
      rw [pow_succ, pow_succ, this]; ring
    rw [this, h3]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    have : ((m : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · rw [Nat.not_even_iff_odd] at he
    have : (-1 : ℝ) ^ (m + 1) = 1 := by rw [he.add_one.neg_one_pow]
    have h3 : (-1 : ℝ) ^ (m + 2 + 1) = 1 := by
      rw [pow_succ, pow_succ, this]; ring
    rw [this, h3]; simp

theorem beta22Moment : Beta22Moment := by
  intro j
  have h : ∀ x : ℝ, x ^ j * (6 * x * (1 - x)) = 6 * x ^ (j + 1) - 6 * x ^ (j + 2) := by
    intro x; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_pow, integral_pow]
  have : ((j : ℝ) + 2) ≠ 0 := by positivity
  have : ((j : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem integral_one_add_pow (n : ℕ) :
    ∫ τ in (-1 : ℝ)..1, (1 + τ) ^ n = 2 ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ n), integral_pow]
  norm_num

private theorem integral_one_add_pow_weight (j : ℕ) :
    ∫ τ in (-1 : ℝ)..1, (1 + τ) ^ j * (3 / 4 * (1 - τ ^ 2)) =
      6 * 2 ^ j / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
  have h : ∀ τ : ℝ, (1 + τ) ^ j * (3 / 4 * (1 - τ ^ 2)) =
      3 / 2 * (1 + τ) ^ (j + 1) - 3 / 4 * (1 + τ) ^ (j + 2) := by
    intro τ; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_one_add_pow, integral_one_add_pow]
  have : ((j : ℝ) + 2) ≠ 0 := by positivity
  have : ((j : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The binomial sum over all `m ≤ j`, with the odd terms written as `0`. -/
private theorem sum_range_tau (j : ℕ) :
    (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) *
        (if Even m then 3 / (((m : ℝ) + 1) * ((m : ℝ) + 3)) else 0)) / 2 ^ j =
      6 / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
  have h1 : ∀ τ : ℝ, (1 + τ) ^ j * (3 / 4 * (1 - τ ^ 2)) =
      ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * (τ ^ m * (3 / 4 * (1 - τ ^ 2))) := by
    intro τ
    rw [add_comm 1 τ, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [one_pow, mul_one]; ring
  have h2 := integral_one_add_pow_weight j
  simp_rw [h1] at h2
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    by apply Continuous.intervalIntegrable; fun_prop)] at h2
  simp_rw [intervalIntegral.integral_const_mul, tauLawMoment _] at h2
  rw [h2]
  have : (2 : ℝ) ^ j ≠ 0 := by positivity
  have : ((j : ℝ) + 2) ≠ 0 := by positivity
  have : ((j : ℝ) + 3) ≠ 0 := by positivity
  field_simp

private theorem sum_range_tau_C (j : ℕ) :
    (∑ m ∈ Finset.range (j + 1), (j.choose m : ℂ) *
        (if Even m then 3 / (((m : ℂ) + 1) * ((m : ℂ) + 3)) else 0)) / 2 ^ j =
      6 / (((j : ℂ) + 2) * ((j : ℂ) + 3)) := by
  have := congrArg (fun x : ℝ => (x : ℂ)) (sum_range_tau j)
  simpa [apply_ite, Complex.ofReal_sum] using this

theorem xiFromTauSum : XiFromTauSum := by
  intro j
  rw [← sum_range_tau j]
  congr 1
  have hsub : (Finset.range (j / 2 + 1)).image (fun i => 2 * i) =
      (Finset.range (j + 1)).filter Even := by
    ext m
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, even_two_mul i⟩
    · rintro ⟨hm, i, hi⟩
      exact ⟨i, by omega, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1)) Even]
  have hodd : ∑ m ∈ (Finset.range (j + 1)).filter (fun m => ¬ Even m), (j.choose m : ℝ) *
      (if Even m then 3 / (((m : ℝ) + 1) * ((m : ℝ) + 3)) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [Finset.mem_filter] at hm; simp [hm.2]
  rw [hodd, add_zero, ← hsub, Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [even_two_mul, ↓reduceIte]
  push_cast
  ring


/-- Moments of `f` from moments of `τ = 2f - 1`, for a bounded measurable `f`. -/
private theorem moments_of_tau {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (f : Ω → ℂ) (hf : Measurable f) (hb : ∀ᵐ ω ∂ν, ‖f ω‖ ≤ 1)
    (K : ℕ)
    (h : ∀ m ≤ 2 * K, ∫ ω, (2 * f ω - 1) ^ m ∂ν =
        if Even m then (3 / (((m : ℂ) + 1) * ((m : ℂ) + 3))) else 0) :
    ∀ j ≤ 2 * K, ∫ ω, f ω ^ j ∂ν = 6 / (((j : ℂ) + 2) * ((j : ℂ) + 3)) := by
  intro j hj
  have hint : ∀ m : ℕ, Integrable (fun ω => (2 * f ω - 1) ^ m) ν := by
    intro m
    refine Integrable.of_bound (by fun_prop) (3 ^ m) ?_
    filter_upwards [hb] with ω hω
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
    calc ‖2 * f ω - 1‖ ≤ ‖2 * f ω‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 := by
        rw [norm_mul]; simp; linarith
  have h1 : ∀ ω, f ω ^ j = (∑ m ∈ Finset.range (j + 1),
      (j.choose m : ℂ) * (2 * f ω - 1) ^ m) / 2 ^ j := by
    intro ω
    have key : ∀ τ : ℂ, ((τ + 1) / 2) ^ j =
        (∑ m ∈ Finset.range (j + 1), (j.choose m : ℂ) * τ ^ m) / 2 ^ j := by
      intro τ
      rw [div_pow, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [one_pow, mul_one]; ring
    have := key (2 * f ω - 1)
    rwa [show (2 * f ω - 1 + 1) / 2 = f ω by ring] at this
  simp_rw [h1]
  rw [integral_div, integral_finsetSum _ (fun m _ => (hint m).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl (fun m hm => by
    rw [h m (by have := Finset.mem_range.mp hm; omega)])]
  exact sum_range_tau_C j

theorem xiMomentsOfTau : XiMomentsOfTau := by
  intro μ _ K hb h
  exact moments_of_tau μ id measurable_id hb K h

private theorem norm_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hc : Fintype.card ι = 4) (R : Matrix ι ι ℂ) (htr : (Rᴴ * R).trace = 4) :
    ‖R.det‖ ≤ 1 := by
  have hA : (Rᴴ * R).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self R
  have hH := hA.isHermitian
  have hdet' : ‖R.det‖ ^ 2 = ∏ i, hH.eigenvalues i := by
    have h := hH.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul'] at h
    apply Complex.ofReal_injective
    simpa using h
  have htr' : ∑ i, hH.eigenvalues i = 4 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    apply Complex.ofReal_injective
    simpa using h.symm
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg
  have hcard : (Finset.univ : Finset ι).card = 4 := by rw [Finset.card_univ, hc]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset ι)
    (fun _ => (1 / 4 : ℝ)) hH.eigenvalues (fun _ _ => by norm_num)
    (by simp [hcard]) (fun i _ => hnn i)
  rw [← Finset.mul_sum, htr'] at hamgm
  rw [Real.finsetProd_rpow _ _ (fun i _ => hnn i)] at hamgm
  rw [← hdet'] at hamgm
  have h2 : (‖R.det‖ ^ 2) ^ (1 / 4 : ℝ) ≤ 1 := by linarith
  by_contra hcon
  push Not at hcon
  have : 1 < (‖R.det‖ ^ 2) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow (by nlinarith only [hcon]) (by norm_num)
  linarith

private theorem trace_realign (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((realign U)ᴴ * realign U).trace = (Uᴴ * U).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, realign,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem xiAbsLe : XiAbsLe := by
  intro U hU
  have hU' : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.mp hU)
    exact this
  have hdU : ‖U.det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have htr : ((realign U)ᴴ * realign U).trace = 4 := by
    rw [trace_realign, hU']; simp
  have := norm_det_le_one (by simp) (realign U) htr
  unfold xi
  rw [norm_div, hdU, div_one]
  exact this

private theorem realign_smul (c : ℂ) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    realign (c • U) = c • realign U := rfl

theorem xiLocalInvariant : XiLocalInvariant := by
  intro U u₁ u₂ v₁ v₂ c h1 h2 h3 h4 hc
  unfold xi
  rw [realign_smul, realignLocal, det_smul, det_smul, det_mul, det_mul, det_mul, det_mul,
    det_kronecker, det_kronecker, det_kronecker, det_kronecker, det_transpose, det_transpose]
  simp only [Fintype.card_fin]
  have : c ^ Fintype.card (Fin 2 × Fin 2) ≠ 0 := pow_ne_zero _ hc
  by_cases hU : U.det = 0
  · simp [hU]
  · simp only [Fintype.card_prod, Fintype.card_fin] at this ⊢
    field_simp

private theorem measurable_xi_coe :
    Measurable (fun U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ =>
      xi (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
  have hent : ∀ i j : Fin 2 × Fin 2, Measurable (fun U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ =>
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) i j) := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  unfold xi
  simp only [Matrix.det_apply, realign, Units.smul_def, zsmul_eq_mul]
  refine Measurable.div ?_ ?_
  all_goals
    refine Finset.measurable_sum _ fun σ _ => Measurable.const_mul ?_ _
    refine Finset.measurable_prod _ fun i _ => hent _ _

theorem xiHaarMoments : XiHaarMoments := by
  intro ν _ K h
  exact moments_of_tau ν _ measurable_xi_coe
    (Filter.Eventually.of_forall fun U => xiAbsLe _ U.2) K h

end NewEigenvalues
