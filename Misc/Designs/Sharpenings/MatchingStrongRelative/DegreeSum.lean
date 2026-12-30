import Designs.Operational.Coherent.Doubling
import Designs.Strong.Relative.BurnIn
import Designs.Strong.Relative.DegreeDecay.Proof
import Misc.Designs.Sharpenings.MatchingStrongRelative.FourthMoment
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Proof
import RqcLean.Haar.DegreeFiltration

/-!
# Strong relative error from the decay on traceless operators, with the factor `q ^ (n j)`

A circuit consists of a part with the law `ν₂`, followed by a part with the law `ν₁`. Suppose `ν₁` is a weak `k`-design with
relative error `1`, and the average over `ν₂` contracts the traceless operators on `j` copies by `c j`. Then the circuit is
a strong `k`-design with relative error `∑_{j = 1}^k √C √(2 j!) q ^ (n j) c j`, where `C` is the constant in the comparison
of fourth and second moments. `isStrongRelativeDesign_of_isTraceless_bound` has `q ^ (4 n j)` in place of `q ^ (n j)`.

## Main results

* **`norm_integral_sq_le_of_isRelativeDesign`**: `|∫ v dν₁|² ≤ 2 j! q ^ (2 n j) ‖v‖²` for a function `v` of degree `j`.
* **`isStrongRelativeDesign_of_burnIn_of_traceless`**: the result above.
* `integral_matchingSchedule_add`: random matchings are such a circuit.

## Proof

Let `f = |ℓ|²` for a form `ℓ` in the entries of `U^{⊗p} ⊗ Ū^{⊗p'}` and `u_j` its part of exact degree `j`, as in
`RqcLean/Haar/DegreeFiltration.lean`. Then `∫ u_j dν = ∫ (R u_j) dν₁` with the average `R = avgR ν₂` over right
translations, `‖R u_j‖ ≤ c j ‖u_j‖` by `Rqc.norm_avgR_sq_le`, and `‖u_j‖ ≤ ‖f‖ = (E |ℓ|⁴)^(1/2) ≤ √C E |ℓ|²`.

For the first result write `v(U) = tr (Aᴴ (U^{⊗j} ⊗ Ū^{⊗j}))` with `A` in the span, so that `‖A‖² ≤ q ^ (2 n j) ‖v‖²`
(`exists_span_coef`). The squared norm of the average of `U^{⊗j} ⊗ Ū^{⊗j}` over `ν₁` is the mean of
`|tr (U Vᴴ)|^(2j)` for independent `U`, `V`, which is at most twice its Haar value `j!`.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign scheduleLaw)
open Rqc (HaarFun degreeHaar tpowRepι groupTwirl)
open Rqc.Weingarten (IsTraceless)

variable {n q k : ℕ}

/-! ## Averages of functions of bounded degree over a weak design -/

/-- The average of a form is the form at the average of `R(U)`. -/
theorem integral_secForm {p p' : ℕ} (ν : Measure (UG (Reg n q))) [IsFiniteMeasure ν]
    (z : PReg n q p p' × PReg n q p p' → ℂ) :
    ∫ U : UG (Reg n q), secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν =
      ∑ s, star (z s) * ∫ U : UG (Reg n q), parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 ∂ν := by
  have hint : ∀ s : PReg n q p p' × PReg n q p p', Integrable
      (fun U : UG (Reg n q) => star (z s) * parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2) ν := fun s =>
    Rqc.integrable_of_continuous _ (continuous_const.mul (continuous_parRep_apply p p' s.1 s.2 continuous_subtype_val))
  simp only [secForm]
  rw [integral_finsetSum _ fun s _ => hint s]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

/-- The squared norm of the average of `U^{⊗j} ⊗ Ū^{⊗j}` over a weak `k`-design with relative error `1`, `j ≤ k`. -/
theorem sum_norm_sq_integral_parRep_le (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} (hν : IsRelativeDesign ν k 1)
    {j : ℕ} (hj : j ≤ k) : ∑ s : PReg n q j j × PReg n q j j,
      ‖∫ U : UG (Reg n q), parRep j j (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 ∂ν‖ ^ 2 ≤ 2 * (j.factorial : ℝ) := by
  have := nonempty_reg (n := n) hq
  have hprob : IsProbabilityMeasure ν := hν.1
  obtain ⟨M, hM⟩ : ∃ M : PReg n q j j × PReg n q j j → ℂ, ∀ s, M s =
    ∫ U : UG (Reg n q), parRep j j (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 ∂ν := ⟨_, fun _ => rfl⟩
  have hL : ∀ z : PReg n q j j × PReg n q j j → ℂ,
      ∫ U : UG (Reg n q), secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν = ∑ s, star (z s) * M s := fun z => by
    simp only [hM]
    exact integral_secForm ν z
  -- the form at the average is bounded on every unitary
  have hB : ∀ U : UG (Reg n q), ‖secForm M (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ≤ 2 * (j.factorial : ℝ) := fun U => by
    have h1 : star (secForm M (U : Matrix (Reg n q) (Reg n q) ℂ)) = ∫ V : UG (Reg n q),
        secForm (sectorVec j j (U : Matrix (Reg n q) (Reg n q) ℂ)) (V : Matrix (Reg n q) (Reg n q) ℂ) ∂ν := by
      rw [hL, secForm, star_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_mul', star_star, mul_comm]
      rfl
    have h2 : ∀ V : UG (Reg n q),
        ‖secForm (sectorVec j j (U : Matrix (Reg n q) (Reg n q) ℂ)) (V : Matrix (Reg n q) (Reg n q) ℂ)‖ =
        ‖((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * (V : Matrix (Reg n q) (Reg n q) ℂ)).trace‖ ^ (2 * (j + 0)) := fun V => by
      change ‖secForm (fun s => parRep j j (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2) _‖ = _
      rw [secForm_matrix, ← parRep_conjTranspose, ← parRep_mul, norm_trace_parRep]
      congr 1
      omega
    have h3 : ∫ V : UG (Reg n q),
        ‖secForm (sectorVec j j (U : Matrix (Reg n q) (Reg n q) ℂ)) (V : Matrix (Reg n q) (Reg n q) ℂ)‖ ∂ν =
        formAvg ν (sectorVec j 0 (U : Matrix (Reg n q) (Reg n q) ℂ)) :=
      (integral_congr_ae (.of_forall h2)).trans (formAvg_sectorVec (p := j) (p' := 0) ν U).symm
    have h4 := (formAvg_bounds_of_isRelativeDesign hν hj (sectorVec j 0 (U : Matrix (Reg n q) (Reg n q) ℂ))).2
    have h5 : formAvg (haar (Reg n q)) (sectorVec j 0 (U : Matrix (Reg n q) (Reg n q) ℂ)) ≤ (j.factorial : ℝ) :=
      formAvg_haar_sectorVec_le (p := j) (p' := 0) U
    calc ‖secForm M (U : Matrix (Reg n q) (Reg n q) ℂ)‖
        = ‖star (secForm M (U : Matrix (Reg n q) (Reg n q) ℂ))‖ := (norm_star _).symm
      _ ≤ formAvg ν (sectorVec j 0 (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
          rw [h1, ← h3]
          exact norm_integral_le_integral_norm _
      _ ≤ _ := by linarith only [h4, h5]
  have h6 : ∫ U : UG (Reg n q), secForm M (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν = ((∑ s, ‖M s‖ ^ 2 : ℝ) : ℂ) := by
    rw [hL, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h7 : ‖∫ U : UG (Reg n q), secForm M (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν‖ ≤ 2 * (j.factorial : ℝ) :=
    (norm_integral_le_of_norm_le_const (.of_forall hB)).trans_eq (by rw [probReal_univ, mul_one])
  rw [h6, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h7
  simp only [hM] at h7
  exact h7

/-- A function in `degreeHaar` as a form. -/
theorem exists_secForm_of_mem_degreeHaar {j : ℕ} {v : HaarFun (Reg n q)} (hv : v ∈ degreeHaar (Reg n q) j) :
    ∃ z : PReg n q j j × PReg n q j j → ℂ, ∀ U : UG (Reg n q), v U = secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [degreeHaar] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  refine ⟨fun s => star (c s), fun U => ?_⟩
  rw [← hc, Rqc.HaarFun.sum_apply]
  change _ = ∑ s : PReg n q j j × PReg n q j j,
    star (star (c s)) * parRep j j (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_star]
  exact congrArg (c s * ·) (parRep_eq_mul (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2).symm

/-- **Averages of functions of bounded degree over a weak design.** -/
theorem norm_integral_sq_le_of_isRelativeDesign (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} (hν : IsRelativeDesign ν k 1)
    {j : ℕ} (hj : j ≤ k) {v : HaarFun (Reg n q)} (hv : v ∈ degreeHaar (Reg n q) j) :
    ‖∫ U, v U ∂ν‖ ^ 2 ≤ 2 * (j.factorial : ℝ) * (q : ℝ) ^ (2 * (n * j)) * ‖v‖ ^ 2 := by
  have hprob : IsProbabilityMeasure ν := hν.1
  obtain ⟨z, hz⟩ := exists_secForm_of_mem_degreeHaar hv
  obtain ⟨A, hA, hAz⟩ := exists_span_coef hq z
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  -- the coefficients
  have h1 : formAvg (haar (Reg n q)) z = ‖v‖ ^ 2 := by
    rw [formAvg_eq_norm_sq, Rqc.HaarFun.norm_sq_eq]
    exact integral_congr_ae (.of_forall fun U => congrArg (fun x : ℂ => ‖x‖ ^ 2) (hz U).symm)
  have h2 : ∑ s, ‖A s‖ ^ 2 ≤ ‖v‖ ^ 2 * (q : ℝ) ^ (n * (j + j)) := by
    have h3 : (∑ s, ‖A s‖ ^ 2) / (q : ℝ) ^ (n * (j + j)) ≤ formAvg (haar (Reg n q)) z := hAz
    rw [← h1]
    exact (div_le_iff₀ (pow_pos hq0 _)).1 h3
  -- the average of `R(U)`
  obtain ⟨M, hM⟩ : ∃ M : PReg n q j j × PReg n q j j → ℂ, ∀ s, M s =
    ∫ U : UG (Reg n q), parRep j j (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 ∂ν := ⟨_, fun _ => rfl⟩
  have h3 : ∑ s, ‖M s‖ ^ 2 ≤ 2 * (j.factorial : ℝ) := by
    simp only [hM]
    exact sum_norm_sq_integral_parRep_le hq hν hj
  have h4 : ∫ U, v U ∂ν = ∑ s, star (A s) * M s := by
    have h5 : ∫ U, v U ∂ν = ∫ U : UG (Reg n q), secForm A (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν :=
      integral_congr_ae (.of_forall fun U => (hz U).trans (hA U))
    rw [h5, integral_secForm]
    simp only [hM]
  have h5 : ‖∫ U, v U ∂ν‖ ≤ ∑ s, ‖A s‖ * ‖M s‖ := by
    rw [h4]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
    rw [norm_mul, norm_star]
  calc ‖∫ U, v U ∂ν‖ ^ 2 ≤ (∑ s, ‖A s‖ * ‖M s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    _ ≤ (∑ s, ‖A s‖ ^ 2) * ∑ s, ‖M s‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ‖v‖ ^ 2 * (q : ℝ) ^ (n * (j + j)) * (2 * (j.factorial : ℝ)) :=
        mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hq0.le _))
    _ = 2 * (j.factorial : ℝ) * (q : ℝ) ^ (2 * (n * j)) * ‖v‖ ^ 2 := by
        have h6 : n * (j + j) = 2 * (n * j) := by ring
        rw [h6]
        ring

/-! ## The parts of exact degree -/

/-- A function of degree `t` is the sum of a constant and of functions of exact degree `1, …, t` with norms at most its
norm. -/
theorem exists_degree_parts {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {t : ℕ} {f : HaarFun ι}
    (hf : f ∈ degreeHaar ι t) : ∃ (w : HaarFun ι) (u : ℕ → HaarFun ι), w ∈ degreeHaar ι 0 ∧
      (∀ j, u j ∈ degreeHaar ι (j + 1)) ∧ (∀ j, u j ∈ (degreeHaar ι j)ᗮ) ∧ (∀ j, ‖u j‖ ≤ ‖f‖) ∧
      f = w + ∑ j ∈ Finset.range t, u j := by
  let P : ℕ → HaarFun ι := fun j => (degreeHaar ι j).starProjection f
  let u : ℕ → HaarFun ι := fun j => P (j + 1) - P j
  have hPmem : ∀ j, P j ∈ degreeHaar ι j := fun j => Submodule.starProjection_apply_mem _ _
  have hPorth : ∀ j, f - P j ∈ (degreeHaar ι j)ᗮ := fun j => Submodule.sub_starProjection_mem_orthogonal _
  have hu : ∀ j, u j ∈ degreeHaar ι (j + 1) := fun j =>
    Submodule.sub_mem _ (hPmem _) (Rqc.degreeHaar_mono (Nat.le_succ j) (hPmem j))
  have hu' : ∀ j, u j ∈ (degreeHaar ι j)ᗮ := fun j => by
    have h : u j = (f - P j) - (f - P (j + 1)) := by
      simp only [u]
      abel
    rw [h]
    exact Submodule.sub_mem _ (hPorth j)
      (Submodule.orthogonal_le (Rqc.degreeHaar_mono (Nat.le_succ j)) (hPorth (j + 1)))
  have huf : ∀ j, ‖u j‖ ^ 2 ≤ ‖⟪u j, f⟫_ℂ‖ := fun j => by
    have h1 : f = (f - P (j + 1)) + u j + P j := by
      simp only [u]
      abel
    have h2 : ⟪u j, f - P (j + 1)⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 (hPorth (j + 1)) _ (hu j)
    have h3 : ⟪u j, P j⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1 (hu' j) _ (hPmem j)
    have h4 : ⟪u j, f⟫_ℂ = ⟪u j, u j⟫_ℂ := by
      conv_lhs => rw [h1]
      rw [inner_add_right, inner_add_right, h2, h3, zero_add, add_zero]
    rw [h4, inner_self_eq_norm_sq_to_K]
    simp
  refine ⟨P 0, u, hPmem 0, hu, hu', fun j => ?_, ?_⟩
  · rcases (norm_nonneg (u j)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg f
    · refine le_of_mul_le_mul_left ?_ h0
      calc ‖u j‖ * ‖u j‖ = ‖u j‖ ^ 2 := (sq _).symm
        _ ≤ ‖⟪u j, f⟫_ℂ‖ := huf j
        _ ≤ ‖u j‖ * ‖f‖ := norm_inner_le_norm _ _
  · have h1 : P t = f := Submodule.starProjection_eq_self_iff.2 hf
    rw [Finset.sum_range_sub P t, h1, add_sub_cancel]

/-- The error of the average of a function of degree `t` over the circuit. -/
theorem norm_integral_sub_haar_le (hq : 1 ≤ q) {ν ν₁ ν₂ : Measure (UG (Reg n q))}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν₂]
    (hsplit : ∀ u : HaarFun (Reg n q), ∫ g, u g ∂ν = ∫ g, ∫ h, u (g * h) ∂ν₂ ∂ν₁) (hν₁ : IsRelativeDesign ν₁ k 1)
    {c : ℕ → ℝ} (hc0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ c j)
    (hc : ∀ j, 1 ≤ j → j ≤ k → ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTraceless X →
      hsN (groupTwirl ν₂ (tpowRepι j (Reg n q)) X) ≤ c j ^ 2 * hsN X)
    {t : ℕ} (ht : t ≤ k) {f : HaarFun (Reg n q)} (hf : f ∈ degreeHaar (Reg n q) t) :
    ‖∫ g, f g ∂ν - ∫ g, f g ∂(Rqc.haarι (Reg n q))‖ ≤
      (∑ j ∈ Finset.Icc 1 t, √(2 * (j.factorial : ℝ)) * (q : ℝ) ^ (n * j) * c j) * ‖f‖ := by
  have := nonempty_reg (n := n) hq
  obtain ⟨w, u, hw, hu, hu', hun, hsum⟩ := exists_degree_parts hf
  have hdiff : Rqc.HaarFun.integralL ν f - Rqc.HaarFun.integralL (Rqc.haarι (Reg n q)) f =
      ∑ j ∈ Finset.range t, Rqc.HaarFun.integralL ν (u j) := by
    rw [hsum, map_add, map_add, map_sum, map_sum, Rqc.integral_eq_of_mem_degreeHaar_zero ν hw,
      Finset.sum_eq_zero fun j _ => Rqc.integral_eq_zero_of_mem_orthogonal (hu' j)]
    ring
  have hIcc : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 t, g j = ∑ j ∈ Finset.range t, g (j + 1) := fun g => by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 t 1]
    rfl
  change ‖Rqc.HaarFun.integralL ν f - Rqc.HaarFun.integralL (Rqc.haarι (Reg n q)) f‖ ≤ _
  rw [hdiff, Finset.sum_mul, hIcc]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjt : j + 1 ≤ t := Finset.mem_range.1 hj
  have hjk : j + 1 ≤ k := hjt.trans ht
  have hj1 : 1 ≤ j + 1 := Nat.le_add_left 1 j
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Rqc.HaarFun.integralL ν (u j) = ∫ g, Rqc.HaarFun.avgR ν₂ (u j) g ∂ν₁ := hsplit (u j)
  have h2 := norm_integral_sq_le_of_isRelativeDesign hq hν₁ hjk (Rqc.avgR_mem ν₂ (hu j))
  have h3 := Rqc.norm_avgR_sq_le ν₂ (hc (j + 1) hj1 hjk) (hu j) (hu' j)
  have h4 : ‖Rqc.HaarFun.avgR ν₂ (u j)‖ ^ 2 ≤ c (j + 1) ^ 2 * ‖f‖ ^ 2 :=
    h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hun j) 2) (sq_nonneg _))
  have h5 : (0 : ℝ) ≤ 2 * ((j + 1).factorial : ℝ) := by positivity
  have h6 : (0 : ℝ) ≤ 2 * ((j + 1).factorial : ℝ) * (q : ℝ) ^ (2 * (n * (j + 1))) := by positivity
  rw [h1]
  refine le_of_sq_le_sq ((h2.trans (mul_le_mul_of_nonneg_left h4 h6)).trans_eq ?_)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0.le _)) (hc0 _ hj1 hjk)) (norm_nonneg _))
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h5, ← pow_mul, Nat.mul_comm (n * (j + 1)) 2]
  ring

/-! ## The design -/


/-- **Strong relative error from the decay on traceless operators.** -/
theorem isStrongRelativeDesign_of_burnIn_of_traceless (hq : 1 ≤ q) {ν ν₁ ν₂ : Measure (UG (Reg n q))}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν₂]
    (hsplit : ∀ u : HaarFun (Reg n q), ∫ g, u g ∂ν = ∫ g, ∫ h, u (g * h) ∂ν₂ ∂ν₁) (hν₁ : IsRelativeDesign ν₁ k 1)
    {C : ℝ} (hC : ∀ p p' : ℕ, p + p' ≤ k → ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
        C * formAvg (haar (Reg n q)) z ^ 2)
    {c : ℕ → ℝ} (hc0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ c j)
    (hc : ∀ j, 1 ≤ j → j ≤ k → ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTraceless X →
      hsN (groupTwirl ν₂ (tpowRepι j (Reg n q)) X) ≤ c j ^ 2 * hsN X)
    {ε : ℝ} (hε : ∑ j ∈ Finset.Icc 1 k, √C * √(2 * (j.factorial : ℝ)) * (q : ℝ) ^ (n * j) * c j ≤ ε) :
    IsStrongRelativeDesign ν k ε := by
  refine isStrongRelativeDesign_of_measChoi fun p p' hp => ?_
  have hd : ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      |formAvg ν z - formAvg (haar (Reg n q)) z| ≤ ε * formAvg (haar (Reg n q)) z := by
    intro z
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = formAvg (haar (Reg n q)) z := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by
      rw [hm]
      exact integral_nonneg fun U => Complex.normSq_nonneg _
    -- `|ℓ|²` as a function of degree `p + p'`
    have hF : (fun U : Rqc.UGι (Reg n q) => (Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ)) ∈
        Rqc.degreeFun (Reg n q) (p + p') := by
      have h := Rqc.normSq_sum_mem_degreeFun (ι := Reg n q) (rfl : p + p' = p + p')
        (fun s : PReg n q p p' × PReg n q p p' => star (z s)) (fun s => s.1.1) (fun s => s.2.1) (fun s => s.1.2)
        (fun s => s.2.2)
      exact h
    rw [← Rqc.map_degreeHaar] at hF
    obtain ⟨f, hf, hfF⟩ := hF
    have hfF' : ∀ U : UG (Reg n q), f U = (Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ) :=
      fun U => congrFun hfF U
    have hint : ∀ μ : Measure (UG (Reg n q)), ∫ g, f g ∂μ = ((formAvg μ z : ℝ) : ℂ) := fun μ => by
      simp only [hfF']
      exact integral_complex_ofReal
    -- the norm of `|ℓ|²` is the root of the fourth moment
    have hfm : ‖f‖ ≤ √C * m := by
      have h1 : ‖f‖ ^ 2 ≤ C * m ^ 2 := by
        have h2 : ‖f‖ ^ 2 =
            ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) := by
          rw [Rqc.HaarFun.norm_sq_eq]
          refine integral_congr_ae (.of_forall fun U => ?_)
          change ‖f U‖ ^ 2 = ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4
          rw [hfF' U, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
          ring
        rw [h2, hm]
        exact hC p p' hp z
      calc ‖f‖ = √(‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
        _ ≤ √(C * m ^ 2) := Real.sqrt_le_sqrt h1
        _ = √C * m := by rw [Real.sqrt_mul' C (sq_nonneg m), Real.sqrt_sq hm0]
    have h3 := norm_integral_sub_haar_le hq hsplit hν₁ hc0 hc hp hf
    have h4 : |formAvg ν z - m| = ‖∫ g, f g ∂ν - ∫ g, f g ∂(Rqc.haarι (Reg n q))‖ := by
      have h5 : ∫ g, f g ∂(Rqc.haarι (Reg n q)) = ((m : ℝ) : ℂ) := by
        rw [hm]
        exact hint (haar (Reg n q))
      rw [hint ν, h5, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hS0 : ∀ j ∈ Finset.Icc 1 k, 0 ≤ √(2 * (j.factorial : ℝ)) * (q : ℝ) ^ (n * j) * c j := fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0 _)) (hc0 j h1 h2)
    rw [← hm, h4]
    calc _ ≤ (∑ j ∈ Finset.Icc 1 (p + p'), √(2 * (j.factorial : ℝ)) * (q : ℝ) ^ (n * j) * c j) * ‖f‖ := h3
      _ ≤ (∑ j ∈ Finset.Icc 1 k, √(2 * (j.factorial : ℝ)) * (q : ℝ) ^ (n * j) * c j) * (√C * m) := by
          refine mul_le_mul ?_ hfm (norm_nonneg f) (Finset.sum_nonneg hS0)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hp) fun j hj _ => hS0 j hj
      _ = (∑ j ∈ Finset.Icc 1 k, √C * √(2 * (j.factorial : ℝ)) * (q : ℝ) ^ (n * j) * c j) * m := by
          rw [← mul_assoc, Finset.sum_mul]
          refine congrArg (· * m) (Finset.sum_congr rfl fun j _ => ?_)
          ring
      _ ≤ ε * m := mul_le_mul_of_nonneg_right hε hm0
  have h1 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' ν)
    (measChoi_isHermitian p p' (haar (Reg n q))) 1 (1 - ε)
  have h2 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' (haar (Reg n q)))
    (measChoi_isHermitian p p' ν) (1 + ε) 1
  simp only [Complex.ofReal_one, one_smul, one_mul, re_form_measChoi] at h1 h2
  exact ⟨h1.2 fun z => by linarith only [(abs_le.1 (hd z)).1], h2.2 fun z => by linarith only [(abs_le.1 (hd z)).2]⟩

/-- `T₂ + T₁` random matchings are `T₂` of them followed by `T₁`. -/
theorem integral_matchingSchedule_add (T₁ T₂ : ℕ) (u : HaarFun (Reg n q)) :
    ∫ g, u g ∂scheduleLaw q (matchingSchedule n (T₂ + T₁)) =
      ∫ g, ∫ h, u (g * h) ∂scheduleLaw q (matchingSchedule n T₂) ∂scheduleLaw q (matchingSchedule n T₁) := by
  have hint : Integrable (fun x : UG (Reg n q) × UG (Reg n q) => u (x.1 * x.2))
      ((scheduleLaw q (matchingSchedule n T₁)).prod (scheduleLaw q (matchingSchedule n T₂))) :=
    Rqc.integrable_of_continuous _ (u.continuous.comp continuous_mul)
  rw [scheduleLaw_matchingSchedule_add, Measure.mconv]
  exact (integral_map measurable_mul.aemeasurable u.continuous.aestronglyMeasurable).trans (integral_prod _ hint)

end StrongKDesign.MatchingStrongRelative

end
