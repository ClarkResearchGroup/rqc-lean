import Mathlib.Probability.Moments.SubGaussian

/-!
# Products of Bernoulli laws: moments, Chernoff bounds, and a greedy packing

Finite tools for tests built from `{0,1}`-valued statistics.

* `bernoulli_mgf_le`: Hoeffding's lemma for one Bernoulli variable, `1 − p + p eᵗ ≤ exp(t p + t²/8)` for
  `p ∈ [0, 1]` (from Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`).
* `bernW c β = ∏ᵢ (cᵢ if βᵢ else 1 − cᵢ)`: the weight of `β : ι → Bool` under the product of Bernoulli laws with
  means `c`.
* `sum_mul_eq_of_moments`: a weight `P` on a finite set `Ω` and `{0,1}`-valued statistics `Bᵢ` whose mixed moments
  are `E_P ∏_{i ∈ T} Bᵢ = a ∏_{i ∈ T} cᵢ + b` for every `T` give every function of `B` the expectation
  `a · E_{bernW c} f + b · f(1, …, 1)`. The moments determine the law.
* `bernW_upper_tail`, `bernW_lower_tail`: Hoeffding bounds `exp(−2 m δ²)` for the sum of the coordinates of `β`
  over a set `S` of size `m`, at distance `m δ` above (below) a bound `m p` on the means.
* `exists_large_indep`: a reflexive symmetric relation on a finite set `V` in which every vertex has at most `Δ`
  related vertices in `V` has a pairwise unrelated subset `I` with `|V| ≤ Δ |I|` (greedy choice).
-/

open Finset Real

noncomputable section

namespace Rqc

/-! ## Hoeffding's lemma for a Bernoulli variable -/

/-- **Hoeffding's lemma, Bernoulli form.** For `p ∈ [0, 1]` and real `t`, `1 − p + p eᵗ ≤ exp(t p + t²/8)`. -/
theorem bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    1 - p + p * exp t ≤ exp (t * p + t ^ 2 / 8) := by
  set μ : MeasureTheory.Measure Bool := ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false +
    ENNReal.ofReal p • MeasureTheory.Measure.dirac true with hμdef
  have hμ : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    simp only [hμdef, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]
    simp
  set X : Bool → ℝ := fun b => if b then 1 else 0
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 - p) * f false + p * f true := by
    intro f
    rw [hμdef, MeasureTheory.integral_add_measure
      (MeasureTheory.Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
      (MeasureTheory.Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
      MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, MeasureTheory.integral_dirac,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]
  have hX : ∫ b, X b ∂μ = p := by rw [hint]; simp [X]
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    (Measurable.aemeasurable (measurable_from_top))
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [X])
  have hm := h.mgf_le t
  rw [ProbabilityTheory.mgf, hint, hX] at hm
  simp only [X, Bool.false_eq_true, ite_false, ite_true] at hm
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    simp; norm_num
  rw [hc] at hm
  have hexp : exp (t * (0 - p)) = exp (-(t * p)) := by ring_nf
  have hexp1 : exp (t * (1 - p)) = exp t * exp (-(t * p)) := by rw [← exp_add]; ring_nf
  rw [hexp, hexp1] at hm
  have hpos : 0 < exp (-(t * p)) := exp_pos _
  have key : (1 - p + p * exp t) * exp (-(t * p)) ≤ exp (1 / 4 * t ^ 2 / 2) := by
    calc (1 - p + p * exp t) * exp (-(t * p)) = (1 - p) * exp (-(t * p)) + p * (exp t * exp (-(t * p))) := by
          ring
      _ ≤ _ := hm
  have : exp (t * p + t ^ 2 / 8) = exp (1 / 4 * t ^ 2 / 2) * exp (t * p) := by
    rw [← exp_add]; ring_nf
  rw [this]
  have hinv : exp (-(t * p)) * exp (t * p) = 1 := by rw [← exp_add]; simp
  calc 1 - p + p * exp t = (1 - p + p * exp t) * exp (-(t * p)) * exp (t * p) := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ exp (1 / 4 * t ^ 2 / 2) * exp (t * p) := by gcongr

/-! ## Products of Bernoulli laws -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `1` for `true`, `0` for `false`. -/
def ind01 (b : Bool) : ℝ := if b then 1 else 0

/-- The weight of `β` under the product of Bernoulli laws with means `c`. -/
def bernW (c : ι → ℝ) (β : ι → Bool) : ℝ := ∏ i, if β i then c i else 1 - c i

omit [DecidableEq ι] in
theorem bernW_nonneg {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (β : ι → Bool) : 0 ≤ bernW c β :=
  Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact (hc i).1
    · linarith [(hc i).2]

/-- `∑_β bernW c β ∏ᵢ g i (βᵢ) = ∏ᵢ ((1 − cᵢ) g i false + cᵢ g i true)`. -/
theorem sum_bernW_mul_prod (c : ι → ℝ) (g : ι → Bool → ℝ) :
    ∑ β : ι → Bool, bernW c β * ∏ i, g i (β i) = ∏ i, ((1 - c i) * g i false + c i * g i true) := by
  set F : ι → Bool → ℝ := fun i b => (if b then c i else 1 - c i) * g i b with hF
  calc ∑ β : ι → Bool, bernW c β * ∏ i, g i (β i) = ∑ β : ι → Bool, ∏ i, F i (β i) :=
        Finset.sum_congr rfl fun β _ => by rw [bernW, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b, F i b := (Fintype.prod_sum F).symm
    _ = _ := Finset.prod_congr rfl fun i _ => by
        rw [Fintype.sum_bool]
        simp only [hF, ite_true, Bool.false_eq_true, ite_false]
        ring

theorem sum_bernW (c : ι → ℝ) : ∑ β : ι → Bool, bernW c β = 1 := by
  have h := sum_bernW_mul_prod c (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, sub_add_cancel] at h
  simpa using h

/-- `∑_β bernW c β · exp(∑ᵢ λᵢ [βᵢ]) = ∏ᵢ (1 − cᵢ + cᵢ e^{λᵢ})`. -/
theorem sum_bernW_exp (c lam : ι → ℝ) :
    ∑ β : ι → Bool, bernW c β * exp (∑ i, lam i * ind01 (β i)) = ∏ i, (1 - c i + c i * exp (lam i)) := by
  have h := sum_bernW_mul_prod c (fun i b => exp (lam i * ind01 b))
  simp only [ind01, Bool.false_eq_true, ite_false, mul_zero, exp_zero, mul_one, ite_true] at h
  rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [exp_sum]
  rfl

/-! ## Moments determine the law -/

omit [DecidableEq ι] in
/-- The indicator `[β = γ]` as a product of affine functions of the coordinates of `γ`. -/
theorem ite_eq_prod (β γ : ι → Bool) :
    (if γ = β then (1 : ℝ) else 0) =
      ∏ i, ((if β i then 1 else -1) * ind01 (γ i) + (if β i then 0 else 1)) := by
  by_cases h : γ = β
  · subst h
    simp only [ite_true]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    cases γ i <;> simp [ind01]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, γ i ≠ β i := Function.ne_iff.mp h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    revert hi
    cases γ i <;> cases β i <;> simp [ind01]

/-- **Moments determine the law.** Let `P` be a weight on a finite set `Ω` and `B ω : ι → Bool` a family of
`{0,1}` statistics with `∑_ω P ω ∏_{i ∈ T} [B ω i] = a ∏_{i ∈ T} cᵢ + b` for every `T`. Then every function `f` of
`B` has `∑_ω P ω f (B ω) = a ∑_β f β · bernW c β + b f (1, …, 1)`. -/
theorem sum_mul_eq_of_moments {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (B : Ω → ι → Bool) (c : ι → ℝ) (a b : ℝ)
    (h : ∀ T : Finset ι, ∑ ω, P ω * ∏ i ∈ T, ind01 (B ω i) = a * ∏ i ∈ T, c i + b)
    (f : (ι → Bool) → ℝ) :
    ∑ ω, P ω * f (B ω) = a * ∑ β, f β * bernW c β + b * f (fun _ => true) := by
  -- the probability of each value `β`
  have hδ : ∀ β : ι → Bool, ∑ ω, P ω * (if B ω = β then (1 : ℝ) else 0) =
      a * bernW c β + b * (if (fun _ => true) = β then 1 else 0) := by
    intro β
    set u : ι → ℝ := fun i => if β i then 0 else 1
    set v : ι → ℝ := fun i => if β i then 1 else -1
    have hexp : ∀ γ : ι → Bool, (if γ = β then (1 : ℝ) else 0) =
        ∑ T ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ T, v i * ind01 (γ i)) * ∏ i ∈ Finset.univ \ T, u i := by
      intro γ
      rw [ite_eq_prod, Finset.prod_add]
    rw [Finset.sum_congr rfl fun ω _ => by rw [hexp (B ω)]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hT : ∀ T ∈ (Finset.univ : Finset ι).powerset,
        ∑ ω, P ω * ((∏ i ∈ T, v i * ind01 (B ω i)) * ∏ i ∈ Finset.univ \ T, u i) =
          (∏ i ∈ T, v i) * (∏ i ∈ Finset.univ \ T, u i) * (a * ∏ i ∈ T, c i + b) := by
      intro T _
      rw [← h T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl hT]
    have e1 : ∑ T ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ T, v i) * (∏ i ∈ Finset.univ \ T, u i) *
        (a * ∏ i ∈ T, c i + b) =
        a * ∑ T ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ T, v i * c i) * ∏ i ∈ Finset.univ \ T, u i +
        b * ∑ T ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ T, v i) * ∏ i ∈ Finset.univ \ T, u i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    have q1 : ∑ T ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ T, v i * c i) * ∏ i ∈ Finset.univ \ T, u i =
        bernW c β := by
      rw [← Finset.prod_add]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [u, v]
      split_ifs <;> ring
    have q2 : ∑ T ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ T, v i) * ∏ i ∈ Finset.univ \ T, u i =
        if (fun _ => true) = β then 1 else 0 := by
      rw [← Finset.prod_add]
      split_ifs with hβ
      · refine Finset.prod_eq_one fun i _ => ?_
        have : β i = true := by rw [← hβ]
        simp [u, v, this]
      · obtain ⟨i, hi⟩ : ∃ i, true ≠ β i := Function.ne_iff.mp hβ
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have : β i = false := by cases h : β i <;> simp_all
        simp [u, v, this]
    rw [e1, q1, q2]
  have hf : ∀ ω, f (B ω) = ∑ β, f β * (if B ω = β then (1 : ℝ) else 0) := by
    intro ω
    rw [Finset.sum_eq_single (B ω)]
    · simp
    · intro β _ hβ
      simp [Ne.symm hβ]
    · simp
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ β : ι → Bool, ∑ ω, P ω * (f β * if B ω = β then (1 : ℝ) else 0) =
      f β * (a * bernW c β + b * (if (fun _ => true) = β then 1 else 0)) := by
    intro β
    rw [← hδ β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  simp_rw [this]
  have e2 : ∀ β : ι → Bool, f β * (a * bernW c β + b * (if (fun _ => true) = β then 1 else 0)) =
      a * (f β * bernW c β) + b * (if (fun _ => true) = β then f β else 0) := by
    intro β; split_ifs <;> ring
  simp_rw [e2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
  simp

/-! ## Hoeffding bounds for products of Bernoulli laws -/

/-- `∏ᵢ (1 − cᵢ + cᵢ e^{λᵢ})` with `λᵢ = s` on `S` and `0` off `S` is the product over `S`. -/
theorem prod_exp_ite (c : ι → ℝ) (S : Finset ι) (s : ℝ) :
    ∏ i, (1 - c i + c i * exp (if i ∈ S then s else 0)) = ∏ i ∈ S, (1 - c i + c i * exp s) := by
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [hi]

/-- `∑ᵢ λᵢ [βᵢ]` with `λᵢ = s` on `S` and `0` off `S`. -/
theorem sum_ite_mul_ind (S : Finset ι) (s : ℝ) (β : ι → Bool) :
    ∑ i, (if i ∈ S then s else 0) * ind01 (β i) = s * ∑ i ∈ S, ind01 (β i) := by
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-- **Upper tail.** If the means on `S` (of size `m`) are at most `p ∈ [0, 1]`, the sum over `S` reaches
`m (p + δ)` with probability at most `exp(−2 m δ²)`. -/
theorem bernW_upper_tail {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (S : Finset ι) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hcp : ∀ i ∈ S, c i ≤ p) (hδ : 0 ≤ δ) :
    ∑ β, bernW c β * (if (S.card : ℝ) * (p + δ) ≤ ∑ i ∈ S, ind01 (β i) then 1 else 0) ≤
      exp (-(2 * S.card * δ ^ 2)) := by
  set m : ℝ := (S.card : ℝ) with hm
  set t : ℝ := 4 * δ with ht
  have ht0 : 0 ≤ t := by positivity
  have hpt : ∀ β : ι → Bool, (if m * (p + δ) ≤ ∑ i ∈ S, ind01 (β i) then (1 : ℝ) else 0) ≤
      exp (-(t * (m * (p + δ)))) * exp (∑ i, (if i ∈ S then t else 0) * ind01 (β i)) := by
    intro β
    rw [sum_ite_mul_ind, ← exp_add]
    split_ifs with h
    · exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  have hfac : ∀ i ∈ S, 1 - c i + c i * exp t ≤ exp (t * p + t ^ 2 / 8) := by
    intro i hi
    have he : 1 ≤ exp t := one_le_exp ht0
    calc 1 - c i + c i * exp t = 1 + c i * (exp t - 1) := by ring
      _ ≤ 1 + p * (exp t - 1) := by have := hcp i hi; nlinarith
      _ = 1 - p + p * exp t := by ring
      _ ≤ _ := bernoulli_mgf_le hp0 hp1 t
  calc _ ≤ ∑ β, bernW c β * (exp (-(t * (m * (p + δ)))) *
          exp (∑ i, (if i ∈ S then t else 0) * ind01 (β i))) :=
        Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hpt β) (bernW_nonneg hc β)
    _ = exp (-(t * (m * (p + δ)))) * ∏ i ∈ S, (1 - c i + c i * exp t) := by
        rw [← prod_exp_ite, ← sum_bernW_exp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
    _ ≤ exp (-(t * (m * (p + δ)))) * ∏ _i ∈ S, exp (t * p + t ^ 2 / 8) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) hfac) (exp_pos _).le
        have := (hc i).2
        have : 0 ≤ c i * exp t := mul_nonneg (hc i).1 (exp_pos _).le
        linarith
    _ = exp (-(2 * m * δ ^ 2)) := by
        rw [← exp_sum, Finset.sum_const, nsmul_eq_mul, ← exp_add, ht]
        congr 1
        ring

/-- **Lower tail.** If the means on `S` (of size `m`) are at least `p ∈ [0, 1]`, the sum over `S` stays below
`m (p − δ)` with probability at most `exp(−2 m δ²)`. -/
theorem bernW_lower_tail {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (S : Finset ι) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hcp : ∀ i ∈ S, p ≤ c i) (hδ : 0 ≤ δ) :
    ∑ β, bernW c β * (if ∑ i ∈ S, ind01 (β i) < (S.card : ℝ) * (p - δ) then 1 else 0) ≤
      exp (-(2 * S.card * δ ^ 2)) := by
  set m : ℝ := (S.card : ℝ) with hm
  set t : ℝ := 4 * δ with ht
  have ht0 : 0 ≤ t := by positivity
  have hpt : ∀ β : ι → Bool, (if ∑ i ∈ S, ind01 (β i) < m * (p - δ) then (1 : ℝ) else 0) ≤
      exp (t * (m * (p - δ))) * exp (∑ i, (if i ∈ S then -t else 0) * ind01 (β i)) := by
    intro β
    rw [sum_ite_mul_ind, ← exp_add]
    split_ifs with h
    · exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  have hfac : ∀ i ∈ S, 1 - c i + c i * exp (-t) ≤ exp (-t * p + (-t) ^ 2 / 8) := by
    intro i hi
    have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    calc 1 - c i + c i * exp (-t) = 1 - c i * (1 - exp (-t)) := by ring
      _ ≤ 1 - p * (1 - exp (-t)) := by have := hcp i hi; nlinarith
      _ = 1 - p + p * exp (-t) := by ring
      _ ≤ _ := bernoulli_mgf_le hp0 hp1 (-t)
  calc _ ≤ ∑ β, bernW c β * (exp (t * (m * (p - δ))) *
          exp (∑ i, (if i ∈ S then -t else 0) * ind01 (β i))) :=
        Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hpt β) (bernW_nonneg hc β)
    _ = exp (t * (m * (p - δ))) * ∏ i ∈ S, (1 - c i + c i * exp (-t)) := by
        rw [← prod_exp_ite, ← sum_bernW_exp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
    _ ≤ exp (t * (m * (p - δ))) * ∏ _i ∈ S, exp (-t * p + (-t) ^ 2 / 8) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) hfac) (exp_pos _).le
        have := (hc i).2
        have : 0 ≤ c i * exp (-t) := mul_nonneg (hc i).1 (exp_pos _).le
        linarith
    _ = exp (-(2 * m * δ ^ 2)) := by
        rw [← exp_sum, Finset.sum_const, nsmul_eq_mul, ← exp_add, ht]
        congr 1
        ring

/-! ## Greedy packing -/

/-- **Greedy packing.** A reflexive symmetric relation on a finite set `V` in which every vertex is related to at
most `Δ` vertices of `V` has a pairwise unrelated subset `I ⊆ V` with `|V| ≤ Δ |I|`. -/
theorem exists_large_indep {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ v, R v v) (hsymm : ∀ v w, R v w → R w v) (Δ : ℕ) (V : Finset α)
    (hdeg : ∀ v ∈ V, (V.filter (R v)).card ≤ Δ) :
    ∃ I ⊆ V, V.card ≤ Δ * I.card ∧ ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ¬ R v w := by
  induction V using Finset.strongInduction with
  | H V ih =>
  rcases V.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exact ⟨∅, by simp [h]⟩
  set V' := V.filter (fun w => ¬ R v w) with hV'def
  have hV' : V' ⊂ V := Finset.filter_ssubset.mpr ⟨v, hv, by simpa using hrefl v⟩
  have hdeg' : ∀ w ∈ V', (V'.filter (R w)).card ≤ Δ := fun w hw =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      (hdeg w (Finset.mem_of_mem_filter _ hw))
  obtain ⟨I', hI'V, hcard, hpair⟩ := ih V' hV' hdeg'
  have hvI' : v ∉ I' := fun h => (Finset.mem_filter.mp (hI'V h)).2 (hrefl v)
  refine ⟨insert v I', Finset.insert_subset hv (hI'V.trans (Finset.filter_subset _ _)), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hvI']
    have hsplit : (V.filter (R v)).card + V'.card = V.card :=
      Finset.card_filter_add_card_filter_not _
    have := hdeg v hv
    rw [mul_add, mul_one]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha]; exact (Finset.mem_filter.mp (hI'V hb)).2
    · rw [hb]; exact fun h => (Finset.mem_filter.mp (hI'V ha)).2 (hsymm _ _ h)
    · exact hpair a ha b hb hab

end Rqc
