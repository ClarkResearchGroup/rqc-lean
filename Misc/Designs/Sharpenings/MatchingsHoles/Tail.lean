import Designs.LowerBounds.SharpTwoDesign.MatchingMoments
import Misc.Designs.Sharpenings.MatchingsHoles.Layer

/-!
# Empty sites after a layer of a random perfect matching

Let `u = 2/(q² + 1)`. In equilibrium a fraction `1/q²` of the sites is not in the support. Here: from a set with about
that many empty sites, a layer leaves more than slightly more empty sites only with exponentially small probability.
The number of pairs of a random perfect matching inside a set has the exponential moments of a sum of independent
variables with the same mean; this is Chebyshev's sum inequality, one site at a time.

## Main results

* `permAvg_pow_insideCount_le`: `E t^S ≤ exp ((t - 1) |V|²/(2n))` for the number `S` of pairs inside `V` and `t ≥ 1`.
* `permAvg_suppEx_tail_le`: exponential Markov bound for the number of empty sites after a layer.
* `permAvg_suppEx_tail_good`: from at most `(1 + y/2) n/q²` empty sites, a layer leaves more than `(1 + 2y/5) n/q²`
  with probability at most `exp (-9 n y²/(1600 q²))`.
* `permAvg_suppEx_card_sub_le`: the mean number of sites in which two nested supports differ grows at most by the factor
  `(2 - u) (n - |V|)/n`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Graphical StrongKDesign LayerGates PairCount SharpLower

variable {n q : ℕ}

/-- Chebyshev's sum inequality for the mean over permutations. -/
theorem permAvg_mul_le_of_antivary {f g : Equiv.Perm (Fin n) → ℝ} (h : Antivary f g) :
    permAvg n (fun σ => f σ * g σ) ≤ permAvg n f * permAvg n g := by
  have h1 := h.card_mul_sum_le_sum_mul_sum
  rw [Fintype.card_perm, Fintype.card_fin] at h1
  have h0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  unfold permAvg
  rw [inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div, div_mul_div_comm, div_le_div_iff₀ h0 (mul_pos h0 h0)]
  have h2 := mul_le_mul_of_nonneg_right h1 h0.le
  linarith only [h2]

/-- The number of pairs of the matching with both sites in `V`. -/
def insideCount (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i : Fin (n / 2) => ptA σ i ∈ V ∧ ptB σ i ∈ V).card

theorem insideCount_cast (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (insideCount V σ : ℝ) = ∑ i, pairIn V σ i := by
  unfold insideCount pairIn
  rw [sum_boole]

theorem permAvg_pow_insert_comm {V : Finset (Fin n)} {x x' : Fin n} (hx : x ∉ V) (hx' : x' ∉ V) (t : ℝ) :
    permAvg n (fun σ => t ^ insideCount (insert x V) σ) = permAvg n fun σ => t ^ insideCount (insert x' V) σ := by
  unfold permAvg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap x x')) _ _ fun σ => ?_
  have key : ∀ z, Equiv.swap x x' z ∈ insert x' V ↔ z ∈ insert x V := by
    intro z
    by_cases h1 : z = x
    · simp [h1]
    by_cases h2 : z = x'
    · subst h2
      rw [Equiv.swap_apply_right]
      simp only [mem_insert, hx, hx', or_false]
      exact eq_comm
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [h1, h2]
  unfold insideCount
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr (key _).symm (key _).symm

/-- Numbers for `permAvg_suppEx_tail_good`. -/
theorem good_step {b y : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 4) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    b / (1 + b) + 1 / (1 + b) * (b * (1 + y / 2)) ^ 2 + 3 / 20 * (b * y) ≤ b * (1 + 2 * y / 5) := by
  have h1 : 0 < 1 + b := by linarith only [hb0]
  have e : b / (1 + b) + 1 / (1 + b) * (b * (1 + y / 2)) ^ 2 = (b + (b * (1 + y / 2)) ^ 2) / (1 + b) := by ring
  rw [e, ← le_sub_iff_add_le, div_le_iff₀ h1]
  have h2 : 0 ≤ b * y * (1 / 4 - b * (3 / 4 + y / 4)) := by
    refine mul_nonneg (mul_nonneg hb0.le hy0) ?_
    nlinarith only [hb, hy1, hb0, hy0]
  linarith only [h2]

theorem good_var {b y : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 4) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    b * (1 + 2 * y / 5) + (b * (1 + y / 2)) ^ 2 ≤ 2 * b := by
  have h1 : (1 + y / 2) ^ 2 ≤ 9 / 4 := by nlinarith only [hy0, hy1]
  have h2 : b ^ 2 ≤ b * (1 / 4) := by nlinarith only [hb0, hb]
  have h3 : (b * (1 + y / 2)) ^ 2 ≤ b * (1 / 4) * (9 / 4) := by
    rw [mul_pow]
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  nlinarith only [h3, hb0, hy1]

theorem inv_yy_sub_one_le {u μ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hμ : 0 ≤ μ) :
    (1 + μ) ^ 2 / (1 + u * μ) - 1 ≤ (2 - u) * μ + μ ^ 2 := by
  have h1 : 0 < 1 + u * μ := by positivity
  rw [sub_le_iff_le_add, div_le_iff₀ h1]
  have h2 : 0 ≤ u * μ ^ 2 * (2 - u + μ) := by
    refine mul_nonneg (by positivity) (by linarith only [hu1, hμ])
  linarith only [h2]

theorem pt_ne (σ : Equiv.Perm (Fin n)) (i : Fin (n / 2)) : ptA σ i ≠ ptB σ i := by
  intro h
  have h1 := congrArg Fin.val (σ.injective h)
  change 2 * i.val = 2 * i.val + 1 at h1
  omega

/-- The number (`0` or `1`) of pairs that join `x` to a site of `V`. -/
def joins (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  (univ.filter fun i : Fin (n / 2) => (ptA σ i = x ∧ ptB σ i ∈ V) ∨ (ptB σ i = x ∧ ptA σ i ∈ V)).card

theorem joins_le_one (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (x : Fin n) : joins V σ x ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  have h1 : ∀ i : Fin (n / 2), i ∈ (univ.filter fun i : Fin (n / 2) => (ptA σ i = x ∧ ptB σ i ∈ V) ∨
      (ptB σ i = x ∧ ptA σ i ∈ V)) → i.val = (σ.symm x).val / 2 := by
    intro i hi
    rcases (mem_filter.1 hi).2 with ⟨h, -⟩ | ⟨h, -⟩
    · have h2 := congrArg Fin.val ((Equiv.eq_symm_apply σ).2 h)
      change 2 * i.val = _ at h2
      omega
    · have h2 := congrArg Fin.val ((Equiv.eq_symm_apply σ).2 h)
      change 2 * i.val + 1 = _ at h2
      omega
  exact Fin.ext ((h1 i hi).trans (h1 j hj).symm)

theorem insideCount_insert {V : Finset (Fin n)} {x : Fin n} (hx : x ∉ V) (σ : Equiv.Perm (Fin n)) :
    insideCount (insert x V) σ = insideCount V σ + joins V σ x := by
  unfold insideCount joins
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    have h1 := pt_ne σ i
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert]
    constructor
    · rintro ⟨h2 | h2, h3 | h3⟩
      · exact absurd (h2.trans h3.symm) h1
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h3, h2⟩)
      · exact Or.inl ⟨h2, h3⟩
    · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩)
      · exact ⟨Or.inr h2, Or.inr h3⟩
      · exact ⟨Or.inl h2, Or.inr h3⟩
      · exact ⟨Or.inr h3, Or.inl h2⟩
  · refine disjoint_filter.2 fun i _ h2 h3 => ?_
    rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact hx (h3 ▸ h2.1)
    · exact hx (h3 ▸ h2.2)

theorem card_eq_sum_pairs (hn : Even n) (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : (V.card : ℝ) =
    ∑ i : Fin (n / 2), ((if ptA σ i ∈ V then (1 : ℝ) else 0) + if ptB σ i ∈ V then (1 : ℝ) else 0) := by
  have h3 : ∑ x, (if σ x ∈ V then (1 : ℝ) else 0) = V.card :=
    (Equiv.sum_comp σ fun y => if y ∈ V then (1 : ℝ) else 0).trans (by simp)
  exact h3.symm.trans (sum_halves hn fun x => if σ x ∈ V then (1 : ℝ) else 0)

theorem sum_joins (hn : Even n) (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ∑ x ∈ Vᶜ, (joins V σ x : ℝ) = V.card - 2 * insideCount V σ := by
  have h1 : ∀ x ∈ Vᶜ, (joins V σ x : ℝ) = ∑ i : Fin (n / 2),
      ((if ptA σ i = x then (if ptB σ i ∈ V then (1 : ℝ) else 0) else 0) +
        if ptB σ i = x then (if ptA σ i ∈ V then (1 : ℝ) else 0) else 0) := by
    intro x _
    unfold joins
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    have h2 := pt_ne σ i
    by_cases ha : ptA σ i = x
    · have hb : ptB σ i ≠ x := fun h => h2 (ha.trans h.symm)
      simp [ha, hb]
    · simp [ha, ite_and]
  rw [sum_congr rfl h1, sum_comm, card_eq_sum_pairs hn V σ, insideCount_cast, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  unfold pairIn
  by_cases ha : ptA σ i ∈ V <;> by_cases hb : ptB σ i ∈ V <;> (simp [ha, hb]; try norm_num)

/-- Every pair meets `V` or lies outside `V`. -/
theorem meetCount_add_insideCount_compl (hn : Even n) (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    meetCount V (matchLayer σ) + insideCount Vᶜ σ = n / 2 := by
  have h1 := meetCount_eq hn σ V
  have h2 : (meetCount V (matchLayer σ) : ℝ) + insideCount Vᶜ σ = ((n / 2 : ℕ) : ℝ) := by
    rw [h1, insideCount_cast, card_eq_sum_pairs hn V σ, ← sum_sub_distrib, ← sum_add_distrib]
    have h3 : ∀ i : Fin (n / 2), ((if ptA σ i ∈ V then (1 : ℝ) else 0) + (if ptB σ i ∈ V then (1 : ℝ) else 0)) -
        pairIn V σ i + pairIn Vᶜ σ i = 1 := by
      intro i
      unfold pairIn
      by_cases ha : ptA σ i ∈ V <;> by_cases hb : ptB σ i ∈ V <;> simp [ha, hb]
    rw [sum_congr rfl fun i _ => h3 i]
    simp
  exact_mod_cast h2

theorem permAvg_insideCount (hn : Even n) (h2 : 2 ≤ n) (V : Finset (Fin n)) :
    permAvg n (fun σ => (insideCount V σ : ℝ)) = V.card * (V.card - 1) / (2 * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have h1 : (n : ℝ) ≠ 0 := by intro h; linarith only [hn', h]
  have h3 : (n : ℝ) - 1 ≠ 0 := by intro h; linarith only [hn', h]
  simp only [insideCount_cast]
  rw [permAvg_sum_pairIn, pairProb, show ((n / 2 : ℕ) : ℝ) = n / 2 by linarith only [two_mul_half hn]]
  field_simp

/-- One more site. -/
theorem permAvg_pow_insideCount_insert_le (hn : Even n) (h2 : 2 ≤ n) {V : Finset (Fin n)} {x : Fin n} (hx : x ∉ V)
    {t : ℝ} (ht : 1 ≤ t) : permAvg n (fun σ => t ^ insideCount (insert x V) σ) ≤
      permAvg n (fun σ => t ^ insideCount V σ) * (1 + (t - 1) * (V.card / ((n : ℝ) - 1))) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith only [this]
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hc : ((Vᶜ).card : ℝ) = n - V.card := by
    have := card_add_card_compl V
    rw [Fintype.card_fin] at this
    have h : (V.card : ℝ) + (Vᶜ).card = n := by exact_mod_cast this
    linarith only [h]
  have hpos : (0 : ℝ) < n - V.card := by
    rw [← hc]
    exact_mod_cast card_pos.2 ⟨x, mem_compl.2 hx⟩
  -- average over the new site
  have h3 : ((n : ℝ) - V.card) * permAvg n (fun σ => t ^ insideCount (insert x V) σ) =
      permAvg n fun σ => t ^ insideCount V σ * ((n - V.card) + (t - 1) * (V.card - 2 * insideCount V σ)) := by
    rw [← hc, ← nsmul_eq_mul, ← sum_const, sum_congr rfl fun x' hx' =>
      permAvg_pow_insert_comm hx (mem_compl.1 hx') t, ← permAvg_sum]
    congr 1
    funext σ
    rw [← sum_joins hn V σ, mul_sum, hc, ← hc, mul_add, mul_sum, mul_comm _ ((Vᶜ).card : ℝ), ← nsmul_eq_mul,
      ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun x' hx' => ?_
    rw [insideCount_insert (mem_compl.1 hx')]
    have h4 := joins_le_one V σ x'
    interval_cases joins V σ x'
    · simp
    · push_cast
      ring
  have h5 : Antivary (fun σ : Equiv.Perm (Fin n) => t ^ insideCount V σ)
      fun σ => ((n : ℝ) - V.card) + (t - 1) * (V.card - 2 * insideCount V σ) := by
    intro σ τ hστ
    refine pow_le_pow_right₀ ht (not_lt.1 fun h => hστ.not_ge ?_)
    have h6 : (insideCount V σ : ℝ) ≤ insideCount V τ := by exact_mod_cast h.le
    linarith only [mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 ht)]
  have h7 := permAvg_mul_le_of_antivary h5
  rw [← h3, permAvg_add, permAvg_const, permAvg_const_mul, permAvg_sub, permAvg_const, permAvg_const_mul,
    permAvg_insideCount hn h2] at h7
  have h8 : (n : ℝ) - V.card + (t - 1) * (V.card - 2 * (V.card * (V.card - 1) / (2 * ((n : ℝ) - 1)))) =
      (n - V.card) * (1 + (t - 1) * (V.card / ((n : ℝ) - 1))) := by
    field_simp
    ring
  rw [h8, mul_left_comm] at h7
  exact le_of_mul_le_mul_left h7 hpos

/-- **Exponential moments of the number of pairs inside `V`.** -/
theorem permAvg_pow_insideCount_le (hn : Even n) (h2 : 2 ≤ n) (V : Finset (Fin n)) {t : ℝ} (ht : 1 ≤ t) :
    permAvg n (fun σ => t ^ insideCount V σ) ≤ Real.exp ((t - 1) * ((V.card : ℝ) ^ 2 / (2 * n))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  have h1 : permAvg n (fun σ => t ^ insideCount V σ) ≤
      Real.exp ((t - 1) * (V.card * (V.card - 1) / (2 * ((n : ℝ) - 1)))) := by
    induction V using Finset.induction_on with
    | empty => simp [insideCount, permAvg_const]
    | insert x V hx ih =>
      refine (permAvg_pow_insideCount_insert_le hn h2 hx ht).trans ?_
      have h3 := Real.add_one_le_exp ((t - 1) * (V.card / ((n : ℝ) - 1)))
      have h4 : 0 ≤ (t - 1) * (V.card / ((n : ℝ) - 1)) := mul_nonneg (sub_nonneg.2 ht) (by positivity)
      refine (mul_le_mul ih ((add_comm 1 _).trans_le h3) (by linarith only [h4]) (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add, card_insert_of_notMem hx]
      congr 1
      push_cast
      field_simp
      ring
  refine h1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 ht)))
  have hv : (V.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
  rw [div_le_div_iff₀ (by linarith only [hn1]) (by linarith only [hn'])]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) V.card) (sub_nonneg.2 hv)
  linarith only [this]

theorem yy_inv {u μ : ℝ} (hμ : 0 ≤ μ) : yy u (1 / (1 + μ)) = (1 + u * μ) / (1 + μ) ^ 2 := by
  have h : 1 + μ ≠ 0 := by positivity
  unfold yy
  field_simp
  ring

/-- Exponential Markov bound for the number of empty sites after a layer. -/
theorem permAvg_suppEx_tail_le (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) (V : Finset (Fin n)) {x γ μ : ℝ}
    (hx : (n : ℝ) - V.card ≤ x * n) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) :
    permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => if γ * n < (n : ℝ) - (φ V).card then (1 : ℝ) else 0) ≤
      Real.exp (n * (-(μ * (γ - oneSiteProb q / 2 - (2 - oneSiteProb q) / 2 * x ^ 2)) +
        μ ^ 2 * (γ + x ^ 2) / 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hu0 := oneSiteProb_pos q
  have hu1 := oneSiteProb_le_one hq
  have hm : 0 < 1 + μ := by linarith only [hμ]
  have ha : 0 < 1 + oneSiteProb q * μ := by positivity
  have hL := Real.le_log_one_add_of_nonneg hμ
  have hL0 : 0 ≤ Real.log (1 + μ) := Real.log_nonneg (by linarith only [hμ])
  set t : ℝ := (1 + μ) ^ 2 / (1 + oneSiteProb q * μ) with ht
  have ht1 : 1 ≤ t := by
    rw [ht, one_le_div ha]
    nlinarith only [hμ, mul_le_mul_of_nonneg_right hu1 hμ, sq_nonneg μ]
  have hty : yy (oneSiteProb q) (1 / (1 + μ)) * t = 1 := by
    rw [yy_inv hμ, ht]
    field_simp
  have hyy : 0 ≤ yy (oneSiteProb q) (1 / (1 + μ)) := yy_nonneg hu0 hu1 (by positivity)
  -- one matching
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      suppEx q (matchLayer σ) (fun φ => if γ * n < (n : ℝ) - (φ V).card then (1 : ℝ) else 0) ≤
        Real.exp (-(Real.log (1 + μ) * (γ * n))) * (1 + oneSiteProb q * μ) ^ (n / 2) * t ^ insideCount Vᶜ σ := by
    intro σ
    have h3 : ∀ φ : Finset (Fin n) → Finset (Fin n), (if γ * n < (n : ℝ) - (φ V).card then (1 : ℝ) else 0) ≤
        Real.exp (-(Real.log (1 + μ) * (γ * n))) * (1 + μ) ^ n * ((1 / (1 + μ)) ^ (φ V).card * 1) := by
      intro φ
      have e : Real.exp (-(Real.log (1 + μ) * (γ * n))) * (1 + μ) ^ n * ((1 / (1 + μ)) ^ (φ V).card * 1) =
          Real.exp (Real.log (1 + μ) * ((n : ℝ) - (φ V).card - γ * n)) := by
        nth_rewrite 2 3 [← Real.exp_log hm]
        rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [e]
      split_ifs with h
      · exact Real.one_le_exp (mul_nonneg hL0 (by linarith only [h]))
      · exact Real.exp_nonneg _
    refine (suppEx_mono_nested (by omega) _ fun φ _ _ => h3 φ).trans (le_of_eq ?_)
    rw [suppEx_const_mul, suppEx_matchLayer_card hn q σ V fun w => (1 / (1 + μ)) ^ w * 1, sizeEx_pow, mul_one,
      mul_assoc, mul_assoc]
    congr 1
    change (1 + μ) ^ n * yy (oneSiteProb q) (1 / (1 + μ)) ^ meetCount V (matchLayer σ) = _
    have h4 := meetCount_add_insideCount_compl hn V σ
    have h5 : yy (oneSiteProb q) (1 / (1 + μ)) ^ meetCount V (matchLayer σ) =
        yy (oneSiteProb q) (1 / (1 + μ)) ^ (n / 2) * t ^ insideCount Vᶜ σ := by
      rw [← h4, pow_add, mul_assoc, ← mul_pow, hty, one_pow, mul_one]
    have h6 : (1 + μ) ^ n = ((1 + μ) ^ 2) ^ (n / 2) := by
      rw [← pow_mul, Nat.two_mul_div_two_of_even hn]
    rw [h5, h6, ← mul_assoc, ← mul_pow, yy_inv hμ]
    congr 2
    field_simp
  refine (permAvg_mono hpt).trans ?_
  rw [permAvg_const_mul]
  have h7 := permAvg_pow_insideCount_le hn h2 Vᶜ ht1
  have h8 : (1 + oneSiteProb q * μ) ^ (n / 2) ≤ Real.exp (n * (oneSiteProb q * μ / 2)) := by
    refine (pow_le_pow_left₀ ha.le ((add_comm 1 _).trans_le (Real.add_one_le_exp (oneSiteProb q * μ))) _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    linear_combination (oneSiteProb q * μ / 2) * two_mul_half hn
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h8 (Real.exp_nonneg _)) h7 ?_ (by positivity)).trans ?_
  · rw [← permAvg_const (n := n) 0]
    exact permAvg_mono fun σ => by positivity
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hc : ((Vᶜ).card : ℝ) = n - V.card := by
    have := card_add_card_compl V
    rw [Fintype.card_fin] at this
    have h : (V.card : ℝ) + (Vᶜ).card = n := by exact_mod_cast this
    linarith only [h]
  have hc0 : (0 : ℝ) ≤ (Vᶜ).card := Nat.cast_nonneg _
  have h9 : ((Vᶜ).card : ℝ) ^ 2 / (2 * n) ≤ n * x ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by linarith only [hn']) two_pos]
    have := pow_le_pow_left₀ hc0 (hc.trans_le hx) 2
    linarith only [this]
  have h10 := inv_yy_sub_one_le hu0.le hu1 hμ
  have h11 : (t - 1) * (((Vᶜ).card : ℝ) ^ 2 / (2 * n)) ≤ ((2 - oneSiteProb q) * μ + μ ^ 2) * (n * x ^ 2 / 2) :=
    mul_le_mul h10 h9 (by positivity) (add_nonneg (mul_nonneg (by linarith only [hu1]) hμ) (sq_nonneg μ))
  have h12 : μ - μ ^ 2 / 2 ≤ Real.log (1 + μ) := by
    refine le_trans ?_ hL
    rw [le_div_iff₀ (by linarith only [hμ])]
    nlinarith only [pow_nonneg hμ 3]
  have h13 := mul_le_mul_of_nonneg_right h12 (show 0 ≤ γ * n by positivity)
  linarith only [h11, h13]

/-- **The mean number of differences of two nested supports.** -/
theorem permAvg_suppEx_card_sub_le (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {V W : Finset (Fin n)} (h : V ⊆ W) :
    permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => ((φ W).card : ℝ) - (φ V).card) ≤
      (2 - oneSiteProb q) * (((n : ℝ) - V.card) / n) * ((W.card : ℝ) - V.card) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  have hm : 0 ≤ 2 - oneSiteProb q := by linarith only [oneSiteProb_le_one hq]
  have h1 : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => ((φ W).card : ℝ) - (φ V).card) =
      (2 - oneSiteProb q) * ((W.card - insideCount W σ) - (V.card - insideCount V σ)) := by
    intro σ
    rw [suppEx_sub, suppEx_matchLayer_card hn q σ W fun w => (w : ℝ), suppEx_matchLayer_card hn q σ V fun w => (w : ℝ),
      sizeEx_cast, sizeEx_cast, meetCount_eq hn, meetCount_eq hn, insideCount_cast, insideCount_cast]
    ring
  simp only [h1]
  rw [permAvg_const_mul, permAvg_sub, permAvg_sub, permAvg_sub, permAvg_const, permAvg_const, permAvg_insideCount hn h2,
    permAvg_insideCount hn h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rcases h.eq_or_ssubset with rfl | hlt
  · simp
  have h3 : (V.card : ℝ) + 1 ≤ W.card := by exact_mod_cast card_lt_card hlt
  have h4 : (W.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ W).trans_eq (Fintype.card_fin n)
  have h5 : (W.card - W.card * (W.card - 1) / (2 * ((n : ℝ) - 1))) -
      (V.card - V.card * (V.card - 1) / (2 * ((n : ℝ) - 1))) =
      (2 * n - W.card - V.card - 1) / (2 * ((n : ℝ) - 1)) * (W.card - V.card) := by
    field_simp
    ring
  rw [h5]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith only [h3])
  rw [div_le_div_iff₀ (by linarith only [hn1]) (by linarith only [hn'])]
  have h6 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  nlinarith only [h3, h4, h6, hn', mul_nonneg h6 hn1.le,
    mul_nonneg (sub_nonneg.2 h3) (by linarith only [hn'] : (0 : ℝ) ≤ n)]

/-- **Few empty sites stay few.** -/
theorem permAvg_suppEx_tail_good (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {V : Finset (Fin n)} {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hV : (n : ℝ) - V.card ≤ (1 + y / 2) / (q : ℝ) ^ 2 * n) :
    permAvg n (fun σ => suppEx q (matchLayer σ) fun φ =>
      if (1 + 2 * y / 5) / (q : ℝ) ^ 2 * n < (n : ℝ) - (φ V).card then (1 : ℝ) else 0) ≤
      Real.exp (-(9 * n * y ^ 2 / (1600 * (q : ℝ) ^ 2))) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 / 4 := by
    rw [hb]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hq'])
  have e : ∀ c : ℝ, c / (q : ℝ) ^ 2 = b * c := fun c => by rw [hb]; ring
  have hu : oneSiteProb q / 2 = b / (1 + b) := by
    unfold oneSiteProb
    rw [hb]
    field_simp
  have hm : (2 - oneSiteProb q) / 2 = 1 / (1 + b) := by
    have h1 : 1 + b ≠ 0 := by positivity
    have h3 : (2 - oneSiteProb q) / 2 = 1 - b / (1 + b) := by linarith only [hu]
    rw [h3]
    field_simp
    ring
  rw [e] at hV ⊢
  refine (permAvg_suppEx_tail_le hq hn h2 V hV (by positivity) (show 0 ≤ 3 * y / 40 by positivity)).trans ?_
  refine Real.exp_le_exp.2 ?_
  rw [hu, hm]
  have h1 := good_step hb0 hb1 hy0 hy1
  have h3 := good_var hb0 hb1 hy0 hy1
  have h4 := mul_le_mul_of_nonneg_left (show 3 / 20 * (b * y) ≤ b * (1 + 2 * y / 5) - b / (1 + b) -
    1 / (1 + b) * (b * (1 + y / 2)) ^ 2 by linarith only [h1]) (show 0 ≤ 3 * y / 40 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (3 * y / 40) ^ 2 / 2 by positivity)
  have h6 : -(9 * n * y ^ 2 / (1600 * (q : ℝ) ^ 2)) = n * (-(9 / 1600) * (b * y ^ 2)) := by
    rw [hb]
    field_simp
  rw [h6]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  linarith only [h4, h5]

end StrongDesign

end
