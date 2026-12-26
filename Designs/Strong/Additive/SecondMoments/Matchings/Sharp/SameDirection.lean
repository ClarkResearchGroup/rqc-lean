import Designs.Strong.Additive.SecondMoments.Matchings.RandomMatchings
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.Interface
import Designs.Strong.Additive.SecondMoments.Matchings.TwoQuery
import Designs.TwoCopies.Criteria.SameKernel
import Designs.TwoCopies.Criteria.SameValue

/-!
# Random perfect matchings, two queries in the same direction

By `RandomSchedule.advantage_same_le` the advantage is at most the mean of `sameVal`, the expected number of classes minus
one of a random partition of the sites, with `θ = 2q/(q² + 1)`. One layer multiplies this number by at most
`ρ = matchingRate q`, and it starts at `n - 1`.

For one layer, follow a class `A` of `a` sites (`oneClassVal`). If `m` pairs of the matching have exactly one site in `A`,
its value is at most `1/2 + θ^m/2 - [m = a] (θ/2)^m`, which is at most `1 - (1 - ρ) m/a` because `a - m` is even. The mean
of `m/a` is at least `1 - a/n`.

## Main results

* `oneClassVal_disjoint_le`: the value of a class after a list of disjoint gates.
* `mean_sameVal_matchingBlock_le`: one layer contracts `sameVal` by the factor `ρ`.
* **`matchingSameDirection : MatchingSameDirection`**: the advantage is at most `(n - 1) ρ^T`.
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n q : ℕ}

/-! ## Disjoint gates -/

theorem card_of_isConflict {A : Finset (Fin n)} {e : Edge n} (h : IsConflict A e) :
    ((A.erase e.1.1).erase e.1.2).card + 1 = A.card ∧ (insert e.1.1 (insert e.1.2 A)).card = A.card + 1 := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · constructor
    · rw [erase_eq_of_notMem fun h => hv (mem_of_mem_erase h), card_erase_add_one hu]
    · rw [insert_eq_of_mem (mem_insert_of_mem hu), card_insert_of_notMem hv]
  · constructor
    · rw [erase_eq_of_notMem hu, card_erase_add_one hv]
    · rw [insert_eq_of_mem hv, card_insert_of_notMem hu]

/-- **Disjoint gates.** Let `m` of the gates have exactly one site in `A`. The value of `A` is at most `1/2 + th^m/2`, and
less by `(th/2)^m` if every site of `A` is on such a gate. -/
theorem oneClassVal_disjoint_le {th : ℝ} (h0 : 0 ≤ th) (S : List (Edge n)) (hS : S.Pairwise GDisj)
    (A : Finset (Fin n)) :
    cnt A S ≤ A.card ∧
      oneClassVal th S A ≤ 1 / 2 + th ^ cnt A S / 2 - if cnt A S = A.card then (th / 2) ^ cnt A S else 0 := by
  induction S generalizing A with
  | nil =>
    have hz : cnt A ([] : List (Edge n)) = 0 := by simp [cnt]
    rw [hz]
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [oneClassVal, pow_zero]
    by_cases hA : A = ∅
    · have hc : 0 = A.card := by rw [hA, card_empty]
      rw [ite_eq_left hA, ite_eq_left hc]
      norm_num
    · have hc : ¬ 0 = A.card := fun h => hA (card_eq_zero.1 h.symm)
      rw [ite_eq_right hA, ite_eq_right hc]
      norm_num
  | cons e S ih =>
    obtain ⟨he, hS'⟩ := List.pairwise_cons.1 hS
    by_cases hc : IsConflict A e
    · obtain ⟨c1, c2⟩ := cnt_step he A
      obtain ⟨k1, k2⟩ := card_of_isConflict hc
      obtain ⟨i1, i2⟩ := ih hS' ((A.erase e.1.1).erase e.1.2)
      obtain ⟨-, j2⟩ := ih hS' (insert e.1.1 (insert e.1.2 A))
      rw [c2] at i1 i2
      rw [c1] at j2
      have hj : ¬ cnt A S = (insert e.1.1 (insert e.1.2 A)).card := by omega
      rw [ite_eq_right hj, sub_zero] at j2
      rw [cnt_cons_pos S hc, oneClassVal_cons_pos S hc]
      refine ⟨by omega, ?_⟩
      have m := mul_le_mul_of_nonneg_left (add_le_add i2 j2) h0
      by_cases hm : cnt A S = ((A.erase e.1.1).erase e.1.2).card
      · have hm' : cnt A S + 1 = A.card := by omega
        rw [ite_eq_left hm] at m
        rw [ite_eq_left hm']
        linear_combination m / 2
      · have hm' : ¬ cnt A S + 1 = A.card := by omega
        rw [ite_eq_right hm] at m
        rw [ite_eq_right hm']
        linear_combination m / 2
    · rw [cnt_cons_neg S hc, oneClassVal_cons_neg S hc]
      exact ih hS' A

/-! ## The rate -/

/-- The bound of `oneClassVal_disjoint_le` is at most `1 - (1/2 - d) m/a`, for `d ≥ x²/3` and `a - m` even. -/
theorem layer_scalar {x d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 4 / 5) (hd : x ^ 2 / 3 ≤ d) (hd1 : d ≤ 1 / 2) {a m k : ℕ}
    (ha : 1 ≤ a) (hk : m + 2 * k = a) :
    1 / 2 + x ^ m / 2 - (if m = a then (x / 2) ^ m else 0) ≤ 1 - (1 / 2 - d) * ((m : ℝ) / a) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hx2 : x ^ 2 ≤ 16 / 25 := by nlinarith only [hx0, hx1]
  have hx2' : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : x ^ 3 ≤ 4 / 5 * x ^ 2 := by nlinarith only [mul_nonneg hx2' (sub_nonneg.2 hx1)]
  -- the right side decreases in `m/a`
  have key : ∀ s t : ℕ, 0 < t → m * t ≤ s * a →
      1 / 2 + x ^ m / 2 - (if m = a then (x / 2) ^ m else 0) ≤ 1 - (1 / 2 - d) * ((s : ℝ) / t) →
      1 / 2 + x ^ m / 2 - (if m = a then (x / 2) ^ m else 0) ≤ 1 - (1 / 2 - d) * ((m : ℝ) / a) := by
    intro s t ht h h'
    have h1 : (m : ℝ) / a ≤ (s : ℝ) / t :=
      (div_le_div_iff₀ ha0 (by exact_mod_cast ht)).2 (by exact_mod_cast h)
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hd1)
    linarith only [h', h2]
  obtain rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h : m = 0 ∨ (m = 1 ∧ a = 1) ∨
      (m = 1 ∧ 3 ≤ a) ∨ (m = 2 ∧ a = 2) ∨ (m = 2 ∧ 4 ≤ a) ∨ (m = 3 ∧ a = 3) ∨ (m = 3 ∧ 5 ≤ a) ∨ 4 ≤ m := by omega
  · have hne : ¬ 0 = a := by omega
    refine key 0 1 one_pos (by omega) ?_
    rw [ite_eq_right hne]
    norm_num
  · refine key 1 1 one_pos (by omega) ?_
    rw [ite_eq_left h.symm]
    push_cast
    nlinarith only [hd, hx2']
  · have hne : ¬ 1 = a := by omega
    refine key 1 3 (by norm_num) (by omega) ?_
    rw [ite_eq_right hne]
    push_cast
    nlinarith only [hd, hx1, sq_nonneg (4 / 5 - x)]
  · refine key 1 1 one_pos (by omega) ?_
    rw [ite_eq_left h.symm]
    push_cast
    nlinarith only [hd, hx2']
  · have hne : ¬ 2 = a := by omega
    refine key 1 2 (by norm_num) (by omega) ?_
    rw [ite_eq_right hne]
    push_cast
    nlinarith only [hd, hx2]
  · refine key 1 1 one_pos (by omega) ?_
    rw [ite_eq_left h.symm]
    push_cast
    nlinarith only [hd, hx2', hx3]
  · have hne : ¬ 3 = a := by omega
    refine key 3 5 (by norm_num) (by omega) ?_
    rw [ite_eq_right hne]
    push_cast
    nlinarith only [hd, hx2, hx3]
  · refine key 1 1 one_pos (by omega) ?_
    have h1 : 0 ≤ if m = a then (x / 2) ^ m else 0 := by
      split_ifs
      · exact pow_nonneg (div_nonneg hx0 zero_le_two) m
      · exact le_rfl
    have h2 : x ^ m ≤ x ^ 4 := pow_le_pow_of_le_one hx0 (hx1.trans (by norm_num)) h
    have h3 : x ^ 4 ≤ 16 / 25 * x ^ 2 := by nlinarith only [mul_nonneg hx2' (sub_nonneg.2 hx2)]
    push_cast
    linarith only [h1, h2, h3, hd, hx2']

/-- The numbers `θ = 2q/(q² + 1)` and `ρ = matchingRate q`. -/
theorem matchingRate_facts (hq : 2 ≤ q) :
    0 ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ∧ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 4 / 5 ∧
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2 / 3 ≤ matchingRate q - 1 / 2 ∧ matchingRate q ≤ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hD : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have e : (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2 =
      2 * (2 / ((q : ℝ) ^ 2 + 1)) - (2 / ((q : ℝ) ^ 2 + 1)) ^ 2 := by
    field_simp
    ring
  have h1 : 2 / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hq'])
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_nonneg (sub_nonneg.2 hq') (by linarith only [hq'] : (0 : ℝ) ≤ 4 * q - 2)]
  · rw [e]
    unfold matchingRate
    generalize 2 / ((q : ℝ) ^ 2 + 1) = u
    linarith only [sq_nonneg u]
  · unfold matchingRate
    generalize 2 / ((q : ℝ) ^ 2 + 1) = u at h1 ⊢
    linarith only [sq_nonneg u, h1]

/-! ## One layer -/

/-- A class of `a` sites of which `m` are matched to sites outside. -/
theorem oneClassVal_matchLayer_le (hq : 2 ≤ q) (hn : Even n) (σ : Equiv.Perm (Fin n)) {A : Finset (Fin n)}
    (hA : A.Nonempty) : oneClassVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) (matchLayer σ) A ≤
      1 - (1 - matchingRate q) * ((cnt A (matchLayer σ) : ℝ) / A.card) := by
  obtain ⟨h0, h1, h2, h3⟩ := matchingRate_facts hq
  obtain ⟨k, hk⟩ := exists_cnt_matchLayer_add hn σ A
  have h := layer_scalar h0 h1 h2 (by linarith only [h3]) (card_pos.2 hA) hk
  have e : 1 / 2 - (matchingRate q - 1 / 2) = 1 - matchingRate q := by ring
  rw [e] at h
  exact (oneClassVal_disjoint_le h0 (matchLayer σ) (matchLayer_pairwise σ) A).2.trans h

/-- The mean value of a class after one layer. -/
theorem mean_oneClassVal_matchingBlock_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {A : Finset (Fin n)}
    (hA : A.Nonempty) :
    (matchingBlock n).mean (fun S => oneClassVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) S A) ≤
      matchingRate q + (1 - matchingRate q) * ((A.card : ℝ) / n) := by
  obtain ⟨-, -, -, hρ⟩ := matchingRate_facts hq
  set r := 1 - matchingRate q with hr
  have hr0 : 0 ≤ r := sub_nonneg.2 hρ
  have ha : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hF : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set C : ℝ := ∑ σ : Equiv.Perm (Fin n), (cnt A (matchLayer σ) : ℝ) with hC
  have h1 : (matchingBlock n).mean (fun S => oneClassVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) S A) ≤
      ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * (1 - r * ((cnt A (matchLayer σ) : ℝ) / A.card)) := by
    change ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) *
      oneClassVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) (matchLayer σ) A ≤ _
    exact sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (oneClassVal_matchLayer_le hq hn σ hA) (one_div_pos.2 hF).le
  have h2 : ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * (1 - r * ((cnt A (matchLayer σ) : ℝ) / A.card)) =
      1 - r * (C / (n.factorial * A.card)) := by
    calc _ = ∑ σ : Equiv.Perm (Fin n),
          (1 / (n.factorial : ℝ) - r / (n.factorial * A.card) * (cnt A (matchLayer σ) : ℝ)) :=
          sum_congr rfl fun σ _ => by ring
      _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, ← hC, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_one_div_cancel hF.ne']
          ring
  -- the mean number of pairs with exactly one site in `A`
  have h3 : 1 - (A.card : ℝ) / n ≤ C / (n.factorial * A.card) := by
    have h := sum_wallCost_matchLayer_ge A hn2
    simp only [wallCost_matchLayer] at h
    have hle : A.card ≤ n := (card_le_univ A).trans_eq (Fintype.card_fin n)
    have h' : (A.card : ℝ) * ((n : ℝ) - A.card) * n.factorial ≤ n * C := by
      rw [← Nat.cast_sub hle, hC]
      exact_mod_cast h
    have e : 1 - (A.card : ℝ) / n = ((n : ℝ) - A.card) / n := by rw [sub_div, div_self hn0.ne']
    rw [e, div_le_div_iff₀ hn0 (mul_pos hF ha)]
    linear_combination h'
  have h4 := mul_le_mul_of_nonneg_left h3 hr0
  have e : matchingRate q = 1 - r := by rw [hr]; ring
  rw [e]
  refine (h1.trans_eq h2).trans ?_
  linarith only [h4]

/-- **One layer** contracts the expected number of classes minus one by the factor `ρ`. -/
theorem mean_sameVal_matchingBlock_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) (t : Setoid (Fin n)) :
    (matchingBlock n).mean (fun S => sameVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) S t) ≤
      matchingRate q * ((numClasses t : ℝ) - 1) := by
  obtain ⟨h0, h1, -, -⟩ := matchingRate_facts hq
  exact mean_sameVal_le_of_oneClassVal (by omega) h0 (h1.trans (by norm_num))
    (fun A hA => mean_oneClassVal_matchingBlock_le hq hn hn2 hA) t

/-! ## `T` layers -/

theorem matchAvg_sameVal_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) (T : ℕ) :
    matchAvg n T (fun S => sameVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) S ⊥) ≤ ((n : ℝ) - 1) * matchingRate q ^ T := by
  obtain ⟨h0, h1, h2, -⟩ := matchingRate_facts hq
  have hρ : 0 ≤ matchingRate q := by linarith only [h2, sq_nonneg (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))]
  have h := mean_concat_replicate_sameVal_le h0 (h1.trans (by norm_num)) hρ (matchingBlock n)
    (mean_sameVal_matchingBlock_le hq hn hn2) T ⊥
  rw [mean_concat_matchingBlock, numClasses_bot, Fintype.card_fin] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Random perfect matchings, two queries in the same direction.** -/
theorem matchingSameDirection : MatchingSameDirection := by
  intro n q _ T hq hn hn2 Q₁ Q₂ hQ α _ _ x
  have h := matchAvg_sameVal_le hq hn hn2 T
  have hrev := (matchAvg_reverse fun S => sameVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) S ⊥).trans_le h
  refine ((matchingSchedule n T).advantage_same_le hq hn2 Q₁ Q₂ hQ x).trans ?_
  cases Q₂
  · exact hrev
  · exact h
  · exact h
  · exact hrev

end StrongDesign

end
