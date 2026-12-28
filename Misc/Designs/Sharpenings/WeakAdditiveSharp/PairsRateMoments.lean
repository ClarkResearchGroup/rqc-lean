import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsDefs

/-!
# Moments of the untouched set of random pairs

The sites `W` are all untouched by `T` random pairs with probability at most `exp (-2 T/n)^|W|`: one pair misses `W`
with probability `(n - b)(n - b - 1)/(n (n - 1)) ≤ (1 - b/n)²`, `b = |W|`.

## Main results

* `mean_subset_untouched_le`: the bound above.
* `untouchedMoments`: the statement `UntouchedMoments`, that is the mean number of untouched sites, and the exponential
  moment of the overlap of the untouched sets of two independent lists.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

variable {n : ℕ}

/-! ## One pair -/

/-- `1` if no end of `e` is in `W`. -/
private def miss (W : Finset (Fin n)) (e : Edge n) : ℝ := if e.1.1 ∉ W ∧ e.1.2 ∉ W then 1 else 0

private theorem miss_nonneg (W : Finset (Fin n)) (e : Edge n) : 0 ≤ miss W e := by
  unfold miss
  split_ifs <;> norm_num

/-- The sites outside `W`. -/
private def out (W : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ W then 0 else 1

private theorem sum_out (W : Finset (Fin n)) : ∑ i, out W i = (n : ℝ) - W.card := by
  have h1 : ∀ i, out W i = 1 - if i ∈ W then (1 : ℝ) else 0 := fun i => by
    unfold out
    split_ifs <;> norm_num
  have h2 : ∑ i, (if i ∈ W then (1 : ℝ) else 0) = W.card := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  simp only [h1, sum_sub_distrib]
  rw [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem out_mul_self (W : Finset (Fin n)) (i : Fin n) : out W i * out W i = out W i := by
  unfold out
  split_ifs <;> norm_num

private theorem miss_eq (W : Finset (Fin n)) (e : Edge n) :
    miss W e = if e.1.1 = e.1.2 then 0 else out W e.1.1 * out W e.1.2 := by
  have he : ¬ e.1.1 = e.1.2 := e.2
  unfold miss out
  by_cases h1 : e.1.1 ∈ W <;> by_cases h2 : e.1.2 ∈ W <;> simp [h1, h2, he]

/-- The number of ordered pairs of sites that miss `W`. -/
private theorem sum_miss (W : Finset (Fin n)) :
    ∑ e : Edge n, miss W e = ((n : ℝ) - W.card) * ((n : ℝ) - W.card) - ((n : ℝ) - W.card) := by
  have h1 : ∑ e : Edge n, miss W e = ∑ i, ∑ j, if i = j then 0 else out W i * out W j := by
    rw [← sum_edge (fun i j => if i = j then 0 else out W i * out W j) (by simp)]
    exact sum_congr rfl fun e _ => miss_eq W e
  have h2 : ∀ i j, (if i = j then 0 else out W i * out W j) = out W i * out W j - if i = j then out W i else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [out_mul_self]
    · simp [h]
  have h3 : ∀ i, ∑ j, (if i = j then 0 else out W i * out W j) = out W i * ((n : ℝ) - W.card) - out W i := by
    intro i
    simp only [h2, sum_sub_distrib, ← mul_sum, sum_out]
    simp
  rw [h1]
  simp only [h3, sum_sub_distrib, ← sum_mul, sum_out]

/-- **One random pair misses `W`** with probability at most `exp (-2 |W|/n)`. -/
private theorem mean_miss_le (hn : 2 ≤ n) (W : Finset (Fin n)) :
    ∑ e, unifW n e * miss W e ≤ Real.exp (-(2 * W.card / n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hD : (0 : ℝ) < n * (n - 1) := mul_pos hn0 (by linarith only [hn'])
  have hb : (W.card : ℝ) ≤ n := by
    have h := card_le_univ W
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hb0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have h1 : ∑ e, unifW n e * miss W e =
      (((n : ℝ) - W.card) * ((n : ℝ) - W.card) - ((n : ℝ) - W.card)) / (n * (n - 1)) := by
    simp only [unifW, ← mul_sum]
    rw [sum_miss, one_div, inv_mul_eq_div]
  have h2 : (((n : ℝ) - W.card) * ((n : ℝ) - W.card) - ((n : ℝ) - W.card)) / (n * (n - 1)) ≤
      (1 - W.card / n) ^ 2 := by
    have e : (1 - (W.card : ℝ) / n) ^ 2 = ((n : ℝ) - W.card) ^ 2 / n ^ 2 := by
      rw [← div_pow, sub_div, div_self hn0.ne']
    rw [e, div_le_div_iff₀ hD (by positivity)]
    have h3 : 0 ≤ (n : ℝ) * (((n : ℝ) - W.card) * W.card) :=
      mul_nonneg hn0.le (mul_nonneg (by linarith only [hb]) hb0)
    linarith only [h3]
  have h3 : 0 ≤ 1 - (W.card : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn0]
    exact hb
  have h4 : (1 - (W.card : ℝ) / n) ^ 2 ≤ Real.exp (-(W.card / n)) ^ 2 :=
    pow_le_pow_left₀ h3 (by linarith only [Real.add_one_le_exp (-((W.card : ℝ) / n))]) 2
  have h5 : Real.exp (-((W.card : ℝ) / n)) ^ 2 = Real.exp (-(2 * W.card / n)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1, ← h5]
  exact h2.trans h4

/-! ## Many pairs -/

/-- The mean over `T + 1` random edges, the first one split off. -/
private theorem mean_randomEdges_succ (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (f : List (Edge n) → ℝ) :
    (randomEdges w h0 h1 (T + 1)).mean f = ∑ e, w e * (randomEdges w h0 h1 T).mean fun S => f (e :: S) := by
  have h : (randomEdges w h0 h1 (T + 1)).mean f =
      (edgeBlock w h0 h1).mean fun S => (randomEdges w h0 h1 T).mean fun S' => f (S ++ S') := by
    unfold randomEdges
    rw [List.replicate_succ]
    exact RandomSchedule.mean_concat_cons _ _ _
  exact h.trans rfl

/-- `1` if no edge of `S` meets `W`. -/
private def missAll (W : Finset (Fin n)) (S : List (Edge n)) : ℝ := if W ⊆ untouched S then 1 else 0

private theorem missAll_nil (W : Finset (Fin n)) : missAll W [] = 1 := by
  have h : W ⊆ untouched ([] : List (Edge n)) := fun k _ => by simp [untouched]
  simp only [missAll, h, ite_true]

private theorem subset_untouched_cons (W : Finset (Fin n)) (e : Edge n) (S : List (Edge n)) :
    W ⊆ untouched (e :: S) ↔ (e.1.1 ∉ W ∧ e.1.2 ∉ W) ∧ W ⊆ untouched S := by
  have hmem : ∀ (S : List (Edge n)) (k : Fin n), k ∈ untouched S ↔ ∀ e ∈ S, e.1.1 ≠ k ∧ e.1.2 ≠ k := fun S k => by
    simp [untouched]
  constructor
  · intro h
    refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, fun k hk => ?_⟩
    · exact ((hmem _ _).1 (h h1) e (List.mem_cons_self ..)).1 rfl
    · exact ((hmem _ _).1 (h h1) e (List.mem_cons_self ..)).2 rfl
    · exact (hmem _ _).2 fun e' he' => (hmem _ _).1 (h hk) e' (List.mem_cons_of_mem _ he')
  · rintro ⟨⟨h1, h2⟩, h3⟩ k hk
    refine (hmem _ _).2 fun e' he' => ?_
    rcases List.mem_cons.1 he' with h | h
    · rw [h]
      refine ⟨fun h4 => h1 ?_, fun h4 => h2 ?_⟩
      · rw [h4]
        exact hk
      · rw [h4]
        exact hk
    · exact (hmem _ _).1 (h3 hk) e' h

private theorem missAll_cons (W : Finset (Fin n)) (e : Edge n) (S : List (Edge n)) :
    missAll W (e :: S) = miss W e * missAll W S := by
  unfold missAll miss
  by_cases h1 : e.1.1 ∉ W ∧ e.1.2 ∉ W
  · by_cases h2 : W ⊆ untouched S
    · rw [ite_eq_left ((subset_untouched_cons W e S).2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, one_mul]
    · have h3 : ¬ W ⊆ untouched (e :: S) := fun h => h2 ((subset_untouched_cons W e S).1 h).2
      rw [ite_eq_right h3, ite_eq_right h2, mul_zero]
  · have h3 : ¬ W ⊆ untouched (e :: S) := fun h => h1 ((subset_untouched_cons W e S).1 h).1
    rw [ite_eq_right h3, ite_eq_right h1, zero_mul]

/-- The sites `W` are all untouched by `T` random edges with probability `(∑ e, w e 1(e misses W))^T`. -/
private theorem mean_missAll (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (W : Finset (Fin n)) (T : ℕ) :
    (randomEdges w h0 h1 T).mean (missAll W) = (∑ e, w e * miss W e) ^ T := by
  induction T with
  | zero =>
    rw [pow_zero]
    exact (RandomSchedule.mean_concat_nil _).trans (missAll_nil W)
  | succ T ih =>
    rw [mean_randomEdges_succ, pow_succ', sum_mul]
    refine sum_congr rfl fun e _ => ?_
    simp only [missAll_cons, RandomSchedule.mean_const_mul]
    rw [ih, mul_assoc]

/-- **All of `W` is untouched** by `T` random pairs with probability at most `exp (-2 T/n)^|W|`. -/
theorem mean_subset_untouched_le (hn : 2 ≤ n) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1)
    (W : Finset (Fin n)) (T : ℕ) :
    (randomEdges (unifW n) h0 h1 T).mean (fun S => if W ⊆ untouched S then 1 else 0) ≤
      Real.exp (-(2 * T / n)) ^ W.card := by
  have h2 : 0 ≤ ∑ e, unifW n e * miss W e := sum_nonneg fun e _ => mul_nonneg (h0 e) (miss_nonneg W e)
  have h3 : Real.exp (-(2 * (W.card : ℝ) / n)) ^ T = Real.exp (-(2 * T / n)) ^ W.card := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← h3]
  exact (mean_missAll (unifW n) h0 h1 W T).trans_le (pow_le_pow_left₀ h2 (mean_miss_le hn W) T)

/-! ## The two moments -/

private theorem sum_pow_card_univ (x : ℝ) : ∑ W : Finset (Fin n), x ^ W.card = (1 + x) ^ n := by
  have h : ∏ _i : Fin n, (1 + x) = ∑ W : Finset (Fin n), ∏ _i ∈ W, x := by rw [prod_one_add, powerset_univ]
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  exact h.symm

/-- `Q^|A ∩ B|` as a sum over the sets contained in both `A` and `B`. -/
private theorem pow_card_inter (Q : ℝ) (A B : Finset (Fin n)) :
    Q ^ (A ∩ B).card = ∑ W : Finset (Fin n),
      (Q - 1) ^ W.card * (if W ⊆ A then 1 else 0) * (if W ⊆ B then 1 else 0) := by
  have h1 : ∏ _i ∈ A ∩ B, (1 + (Q - 1)) = ∑ W ∈ (A ∩ B).powerset, ∏ _i ∈ W, (Q - 1) := by rw [prod_one_add]
  simp only [prod_const, add_sub_cancel] at h1
  have h2 : (A ∩ B).powerset = univ.filter fun W : Finset (Fin n) => W ⊆ A ∩ B := by
    ext W
    rw [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [h1, h2, sum_filter]
  refine sum_congr rfl fun W _ => ?_
  by_cases hA : W ⊆ A
  · by_cases hB : W ⊆ B
    · rw [ite_eq_left (subset_inter hA hB), ite_eq_left hA, ite_eq_left hB, mul_one, mul_one]
    · have h3 : ¬ W ⊆ A ∩ B := fun h => hB (h.trans inter_subset_right)
      rw [ite_eq_right h3, ite_eq_right hB, mul_zero]
  · have h3 : ¬ W ⊆ A ∩ B := fun h => hA (h.trans inter_subset_left)
    rw [ite_eq_right h3, ite_eq_right hA, mul_zero, zero_mul]

private theorem card_eq_sum_singleton (A : Finset (Fin n)) :
    (A.card : ℝ) = ∑ k : Fin n, if ({k} : Finset (Fin n)) ⊆ A then (1 : ℝ) else 0 := by
  have h : ∀ k : Fin n, (if ({k} : Finset (Fin n)) ⊆ A then (1 : ℝ) else 0) = if k ∈ A then 1 else 0 := by
    intro k
    by_cases hk : k ∈ A
    · rw [ite_eq_left (singleton_subset_iff.2 hk), ite_eq_left hk]
    · have h1 : ¬ ({k} : Finset (Fin n)) ⊆ A := fun h => hk (singleton_subset_iff.1 h)
      rw [ite_eq_right h1, ite_eq_right hk]
  rw [sum_congr rfl fun k _ => h k, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

/-- **Moments of the untouched set** of `T` random pairs. -/
theorem untouchedMoments : UntouchedMoments := by
  intro n T h0 h1 hn
  have hp := fun W : Finset (Fin n) => mean_subset_untouched_le hn h0 h1 W T
  obtain ⟨X, hX⟩ : ∃ X, X = randomEdges (unifW n) h0 h1 T := ⟨_, rfl⟩
  rw [← hX] at hp ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (-(2 * (T : ℝ) / n)) := ⟨_, rfl⟩
  rw [← hu] at hp ⊢
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact (Real.exp_pos _).le
  constructor
  · -- the mean number of untouched sites
    have h2 : X.mean (fun S => ((untouched S).card : ℝ)) =
        ∑ k : Fin n, X.mean fun S => if ({k} : Finset (Fin n)) ⊆ untouched S then (1 : ℝ) else 0 := by
      simp only [card_eq_sum_singleton]
      exact RandomSchedule.mean_sum X univ fun k S => if ({k} : Finset (Fin n)) ⊆ untouched S then (1 : ℝ) else 0
    rw [h2]
    have h3 : ∀ k : Fin n, X.mean (fun S => if ({k} : Finset (Fin n)) ⊆ untouched S then (1 : ℝ) else 0) ≤ u :=
      fun k => by
        have h := hp {k}
        rwa [card_singleton, pow_one] at h
    refine (sum_le_sum fun k _ => h3 k).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · -- the overlap of two copies
    intro Q hQ
    have hQ0 : 0 ≤ Q - 1 := sub_nonneg.2 hQ
    obtain ⟨p, hpdef⟩ : ∃ p : Finset (Fin n) → ℝ,
        ∀ W, p W = X.mean fun S => if W ⊆ untouched S then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
    have hp0 : ∀ W, 0 ≤ p W := fun W => by
      rw [hpdef]
      refine RandomSchedule.mean_nonneg X fun S => ?_
      split_ifs <;> norm_num
    have hp1 : ∀ W, p W ≤ u ^ W.card := fun W => by
      rw [hpdef]
      exact hp W
    have inner : ∀ S : List (Edge n), X.mean (fun S' => Q ^ (untouched S ∩ untouched S').card) =
        ∑ W : Finset (Fin n), (Q - 1) ^ W.card * p W * (if W ⊆ untouched S then (1 : ℝ) else 0) := by
      intro S
      simp only [pow_card_inter]
      refine (RandomSchedule.mean_sum X univ fun (W : Finset (Fin n)) S' =>
        (Q - 1) ^ W.card * (if W ⊆ untouched S then (1 : ℝ) else 0) *
          (if W ⊆ untouched S' then (1 : ℝ) else 0)).trans ?_
      refine sum_congr rfl fun W _ => ?_
      refine (RandomSchedule.mean_const_mul X ((Q - 1) ^ W.card * (if W ⊆ untouched S then (1 : ℝ) else 0))
        fun S' => if W ⊆ untouched S' then (1 : ℝ) else 0).trans ?_
      rw [← hpdef W]
      ring
    have outer : X.mean (fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card) =
        ∑ W : Finset (Fin n), (Q - 1) ^ W.card * p W * p W := by
      simp only [inner]
      refine (RandomSchedule.mean_sum X univ fun (W : Finset (Fin n)) S =>
        (Q - 1) ^ W.card * p W * (if W ⊆ untouched S then (1 : ℝ) else 0)).trans ?_
      refine sum_congr rfl fun W _ => ?_
      refine (RandomSchedule.mean_const_mul X ((Q - 1) ^ W.card * p W)
        fun S => if W ⊆ untouched S then (1 : ℝ) else 0).trans ?_
      rw [← hpdef W]
    rw [outer]
    have h2 : ∀ W : Finset (Fin n), (Q - 1) ^ W.card * p W * p W ≤ ((Q - 1) * u ^ 2) ^ W.card := by
      intro W
      have h3 : p W * p W ≤ u ^ W.card * u ^ W.card := mul_le_mul (hp1 W) (hp1 W) (hp0 W) (pow_nonneg hu0 _)
      have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hQ0 W.card)
      have h5 : ((Q - 1) * u ^ 2) ^ W.card = (Q - 1) ^ W.card * (u ^ W.card * u ^ W.card) := by
        rw [mul_pow, ← mul_pow u u, ← pow_two]
      rw [h5, mul_assoc]
      exact h4
    have h6 : u ^ 2 = Real.exp (-(4 * T / n)) := by
      rw [hu, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine (sum_le_sum fun W _ => h2 W).trans ?_
    rw [sum_pow_card_univ, h6]
    have h7 : 0 ≤ (Q - 1) * Real.exp (-(4 * T / n)) := mul_nonneg hQ0 (Real.exp_pos _).le
    calc (1 + (Q - 1) * Real.exp (-(4 * T / n))) ^ n ≤ Real.exp ((Q - 1) * Real.exp (-(4 * T / n))) ^ n :=
          pow_le_pow_left₀ (by linarith only [h7])
            (by linarith only [Real.add_one_le_exp ((Q - 1) * Real.exp (-(4 * T / n)))]) n
      _ = Real.exp ((Q - 1) * (n * Real.exp (-(4 * T / n)))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring

end StrongDesign.WeakPairs

end
