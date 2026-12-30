import Misc.Designs.Sharpenings.HubGraph.Defs
import Misc.Designs.Sharpenings.PairsStrong.EdgeClasses
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsRateMoments

/-!
# Random edges of a hub graph: the untouched set

**`untouchedSmall : UntouchedSmall`** and **`untouchedLaw : UntouchedLaw`**.

## Proof of `untouchedSmall`

`T` gates miss the sites `W` with probability `(1 - t)^T`, where `t` is the probability that one edge touches `W`. For the
second moment, `Q^|Z ∩ Z'| = ∑ (Q - 1)^|W|` over the sets `W` contained in `Z` and `Z'`. For `|W| ≤ κ n` with a small constant
`κ` the probability `t` is close to `2 |W|/n`; for larger sets `t ≥ (1 - ε₀) |W|/n` is enough.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

open private card_eq_sum_singleton pow_card_inter sum_pow_card_univ from
  Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsRateMoments

variable {n N m q : ℕ}

/-! ## The first gate of the list -/

private theorem mean_zero_gates {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (f : List (Edge n) → ℝ) :
    (randomEdges w h0 h1 0).mean f = f [] :=
  RandomSchedule.mean_concat_nil f

private theorem mean_succ_gates {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (f : List (Edge n) → ℝ) :
    (randomEdges w h0 h1 (T + 1)).mean f = ∑ e, w e * (randomEdges w h0 h1 T).mean fun S => f (e :: S) :=
  RandomSchedule.mean_concat_cons (edgeBlock w h0 h1) (List.replicate T (edgeBlock w h0 h1)) f

/-! ## Untouched sets -/

private theorem subset_untouched_cons_iff (W : Finset (Fin n)) (e : Edge n) (S : List (Edge n)) :
    W ⊆ untouched (e :: S) ↔ ¬ (e.1.1 ∈ W ∨ e.1.2 ∈ W) ∧ W ⊆ untouched S := by
  constructor
  · intro h
    refine ⟨fun h1 => ?_, fun k hk => ?_⟩
    · rcases h1 with h1 | h1
      · exact ((mem_untouched.1 (h h1)) e List.mem_cons_self).1 rfl
      · exact ((mem_untouched.1 (h h1)) e List.mem_cons_self).2 rfl
    · exact mem_untouched.2 fun e' he' => mem_untouched.1 (h hk) e' (List.mem_cons_of_mem _ he')
  · rintro ⟨h1, h2⟩ k hk
    refine mem_untouched.2 fun e' he' => ?_
    rcases List.mem_cons.1 he' with h | h
    · rw [h]
      refine ⟨fun h3 => h1 (Or.inl ?_), fun h3 => h1 (Or.inr ?_)⟩
      · rw [h3]
        exact hk
      · rw [h3]
        exact hk
    · exact mem_untouched.1 (h2 hk) e' h

open Classical in
/-- The probability that no gate touches the set `W`. -/
theorem mean_subset_untouched {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) (W : Finset (Fin n)) :
    (randomEdges w h0 h1 T).mean (fun S => if W ⊆ untouched S then 1 else 0) =
      (1 - ∑ e : Edge n, if e.1.1 ∈ W ∨ e.1.2 ∈ W then w e else 0) ^ T := by
  have hmiss : ∑ e : Edge n, w e * (if e.1.1 ∈ W ∨ e.1.2 ∈ W then (0 : ℝ) else 1) =
      1 - ∑ e : Edge n, if e.1.1 ∈ W ∨ e.1.2 ∈ W then w e else 0 := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun e _ => ?_) h1
    by_cases h : e.1.1 ∈ W ∨ e.1.2 ∈ W
    · rw [ite_eq_left h, ite_eq_left h, mul_zero, zero_add]
    · rw [ite_eq_right h, ite_eq_right h, mul_one, add_zero]
  induction T with
  | zero =>
    rw [pow_zero]
    have h : W ⊆ untouched ([] : List (Edge n)) := fun k _ => mem_untouched.2 fun e he => absurd he (by simp)
    exact (mean_zero_gates h0 h1 _).trans (ite_eq_left h)
  | succ T ih =>
    rw [pow_succ', ← ih, ← hmiss, sum_mul]
    refine (mean_succ_gates h0 h1 T _).trans (sum_congr rfl fun e _ => ?_)
    rw [mul_assoc]
    refine congrArg (w e * ·) ?_
    refine Eq.trans ?_ (RandomSchedule.mean_const_mul (randomEdges w h0 h1 T)
      (if e.1.1 ∈ W ∨ e.1.2 ∈ W then (0 : ℝ) else 1) fun S => if W ⊆ untouched S then (1 : ℝ) else 0)
    refine congrArg (randomEdges w h0 h1 T).mean (funext fun S => ?_)
    have hc := subset_untouched_cons_iff W e S
    by_cases h : e.1.1 ∈ W ∨ e.1.2 ∈ W
    · have h2 : ¬ W ⊆ untouched (e :: S) := fun h3 => (hc.1 h3).1 h
      rw [ite_eq_left h, zero_mul, ite_eq_right h2]
    · by_cases h3 : W ⊆ untouched S
      · rw [ite_eq_right h, one_mul, ite_eq_left h3, ite_eq_left (hc.2 ⟨h, h3⟩)]
      · have h2 : ¬ W ⊆ untouched (e :: S) := fun h4 => h3 (hc.1 h4).2
        rw [ite_eq_right h, one_mul, ite_eq_right h3, ite_eq_right h2]

/-! ## The probability that an edge touches a set -/

open Classical in
/-- The probability that the random edge touches `W`. -/
private def touchW (w : Edge n → ℝ) (W : Finset (Fin n)) : ℝ :=
  ∑ e : Edge n, if e.1.1 ∈ W ∨ e.1.2 ∈ W then w e else 0

private theorem touchW_nonneg {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (W : Finset (Fin n)) : 0 ≤ touchW w W := by
  unfold touchW
  refine sum_nonneg fun e _ => ?_
  split_ifs
  · exact h0 e
  · exact le_rfl

private theorem touchW_le_one {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (W : Finset (Fin n)) :
    touchW w W ≤ 1 := by
  rw [← h1]
  unfold touchW
  refine sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_rfl
  · exact h0 e

/-- The sum of the hitting probabilities of the sites of `W`, edge by edge. -/
private theorem sum_siteRate (w : Edge n → ℝ) (W : Finset (Fin n)) :
    ∑ x ∈ W, siteRate w x = ∑ e : Edge n, ((if e.1.1 ∈ W then w e else 0) + if e.1.2 ∈ W then w e else 0) := by
  unfold siteRate
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h : ∀ x : Fin n, (if Ends x e then w e else 0) =
      (if e.1.1 = x then w e else 0) + if e.1.2 = x then w e else 0 := by
    intro x
    have he : ¬ e.1.1 = e.1.2 := e.2
    by_cases h1 : e.1.1 = x
    · have h2 : ¬ e.1.2 = x := fun h2 => he (h1.trans h2.symm)
      have h3 : Ends x e := Or.inl h1
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, add_zero]
    · by_cases h2 : e.1.2 = x
      · have h3 : Ends x e := Or.inr h2
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, zero_add]
      · have h3 : ¬ Ends x e := fun h3 => h3.elim h1 h2
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]
  rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_ite_eq, sum_ite_eq]

private theorem siteRate_le_touchW {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (k : Fin n) : siteRate w k ≤ touchW w {k} := by
  unfold siteRate touchW
  refine sum_le_sum fun e _ => ?_
  by_cases h : Ends k e
  · have h' : e.1.1 ∈ ({k} : Finset (Fin n)) ∨ e.1.2 ∈ ({k} : Finset (Fin n)) :=
      h.imp (fun h => mem_singleton.2 h) fun h => mem_singleton.2 h
    exact le_of_eq ((ite_eq_left h).trans (ite_eq_left h').symm)
  · rw [ite_eq_right h]
    split_ifs
    · exact h0 e
    · exact le_rfl

/-- An edge touches `W` with at least half the probability `∑ x ∈ W, siteRate w x`. -/
private theorem sum_siteRate_le_two_mul {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (W : Finset (Fin n)) :
    ∑ x ∈ W, siteRate w x ≤ 2 * touchW w W := by
  rw [sum_siteRate]
  unfold touchW
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h := h0 e
  by_cases h1 : e.1.1 ∈ W
  · have h3 : e.1.1 ∈ W ∨ e.1.2 ∈ W := Or.inl h1
    rw [ite_eq_left h1, ite_eq_left h3]
    split_ifs
    · linarith only
    · linarith only [h]
  · by_cases h2 : e.1.2 ∈ W
    · have h3 : e.1.1 ∈ W ∨ e.1.2 ∈ W := Or.inr h2
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      linarith only [h]
    · have h3 : ¬ (e.1.1 ∈ W ∨ e.1.2 ∈ W) := fun h3 => h3.elim h1 h2
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      norm_num

/-- There are at most `|W|²` ordered pairs of different sites in `W`. -/
private theorem sum_both_le {a : ℝ} (ha : 0 ≤ a) (W : Finset (Fin n)) :
    ∑ e : Edge n, (if e.1.1 ∈ W then (if e.1.2 ∈ W then a else 0) else 0) ≤ a * (W.card : ℝ) ^ 2 := by
  have h1 : ∑ e : Edge n, (if e.1.1 ∈ W then (if e.1.2 ∈ W then a else 0) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else if i ∈ W then (if j ∈ W then a else 0) else 0 := by
    rw [← StrongDesign.sum_edge (fun i j : Fin n => if i = j then (0 : ℝ) else if i ∈ W then (if j ∈ W then a else 0)
      else 0) fun i => ite_eq_left rfl]
    exact sum_congr rfl fun e _ => (ite_eq_right e.2).symm
  have h2 : ∀ i : Fin n, (∑ j : Fin n, if i = j then 0 else if i ∈ W then (if j ∈ W then a else 0) else 0) ≤
      if i ∈ W then (W.card : ℝ) * a else 0 := by
    intro i
    by_cases hi : i ∈ W
    · rw [ite_eq_left hi]
      have h3 : ∑ j : Fin n, (if j ∈ W then a else 0) = (W.card : ℝ) * a := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      rw [← h3]
      refine sum_le_sum fun j _ => ?_
      rw [ite_eq_left hi]
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        split_ifs
        · exact ha
        · exact le_rfl
      · exact le_of_eq (ite_eq_right hij)
    · rw [ite_eq_right hi]
      refine le_of_eq (sum_eq_zero fun j _ => ?_)
      rw [ite_eq_right hi]
      split_ifs <;> rfl
  rw [h1]
  refine (sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

private theorem touchW_ge {c C ε₀ : ℝ} {blk : Fin n → Fin m} {w : Edge n → ℝ} (hn : 1 ≤ n)
    (h : GoodWeight c C ε₀ 0 blk w) (W : Finset (Fin n)) :
    (1 - ε₀) * (2 / n) * W.card - C * (W.card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ touchW w W := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hC : 0 ≤ C / (n : ℝ) ^ 2 := by
    by_contra hC
    have h2 : ∑ e : Edge n, w e ≤ 0 := sum_nonpos fun e _ => (h.le e).trans (not_le.1 hC).le
    rw [h.sum_one] at h2
    linarith only [h2]
  have h3 : (1 - ε₀) * (2 / n) * W.card ≤ ∑ x ∈ W, siteRate w x := by
    have h4 : ∑ _x ∈ W, (1 - ε₀) * (2 / (n : ℝ)) ≤ ∑ x ∈ W, siteRate w x := sum_le_sum fun x _ => h.rate_ge x
    rw [sum_const, nsmul_eq_mul] at h4
    linarith only [h4]
  have h5 : ∑ x ∈ W, siteRate w x ≤ touchW w W +
      ∑ e : Edge n, (if e.1.1 ∈ W then (if e.1.2 ∈ W then C / (n : ℝ) ^ 2 else 0) else 0) := by
    rw [sum_siteRate]
    unfold touchW
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have he := h.le e
    by_cases h1 : e.1.1 ∈ W
    · have h3 : e.1.1 ∈ W ∨ e.1.2 ∈ W := Or.inl h1
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h3]
      by_cases h2 : e.1.2 ∈ W
      · rw [ite_eq_left h2, ite_eq_left h2]
        linarith only [he]
      · exact le_of_eq (by rw [ite_eq_right h2, ite_eq_right h2])
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : e.1.2 ∈ W
      · have h3 : e.1.1 ∈ W ∨ e.1.2 ∈ W := Or.inr h2
        rw [ite_eq_left h2, ite_eq_left h3]
        linarith only
      · have h3 : ¬ (e.1.1 ∈ W ∨ e.1.2 ∈ W) := fun h3 => h3.elim h1 h2
        exact le_of_eq (by rw [ite_eq_right h2, ite_eq_right h3])
  have h6 := sum_both_le hC W
  have h7 : C / (n : ℝ) ^ 2 * (W.card : ℝ) ^ 2 = C * (W.card : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
  rw [h7] at h6
  linarith only [h3, h5, h6]

open Classical in
/-- The probability that the random edge touches `W`, for small sets. -/
theorem le_touch_prob {c C ε₀ : ℝ} {blk : Fin n → Fin m} {w : Edge n → ℝ} (hn : 1 ≤ n) (h : GoodWeight c C ε₀ 0 blk w)
    (W : Finset (Fin n)) : (1 - ε₀) * (2 / n) * W.card - C * (W.card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      ∑ e : Edge n, if e.1.1 ∈ W ∨ e.1.2 ∈ W then w e else 0 :=
  touchW_ge hn h W

/-- The probability that no gate touches `W`, bounded by an exponential. -/
private theorem mean_untouched_le_exp {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (W : Finset (Fin n)) {t : ℝ} (ht : t ≤ touchW w W) :
    (randomEdges w h0 h1 T).mean (fun S => if W ⊆ untouched S then 1 else 0) ≤ Real.exp (-(T * t)) := by
  have h2 : (randomEdges w h0 h1 T).mean (fun S => if W ⊆ untouched S then 1 else 0) = (1 - touchW w W) ^ T :=
    mean_subset_untouched h0 h1 T W
  rw [h2]
  have h3 : 0 ≤ 1 - touchW w W := sub_nonneg.2 (touchW_le_one h0 h1 W)
  have h4 : 1 - touchW w W ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t), ht]
  refine (pow_le_pow_left₀ h3 h4 T).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-! ## The two moments -/

/-- The mean number of untouched sites. -/
private theorem mean_card_untouched (X : RandomSchedule n) {u : ℝ}
    (hu : ∀ k : Fin n, X.mean (fun S => if ({k} : Finset (Fin n)) ⊆ untouched S then (1 : ℝ) else 0) ≤ u) :
    X.mean (fun S => ((untouched S).card : ℝ)) ≤ n * u := by
  have h2 : X.mean (fun S => ((untouched S).card : ℝ)) =
      ∑ k : Fin n, X.mean fun S => if ({k} : Finset (Fin n)) ⊆ untouched S then (1 : ℝ) else 0 := by
    simp only [card_eq_sum_singleton]
    exact RandomSchedule.mean_sum X univ fun k S => if ({k} : Finset (Fin n)) ⊆ untouched S then (1 : ℝ) else 0
  rw [h2]
  refine (sum_le_sum fun k _ => hu k).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The exponential moment of the overlap of two independent copies, as a sum over sets. -/
private theorem mean_overlap_eq (X : RandomSchedule n) (Q : ℝ) :
    X.mean (fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card) =
      ∑ W : Finset (Fin n), (Q - 1) ^ W.card * X.mean (fun S => if W ⊆ untouched S then (1 : ℝ) else 0) *
        X.mean (fun S => if W ⊆ untouched S then (1 : ℝ) else 0) := by
  obtain ⟨p, hpdef⟩ : ∃ p : Finset (Fin n) → ℝ,
      ∀ W, p W = X.mean fun S => if W ⊆ untouched S then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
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
  exact sum_congr rfl fun W _ => by rw [hpdef W]

private theorem eventually_exp_log_le (c : ℝ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    ∀ᶠ n : ℕ in Filter.atTop, c * Real.exp (-(s * Real.log (n : ℝ))) ≤ b := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => c * Real.exp (-(s * Real.log (n : ℝ)))) Filter.atTop (nhds (c * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop hs)).const_mul c
  rw [mul_zero] at h1
  exact h1.eventually (ge_mem_nhds hb)

/-- One term of the second moment. `L = log n`, `b = |W|`, `t` is the probability that an edge touches `W`. -/
private theorem overlap_term_le {η ε₀ C κ L t n T b : ℝ} (hη : 0 < η) (hε : (1 + η) * ε₀ = η / 4)
    (hκ : (1 + η) * (|C| * κ) ≤ η / 2) (hn : 0 < n) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hT : (1 + η) * (1 / 4 * (n * L)) ≤ T) (ht0 : 0 ≤ t)
    (ht : (1 - ε₀) * (2 / n) * b - C * b ^ 2 / n ^ 2 ≤ t) (ht2 : (1 - ε₀) * (2 / n) * b ≤ 2 * t) :
    (b ≤ κ * n → (1 + η / 2) * L * b ≤ 2 * (T * t)) ∧ 1 / 2 * L * b ≤ 2 * (T * t) := by
  have hi : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  have h1 := mul_le_mul_of_nonneg_right hT ht0
  have hLb : 0 ≤ L * b := mul_nonneg hL hb
  have key : ∀ a : ℝ, a * b ≤ n * t → (1 + η) * a * (L * b) ≤ 4 * (T * t) := by
    intro a ha
    have h2 := mul_le_mul_of_nonneg_left ha (mul_nonneg (by linarith only [hη] : 0 ≤ 1 + η) hL)
    linarith only [h1, h2]
  constructor
  · intro hbκ
    have h2 : (2 * (1 - ε₀) - |C| * κ) * b ≤ n * t := by
      have h3 := mul_le_mul_of_nonneg_left ht hn.le
      have h4 : n * ((1 - ε₀) * (2 / n) * b - C * b ^ 2 / n ^ 2) = 2 * (1 - ε₀) * b - C * b * (b / n) := by
        linear_combination (2 * (1 - ε₀) * b - C * b ^ 2 * n⁻¹) * hi
      rw [h4] at h3
      have h5 : b / n ≤ κ := by
        rw [div_le_iff₀ hn]
        exact hbκ
      have h6 : 0 ≤ b / n := div_nonneg hb hn.le
      have h7 : C * b * (b / n) ≤ |C| * b * (b / n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hb) h6
      have h8 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (abs_nonneg C) hb)
      linarith only [h3, h7, h8]
    have h3 := key _ h2
    have h4 : 2 + η ≤ (1 + η) * (2 * (1 - ε₀) - |C| * κ) := by linarith only [hε, hκ, hη]
    have h5 := mul_le_mul_of_nonneg_right h4 hLb
    linarith only [h3, h5]
  · have h2 : (1 - ε₀) * b ≤ n * t := by
      have h3 := mul_le_mul_of_nonneg_left ht2 hn.le
      have h4 : n * ((1 - ε₀) * (2 / n) * b) = 2 * ((1 - ε₀) * b) := by
        linear_combination 2 * (1 - ε₀) * b * hi
      rw [h4] at h3
      linarith only [h3]
    have h3 := key _ h2
    have h4 : 1 ≤ (1 + η) * (1 - ε₀) := by linarith only [hε, hη]
    have h5 := mul_le_mul_of_nonneg_right h4 hLb
    linarith only [h3, h5]

/-- **Moments of the untouched set.** -/
theorem untouchedSmall : UntouchedSmall := by
  intro η hη
  have hη1 : 0 < 1 + η := by linarith only [hη]
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = η / (4 * (1 + η)) := ⟨_, rfl⟩
  have hε : (1 + η) * ε₀ = η / 4 := by
    have h1 : ε₀ * (4 * (1 + η)) = η := by
      rw [hε₀]
      exact div_mul_cancel₀ _ (mul_pos (by norm_num) hη1).ne'
    linarith only [h1]
  have hε0 : 0 < ε₀ := by
    rw [hε₀]
    positivity
  have hε1 : ε₀ ≤ 1 / 4 := by
    rw [hε₀, div_le_iff₀ (by positivity)]
    linarith only
  refine ⟨ε₀, hε0, hε1, fun m c C Q δ hc hQ hδ => ?_⟩
  -- the size up to which a set counts as small
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = η / (2 * (1 + η) * (|C| + 1)) := ⟨_, rfl⟩
  have hC1 : 0 < |C| + 1 := by linarith only [abs_nonneg C]
  have hκ0 : 0 < κ := by
    rw [hκdef]
    exact div_pos hη (mul_pos (mul_pos two_pos hη1) hC1)
  have hκ : (1 + η) * (|C| * κ) ≤ η / 2 := by
    have h1 : (1 + η) * ((|C| + 1) * κ) = η / 2 := by
      have h3 : κ * (2 * (1 + η) * (|C| + 1)) = η := by
        rw [hκdef]
        exact div_mul_cancel₀ _ (mul_pos (mul_pos two_pos hη1) hC1).ne'
      linarith only [h3]
    have h2 : 0 ≤ (1 + η) * κ := mul_nonneg hη1.le hκ0.le
    linarith only [h1, h2]
  have hlogδ : 0 < Real.log (1 + δ / 2) := Real.log_pos (by linarith only [hδ])
  have e1 := eventually_exp_log_le 1 (by linarith only [hη] : 0 < 3 * η / 8) hδ
  have e2 := eventually_exp_log_le Q (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos (-(2 / κ)))
  have e3 := eventually_exp_log_le Q (half_pos hη) hlogδ
  have e4 : ∀ᶠ n : ℕ in Filter.atTop, Real.exp (-(n : ℝ)) ≤ δ / 2 := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    exact h1.eventually (ge_mem_nhds (half_pos hδ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 ((e1.and e2).and ((e3.and e4).and (Filter.eventually_ge_atTop 1)))
  refine ⟨n₀, fun n T blk w h0 h1 hn hw hT => ?_⟩
  obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, hn1⟩ := hn₀ n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith only [hn']
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  have hexpL : Real.exp L = n := by
    rw [hL]
    exact Real.exp_log hnpos
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Real.log_nonneg hn'
  rw [← hL] at f1 f2 f3 hT
  rw [one_mul] at f1
  constructor
  · -- the mean number of untouched sites
    have hu : ∀ k : Fin n, (randomEdges w h0 h1 T).mean
        (fun S => if ({k} : Finset (Fin n)) ⊆ untouched S then (1 : ℝ) else 0) ≤
          Real.exp (-((1 / 2 + 3 * η / 8) * L)) := by
      intro k
      refine (mean_untouched_le_exp h0 h1 T {k} ((hw.rate_ge k).trans (siteRate_le_touchW h0 k))).trans ?_
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h2 : 0 ≤ (1 - ε₀) * (2 / (n : ℝ)) :=
        mul_nonneg (by linarith only [hε1]) (div_nonneg zero_le_two hnpos.le)
      have h3 := mul_le_mul_of_nonneg_right hT h2
      have h4 : (1 + η) * (1 / 4 * (n * L)) * ((1 - ε₀) * (2 / (n : ℝ))) = (1 + η) * (1 - ε₀) * L / 2 := by
        have hi : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnpos.ne'
        linear_combination (1 + η) * (1 - ε₀) * L / 2 * hi
      have h5 : (1 + η) * (1 - ε₀) = 1 + 3 * η / 4 := by linarith only [hε]
      rw [h4, h5] at h3
      linarith only [h3]
    refine (mean_card_untouched (randomEdges w h0 h1 T) hu).trans ?_
    have h2 : √(n : ℝ) = Real.exp (L / 2) := by
      have h4 : (n : ℝ) = Real.exp (L / 2) * Real.exp (L / 2) := by
        rw [← Real.exp_add, add_halves, hexpL]
      rw [h4, Real.sqrt_mul_self (Real.exp_pos _).le]
    have h3 : (n : ℝ) * Real.exp (-((1 / 2 + 3 * η / 8) * L)) = Real.exp (-(3 * η / 8 * L)) * √(n : ℝ) := by
      rw [h2, ← hexpL, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right f1 (Real.sqrt_nonneg _)
  · -- the overlap of two copies
    have hQ0 : 0 ≤ Q - 1 := sub_nonneg.2 hQ
    have hQ1 : 0 ≤ Q := zero_le_one.trans hQ
    rw [mean_overlap_eq]
    obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (-((1 + η / 2) * L)) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by
      rw [hu]
      exact (Real.exp_pos _).le
    have hterm : ∀ W : Finset (Fin n), (Q - 1) ^ W.card *
        (randomEdges w h0 h1 T).mean (fun S => if W ⊆ untouched S then (1 : ℝ) else 0) *
          (randomEdges w h0 h1 T).mean (fun S => if W ⊆ untouched S then (1 : ℝ) else 0) ≤
            (Q * u) ^ W.card + Real.exp (-(2 * n)) := by
      intro W
      have hp0 : 0 ≤ (randomEdges w h0 h1 T).mean (fun S => if W ⊆ untouched S then (1 : ℝ) else 0) := by
        refine RandomSchedule.mean_nonneg _ fun S => ?_
        split_ifs <;> norm_num
      have hp1 := mean_untouched_le_exp h0 h1 T W (le_refl (touchW w W))
      generalize (randomEdges w h0 h1 T).mean (fun S => if W ⊆ untouched S then (1 : ℝ) else 0) = p at hp0 hp1 ⊢
      have ht2 : (1 - ε₀) * (2 / (n : ℝ)) * W.card ≤ 2 * touchW w W := by
        refine le_trans ?_ (sum_siteRate_le_two_mul h0 W)
        have h4 : ∑ _x ∈ W, (1 - ε₀) * (2 / (n : ℝ)) ≤ ∑ x ∈ W, siteRate w x := sum_le_sum fun x _ => hw.rate_ge x
        rw [sum_const, nsmul_eq_mul] at h4
        linarith only [h4]
      have hb0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
      obtain ⟨s1, s2⟩ := overlap_term_le (C := C) hη hε hκ hnpos hL0 hb0 hT (touchW_nonneg h0 W)
        (touchW_ge hn1 hw W) ht2
      -- the square of the probability
      have h2 : (Q - 1) ^ W.card * p * p ≤ Q ^ W.card * Real.exp (-(2 * (T * touchW w W))) := by
        have h3 : p * p ≤ Real.exp (-(T * touchW w W)) * Real.exp (-(T * touchW w W)) :=
          mul_le_mul hp1 hp1 hp0 (Real.exp_pos _).le
        have h4 : Real.exp (-(T * touchW w W)) * Real.exp (-(T * touchW w W)) =
            Real.exp (-(2 * (T * touchW w W))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h5 : (Q - 1) ^ W.card ≤ Q ^ W.card := pow_le_pow_left₀ hQ0 (by linarith only) _
        rw [h4] at h3
        rw [mul_assoc]
        exact mul_le_mul h5 h3 (mul_nonneg hp0 hp0) (pow_nonneg hQ1 _)
      refine h2.trans ?_
      by_cases hWκ : (W.card : ℝ) ≤ κ * n
      · -- a small set
        have h3 : Real.exp (-(2 * (T * touchW w W))) ≤ u ^ W.card := by
          rw [hu, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          linarith only [s1 hWκ]
        have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hQ1 W.card)
        rw [← mul_pow] at h4
        linarith only [h4, Real.exp_pos (-(2 * (n : ℝ)))]
      · -- a large set
        have h3 : Real.exp (-(2 * (T * touchW w W))) ≤ Real.exp (-(1 / 2 * L)) ^ W.card := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          linarith only [s2]
        have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hQ1 W.card)
        rw [← mul_pow] at h4
        have h5 : (Q * Real.exp (-(1 / 2 * L))) ^ W.card ≤ Real.exp (-(2 / κ)) ^ W.card :=
          pow_le_pow_left₀ (mul_nonneg hQ1 (Real.exp_pos _).le) f2 _
        have h6 : Real.exp (-(2 / κ)) ^ W.card ≤ Real.exp (-(2 * n)) := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have h7 := mul_le_mul_of_nonneg_left (not_le.1 hWκ).le (div_pos two_pos hκ0).le
          have h8 : 2 / κ * (κ * n) = 2 * n := by
            have hi : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ0.ne'
            linear_combination 2 * (n : ℝ) * hi
          rw [h8] at h7
          linarith only [h7]
        have h9 : 0 ≤ (Q * u) ^ W.card := pow_nonneg (mul_nonneg hQ1 hu0) _
        linarith only [h4, h5, h6, h9]
    refine (sum_le_sum fun W _ => hterm W).trans ?_
    rw [sum_add_distrib, sum_pow_card_univ, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul]
    -- the small sets
    have h2 : (1 + Q * u) ^ n ≤ 1 + δ / 2 := by
      have h3 : 0 ≤ Q * u := mul_nonneg hQ1 hu0
      calc (1 + Q * u) ^ n ≤ Real.exp (Q * u) ^ n :=
            pow_le_pow_left₀ (by linarith only [h3]) (by linarith only [Real.add_one_le_exp (Q * u)]) n
        _ = Real.exp (Q * Real.exp (-(η / 2 * L))) := by
            rw [← Real.exp_nat_mul]
            congr 1
            have h4 : (n : ℝ) * u = Real.exp (-(η / 2 * L)) := by
              rw [hu, ← hexpL, ← Real.exp_add]
              congr 1
              ring
            rw [← h4]
            ring
        _ ≤ Real.exp (Real.log (1 + δ / 2)) := Real.exp_le_exp.2 f3
        _ = 1 + δ / 2 := Real.exp_log (by linarith only [hδ])
    -- the large sets
    have h3 : ((2 ^ n : ℕ) : ℝ) * Real.exp (-(2 * n)) ≤ Real.exp (-(n : ℝ)) := by
      have h4 : (2 : ℝ) ^ n ≤ Real.exp n := by
        have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h5 n
        rwa [← Real.exp_nat_mul, mul_one] at h6
      have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(2 * (n : ℝ)))).le
      have h8 : Real.exp (n : ℝ) * Real.exp (-(2 * (n : ℝ))) = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h8] at h7
      push_cast
      exact h7
    linarith only [h2, h3, f4]

/-! ## The law of the untouched set -/

/-- The sites of the block `b`, inside or outside `Z`. -/
private theorem card_blk_mem (blk : Fin n → Fin m) (Z : Finset (Fin n)) (b : Fin m) (t : Bool) :
    Fintype.card {x : Fin n // (blk x, decide (x ∈ Z)) = (b, t)} =
      if t = true then (Z ∩ cell blk b).card else (cell blk b).card - (Z ∩ cell blk b).card := by
  rw [Fintype.card_subtype]
  cases t
  · have h1 : (univ.filter fun x : Fin n => (blk x, decide (x ∈ Z)) = (b, false)) = cell blk b \ Z := by
      ext x
      simp only [cell, mem_filter, mem_univ, true_and, mem_sdiff, Prod.mk.injEq, decide_eq_false_iff_not]
    have h2 := card_sdiff_add_card_inter (cell blk b) Z
    rw [h1, inter_comm Z]
    simp only [Bool.false_eq_true, ite_false]
    omega
  · have h1 : (univ.filter fun x : Fin n => (blk x, decide (x ∈ Z)) = (b, true)) = Z ∩ cell blk b := by
      ext x
      simp only [cell, mem_filter, mem_univ, true_and, mem_inter, Prod.mk.injEq, decide_eq_true_eq]
      exact and_comm
    rw [h1]
    simp only [ite_true]

/-- A permutation that keeps the blocks and maps `Z` to `Z'`. -/
theorem exists_perm (blk : Fin n → Fin m) {Z Z' : Finset (Fin n)}
    (h : ∀ b, (Z ∩ cell blk b).card = (Z' ∩ cell blk b).card) :
    ∃ σ : Equiv.Perm (Fin n), (∀ x, blk (σ x) = blk x) ∧ Z.map σ.toEmbedding = Z' := by
  have hcard : ∀ p : Fin m × Bool, Fintype.card {x : Fin n // (blk x, decide (x ∈ Z)) = p} =
      Fintype.card {x : Fin n // (blk x, decide (x ∈ Z')) = p} := by
    rintro ⟨b, t⟩
    rw [card_blk_mem, card_blk_mem, h b]
  have e : ∀ p : Fin m × Bool, {x : Fin n // (blk x, decide (x ∈ Z)) = p} ≃
      {x : Fin n // (blk x, decide (x ∈ Z')) = p} := fun p => Fintype.equivOfCardEq (hcard p)
  let σ : Equiv.Perm (Fin n) := (Equiv.sigmaFiberEquiv fun x : Fin n => (blk x, decide (x ∈ Z))).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv fun x : Fin n => (blk x, decide (x ∈ Z'))))
  have hσ : ∀ x, (blk (σ x), decide (σ x ∈ Z')) = (blk x, decide (x ∈ Z)) := fun x =>
    (e (blk x, decide (x ∈ Z)) ⟨x, rfl⟩).2
  have hmem : ∀ x, σ x ∈ Z' ↔ x ∈ Z := fun x => decide_eq_decide.1 (congrArg Prod.snd (hσ x))
  refine ⟨σ, fun x => congrArg Prod.fst (hσ x), ?_⟩
  ext y
  rw [mem_map_equiv, ← hmem (σ.symm y), Equiv.apply_symm_apply]

/-- A relabelling of the sites that keeps the law of the edges keeps the law of the list. -/
private theorem mean_map_relabel {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ e, w (relabelEdge σ e) = w e) (T : ℕ) : ∀ f : List (Edge n) → ℝ,
      (randomEdges w h0 h1 T).mean (fun S => f (S.map (relabelEdge σ))) = (randomEdges w h0 h1 T).mean f := by
  induction T with
  | zero =>
    intro f
    rw [mean_zero_gates, mean_zero_gates, List.map_nil]
  | succ T ih =>
    intro f
    calc (randomEdges w h0 h1 (T + 1)).mean (fun S => f (S.map (relabelEdge σ)))
        = ∑ e, w e * (randomEdges w h0 h1 T).mean fun S => f (relabelEdge σ e :: S.map (relabelEdge σ)) :=
          mean_succ_gates h0 h1 T fun S => f (S.map (relabelEdge σ))
      _ = ∑ e, w (relabelEdge σ e) * (randomEdges w h0 h1 T).mean fun S => f (relabelEdge σ e :: S) := by
          refine sum_congr rfl fun e _ => ?_
          rw [hσ e]
          exact congrArg (w e * ·) (ih fun S => f (relabelEdge σ e :: S))
      _ = ∑ e, w e * (randomEdges w h0 h1 T).mean fun S => f (e :: S) :=
          sum_relabelEdge σ fun e => w e * (randomEdges w h0 h1 T).mean fun S => f (e :: S)
      _ = (randomEdges w h0 h1 (T + 1)).mean f := (mean_succ_gates h0 h1 T f).symm

private theorem untouched_map_relabel (σ : Equiv.Perm (Fin n)) (S : List (Edge n)) :
    untouched (S.map (relabelEdge σ)) = (untouched S).map σ.toEmbedding := by
  ext y
  rw [mem_map_equiv, mem_untouched, mem_untouched]
  constructor
  · intro h e he
    have h2 := h (relabelEdge σ e) (List.mem_map_of_mem he)
    exact ⟨fun h3 => h2.1 ((Equiv.symm_apply_eq σ).1 h3.symm).symm,
      fun h3 => h2.2 ((Equiv.symm_apply_eq σ).1 h3.symm).symm⟩
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have h2 := h e' he'
    exact ⟨fun h3 => h2.1 ((Equiv.symm_apply_eq σ).2 h3.symm).symm,
      fun h3 => h2.2 ((Equiv.symm_apply_eq σ).2 h3.symm).symm⟩

/-- **The law of the untouched set** depends only on the number of its sites in each block. -/
theorem untouchedLaw : UntouchedLaw := by
  intro n m T blk w h0 h1 hw Z Z' hZ
  obtain ⟨σ, hσ, hσZ⟩ := exists_perm blk hZ
  have hw' : ∀ e, w (relabelEdge σ e) = w e := fun e => hw (relabelEdge σ e) e (hσ e.1.1) (hσ e.1.2)
  refine Eq.trans ?_ (mean_map_relabel h0 h1 σ hw' T fun S => if untouched S = Z' then 1 else 0)
  refine congrArg (randomEdges w h0 h1 T).mean (funext fun S => ?_)
  have h2 : untouched (S.map (relabelEdge σ)) = Z' ↔ untouched S = Z := by
    rw [untouched_map_relabel, ← hσZ]
    exact Finset.map_inj
  change (if untouched S = Z then (1 : ℝ) else 0) = if untouched (S.map (relabelEdge σ)) = Z' then 1 else 0
  by_cases h3 : untouched S = Z
  · rw [ite_eq_left h3, ite_eq_left (h2.2 h3)]
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.1 h4)]

end StrongDesign.HubGraph

end
