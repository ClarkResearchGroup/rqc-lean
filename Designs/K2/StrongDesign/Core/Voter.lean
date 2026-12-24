import StrongDesign.Core.Basic
import StrongDesign.RandomEdge.Hit

/-!
# The biased voter model along random schedules

Properties of `RandomSchedule.voterInfluence q X x y = P[x ∈ D_end | D_0 = {y}]`, used for the influence and
connectivity criteria. Throughout, `Q = q²`, `p = Q/(Q+1)` and `w = 1/Q`.

## Main results (namespace `StrongDesign`)

* `voter_deficit`: `(Q-1)/(Q+1) · P[D_end is not absorbed | D_0 = {y}] ≤ ∑_x (haarInfluence - influence(x, y))`.
  It uses the martingale `E w^|D| = w` and the concavity of `d ↦ n (1 - w^d)/(1 - w^n) - d`.
* `ex_mem_reverse`, `voterInfluence_rev`: reversing the schedule exchanges the two sites. It follows from the one-gate
  self-duality of the voter with respect to the symmetric function `(D, B) ↦ w^|D ∩ B|`.
* `mean_concat_notAbs_le`, `mean_concat_rev_notAbs_le`: `R` independent blocks, each with all pair influences at least
  `c`, leave the voter non-absorbed with probability at most `(n - 1)(1 - c (1 - w))^R`, also in reversed order.
* `voter_deficit_concat_le`: under the same condition the total deficit `∑_x (haarInfluence - influence(x, y))`
  is at most `(n - 1)(1 - c (1 - w))^R`.
* `crossesCuts_of_voterInfluence`: a block with all pair influences at least `c` crosses every cut with probability at
  least `c`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Coins Graphical RandomSchedule

variable {n q : ℕ}

/-! ## Linearity, commutation and monotonicity -/

private theorem ex_finset_sum {ι : Type*} (S : List (Edge n)) (V : Finset (Fin n)) (s : Finset ι)
    (F : ι → Finset (Fin n) → ℝ) : ex q S V (fun D => ∑ i ∈ s, F i D) = ∑ i ∈ s, ex q S V (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_const]
  | insert a s ha ih => simp only [sum_insert ha, ex_add, ih]

private theorem ex_sub (S : List (Edge n)) (V : Finset (Fin n)) (F G : Finset (Fin n) → ℝ) :
    ex q S V (fun D => F D - G D) = ex q S V F - ex q S V G := by
  have h := ex_add q S V (fun D => F D - G D) G
  simp only [sub_add_cancel] at h
  linarith

private theorem mean_comm (X Y : RandomSchedule n) (f : List (Edge n) → List (Edge n) → ℝ) :
    X.mean (fun S => Y.mean fun T => f S T) = Y.mean fun T => X.mean fun S => f S T := by
  simp only [RandomSchedule.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem ex_mean (X : RandomSchedule n) (S : List (Edge n)) (V : Finset (Fin n))
    (F : Finset (Fin n) → List (Edge n) → ℝ) :
    ex q S V (fun D => X.mean (F D)) = X.mean fun T => ex q S V fun D => F D T := by
  induction S generalizing V with
  | nil => rfl
  | cons e S ih => simp only [ex_cons, ih, mean_add, mean_const_mul]

private theorem mem_step_conflict {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) (β : Bool) {x : Fin n}
    (hx : x = e.1.1 ∨ x = e.1.2) : x ∈ step V e β ↔ β = true := by
  cases β
  · rw [step_false h]; rcases hx with rfl | rfl <;> simp
  · rw [step_true h]; rcases hx with rfl | rfl <;> simp

private theorem step_mono {V W : Finset (Fin n)} (h : V ⊆ W) (e : Edge n) (β : Bool) : step V e β ⊆ step W e β := by
  intro x hx
  by_cases hxe : x = e.1.1 ∨ x = e.1.2
  · by_cases hW : IsConflict W e
    · rw [mem_step_conflict hW β hxe]
      by_cases hV : IsConflict V e
      · exact (mem_step_conflict hV β hxe).1 hx
      · rw [step_of_not_conflict hV] at hx
        have hxV := h hx
        unfold IsConflict at hV hW
        have h1 : e.1.1 ∈ V → e.1.1 ∈ W := fun a => h a
        have h2 : e.1.2 ∈ V → e.1.2 ∈ W := fun a => h a
        rcases hxe with rfl | rfl <;> exfalso <;> tauto
    · rw [step_of_not_conflict hW]
      by_cases hV : IsConflict V e
      · unfold IsConflict at hV hW
        have h1 : e.1.1 ∈ V → e.1.1 ∈ W := fun a => h a
        have h2 : e.1.2 ∈ V → e.1.2 ∈ W := fun a => h a
        rcases hxe with rfl | rfl <;> tauto
      · rw [step_of_not_conflict hV] at hx
        exact h hx
  · push Not at hxe
    rw [mem_step_iff β (Or.inr hxe)] at hx ⊢
    exact h hx

private theorem ex_mono_set (S : List (Edge n)) {V W : Finset (Fin n)} (h : V ⊆ W) {F : Finset (Fin n) → ℝ}
    (hF : ∀ D D', D ⊆ D' → F D ≤ F D') : ex q S V F ≤ ex q S W F := by
  induction S generalizing V W with
  | nil => exact hF _ _ h
  | cons e S ih =>
    simp only [ex_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (step_mono h e true)) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (ih (step_mono h e false)) (one_sub_coefP_nonneg q))

private theorem ex_mem_mono (S : List (Edge n)) {V W : Finset (Fin n)} (h : V ⊆ W) (x : Fin n) :
    ex q S V (fun D => if x ∈ D then 1 else 0) ≤ ex q S W fun D => if x ∈ D then 1 else 0 := by
  refine ex_mono_set S h fun D D' hD => ?_
  by_cases hx : x ∈ D
  · simp [hx, hD hx]
  · simp only [hx, ↓reduceIte]
    split_ifs <;> norm_num

private theorem voterInfluence_le_one (X : RandomSchedule n) (x y : Fin n) : X.voterInfluence q x y ≤ 1 := by
  refine (X.mean_mono fun S => ?_).trans_eq (X.mean_const 1)
  exact ex_le_of_le q S _ fun D => by split_ifs <;> norm_num

/-! ## The deficit bound -/

private theorem ex_martingale (hq : 2 ≤ q) (S : List (Edge n)) (V : Finset (Fin n)) :
    ex q S V (fun D => wq q ^ D.card) = wq q ^ V.card := by
  have h := ex_ofFn_eq q S.get V (fun D => wq q ^ D.card)
  rw [List.ofFn_get] at h
  rw [h, voterKernel_sum]
  exact voter_martingale hq _ _

/-- The concave function `d ↦ n (1 - w^d) - (d + c)(1 - w^n)` is nonnegative on `[1, n-1]`, `c = (1-w)/(1+w)`. -/
private theorem concave_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) {n d : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    (1 - w) / (1 + w) * (1 - w ^ n) ≤ n * (1 - w ^ d) - d * (1 - w ^ n) := by
  set h : ℕ → ℝ := fun d => n * (1 - w ^ d) - d * (1 - w ^ n) with hh
  set c : ℝ := (1 - w) / (1 + w) * (1 - w ^ n) with hc
  change c ≤ h d
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hw' : (0 : ℝ) < 1 + w := by linarith
  have hstep : ∀ j, h (j + 1) - h j = n * w ^ j * (1 - w) - (1 - w ^ n) := by
    intro j
    simp only [hh]
    push_cast
    ring
  have hanti : ∀ i j, i ≤ j → h (j + 1) - h j ≤ h (i + 1) - h i := by
    intro i j hij
    rw [hstep, hstep]
    have := pow_le_pow_of_le_one hw0 hw1.le hij
    have h1 : (n : ℝ) * w ^ j ≤ n * w ^ i := mul_le_mul_of_nonneg_left this (by positivity)
    have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hw1.le)
    linarith
  -- the geometric sum
  set G : ℝ := ∑ i ∈ range n, w ^ i with hG
  have hGw : G * (1 - w) = 1 - w ^ n := by
    have := geom_sum_mul w n
    rw [← hG] at this
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hGsum : G = 1 + ∑ i ∈ range (m + 1), w ^ (i + 1) := by
    rw [hG, sum_range_succ', pow_zero, add_comm]
  have hGup : G ≤ 1 + (m + 1) * w := by
    rw [hGsum]
    have : ∑ i ∈ range (m + 1), w ^ (i + 1) ≤ ∑ _i ∈ range (m + 1), w :=
      sum_le_sum fun i _ => pow_le_of_le_one hw0 hw1.le (by omega)
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    linarith
  have hGlow : (m + 1) * w ^ m + w ^ (m + 1) ≤ G := by
    rw [hG, sum_range_succ]
    have : ∑ _i ∈ range (m + 1), w ^ m ≤ ∑ i ∈ range (m + 1), w ^ i :=
      sum_le_sum fun i hi => pow_le_pow_of_le_one hw0 hw1.le (by have := mem_range.1 hi; omega)
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    linarith
  have hfirst : c ≤ h 1 := by
    have key : 2 * G ≤ (m + 2) * (1 + w) := by
      have : (m : ℝ) * w ≤ m * 1 := mul_le_mul_of_nonneg_left hw1.le (by positivity)
      linarith
    have he : h 1 - c = (1 - w) * ((m + 2) * (1 + w) - 2 * G) / (1 + w) := by
      simp only [hh, hc, ← hGw]
      push_cast
      field_simp
      ring
    have : 0 ≤ h 1 - c := by
      rw [he]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hw'.le
    linarith
  have hlast : c ≤ h (m + 1) := by
    have key : (m + 2) * (w ^ m * (1 + w)) ≤ 2 * G := by
      have h1 : w ^ (m + 1) ≤ w ^ m := pow_le_pow_of_le_one hw0 hw1.le (by omega)
      have h2 : (m : ℝ) * w ^ (m + 1) ≤ m * w ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : w ^ (m + 1) = w ^ m * w := pow_succ w m
      linear_combination 2 * hGlow + h2 + (m : ℝ) * e
    have he : h (m + 1) - c = w * (1 - w) * (2 * G - (m + 2) * (w ^ m * (1 + w))) / (1 + w) := by
      have e1 : w ^ (m + 2) = 1 - G * (1 - w) := by rw [hGw]; ring
      have e2 : w ^ (m + 2) = w ^ (m + 1) * w := pow_succ w (m + 1)
      have e3 : w ^ (m + 1) = w ^ m * w := pow_succ w m
      simp only [hh, hc]
      rw [e2, e3] at e1 ⊢
      push_cast
      field_simp
      linear_combination (-2 * w) * e1
    have : 0 ≤ h (m + 1) - c := by
      rw [he]
      exact div_nonneg (mul_nonneg (mul_nonneg hw0 (by linarith)) (by linarith)) hw'.le
    linarith
  rcases le_or_gt 0 (h (d + 1) - h d) with hs | hs
  · have : ∀ j, 1 ≤ j → j ≤ d → h 1 ≤ h j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro hjd
        have := hanti j d (by omega)
        exact (ih (by omega)).trans (by linarith)
    exact hfirst.trans (this d hd le_rfl)
  · have : ∀ j, d ≤ j → j ≤ m + 1 → h j ≤ h d := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hdj ih =>
        intro hjm
        have := hanti d j hdj
        exact le_trans (by linarith) (ih (by omega))
    exact hlast.trans (this (m + 1) (by omega) le_rfl)

private theorem deficit_pointwise (hq : 2 ≤ q) (hn : 2 ≤ n) (D : Finset (Fin n)) :
    ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * notAbs D ≤
      n / (1 - wq q ^ n) * (1 - wq q ^ D.card) - D.card := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hw0 : 0 ≤ wq q := (wq_pos hq).le
  have hw1 : wq q < 1 := by
    unfold wq
    rw [div_lt_one (by positivity)]
    linarith
  have hden : 0 < 1 - wq q ^ n := sub_pos.2 (pow_lt_one₀ hw0 hw1 (by omega))
  have hc : ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = (1 - wq q) / (1 + wq q) := by
    have hq0 : (q : ℝ) ^ 2 ≠ 0 := by positivity
    unfold wq
    field_simp
  by_cases h1 : D = ∅
  · simp [h1, notAbs, Absorbed]
  by_cases h2 : D = univ
  · have : notAbs D = 0 := by simp [notAbs, Absorbed, h2]
    rw [this, h2, card_univ, Fintype.card_fin, mul_zero, div_mul_cancel₀ _ hden.ne', sub_self]
  have hA : ¬ Absorbed D := fun h => h.elim h1 h2
  have hd : 1 ≤ D.card := card_pos.2 (nonempty_iff_ne_empty.2 h1)
  have h := concave_nonneg hw0 hw1 hd (card_of_not_absorbed hA).2
  rw [← hc] at h
  simp only [notAbs, hA, ↓reduceIte, mul_one]
  rw [div_mul_eq_mul_div, div_sub' hden.ne', le_div_iff₀ hden]
  linarith

/-- The total deficit of the influences on the start site, as an expectation over the final set. -/
private theorem list_deficit_eq (hq : 2 ≤ q) (S : List (Edge n)) (y : Fin n) :
    (ex q S {y} fun D => n / (1 - wq q ^ n) * (1 - wq q ^ D.card) - D.card) =
      ∑ x, (haarInfluence n q - ex q S {y} fun D => if x ∈ D then 1 else 0) := by
  rw [ex_sub, ex_smul, ex_sub, ex_const, ex_martingale hq, card_singleton, pow_one]
  have hcard : ex q S {y} (fun D => (D.card : ℝ)) = ∑ x, ex q S {y} fun D => if x ∈ D then 1 else 0 := by
    rw [← ex_finset_sum]
    refine ex_congr q S _ fun D => ?_
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have hH : n * haarInfluence n q = n / (1 - wq q ^ n) * (1 - wq q) := by
    unfold haarInfluence wq
    rw [div_pow, one_pow, ← pow_mul]
    ring
  rw [hcard, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hH]

private theorem list_deficit (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Edge n)) (y : Fin n) :
    ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * ex q S {y} notAbs ≤
      ∑ x, (haarInfluence n q - ex q S {y} fun D => if x ∈ D then 1 else 0) := by
  rw [← list_deficit_eq hq, ← ex_smul]
  exact ex_mono q S {y} fun D => deficit_pointwise hq hn D

/-- **Deficit bound.** The total deficit of the influences on the start site controls non-absorption. -/
theorem voter_deficit (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (y : Fin n) :
    ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * X.mean (fun S => ex q S {y} notAbs) ≤
      ∑ x, (haarInfluence n q - X.voterInfluence q x y) := by
  have h := X.mean_mono (fun S => list_deficit hq hn S y)
  rw [mean_const_mul, mean_sum] at h
  refine h.trans_eq (sum_congr rfl fun x _ => ?_)
  rw [mean_sub, mean_const]
  rfl

/-! ## Reversal symmetry -/

/-- Expectation over the coin of one gate. -/
private def one (q : ℕ) (e : Edge n) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : ℝ :=
  coefP q * F (step V e true) + (1 - coefP q) * F (step V e false)

private theorem card_split (A : Finset (Fin n)) (e : Edge n) :
    A.card = ((A.erase e.1.1).erase e.1.2).card + (if e.1.1 ∈ A then 1 else 0) + (if e.1.2 ∈ A then 1 else 0) := by
  have h : ∀ (B : Finset (Fin n)) (a : Fin n), B.card = (B.erase a).card + if a ∈ B then 1 else 0 := by
    intro B a
    by_cases ha : a ∈ B
    · simp only [ha, ↓reduceIte, card_erase_add_one ha]
    · simp [ha]
  have h2 : (e.1.2 ∈ A.erase e.1.1) ↔ e.1.2 ∈ A := by simp [Ne.symm e.2]
  rw [h A e.1.1, h (A.erase e.1.1) e.1.2]
  simp only [h2]
  omega

private theorem rest_step (V B : Finset (Fin n)) (e : Edge n) (β : Bool) :
    ((step V e β ∩ B).erase e.1.1).erase e.1.2 = ((V ∩ B).erase e.1.1).erase e.1.2 := by
  ext x
  simp only [mem_erase, mem_inter]
  refine and_congr_right fun h2 => and_congr_right fun h1 => and_congr_left fun _ => ?_
  exact mem_step_iff β (Or.inr ⟨h1, h2⟩)

/-- One-gate self-duality of the voter in `w^|D ∩ B|`. -/
private theorem one_dual (hq : 2 ≤ q) (e : Edge n) (D B : Finset (Fin n)) :
    one q e D (fun D' => wq q ^ (D' ∩ B).card) = one q e B (fun B' => wq q ^ (D ∩ B').card) := by
  have hk : coefP q * wq q ^ 2 + (1 - coefP q) = wq q := by
    have h := wq_key hq
    rwa [← coefP_eq, ← one_sub_coefP] at h
  have key : ∀ (V W : Finset (Fin n)) (β : Bool), (step V e β ∩ W).card =
      (((V ∩ W).erase e.1.1).erase e.1.2).card + (if e.1.1 ∈ step V e β ∧ e.1.1 ∈ W then 1 else 0)
        + (if e.1.2 ∈ step V e β ∧ e.1.2 ∈ W then 1 else 0) := by
    intro V W β
    rw [card_split _ e, rest_step]
    simp only [mem_inter]
  have hstep : ∀ (V : Finset (Fin n)) (β : Bool) (x : Fin n), x = e.1.1 ∨ x = e.1.2 →
      (x ∈ step V e β ↔ if IsConflict V e then β = true else x ∈ V) := by
    intro V β x hx
    split_ifs with h
    · exact mem_step_conflict h β hx
    · rw [step_of_not_conflict h]
  unfold one
  beta_reduce
  rw [inter_comm D (step B e true), inter_comm D (step B e false)]
  simp only [key]
  rw [inter_comm B D]
  simp only [hstep _ _ _ (Or.inl rfl), hstep _ _ _ (Or.inr rfl)]
  generalize (((D ∩ B).erase e.1.1).erase e.1.2).card = r
  by_cases h1 : e.1.1 ∈ D <;> by_cases h2 : e.1.2 ∈ D <;> by_cases h3 : e.1.1 ∈ B <;>
    by_cases h4 : e.1.2 ∈ B <;> simp [IsConflict, h1, h2, h3, h4, pow_add]
  all_goals first
    | ring1
    | linear_combination (wq q ^ r) * hk
    | linear_combination (-(wq q ^ r)) * hk

private theorem one_ex_comm (e : Edge n) (V W : Finset (Fin n)) (S : List (Edge n))
    (F : Finset (Fin n) → Finset (Fin n) → ℝ) :
    one q e V (fun D => ex q S W (F D)) = ex q S W fun B => one q e V fun D => F D B := by
  simp only [one, ex_add, ex_smul]

private theorem ex_dual (hq : 2 ≤ q) (S : List (Edge n)) (D B : Finset (Fin n)) :
    ex q S D (fun D' => wq q ^ (D' ∩ B).card) = ex q S.reverse B fun B' => wq q ^ (D ∩ B').card := by
  induction S generalizing D with
  | nil => rfl
  | cons e S ih =>
    change one q e D (fun D₁ => ex q S D₁ fun D' => wq q ^ (D' ∩ B).card) = _
    simp only [ih]
    rw [one_ex_comm, List.reverse_cons, ex_append]
    exact ex_congr q _ _ fun B' => one_dual hq e D B'

/-- Reversing the gate list exchanges the start site and the target site. -/
theorem ex_mem_reverse (hq : 2 ≤ q) (S : List (Edge n)) (x y : Fin n) :
    ex q S {y} (fun D => if x ∈ D then 1 else 0) = ex q S.reverse {x} fun D => if y ∈ D then 1 else 0 := by
  have hw : (1 : ℝ) - wq q ≠ 0 := by
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : wq q < 1 := by
      unfold wq
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have h := ex_dual hq S {y} {x}
  have h1 : ∀ (a : Fin n) (D : Finset (Fin n)),
      wq q ^ (D ∩ {a}).card = 1 - (1 - wq q) * (if a ∈ D then 1 else 0) := by
    intro a D
    by_cases ha : a ∈ D
    · simp [ha, inter_singleton_of_mem ha]
    · simp [ha, inter_singleton_of_notMem ha]
  have h2 : ∀ D : Finset (Fin n), ({y} ∩ D : Finset (Fin n)) = D ∩ {y} := fun D => inter_comm _ _
  simp only [h2, h1, ex_sub, ex_const, ex_smul] at h
  exact mul_left_cancel₀ hw (by linarith)

/-- The influences of the reversed random schedule are those of the schedule with the sites exchanged. -/
theorem voterInfluence_rev (hq : 2 ≤ q) (X : RandomSchedule n) (x y : Fin n) :
    X.rev.voterInfluence q x y = X.voterInfluence q y x := by
  unfold RandomSchedule.voterInfluence
  rw [mean_rev]
  exact congrArg X.mean (funext fun S => (ex_mem_reverse hq S y x).symm)

/-! ## Block contraction -/

/-- A gate does not increase the number of inactive sites on average. -/
private theorem one_inactive_le (hq : 1 ≤ q) (e : Edge n) (V : Finset (Fin n)) :
    one q e V inactive ≤ inactive V := by
  unfold one
  by_cases h : IsConflict V e
  swap
  · rw [step_of_not_conflict h, step_of_not_conflict h]
    exact le_of_eq (by ring)
  have hV : V ≠ ∅ := by
    rintro rfl
    simp [IsConflict] at h
  have hc := card_conflict h
  have h1 : inactive (step V e true) ≤ (n : ℝ) - V.card - 1 := by
    rw [step_true h]
    refine (inactive_le _).trans_eq ?_
    rw [hc.1]; push_cast; ring
  have h2 : inactive (step V e false) ≤ (n : ℝ) - V.card + 1 := by
    rw [step_false h]
    refine (inactive_le _).trans ?_
    have h3 : V.card ≤ ((V.erase e.1.1).erase e.1.2).card + 1 := by
      have := card_split V e
      unfold IsConflict at h
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b] at this <;> omega
    have : (V.card : ℝ) ≤ ((V.erase e.1.1).erase e.1.2).card + 1 := by exact_mod_cast h3
    linarith
  have hin : inactive V = (n : ℝ) - V.card := by simp [inactive, hV]
  rw [hin]
  have hp : 1 / 2 ≤ coefP q := coefP_ge_half hq
  have a := mul_le_mul_of_nonneg_left h1 (coefP_nonneg q)
  have b := mul_le_mul_of_nonneg_left h2 (one_sub_coefP_nonneg q)
  linarith

private theorem ex_inactive_le (hq : 1 ≤ q) (S : List (Edge n)) (V : Finset (Fin n)) :
    ex q S V inactive ≤ inactive V := by
  induction S generalizing V with
  | nil => exact le_rfl
  | cons e S ih =>
    refine le_trans ?_ (one_inactive_le hq e V)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (ih _) (one_sub_coefP_nonneg q))

/-- Successes against growth: `(2p - 1) E|D \ V₀| ≤ p (E|D| - |V₀|)`, as a submartingale. -/
private theorem ex_growth (hq : 1 ≤ q) (V₀ : Finset (Fin n)) (S : List (Edge n)) (V : Finset (Fin n)) :
    coefP q * ((V.card : ℝ) - V₀.card) - (2 * coefP q - 1) * (V \ V₀).card ≤
      ex q S V fun D => coefP q * ((D.card : ℝ) - V₀.card) - (2 * coefP q - 1) * (D \ V₀).card := by
  induction S generalizing V with
  | nil => exact le_rfl
  | cons e S ih =>
    rw [ex_cons]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih _) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (ih _) (one_sub_coefP_nonneg q)))
    by_cases h : IsConflict V e
    swap
    · rw [step_of_not_conflict h, step_of_not_conflict h]
      exact le_of_eq (by ring)
    have hp : 1 / 2 ≤ coefP q := coefP_ge_half hq
    have hp0 := coefP_nonneg q
    have hp1 := one_sub_coefP_nonneg q
    have hc := card_conflict h
    have ht : ((step V e true).card : ℝ) = V.card + 1 := by
      rw [step_true h, hc.1]; push_cast; ring
    have hf : (V.card : ℝ) - 1 ≤ (step V e false).card := by
      have h3 : V.card ≤ (step V e false).card + 1 := by
        rw [step_false h]
        have := card_split V e
        unfold IsConflict at h
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b] at this <;> omega
      have : (V.card : ℝ) ≤ (step V e false).card + 1 := by exact_mod_cast h3
      linarith
    have hfo : (((step V e false) \ V₀).card : ℝ) ≤ (V \ V₀).card := by
      have : step V e false ⊆ V := by
        rw [step_false h]
        exact (erase_subset _ _).trans (erase_subset _ _)
      exact_mod_cast card_le_card (sdiff_subset_sdiff this (Subset.refl _))
    have hto : (((step V e true) \ V₀).card : ℝ) ≤ (V \ V₀).card + 1 := by
      have h1 : (step V e true \ V).card = 1 := by
        have hs : V ⊆ insert e.1.1 (insert e.1.2 V) := (subset_insert _ _).trans (subset_insert _ _)
        have := card_sdiff_add_card_eq_card hs
        have := hc.1
        rw [step_true h]
        omega
      have hsub : step V e true \ V₀ ⊆ (V \ V₀) ∪ (step V e true \ V) := by
        intro x hx
        simp only [mem_union, mem_sdiff] at hx ⊢
        tauto
      exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans_eq (by rw [h1]))
    have hs : 0 ≤ 2 * coefP q - 1 := by linarith
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hto hs) hp0
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfo hs) hp1
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hp0) hp1
    rw [ht]
    linear_combination a + b + c

/-- A block in which every pair influence is at least `c` contracts the number of inactive sites. -/
private theorem block_contract (hq : 1 ≤ q) {c : ℝ} (B : RandomSchedule n)
    (hB : ∀ x y : Fin n, x ≠ y → c ≤ B.voterInfluence q x y) (V : Finset (Fin n)) :
    B.mean (fun S => ex q S V inactive) ≤ (1 - c * (1 - 1 / (q : ℝ) ^ 2)) * inactive V := by
  rcases Finset.eq_empty_or_nonempty V with rfl | ⟨y, hy⟩
  · have : ∀ S : List (Edge n), ex q S ∅ inactive = 0 := fun S => by
      rw [ex_of_absorbed q S (Or.inl rfl)]; simp [inactive]
    simp only [this, mean_const]
    simp [inactive]
  have hV : V ≠ ∅ := ne_empty_of_mem hy
  have hin : inactive V = (n : ℝ) - V.card := by simp [inactive, hV]
  have hp0 : 0 < coefP q := by linarith [coefP_ge_half hq]
  have hp1 : 0 ≤ 2 * coefP q - 1 := by linarith [coefP_ge_half hq]
  set E : ℝ := B.mean fun S => ex q S V fun D => (D.card : ℝ) with hE
  set F : ℝ := B.mean fun S => ex q S V fun D => ((D \ V).card : ℝ) with hF
  have hhit : c * ((n : ℝ) - V.card) ≤ F := by
    have h1 : ∀ x ∈ Vᶜ, c ≤ B.mean fun S => ex q S V fun D => if x ∈ D then 1 else 0 := by
      intro x hx
      have hxy : x ≠ y := fun h => mem_compl.1 hx (h ▸ hy)
      exact (hB x y hxy).trans (B.mean_mono fun S => ex_mem_mono S (singleton_subset_iff.2 hy) x)
    have h2 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
      Nat.cast_sub ((card_le_univ V).trans (by simp)), ← mean_sum] at h2
    refine le_of_eq_of_le (mul_comm _ _) (h2.trans_eq ?_)
    refine congrArg B.mean (funext fun S => ?_)
    rw [← ex_finset_sum]
    refine ex_congr q S _ fun D => ?_
    rw [sum_boole]
    congr 2
    ext x
    simp [and_comm]
  have hgrow : (2 * coefP q - 1) * F ≤ coefP q * (E - V.card) := by
    have h := B.mean_mono (fun S => ex_growth hq V S V)
    have hr : (B.mean fun S => ex q S V fun D =>
        coefP q * ((D.card : ℝ) - V.card) - (2 * coefP q - 1) * (D \ V).card) =
        coefP q * (E - V.card) - (2 * coefP q - 1) * F := by
      simp only [ex_sub, ex_smul, ex_const, mean_sub, mean_const_mul, mean_const, hE, hF]
    have hl : coefP q * ((V.card : ℝ) - V.card) - (2 * coefP q - 1) * ((V \ V).card : ℝ) = 0 := by simp
    rw [hr, hl, mean_const] at h
    linarith
  have hle : B.mean (fun S => ex q S V inactive) ≤ (n : ℝ) - E := by
    have h := B.mean_mono (fun S => ex_mono q S V (F := inactive) (G := fun D => (n : ℝ) - D.card) inactive_le)
    simpa only [ex_sub, ex_const, mean_sub, mean_const] using h
  have hkey : (2 * coefP q - 1) / coefP q * (c * ((n : ℝ) - V.card)) ≤ E - V.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
    have := mul_le_mul_of_nonneg_left hhit hp1
    linarith
  rw [coefP_ratio hq] at hkey
  rw [hin]
  linarith

private theorem concat_inactive_le (hq : 1 ≤ q) (Bs : List (RandomSchedule n)) (V : Finset (Fin n)) :
    (concat Bs).mean (fun S => ex q S V inactive) ≤ inactive V :=
  ((concat Bs).mean_mono fun S => ex_inactive_le hq S V).trans_eq (mean_const _ _)

private theorem concat_contract (hq : 1 ≤ q) {r : ℝ} (hr : 0 ≤ r) (P : RandomSchedule n → Prop)
    (hP : ∀ B, P B → ∀ V : Finset (Fin n), B.mean (fun S => ex q S V inactive) ≤ r * inactive V)
    (Bs : List (RandomSchedule n)) (V : Finset (Fin n)) :
    (concat Bs).mean (fun S => ex q S V inactive) ≤ r ^ countBlocks P Bs * inactive V := by
  classical
  induction Bs generalizing V with
  | nil => simp [countBlocks, mean_concat_nil]
  | cons B Bs ih =>
    have h1 : (concat (B :: Bs)).mean (fun S => ex q S V inactive) ≤
        r ^ countBlocks P Bs * B.mean (fun S => ex q S V inactive) := by
      rw [mean_concat_cons, ← mean_const_mul]
      refine B.mean_mono fun S => ?_
      simp only [ex_append]
      rw [← ex_mean, ← ex_smul]
      exact ex_mono q _ _ fun D => ih D
    refine h1.trans ?_
    by_cases hB : P B
    · have : countBlocks P (B :: Bs) = countBlocks P Bs + 1 := by simp [countBlocks, hB]
      rw [this, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hP B hB V) (pow_nonneg hr _)
    · have : countBlocks P (B :: Bs) = countBlocks P Bs := by simp [countBlocks, hB]
      rw [this]
      exact mul_le_mul_of_nonneg_left
        ((B.mean_mono fun S => ex_inactive_le hq S V).trans_eq (mean_const _ _)) (pow_nonneg hr _)

/-- The total deficit of the influences on the start site is at most the expected number of inactive sites. -/
private theorem voter_deficit_le_inactive (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (y : Fin n) :
    ∑ x, (haarInfluence n q - X.voterInfluence q x y) ≤ X.mean fun S => ex q S {y} inactive := by
  have hw0 : 0 ≤ wq q := (wq_pos hq).le
  have hw1 : wq q < 1 := by
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    unfold wq
    rw [div_lt_one (by positivity)]
    nlinarith only [hqR]
  have hden : 0 < 1 - wq q ^ n := sub_pos.2 (pow_lt_one₀ hw0 hw1 (by omega))
  have hpt : ∀ D : Finset (Fin n), n / (1 - wq q ^ n) * (1 - wq q ^ D.card) - D.card ≤ inactive D := by
    intro D
    by_cases hD : D = ∅
    · simp [hD, inactive]
    have hin : inactive D = (n : ℝ) - D.card := by simp [inactive, hD]
    have hcard : D.card ≤ n := (card_le_univ D).trans (by simp)
    have hpow : wq q ^ n ≤ wq q ^ D.card := pow_le_pow_of_le_one hw0 hw1.le hcard
    have h : (n : ℝ) / (1 - wq q ^ n) * (1 - wq q ^ D.card) ≤ n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      exact mul_le_mul_of_nonneg_left (by linarith only [hpow]) (Nat.cast_nonneg n)
    rw [hin]
    linarith only [h]
  have h := X.mean_mono fun S => (list_deficit_eq hq S y).symm.le.trans (ex_mono q S {y} hpt)
  rw [mean_sum] at h
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) h
  rw [mean_sub, mean_const]
  rfl

/-- **Block contraction** for the number of inactive sites: `R` independent blocks with all pair influences at least
`c`. -/
private theorem mean_concat_inactive_le (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hR : R ≤ countBlocks (fun B => ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y) Bs) (y : Fin n) :
    (concat Bs).mean (fun S => ex q S {y} inactive) ≤ ((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hin : inactive ({y} : Finset (Fin n)) = (n : ℝ) - 1 := by simp [inactive]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := hin ▸ inactive_nonneg _
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · rw [pow_zero, mul_one, ← hin]
    exact concat_inactive_le hq1 Bs _
  have hc1 : c ≤ 1 := by
    obtain ⟨B, -, hB⟩ := List.countP_pos_iff.1 (hRpos.trans_le hR)
    have hB' : ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y := by simpa only [decide_eq_true_eq] using hB
    exact (hB' ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])).trans (voterInfluence_le_one B _ _)
  have hs0 : 0 ≤ 1 - 1 / (q : ℝ) ^ 2 := by
    have : 1 / (q : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hs1 : 1 - 1 / (q : ℝ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    linarith
  have hr0 : 0 ≤ 1 - c * (1 - 1 / (q : ℝ) ^ 2) := by nlinarith
  have hr1 : 1 - c * (1 - 1 / (q : ℝ) ^ 2) ≤ 1 := by nlinarith
  refine (concat_contract hq1 hr0 _ (fun B hB V => block_contract hq1 B hB V) Bs {y}).trans ?_
  rw [hin, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hR) hn1

/-- **Block contraction.** `R` independent blocks with all pair influences at least `c`. -/
theorem mean_concat_notAbs_le (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hR : R ≤ countBlocks (fun B => ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y) Bs) (y : Fin n) :
    (concat Bs).mean (fun S => ex q S {y} notAbs) ≤ ((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R :=
  ((concat Bs).mean_mono fun _ => ex_mono q _ _ notAbs_le_inactive).trans (mean_concat_inactive_le hq hn Bs R hc hR y)

/-- **Decay of the deficit.** After `R` independent blocks with all pair influences at least `c`, the influences on the
start site are close to their Haar values. -/
theorem voter_deficit_concat_le (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hR : R ≤ countBlocks (fun B => ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y) Bs) (y : Fin n) :
    ∑ x, (haarInfluence n q - (concat Bs).voterInfluence q x y) ≤
      ((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R :=
  (voter_deficit_le_inactive hq hn (concat Bs) y).trans (mean_concat_inactive_le hq hn Bs R hc hR y)

private theorem mean_concat_append (As Cs : List (RandomSchedule n)) (f : List (Edge n) → ℝ) :
    (concat (As ++ Cs)).mean f = (concat As).mean fun S => (concat Cs).mean fun T => f (S ++ T) := by
  induction As generalizing f with
  | nil => simp [mean_concat_nil]
  | cons B As ih => simp only [List.cons_append, mean_concat_cons, ih, List.append_assoc]

/-- Reversing a concatenation reverses the order of the blocks and each block. -/
theorem mean_concat_rev (Bs : List (RandomSchedule n)) (f : List (Edge n) → ℝ) :
    (concat Bs).rev.mean f = (concat (Bs.reverse.map RandomSchedule.rev)).mean f := by
  induction Bs generalizing f with
  | nil => simp [mean_rev, mean_concat_nil]
  | cons B Bs ih =>
    rw [List.reverse_cons, List.map_append, mean_concat_append, ← ih, mean_rev, mean_concat_cons]
    simp only [List.reverse_append, List.map_cons, List.map_nil, mean_concat_cons, mean_concat_nil,
      List.append_nil, mean_rev]
    exact mean_comm _ _ _

/-- **Block contraction, reversed order.** -/
theorem mean_concat_rev_notAbs_le (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hR : R ≤ countBlocks (fun B => ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y) Bs) (y : Fin n) :
    (concat Bs).rev.mean (fun S => ex q S {y} notAbs) ≤ ((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R := by
  classical
  rw [mean_concat_rev]
  refine mean_concat_notAbs_le hq hn _ R hc (hR.trans ?_) y
  unfold countBlocks
  rw [List.countP_map, List.countP_reverse]
  refine List.countP_mono_left fun B _ hB => ?_
  have hB' : ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y := by simpa only [decide_eq_true_eq] using hB
  simp only [Function.comp_apply, decide_eq_true_eq]
  intro x z hxz
  rw [voterInfluence_rev hq]
  exact hB' z x hxz.symm

/-! ## Crossing of cuts -/

private theorem ex_of_no_conflict (S : List (Edge n)) {V : Finset (Fin n)} (h : ∀ e ∈ S, ¬ IsConflict V e)
    (F : Finset (Fin n) → ℝ) : ex q S V F = F V := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    have he := h e (by simp)
    rw [ex_cons, step_of_not_conflict he, step_of_not_conflict he, ih fun e' he' => h e' (by simp [he'])]
    ring

/-- A block with all pair influences at least `c` crosses every cut with probability at least `c`. -/
theorem crossesCuts_of_voterInfluence {c : ℝ} (B : RandomSchedule n)
    (hB : ∀ x y : Fin n, x ≠ y → c ≤ B.voterInfluence q x y) : B.CrossesCuts c := by
  classical
  intro A hA hAu
  obtain ⟨y, hy⟩ := hA
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
    by_contra h
    push Not at h
    exact hAu (eq_univ_iff_forall.2 h)
  refine (hB x y fun h => hx (h ▸ hy)).trans (B.mean_mono fun S => ?_)
  split_ifs with h
  · exact ex_le_of_le q S _ fun D => by split_ifs <;> norm_num
  · push Not at h
    refine (ex_mem_mono S (singleton_subset_iff.2 hy) x).trans_eq ?_
    rw [ex_of_no_conflict S h]
    simp [hx]

end StrongDesign
