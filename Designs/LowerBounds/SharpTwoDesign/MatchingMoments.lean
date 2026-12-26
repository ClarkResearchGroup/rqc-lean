import Designs.Strong.Additive.HigherMoments.Matchings.SetAverages
import Designs.Strong.Additive.SecondMoments.Matchings.MatchingLayer
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeGates
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeLayer

/-!
# Mean and variance of the size of the support after one layer of a random perfect matching

Let `V` be a set of `w` sites. A uniformly random perfect matching has `S` pairs inside `V`, so `o = w - S` pairs meet
`V`. Given `o`, the size of the support after the layer is a sum of `o` independent terms, each `1` with probability
`p = 2/(q² + 1)` and `2` otherwise.

## Main results

* `permAvg_two`, `permAvg_four`: the probability that two or four fixed positions are sent into `V`.
* `meetCount_eq`: `o = w - S`.
* `permAvg_sum_pairIn`, `permAvg_var_pairIn_le`: `S` has mean `w (w - 1) / (2 (n - 1))` and variance at most `n / 8`.
* `sizeEx_cast`, `sizeEx_sq`: mean and variance of the size given `o`.
-/

open Finset

noncomputable section

namespace StrongDesign.SharpLower

open StrongKDesign LayerGates

variable {n q : ℕ}

/-! ## Fixed positions under a uniform permutation -/

theorem permAvg_subset (J V : Finset (Fin n)) :
    permAvg n (fun σ => if ∀ x ∈ J, σ x ∈ V then (1 : ℝ) else 0) =
      (V.card.choose J.card : ℝ) / (n.choose J.card : ℝ) := by
  have h1 : (fun σ : Equiv.Perm (Fin n) => if ∀ x ∈ J, σ x ∈ V then (1 : ℝ) else 0) =
      fun σ => (fun A : Finset (Fin n) => if A ⊆ V then (1 : ℝ) else 0) (J.map σ.toEmbedding) := by
    funext σ
    refine if_congr ?_ rfl rfl
    constructor
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact h x hx
    · intro h x hx
      exact h (mem_map.2 ⟨x, hx, rfl⟩)
  have h2 : (((univ : Finset (Fin n)).powersetCard J.card).filter fun A => A ⊆ V) = V.powersetCard J.card := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_univ A, h.2⟩, h.1⟩⟩
  rw [h1, permAvg_map_eq_setAvg J fun A => if A ⊆ V then (1 : ℝ) else 0, setAvg, sum_boole, h2, card_powersetCard,
    card_powersetCard, card_univ, Fintype.card_fin, inv_mul_eq_div]

theorem cast_choose_three (w : ℕ) : (w.choose 3 : ℝ) = (w : ℝ) * (w - 1) * (w - 2) / 6 := by
  induction w with
  | zero =>
    have h : Nat.choose 0 3 = 0 := rfl
    rw [h, Nat.cast_zero]
    ring
  | succ w ih =>
    have h : (w + 1).choose 3 = w.choose 2 + w.choose 3 := Nat.choose_succ_succ' w 2
    rw [h, Nat.cast_add, ih, Nat.cast_choose_two, Nat.cast_succ]
    ring

theorem cast_choose_four (w : ℕ) : (w.choose 4 : ℝ) = (w : ℝ) * (w - 1) * (w - 2) * (w - 3) / 24 := by
  induction w with
  | zero =>
    have h : Nat.choose 0 4 = 0 := rfl
    rw [h, Nat.cast_zero]
    ring
  | succ w ih =>
    have h : (w + 1).choose 4 = w.choose 3 + w.choose 4 := Nat.choose_succ_succ' w 3
    rw [h, Nat.cast_add, ih, cast_choose_three, Nat.cast_succ]
    ring

/-- The probability that a uniformly random set of two sites lies in a given set of `w` sites. -/
def pairProb (n : ℕ) (w : ℝ) : ℝ := w * (w - 1) / ((n : ℝ) * (n - 1))

/-- The probability that a uniformly random set of four sites lies in a given set of `w` sites. -/
def quadProb (n : ℕ) (w : ℝ) : ℝ := w * (w - 1) * (w - 2) * (w - 3) / ((n : ℝ) * (n - 1) * (n - 2) * (n - 3))

theorem permAvg_two (V : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    permAvg n (fun σ => if σ a ∈ V ∧ σ b ∈ V then (1 : ℝ) else 0) = pairProb n V.card := by
  have h := permAvg_subset {a, b} V
  have e : (fun σ : Equiv.Perm (Fin n) => if σ a ∈ V ∧ σ b ∈ V then (1 : ℝ) else 0) =
      fun σ => if ∀ x ∈ ({a, b} : Finset (Fin n)), σ x ∈ V then (1 : ℝ) else 0 := by
    funext σ
    refine if_congr ?_ rfl rfl
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  rw [e, h, Finset.card_pair hab, Nat.cast_choose_two, Nat.cast_choose_two, div_div_eq_mul_div,
    div_mul_cancel₀ _ two_ne_zero]
  rfl

theorem permAvg_four (V : Finset (Fin n)) {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    permAvg n (fun σ => if (σ a ∈ V ∧ σ b ∈ V) ∧ (σ c ∈ V ∧ σ d ∈ V) then (1 : ℝ) else 0) =
      quadProb n V.card := by
  have h := permAvg_subset {a, b, c, d} V
  have e : (fun σ : Equiv.Perm (Fin n) => if (σ a ∈ V ∧ σ b ∈ V) ∧ (σ c ∈ V ∧ σ d ∈ V) then (1 : ℝ) else 0) =
      fun σ => if ∀ x ∈ ({a, b, c, d} : Finset (Fin n)), σ x ∈ V then (1 : ℝ) else 0 := by
    funext σ
    refine if_congr ?_ rfl rfl
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, and_assoc]
  have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  have h24 : (24 : ℝ) ≠ 0 := by norm_num
  rw [e, h, hcard, cast_choose_four, cast_choose_four, div_div_eq_mul_div, div_mul_cancel₀ _ h24]
  rfl

/-! ## The number of pairs inside a set -/

/-- The indicator that both sites of the `i`-th pair lie in `V`. -/
def pairIn (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (i : Fin (n / 2)) : ℝ :=
  if ptA σ i ∈ V ∧ ptB σ i ∈ V then 1 else 0

/-- The number of pairs that meet `V` is `|V|` minus the number of pairs inside `V`. -/
theorem meetCount_eq (hn : Even n) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    (meetCount V (matchLayer σ) : ℝ) = V.card - ∑ i, pairIn V σ i := by
  have h1 : meetCount V (matchLayer σ) =
      (univ.filter fun i : Fin (n / 2) => ptA σ i ∈ V ∨ ptB σ i ∈ V).card := by
    unfold meetCount matchLayer
    rw [countP_eq_sum_ite, card_filter, Fin.sum_univ_def, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq]
    rfl
  have h2 : (V.card : ℝ) =
      ∑ i : Fin (n / 2), ((if ptA σ i ∈ V then (1 : ℝ) else 0) + if ptB σ i ∈ V then (1 : ℝ) else 0) := by
    have h3 : ∑ x, (if σ x ∈ V then (1 : ℝ) else 0) = V.card :=
      (Equiv.sum_comp σ fun y => if y ∈ V then (1 : ℝ) else 0).trans (by simp)
    exact h3.symm.trans (sum_halves hn fun x => if σ x ∈ V then (1 : ℝ) else 0)
  rw [h1, h2, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold pairIn
  by_cases ha : ptA σ i ∈ V <;> by_cases hb : ptB σ i ∈ V <;> simp [ha, hb]

theorem pairIn_mul_self (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (i : Fin (n / 2)) :
    pairIn V σ i * pairIn V σ i = pairIn V σ i := by
  unfold pairIn
  split_ifs
  exacts [mul_one 1, mul_zero 0]

theorem ite_mul_ite (A B : Prop) [Decidable A] [Decidable B] :
    (if A then (1 : ℝ) else 0) * (if B then (1 : ℝ) else 0) = if A ∧ B then (1 : ℝ) else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem permAvg_pairIn (V : Finset (Fin n)) (i : Fin (n / 2)) :
    permAvg n (fun σ => pairIn V σ i) = pairProb n V.card := by
  have hab : (⟨2 * i.val, by omega⟩ : Fin n) ≠ ⟨2 * i.val + 1, by omega⟩ := by
    intro h
    have h1 : 2 * i.val = 2 * i.val + 1 := congrArg Fin.val h
    omega
  exact permAvg_two V hab

theorem permAvg_pairIn_mul (V : Finset (Fin n)) {i j : Fin (n / 2)} (hij : i ≠ j) :
    permAvg n (fun σ => pairIn V σ i * pairIn V σ j) = quadProb n V.card := by
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hne : ∀ {x y : ℕ} (hx : x < n) (hy : y < n), x ≠ y → (⟨x, hx⟩ : Fin n) ≠ ⟨y, hy⟩ :=
    fun hx hy h h' => h (congrArg Fin.val h')
  have h1 := permAvg_four V (a := ⟨2 * i.val, by omega⟩) (b := ⟨2 * i.val + 1, by omega⟩)
    (c := ⟨2 * j.val, by omega⟩) (d := ⟨2 * j.val + 1, by omega⟩) (hne _ _ (by omega)) (hne _ _ (by omega))
    (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))
  refine (congrArg (permAvg n) (funext fun σ => ?_)).trans h1
  exact ite_mul_ite _ _

/-- The mean number of pairs inside `V`. -/
theorem permAvg_sum_pairIn (V : Finset (Fin n)) :
    permAvg n (fun σ => ∑ i, pairIn V σ i) = ((n / 2 : ℕ) : ℝ) * pairProb n V.card := by
  refine (permAvg_sum _ _).trans ((sum_congr rfl fun i _ => permAvg_pairIn V i).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The second moment of the number of pairs inside `V`. -/
theorem permAvg_sq_pairIn (V : Finset (Fin n)) :
    permAvg n (fun σ => (∑ i, pairIn V σ i) ^ 2) = ((n / 2 : ℕ) : ℝ) *
      (((n / 2 : ℕ) : ℝ) * quadProb n V.card + (pairProb n V.card - quadProb n V.card)) := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), (∑ i, pairIn V σ i) ^ 2 = ∑ i, ∑ j, pairIn V σ i * pairIn V σ j := by
    intro σ
    rw [sq, sum_mul_sum]
  have h2 : ∀ i j : Fin (n / 2), permAvg n (fun σ => pairIn V σ i * pairIn V σ j) =
      quadProb n V.card + if i = j then pairProb n V.card - quadProb n V.card else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e : (fun σ => pairIn V σ i * pairIn V σ i) = fun σ => pairIn V σ i :=
        funext fun σ => pairIn_mul_self V σ i
      rw [ite_eq_left rfl, e, permAvg_pairIn]
      ring
    · rw [ite_eq_right hij, add_zero]
      exact permAvg_pairIn_mul V hij
  calc permAvg n (fun σ => (∑ i, pairIn V σ i) ^ 2)
      = permAvg n (fun σ => ∑ i, ∑ j, pairIn V σ i * pairIn V σ j) := congrArg (permAvg n) (funext h1)
    _ = ∑ i, permAvg n (fun σ => ∑ j, pairIn V σ i * pairIn V σ j) := permAvg_sum _ _
    _ = ∑ i, ∑ j, permAvg n (fun σ => pairIn V σ i * pairIn V σ j) :=
        sum_congr rfl fun i _ => permAvg_sum _ _
    _ = ∑ i : Fin (n / 2), ∑ j : Fin (n / 2),
          (quadProb n V.card + if i = j then pairProb n V.card - quadProb n V.card else 0) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => h2 i j
    _ = _ := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ,
          ite_true]
        ring

theorem two_mul_half (hn : Even n) : 2 * ((n / 2 : ℕ) : ℝ) = n := by
  have h : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even hn
  exact_mod_cast h

/-- The pairs inside `V` are negatively correlated. -/
theorem quadProb_le (hn4 : 4 ≤ n) {w : ℝ} (hw : w = 1 ∨ 2 ≤ w) (hwn : w ≤ n) : quadProb n w ≤ pairProb n w ^ 2 := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have h2 : 0 < (n : ℝ) * (n - 1) := mul_pos (by linarith only [hN]) (by linarith only [hN])
  have h4 : 0 < (n : ℝ) * (n - 1) * (n - 2) * (n - 3) :=
    mul_pos (mul_pos h2 (by linarith only [hN])) (by linarith only [hN])
  have h5 : 0 ≤ w * (w - 1) * (2 * (n - w) * (w * (2 * n - 3) - 3 * n + 3)) := by
    rcases hw with hw | hw
    · have h6 : w * (w - 1) = 0 := by rw [hw, sub_self, mul_zero]
      rw [h6, zero_mul]
    · have h6 : 0 ≤ (w - 2) * (2 * (n : ℝ) - 3) := mul_nonneg (sub_nonneg.2 hw) (by linarith only [hN])
      exact mul_nonneg (mul_nonneg (by linarith only [hw]) (by linarith only [hw]))
        (mul_nonneg (by linarith only [hwn]) (by linarith only [h6, hN]))
  rw [quadProb, pairProb, div_pow, div_le_div_iff₀ h4 (pow_pos h2 2)]
  refine sub_nonneg.1 ((mul_nonneg h2.le h5).trans_eq ?_)
  ring

theorem pairProb_nonneg (hn : 2 ≤ n) {w : ℝ} (hw : 1 ≤ w) : 0 ≤ pairProb n w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (mul_nonneg (by linarith only [hw]) (by linarith only [hw]))
    (mul_nonneg (by linarith only [hn']) (by linarith only [hn']))

/-- The variance of the number of pairs inside `V` is at most `n / 8`. -/
theorem permAvg_var_pairIn_le (hn4 : 4 ≤ n) {V : Finset (Fin n)}
    (hw : (V.card : ℝ) = 1 ∨ 2 ≤ (V.card : ℝ)) :
    permAvg n (fun σ => (∑ i, pairIn V σ i - ((n / 2 : ℕ) : ℝ) * pairProb n V.card) ^ 2) ≤
      ((n / 2 : ℕ) : ℝ) / 4 := by
  have hwn : (V.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
  have h1 := quadProb_le hn4 hw hwn
  have h3 := permAvg_sum_pairIn V
  have h4 := permAvg_sq_pairIn V
  have hM : 1 ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  obtain ⟨P, hP⟩ : ∃ P, P = pairProb n (V.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = quadProb n (V.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM'⟩ : ∃ M, M = ((n / 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hP, ← hM'] at h3 h4 ⊢
  rw [← hR] at h1 h4
  rw [← hP] at h1
  rw [← hM'] at hM
  have e : (fun σ : Equiv.Perm (Fin n) => (∑ i, pairIn V σ i - M * P) ^ 2) =
      fun σ => (∑ i, pairIn V σ i) ^ 2 - (2 * (M * P) * ∑ i, pairIn V σ i - (M * P) ^ 2) := by
    funext σ
    ring
  rw [e, permAvg_sub, permAvg_sub, permAvg_const_mul, permAvg_const, h3, h4]
  have hM0 : 0 ≤ M := by linarith only [hM]
  have g1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hM0 (sub_nonneg.2 hM))
  have g2 := mul_nonneg hM0 (sq_nonneg (P - 1 / 2))
  linarith only [g1, g2]

/-! ## The size of the support given the number of pairs -/

theorem sizeEx_add_const (p : ℝ) (o : ℕ) : ∀ a : ℝ,
    sizeEx p o (fun w => (w : ℝ) + a) = (2 - p) * o + a := by
  induction o with
  | zero =>
    intro a
    change ((0 : ℕ) : ℝ) + a = (2 - p) * ((0 : ℕ) : ℝ) + a
    rw [Nat.cast_zero, mul_zero]
  | succ o ih =>
    intro a
    have e1 : (fun w : ℕ => ((w + 1 : ℕ) : ℝ) + a) = fun w : ℕ => (w : ℝ) + (1 + a) := by
      funext w
      push_cast
      ring
    have e2 : (fun w : ℕ => ((w + 2 : ℕ) : ℝ) + a) = fun w : ℕ => (w : ℝ) + (2 + a) := by
      funext w
      push_cast
      ring
    simp only [sizeEx, e1, e2, ih]
    push_cast
    ring

/-- The mean size of the support after gates on `o` pairs that meet it. -/
theorem sizeEx_cast (p : ℝ) (o : ℕ) : sizeEx p o (fun w => (w : ℝ)) = (2 - p) * o := by
  have h := sizeEx_add_const p o 0
  simp only [add_zero] at h
  exact h

/-- The second moment of the size of the support after gates on `o` pairs that meet it, around any number `c`. -/
theorem sizeEx_sq (p : ℝ) (o : ℕ) : ∀ c : ℝ,
    sizeEx p o (fun w => ((w : ℝ) - c) ^ 2) = ((2 - p) * o - c) ^ 2 + p * (1 - p) * o := by
  induction o with
  | zero =>
    intro c
    change (((0 : ℕ) : ℝ) - c) ^ 2 = ((2 - p) * ((0 : ℕ) : ℝ) - c) ^ 2 + p * (1 - p) * ((0 : ℕ) : ℝ)
    rw [Nat.cast_zero, mul_zero, mul_zero, add_zero]
  | succ o ih =>
    intro c
    have e1 : (fun w : ℕ => (((w + 1 : ℕ) : ℝ) - c) ^ 2) = fun w : ℕ => ((w : ℝ) - (c - 1)) ^ 2 := by
      funext w
      push_cast
      ring
    have e2 : (fun w : ℕ => (((w + 2 : ℕ) : ℝ) - c) ^ 2) = fun w : ℕ => ((w : ℝ) - (c - 2)) ^ 2 := by
      funext w
      push_cast
      ring
    simp only [sizeEx, e1, e2, ih]
    push_cast
    ring

end StrongDesign.SharpLower

end
