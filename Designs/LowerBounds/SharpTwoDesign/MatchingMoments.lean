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
* `permAvg_sum_pairIn`, `permAvg_var_pairIn_le`: `S` has mean `w (w - 1) / (2 (n - 1))` and variance at most `n / 2`.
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

theorem sum_halves (hn : Even n) (f : Fin n → ℝ) :
    ∑ x, f x = ∑ i : Fin (n / 2), (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  obtain ⟨m, hm⟩ := hn
  have hg : ∀ x : Fin n, x.val / 2 < n / 2 := fun x => by
    have := x.isLt
    omega
  refine (Finset.sum_fiberwise univ (fun x : Fin n => (⟨x.val / 2, hg x⟩ : Fin (n / 2))) f).symm.trans
    (sum_congr rfl fun i _ => ?_)
  have hi := i.isLt
  have e : (univ.filter fun x : Fin n => (⟨x.val / 2, hg x⟩ : Fin (n / 2)) = i) =
      {(⟨2 * i.val, by omega⟩ : Fin n), ⟨2 * i.val + 1, by omega⟩} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  refine (sum_congr e fun _ _ => rfl).trans (Finset.sum_pair fun h => ?_)
  have h1 : 2 * i.val = 2 * i.val + 1 := congrArg Fin.val h
  omega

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

/-- The inequality behind `quadProb_le`. -/
theorem quad_le_sq {M N w P R : ℝ} (hM : 2 * M = N) (hN : 4 ≤ N) (hw : w = 1 ∨ 2 ≤ w) (hwn : w ≤ N)
    (hP : P * (N * (N - 1)) = w * (w - 1))
    (hR : R * (N * (N - 1) * (N - 2) * (N - 3)) = w * (w - 1) * (w - 2) * (w - 3)) :
    (M - 1) * R ≤ M * P ^ 2 := by
  have h0 : 0 < N := by linarith only [hN]
  have h1 : 0 < N - 1 := by linarith only [hN]
  have h3 : 0 < N - 3 := by linarith only [hN]
  have hK : 0 < 2 * N * (N - 1) ^ 2 * (N - 3) := mul_pos (mul_pos (mul_pos two_pos h0) (pow_pos h1 2)) h3
  refine le_of_mul_le_mul_right ?_ hK
  have e1 : (M - 1) * R * (2 * N * (N - 1) ^ 2 * (N - 3)) = (N - 1) * (w * (w - 1) * (w - 2) * (w - 3)) := by
    linear_combination (N - 1) * hR + R * N * (N - 1) ^ 2 * (N - 3) * hM
  have e2 : M * P ^ 2 * (2 * N * (N - 1) ^ 2 * (N - 3)) = (N - 3) * (w * (w - 1)) ^ 2 := by
    linear_combination (N - 3) * (P * (N * (N - 1)) + w * (w - 1)) * hP + P ^ 2 * N * (N - 1) ^ 2 * (N - 3) * hM
  have e3 : (N - 3) * (w * (w - 1)) ^ 2 - (N - 1) * (w * (w - 1) * (w - 2) * (w - 3)) =
      w * (w - 1) * (2 * ((w - 2) * (N - w)) + 2 * ((N - 3) * (w - 1))) := by ring
  have h4 : 0 ≤ w * (w - 1) * (2 * ((w - 2) * (N - w)) + 2 * ((N - 3) * (w - 1))) := by
    rcases hw with hw | hw
    · have h5 : w * (w - 1) = 0 := by rw [hw, sub_self, mul_zero]
      rw [h5, zero_mul]
    · have g1 : 0 ≤ (w - 2) * (N - w) := mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 hwn)
      have g2 : 0 ≤ (N - 3) * (w - 1) := mul_nonneg h3.le (by linarith only [hw])
      have g3 : 0 ≤ w * (w - 1) := mul_nonneg (by linarith only [hw]) (by linarith only [hw])
      exact mul_nonneg g3 (by linarith only [g1, g2])
  rw [e1, e2]
  linarith only [e3, h4]

/-- The pairs inside `V` are negatively correlated. -/
theorem quadProb_le (hn : Even n) (hn4 : 4 ≤ n) {w : ℝ} (hw : w = 1 ∨ 2 ≤ w) (hwn : w ≤ n) :
    (((n / 2 : ℕ) : ℝ) - 1) * quadProb n w ≤ ((n / 2 : ℕ) : ℝ) * pairProb n w ^ 2 := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have h0 : (0 : ℝ) < n := by linarith only [hN]
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hN]
  have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hN]
  have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hN]
  exact quad_le_sq (two_mul_half hn) hN hw hwn (div_mul_cancel₀ _ (mul_pos h0 h1).ne')
    (div_mul_cancel₀ _ (mul_pos (mul_pos (mul_pos h0 h1) h2) h3).ne')

theorem pairProb_nonneg (hn : 2 ≤ n) {w : ℝ} (hw : 1 ≤ w) : 0 ≤ pairProb n w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (mul_nonneg (by linarith only [hw]) (by linarith only [hw]))
    (mul_nonneg (by linarith only [hn']) (by linarith only [hn']))

theorem pairProb_le_one (hn : 2 ≤ n) {w : ℝ} (hw : 1 ≤ w) (hwn : w ≤ n) : pairProb n w ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < (n : ℝ) * (n - 1) := mul_pos (by linarith only [hn']) (by linarith only [hn'])
  rw [pairProb, div_le_one h0]
  exact mul_le_mul hwn (by linarith only [hwn]) (by linarith only [hw]) (by linarith only [hn'])

/-- The variance of the number of pairs inside `V` is at most `n / 2`. -/
theorem permAvg_var_pairIn_le (hn : Even n) (hn4 : 4 ≤ n) {V : Finset (Fin n)}
    (hw : (V.card : ℝ) = 1 ∨ 2 ≤ (V.card : ℝ)) :
    permAvg n (fun σ => (∑ i, pairIn V σ i - ((n / 2 : ℕ) : ℝ) * pairProb n V.card) ^ 2) ≤ ((n / 2 : ℕ) : ℝ) := by
  have hwn : (V.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
  have hw1 : 1 ≤ (V.card : ℝ) := by
    rcases hw with h | h
    · exact h.ge
    · linarith only [h]
  have h1 := quadProb_le hn hn4 hw hwn
  have h2 := pairProb_le_one (by omega) hw1 hwn
  have h3 := permAvg_sum_pairIn V
  have h4 := permAvg_sq_pairIn V
  have hM : 0 ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P, P = pairProb n (V.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = quadProb n (V.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM'⟩ : ∃ M, M = ((n / 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hP, ← hM'] at h1 h3 h4 ⊢
  rw [← hR] at h1 h4
  rw [← hP] at h2
  rw [← hM'] at hM
  have e : (fun σ : Equiv.Perm (Fin n) => (∑ i, pairIn V σ i - M * P) ^ 2) =
      fun σ => (∑ i, pairIn V σ i) ^ 2 - (2 * (M * P) * ∑ i, pairIn V σ i - (M * P) ^ 2) := by
    funext σ
    ring
  rw [e, permAvg_sub, permAvg_sub, permAvg_const_mul, permAvg_const, h3, h4]
  have g1 := mul_le_mul_of_nonneg_left h1 hM
  have g2 := mul_le_mul_of_nonneg_left h2 hM
  have e2 : M * (M * R + (P - R)) - (2 * (M * P) * (M * P) - (M * P) ^ 2) =
      M * ((M - 1) * R) + M * P - M * (M * P ^ 2) := by ring
  rw [e2]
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
