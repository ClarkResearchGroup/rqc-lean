import Misc.Designs.Sharpenings.SlowestGraphWeak.OneStep

/-!
# One gate changes the prediction of `siteSum` little

`predict q w j X` is the mean of `siteSum` after `j` gates from the state `X`, multiplied by `X.h q`. One more gate at
the beginning changes only the characters of sets that meet the blocks at the two ends of the gate, by an amount
proportional to the part of these blocks in the set. Together with the decay of `singleSum` this gives a bound
`8 (1 - g/E)^j`, `g = 1 - eta q`, which does not depend on the number of sites.

## Main results

* `predict_step`: the change by one gate.
* `exists_predict_bound`: the distance of the predictions from a number that does not depend on `j`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q : ℝ} {w : Edge n → ℝ} {E : ℝ}

/-! ## One block -/

private theorem infl_inv_mem (hq : 2 ≤ q) : 0 < q⁻¹ ∧ q⁻¹ ≤ 1 / 2 := by
  have hq0 : 0 < q := by linarith only [hq]
  refine ⟨inv_pos.2 hq0, ?_⟩
  rw [one_div]
  exact inv_anti₀ two_pos hq

private theorem infl_pow_mem (hq : 2 ≤ q) (m : ℕ) : 0 < q⁻¹ ^ m ∧ q⁻¹ ^ m ≤ 1 := by
  obtain ⟨h0, h1⟩ := infl_inv_mem hq
  exact ⟨pow_pos h0 m, pow_le_one₀ h0.le (by linarith only [h1])⟩

/-- The denominator is nonnegative, so it is positive if it is not zero. -/
private theorem infl_den_pos {x y s : ℝ} (hx : 0 < x ∧ x ≤ 1) (hy : 0 < y ∧ y ≤ 1) (hs : s = 1 ∨ s = -1)
    (h : 1 + s * (x * y) ≠ 0) : 0 < 1 + s * (x * y) := by
  have h1 : x * y ≤ 1 * 1 := mul_le_mul hx.2 hy.2 hy.1.le zero_le_one
  have h0 : 0 < x * y := mul_pos hx.1 hy.1
  have h2 : 0 ≤ 1 + s * (x * y) := by
    rcases hs with hs | hs <;> rw [hs] <;> linarith only [h0, h1]
  exact lt_of_le_of_ne h2 h.symm

private theorem infl_factor_le {x y s : ℝ} (hx : 0 < x ∧ x ≤ 1) (hy : 0 < y ∧ y ≤ 1) (hs : s = 1 ∨ s = -1)
    (h : 1 + s * (x * y) ≠ 0) : |(x + s * y) / (1 + s * (x * y))| ≤ 1 := by
  have hD := infl_den_pos hx hy hs h
  have a1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have a2 : 0 ≤ 1 - y := sub_nonneg.2 hy.2
  have a3 : 0 ≤ 1 + x := by linarith only [hx.1]
  have a4 : 0 ≤ 1 + y := by linarith only [hy.1]
  have h1 := mul_nonneg a1 a2
  have h2 := mul_nonneg a1 a4
  have h3 := mul_nonneg a3 a2
  have h4 := mul_nonneg a3 a4
  rw [abs_div, abs_of_pos hD, div_le_one hD]
  rcases hs with hs | hs
  · rw [hs]
    exact abs_le.2 ⟨by nlinarith only [h4], by nlinarith only [h1]⟩
  · rw [hs]
    exact abs_le.2 ⟨by nlinarith only [h3], by nlinarith only [h2]⟩

/-- `(1 - x) (1 - y) ≥ 0` and `(1 + x) (1 - y) ≥ 0` for `x = q^(-a)`, `y = q^(-b)`, and the same with `x` and `y`
exchanged. -/
theorem abs_blockFactor_le (hq : 2 ≤ q) (a b : ℕ) (t : Bool) (h : 1 + spin t * q⁻¹ ^ (a + b) ≠ 0) :
    |(q⁻¹ ^ a + spin t * q⁻¹ ^ b) / (1 + spin t * q⁻¹ ^ (a + b))| ≤ 1 := by
  rw [pow_add q⁻¹ a b] at h ⊢
  exact infl_factor_le (infl_pow_mem hq a) (infl_pow_mem hq b) (spin_cases t) h

private theorem infl_factor_sub_le {x y s : ℝ} (hx : 0 < x ∧ x ≤ 1 / 2) (hy : 0 < y ∧ y ≤ 1) (hs : s = 1 ∨ s = -1) :
    |(x + s * y) / (1 + s * (x * y)) - x| ≤ 2 * y := by
  have h0 : 0 < x * y := mul_pos hx.1 hy.1
  have h1 : x * y ≤ 1 / 2 * 1 := mul_le_mul hx.2 hy.2 hy.1.le (by norm_num)
  have hD2 : 1 / 2 ≤ 1 + s * (x * y) := by
    rcases hs with hs | hs <;> rw [hs] <;> linarith only [h0, h1]
  have hD : 0 < 1 + s * (x * y) := by linarith only [hD2]
  have e : (x + s * y) / (1 + s * (x * y)) - x = s * (y * (1 - x * x)) / (1 + s * (x * y)) := by
    have e1 : s * (y * (1 - x * x)) = (x + s * y) - x * (1 + s * (x * y)) := by ring
    rw [e1, sub_div, mul_div_cancel_right₀ _ hD.ne']
  have hxx : x * x ≤ 1 * 1 := mul_le_mul (by linarith only [hx.2]) (by linarith only [hx.2]) hx.1.le zero_le_one
  have hz0 : 0 ≤ y * (1 - x * x) := mul_nonneg hy.1.le (by linarith only [hxx])
  have hz1 : y * (1 - x * x) ≤ y := mul_le_of_le_one_right hy.1.le (by linarith only [mul_pos hx.1 hx.1])
  have h2 : |s * (y * (1 - x * x))| ≤ y := by
    rcases hs with hs | hs
    · rw [hs, one_mul, abs_of_nonneg hz0]
      exact hz1
    · rw [hs, neg_one_mul, abs_neg, abs_of_nonneg hz0]
      exact hz1
  have h3 : y * (1 / 2) ≤ y * (1 + s * (x * y)) := mul_le_mul_of_nonneg_left hD2 hy.1.le
  rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD, mul_assoc]
  linarith only [h2, h3]

/-- `q^(-b) ≤ 1 / (1 + b)`, by Bernoulli's inequality. -/
private theorem infl_pow_le (hq : 2 ≤ q) (b : ℕ) : q⁻¹ ^ b ≤ 1 / (1 + (b : ℝ)) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ q - 1 by linarith only [hq]) b
  have h2 : 1 + (q - 1) = q := by ring
  rw [h2] at h1
  have h3 : (b : ℝ) ≤ b * (q - 1) := le_mul_of_one_le_right hb (by linarith only [hq])
  have h4 : 0 < 1 + (b : ℝ) := by linarith only [hb]
  rw [inv_pow, one_div]
  exact inv_anti₀ h4 (by linarith only [h1, h3])

/-- For `a = 0` the left side is `0`. For `a ≥ 1` it is at most `q^(-b) / (1 - q⁻¹) ≤ 2 q^(-b) ≤ 2 / (1 + b)`, because
`1 + b ≤ 2 ^ b`. -/
theorem abs_blockFactor_sub_le (hq : 2 ≤ q) (a b : ℕ) (t : Bool) (h : 1 + spin t * q⁻¹ ^ (a + b) ≠ 0) :
    |(q⁻¹ ^ a + spin t * q⁻¹ ^ b) / (1 + spin t * q⁻¹ ^ (a + b)) - q⁻¹ ^ a| ≤ 2 * (a / ((a + b : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_add b] at h ⊢
    rw [pow_zero, div_self h, sub_self, abs_zero]
    exact mul_nonneg zero_le_two (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · obtain ⟨h0, h1⟩ := infl_inv_mem hq
    have hx : q⁻¹ ^ a ≤ 1 / 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ]
      exact (mul_le_of_le_one_left h0.le (infl_pow_mem hq m).2).trans h1
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 := infl_factor_sub_le ⟨(infl_pow_mem hq a).1, hx⟩ (infl_pow_mem hq b) (spin_cases t)
    have h3 := infl_pow_le hq b
    have h4 : 1 / (1 + (b : ℝ)) ≤ a / ((a + b : ℕ) : ℝ) := by
      have h5 : (b : ℝ) ≤ a * b := le_mul_of_one_le_left hb ha1
      rw [Nat.cast_add, div_le_div_iff₀ (by linarith only [hb]) (by linarith only [hb, ha1])]
      linarith only [h5]
    rw [pow_add q⁻¹ a b]
    exact h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) zero_le_two)

/-! ## The normalized characters -/

/-- The mean of the character of `S` in the state `X`. It is used for `X.h q ≠ 0` only. -/
def psi (q : ℝ) (S : Finset (Fin n)) (X : SLab n) : ℝ := charMean q S X / X.h q

/-- The factor of `psi` for a label with the fibre `F` and the sign `t`. -/
private def blk (q : ℝ) (S F : Finset (Fin n)) (t : Bool) : ℝ :=
  (q⁻¹ ^ (S ∩ F).card + spin t * q⁻¹ ^ (F \ S).card) / (1 + spin t * q⁻¹ ^ F.card)

private theorem infl_card_eq (S F : Finset (Fin n)) : F.card = (S ∩ F).card + (F \ S).card := by
  have h := Finset.card_sdiff_add_card_inter F S
  rw [Finset.inter_comm F S] at h
  omega

private theorem abs_blk_le (hq : 2 ≤ q) (S F : Finset (Fin n)) (t : Bool) (h : 1 + spin t * q⁻¹ ^ F.card ≠ 0) :
    |blk q S F t| ≤ 1 := by
  rw [infl_card_eq S F] at h
  unfold blk
  rw [infl_card_eq S F]
  exact abs_blockFactor_le hq _ _ t h

private theorem abs_blk_sub_le (hq : 2 ≤ q) (S F : Finset (Fin n)) (t : Bool) (h : 1 + spin t * q⁻¹ ^ F.card ≠ 0) :
    |blk q S F t - q⁻¹ ^ (S ∩ F).card| ≤ 2 * (((S ∩ F).card : ℝ) / (F.card : ℝ)) := by
  rw [infl_card_eq S F] at h
  unfold blk
  rw [infl_card_eq S F]
  exact abs_blockFactor_sub_le hq _ _ t h

private theorem infl_den_ne {X : SLab n} (hX : X.h q ≠ 0) (k : Fin n) :
    1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card ≠ 0 := by
  have h : ∏ k, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) ≠ 0 := hX
  exact Finset.prod_ne_zero_iff.1 h k (Finset.mem_univ k)

private theorem psi_eq_prod (S : Finset (Fin n)) (X : SLab n) : psi q S X = ∏ k, blk q S (X.fib k) (X.t k) := by
  unfold psi charMean SLab.h blk
  rw [Finset.prod_div_distrib]

/-- `psi` is the product over the labels of the factors in `abs_blockFactor_le`, with `a = |S ∩ F|`, `b = |F \ S|`. -/
theorem abs_psi_le (hq : 2 ≤ q) (S : Finset (Fin n)) {X : SLab n} (hX : X.h q ≠ 0) : |psi q S X| ≤ 1 := by
  rw [psi_eq_prod, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => abs_blk_le hq S _ _ (infl_den_ne hX k)

private theorem psi_univ {X : SLab n} (hX : X.h q ≠ 0) : psi q univ X = X.sgn := by
  unfold psi
  rw [charMean_univ, mul_div_cancel_right₀ _ hX]

private theorem psi_empty {X : SLab n} (hX : X.h q ≠ 0) : psi q ∅ X = 1 := by
  unfold psi
  rw [charMean_empty, div_self hX]

/-- The factors of two labels and the rest. -/
private theorem psi_split (S : Finset (Fin n)) (X : SLab n) {i j : Fin n} (hij : i ≠ j) :
    psi q S X = blk q S (X.fib i) (X.t i) * blk q S (X.fib j) (X.t j) *
      ∏ k ∈ (univ.erase i).erase j, blk q S (X.fib k) (X.t k) := by
  rw [psi_eq_prod, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]

/-- `Y` is one of the states that the process can reach from `X` by a gate between two different blocks. -/
def IsStep (X Y : SLab n) : Prop :=
  ∃ e : Edge n, X.l e.1.1 ≠ X.l e.1.2 ∧ (Y = X.merge (X.l e.1.1) (X.l e.1.2) ∨
    Y = X.move e.1.1 (X.l e.1.2) ∨ Y = X.move e.1.2 (X.l e.1.1))

/-- A step changes only two fibres and their signs. It keeps the union of the two fibres and the product of all
signs. -/
private theorem step_data {X Y : SLab n} (hXY : IsStep X Y) : ∃ i j : Fin n, i ≠ j ∧
    (∀ k, k ≠ i → k ≠ j → Y.fib k = X.fib k ∧ Y.t k = X.t k) ∧
    Y.fib i ∪ Y.fib j = X.fib i ∪ X.fib j ∧ Y.sgn = X.sgn := by
  obtain ⟨e, he, hY⟩ := hXY
  have hu : e.1.1 ∈ X.fib (X.l e.1.1) := SLab.mem_fib.2 rfl
  have hv : e.1.2 ∈ X.fib (X.l e.1.2) := SLab.mem_fib.2 rfl
  refine ⟨X.l e.1.1, X.l e.1.2, he, ?_⟩
  rcases hY with rfl | rfl | rfl
  · refine ⟨fun k h1 h2 => ⟨SLab.merge_fib_other X h1 h2, SLab.merge_t_other X h1 h2⟩, ?_, SLab.sgn_merge X he⟩
    rw [SLab.merge_fib_a X he, SLab.merge_fib_b X he, Finset.empty_union]
  · refine ⟨fun k h1 h2 => ⟨SLab.move_fib_other X h1 h2, rfl⟩, ?_, rfl⟩
    rw [SLab.move_fib_old X he.symm, SLab.move_fib_new X he.symm, Finset.union_insert, ← Finset.insert_union,
      Finset.insert_erase hu]
  · refine ⟨fun k h1 h2 => ⟨SLab.move_fib_other X h2 h1, rfl⟩, ?_, rfl⟩
    rw [SLab.move_fib_old X he, SLab.move_fib_new X he, Finset.insert_union, ← Finset.union_insert,
      Finset.insert_erase hv]

private theorem infl_inter_card (X : SLab n) {i j : Fin n} (hij : i ≠ j) (S : Finset (Fin n)) :
    (S ∩ X.fib i).card + (S ∩ X.fib j).card = (S ∩ (X.fib i ∪ X.fib j)).card := by
  have e : S ∩ (X.fib i ∪ X.fib j) = S ∩ X.fib i ∪ S ∩ X.fib j := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hd : Disjoint (S ∩ X.fib i) (S ∩ X.fib j) := Finset.disjoint_left.2 fun x h1 h2 =>
    hij ((SLab.mem_fib.1 (Finset.mem_inter.1 h1).2).symm.trans (SLab.mem_fib.1 (Finset.mem_inter.1 h2).2))
  rw [e, Finset.card_union_of_disjoint hd]

private theorem infl_prod_sub {A B α β : ℝ} (hB : |B| ≤ 1) (hα : |α| ≤ 1) :
    |A * B - α * β| ≤ |A - α| + |B - β| := by
  have e : A * B - α * β = (A - α) * B + α * (B - β) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hB
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hα

/-- The product of the factors of two labels is close to a number that depends only on the total number of sites of `S`
in the two fibres. -/
private theorem blk_pair_sub_le (hq : 2 ≤ q) (S : Finset (Fin n)) {X : SLab n} (hX : X.h q ≠ 0) (i j : Fin n) :
    |blk q S (X.fib i) (X.t i) * blk q S (X.fib j) (X.t j) - q⁻¹ ^ ((S ∩ X.fib i).card + (S ∩ X.fib j).card)| ≤
      2 * (((S ∩ X.fib i).card : ℝ) / ((X.fib i).card : ℝ)) +
        2 * (((S ∩ X.fib j).card : ℝ) / ((X.fib j).card : ℝ)) := by
  have hp := infl_pow_mem hq (S ∩ X.fib i).card
  have hα : |q⁻¹ ^ (S ∩ X.fib i).card| ≤ 1 := by
    rw [abs_of_pos hp.1]
    exact hp.2
  rw [pow_add q⁻¹ (S ∩ X.fib i).card (S ∩ X.fib j).card]
  exact (infl_prod_sub (abs_blk_le hq S _ _ (infl_den_ne hX j)) hα).trans
    (add_le_add (abs_blk_sub_le hq S _ _ (infl_den_ne hX i)) (abs_blk_sub_le hq S _ _ (infl_den_ne hX j)))

/-- The uniform probability vector on `F` (`0` if `F` is empty). -/
private def share (F : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ F then (F.card : ℝ)⁻¹ else 0

private theorem share_nonneg (F : Finset (Fin n)) (x : Fin n) : 0 ≤ share F x := by
  unfold share
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

private theorem sum_share (S F : Finset (Fin n)) : ∑ x ∈ S, share F x = ((S ∩ F).card : ℝ) / (F.card : ℝ) := by
  unfold share
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem sum_share_univ_le (F : Finset (Fin n)) : ∑ x, share F x ≤ 1 := by
  rw [sum_share, Finset.univ_inter]
  exact div_self_le_one _

/-- The coefficients in `exists_influence`. -/
private def influ (X Y : SLab n) (i j x : Fin n) : ℝ :=
  2 * (share (X.fib i) x + share (X.fib j) x + share (Y.fib i) x + share (Y.fib j) x)

private theorem influ_nonneg (X Y : SLab n) (i j x : Fin n) : 0 ≤ influ X Y i j x := by
  have h1 := share_nonneg (X.fib i) x
  have h2 := share_nonneg (X.fib j) x
  have h3 := share_nonneg (Y.fib i) x
  have h4 := share_nonneg (Y.fib j) x
  unfold influ
  linarith only [h1, h2, h3, h4]

private theorem sum_influ (X Y : SLab n) (i j : Fin n) (S : Finset (Fin n)) :
    ∑ x ∈ S, influ X Y i j x = 2 * (∑ x ∈ S, share (X.fib i) x + ∑ x ∈ S, share (X.fib j) x +
      ∑ x ∈ S, share (Y.fib i) x + ∑ x ∈ S, share (Y.fib j) x) := by
  unfold influ
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]

private theorem sum_influ_le (X Y : SLab n) (i j : Fin n) : ∑ x, influ X Y i j x ≤ 8 := by
  have h1 := sum_share_univ_le (X.fib i)
  have h2 := sum_share_univ_le (X.fib j)
  have h3 := sum_share_univ_le (Y.fib i)
  have h4 := sum_share_univ_le (Y.fib j)
  rw [sum_influ]
  linarith only [h1, h2, h3, h4]

private theorem infl_siteInd_nonneg (x : Fin n) (S : Finset (Fin n)) : 0 ≤ siteInd x S := by
  unfold siteInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem infl_siteInd_one {x : Fin n} {S : Finset (Fin n)} (hx : x ∈ S) (hS : S ≠ univ) : siteInd x S = 1 := by
  have h : x ∈ S ∧ S ≠ univ := ⟨hx, hS⟩
  unfold siteInd
  rw [ite_eq_left h]

private theorem infl_siteInd_zero {x : Fin n} {S : Finset (Fin n)} (hx : x ∉ S) : siteInd x S = 0 := by
  have h : ¬(x ∈ S ∧ S ≠ univ) := fun h => hx h.1
  unfold siteInd
  rw [ite_eq_right h]

private theorem sum_mul_siteInd (c : Fin n → ℝ) {S : Finset (Fin n)} (hS : S ≠ univ) :
    ∑ x, c x * siteInd x S = ∑ x ∈ S, c x := by
  have h1 : ∑ x ∈ S, c x * siteInd x S = ∑ x, c x * siteInd x S :=
    Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [infl_siteInd_zero hx, mul_zero]
  rw [← h1]
  exact Finset.sum_congr rfl fun x hx => by rw [infl_siteInd_one hx hS, mul_one]

/-- `exists_influence` for one set `S ≠ univ`, with the two labels that change. -/
private theorem abs_psi_sub_le (hq : 2 ≤ q) {X Y : SLab n} (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) {i j : Fin n}
    (hij : i ≠ j) (hrest : ∀ k, k ≠ i → k ≠ j → Y.fib k = X.fib k ∧ Y.t k = X.t k)
    (hunion : Y.fib i ∪ Y.fib j = X.fib i ∪ X.fib j) (S : Finset (Fin n)) :
    |psi q S Y - psi q S X| ≤ ∑ x ∈ S, influ X Y i j x := by
  have hcard : (S ∩ Y.fib i).card + (S ∩ Y.fib j).card = (S ∩ X.fib i).card + (S ∩ X.fib j).card := by
    rw [infl_inter_card Y hij, infl_inter_card X hij, hunion]
  have hR : ∏ k ∈ (univ.erase i).erase j, blk q S (Y.fib k) (Y.t k) =
      ∏ k ∈ (univ.erase i).erase j, blk q S (X.fib k) (X.t k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have h1 := Finset.mem_erase.1 hk
    have h2 := hrest k (Finset.mem_erase.1 h1.2).1 h1.1
    rw [h2.1, h2.2]
  have hR1 : |∏ k ∈ (univ.erase i).erase j, blk q S (X.fib k) (X.t k)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => abs_blk_le hq S _ _ (infl_den_ne hX k)
  have hx := blk_pair_sub_le hq S hX i j
  have hy := blk_pair_sub_le hq S hY i j
  rw [hcard] at hy
  rw [sum_influ, sum_share, sum_share, sum_share, sum_share, psi_split S Y hij, psi_split S X hij, hR, ← sub_mul,
    abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hR1).trans ?_
  refine (abs_sub_le _ (q⁻¹ ^ ((S ∩ X.fib i).card + (S ∩ X.fib j).card)) _).trans ?_
  rw [abs_sub_comm (q⁻¹ ^ ((S ∩ X.fib i).card + (S ∩ X.fib j).card))]
  linarith only [hx, hy]

/-- **One gate changes the characters little.** Here
`c x = 2 (1[x ∈ F_i]/|F_i| + 1[x ∈ F_j]/|F_j| + the same for the blocks of Y)`, where `i`, `j` are the labels of the two
ends of the gate. For `S = univ` both values are the product of the signs, which a gate does not change. For `S ≠ univ`
the factors of the other labels agree and are at most `1`; by `abs_blockFactor_sub_le` the product of the factors of the
labels `i`, `j` is close to `q^(-|S ∩ (F_i ∪ F_j)|)`, before and after the gate. -/
theorem exists_influence (hq : 2 ≤ q) {X Y : SLab n} (hXY : IsStep X Y) (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) :
    ∃ c : Fin n → ℝ, (∀ x, 0 ≤ c x) ∧ ∑ x, c x ≤ 8 ∧ ∀ S, |psi q S Y - psi q S X| ≤ ∑ x, c x * siteInd x S := by
  obtain ⟨i, j, hij, hrest, hunion, hsgn⟩ := step_data hXY
  refine ⟨influ X Y i j, influ_nonneg X Y i j, sum_influ_le X Y i j, fun S => ?_⟩
  by_cases hS : S = univ
  · rw [hS, psi_univ hY, psi_univ hX, hsgn, sub_self, abs_zero]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (influ_nonneg X Y i j x) (infl_siteInd_nonneg x _)
  · rw [sum_mul_siteInd (influ X Y i j) hS]
    exact abs_psi_sub_le hq hX hY hij hrest hunion S

/-! ## The predictions -/

/-- The mean of `siteSum` after `j` gates from `X`, multiplied by `X.h q`. -/
def predict (q : ℝ) (w : Edge n → ℝ) (j : ℕ) (X : SLab n) : ℝ := (edgeMean q w)^[j] (siteSum q) X

/-- `edgeMean_iterate_siteSum` divided by `X.h q`; `singleSum_sum` with one summand and the coefficient `(X.h q)⁻¹`. -/
theorem predict_div (hq : 1 < q) (w : Edge n → ℝ) (j : ℕ) (X : SLab n) :
    predict q w j X / X.h q = singleSum q w j (fun S => psi q S X) := by
  have h1 : (fun S => psi q S X) = fun S => ∑ _i ∈ ({()} : Finset Unit), (X.h q)⁻¹ * charMean q S X := by
    funext S
    rw [Finset.sum_singleton]
    exact div_eq_inv_mul _ _
  have h2 : singleSum q w j (fun S => ∑ _i ∈ ({()} : Finset Unit), (X.h q)⁻¹ * charMean q S X) =
      ∑ _i ∈ ({()} : Finset Unit), (X.h q)⁻¹ * singleSum q w j (fun S => charMean q S X) :=
    singleSum_sum q w j ({()} : Finset Unit) (fun _ => (X.h q)⁻¹) (fun _ S => charMean q S X)
  have h3 : predict q w j X = singleSum q w j (fun S => charMean q S X) := edgeMean_iterate_siteSum hq w j X
  rw [h1, h2, Finset.sum_singleton, h3]
  exact div_eq_inv_mul _ _

private theorem singleSum_add (q : ℝ) (w : Edge n → ℝ) (j : ℕ) (f g : Finset (Fin n) → ℝ) :
    singleSum q w j (fun S => f S + g S) = singleSum q w j f + singleSum q w j g := by
  have e1 : (fun S => f S + g S) = fun S => ∑ b : Bool, (1 : ℝ) * (cond b f g) S := by
    funext S
    rw [Fintype.sum_bool]
    change f S + g S = 1 * f S + 1 * g S
    ring
  have e2 : singleSum q w j (fun S => ∑ b : Bool, (1 : ℝ) * (cond b f g) S) =
      ∑ b : Bool, (1 : ℝ) * singleSum q w j (cond b f g) :=
    singleSum_sum q w j (univ : Finset Bool) (fun _ => (1 : ℝ)) (fun b => cond b f g)
  rw [e1, e2, Fintype.sum_bool]
  change 1 * singleSum q w j f + 1 * singleSum q w j g = singleSum q w j f + singleSum q w j g
  ring

private theorem singleSum_le_add (hq : 1 < q) (h0 : ∀ e, 0 ≤ w e) (j : ℕ) {f f' g : Finset (Fin n) → ℝ}
    (h : ∀ S, f S ≤ f' S + g S) : singleSum q w j f ≤ singleSum q w j f' + singleSum q w j g := by
  have h1 : singleSum q w j f ≤ singleSum q w j (fun S => f' S + g S) := singleSum_mono hq h0 j h
  rw [singleSum_add q w j f' g] at h1
  exact h1

/-- Two functions of sets whose difference is bounded by a combination of the `siteInd x`: the difference of their
`singleSum` decays. -/
private theorem abs_singleSum_sub_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) (j : ℕ) {f f' : Finset (Fin n) → ℝ}
    {c : Fin n → ℝ} (hc : ∀ x, 0 ≤ c x) (hf : ∀ S, |f S - f' S| ≤ ∑ x, c x * siteInd x S) :
    |singleSum q w j f - singleSum q w j f'| ≤ (∑ x, c x) * (1 - (1 - eta q) / E) ^ j := by
  have hq1 : 1 < q := by linarith only [hq]
  have hg : singleSum q w j (fun S => ∑ x, c x * siteInd x S) ≤ (∑ x, c x) * (1 - (1 - eta q) / E) ^ j := by
    have e : singleSum q w j (fun S => ∑ x, c x * siteInd x S) = ∑ x, c x * singleSum q w j (siteInd x) :=
      singleSum_sum q w j (univ : Finset (Fin n)) c (fun x => siteInd x)
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (singleSum_siteInd_le hn hq h j x) (hc x)
  have a1 : ∀ S, f S ≤ f' S + ∑ x, c x * siteInd x S := fun S => by
    have := (abs_le.1 (hf S)).2
    linarith only [this]
  have a2 : ∀ S, f' S ≤ f S + ∑ x, c x * siteInd x S := fun S => by
    have := (abs_le.1 (hf S)).1
    linarith only [this]
  have b1 : singleSum q w j f ≤ singleSum q w j f' + singleSum q w j (fun S => ∑ x, c x * siteInd x S) :=
    singleSum_le_add hq1 h.nonneg j a1
  have b2 : singleSum q w j f' ≤ singleSum q w j f + singleSum q w j (fun S => ∑ x, c x * siteInd x S) :=
    singleSum_le_add hq1 h.nonneg j a2
  exact abs_le.2 ⟨by linarith only [b2, hg], by linarith only [b1, hg]⟩

private theorem infl_rate_nonneg (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) : 0 ≤ 1 - (1 - eta q) / E := by
  have hE : 1 ≤ E := IsEdgeLaw.one_le hn h
  have hη := (eta_bounds hq).1
  exact sub_nonneg.2 ((div_le_one (by linarith only [hE])).2 (by linarith only [hE, hη]))

/-- **One gate changes the predictions little.** By `predict_div` both predictions are `singleSum` of characters, by
`exists_influence` the characters differ by a combination of the `siteInd x` with coefficients of sum at most `8`, and
by `singleSum_siteInd_le` the `singleSum` of each `siteInd x` decays. -/
theorem predict_step (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {X Y : SLab n} (hXY : IsStep X Y)
    (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) (j : ℕ) :
    |predict q w j Y / Y.h q - predict q w j X / X.h q| ≤ 8 * (1 - (1 - eta q) / E) ^ j := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨c, hc0, hc8, hc⟩ := exists_influence hq hXY hX hY
  rw [predict_div hq1 w j Y, predict_div hq1 w j X]
  exact (abs_singleSum_sub_le (f := fun S => psi q S Y) (f' := fun S => psi q S X) hn hq h j hc0 hc).trans
    (mul_le_mul_of_nonneg_right hc8 (pow_nonneg (infl_rate_nonneg hn hq h) j))

/-! ## The state with one block -/

/-- All sites have the label `k₀` with sign `b`; the empty labels have the sign `+`. -/
private def oneBlock (k₀ : Fin n) (b : Bool) : SLab n := ⟨fun _ => k₀, Function.update (fun _ : Fin n => true) k₀ b⟩

private theorem spin_oneBlock {k₀ k : Fin n} (b : Bool) (hk : k ≠ k₀) : spin ((oneBlock k₀ b).t k) = 1 := by
  have h : (oneBlock k₀ b).t k = true := by
    change Function.update (fun _ : Fin n => true) k₀ b k = true
    rw [Function.update_of_ne hk]
  rw [h]
  simp [spin]

private theorem sgn_oneBlock (k₀ : Fin n) (b : Bool) : (oneBlock k₀ b).sgn = spin b := by
  have h1 : ∏ k, spin ((oneBlock k₀ b).t k) = spin ((oneBlock k₀ b).t k₀) :=
    Finset.prod_eq_single k₀ (fun k _ hk => spin_oneBlock b hk) fun h => absurd (Finset.mem_univ k₀) h
  have h2 : (oneBlock k₀ b).t k₀ = b := by
    change Function.update (fun _ : Fin n => true) k₀ b k₀ = b
    rw [Function.update_self]
  rw [h2] at h1
  exact h1

private theorem h_oneBlock_ne (hn : 2 ≤ n) (hq : 2 ≤ q) (k₀ : Fin n) (b : Bool) : (oneBlock k₀ b).h q ≠ 0 := by
  have key : ∀ k ∈ (univ : Finset (Fin n)),
      1 + spin ((oneBlock k₀ b).t k) * q⁻¹ ^ ((oneBlock k₀ b).fib k).card ≠ 0 := by
    intro k _
    by_cases hk : k = k₀
    · have hF : (oneBlock k₀ b).fib k = univ := by
        ext x
        rw [SLab.mem_fib]
        exact ⟨fun _ => Finset.mem_univ x, fun _ => hk.symm⟩
      have hc : ((oneBlock k₀ b).fib k).card = n := by rw [hF, Finset.card_univ, Fintype.card_fin]
      obtain ⟨h0, h1⟩ := infl_inv_mem hq
      have h2 : q⁻¹ ^ n < 1 := pow_lt_one₀ h0.le (by linarith only [h1]) (by omega)
      have h3 : 0 < q⁻¹ ^ n := pow_pos h0 n
      have h4 : 0 < 1 + spin ((oneBlock k₀ b).t k) * q⁻¹ ^ n := by
        rcases spin_cases ((oneBlock k₀ b).t k) with hs | hs <;> rw [hs] <;> linarith only [h2, h3]
      rw [hc]
      exact h4.ne'
    · have h3 := (infl_pow_mem hq ((oneBlock k₀ b).fib k).card).1
      have h4 : 0 < 1 + q⁻¹ ^ ((oneBlock k₀ b).fib k).card := by linarith only [h3]
      rw [spin_oneBlock b hk, one_mul]
      exact h4.ne'
  have h : ∏ k, (1 + spin ((oneBlock k₀ b).t k) * q⁻¹ ^ ((oneBlock k₀ b).fib k).card) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 key
  exact h

private theorem exists_spin_eq_sgn (X : SLab n) : ∃ b : Bool, spin b = X.sgn := by
  rcases X.sgn_cases with h | h
  · exact ⟨true, by rw [h]; simp [spin]⟩
  · exact ⟨false, by rw [h]; simp [spin]⟩

private theorem predict_of_const (h1 : ∑ e, w e = 1) {X : SLab n} (hX : ∀ i j, X.l i = X.l j) (j : ℕ) :
    predict q w j X = siteSum q X := by
  unfold predict
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', edgeMean_of_const h1 _ hX, ih]

/-- The characters of two states with the same product of signs agree for `∅` and `univ`, and differ by at most `2`. -/
private theorem abs_psi_sub_le_of_sgn (hq : 2 ≤ q) {X Y : SLab n} (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0)
    (hs : X.sgn = Y.sgn) (S : Finset (Fin n)) : |psi q S X - psi q S Y| ≤ ∑ x, 2 * siteInd x S := by
  have h0 : ∀ x ∈ (univ : Finset (Fin n)), 0 ≤ 2 * siteInd x S := fun x _ =>
    mul_nonneg zero_le_two (infl_siteInd_nonneg x S)
  by_cases hS : S = univ
  · have e : psi q S X - psi q S Y = 0 := by rw [hS, psi_univ hX, psi_univ hY, hs, sub_self]
    rw [e, abs_zero]
    exact Finset.sum_nonneg h0
  · by_cases hE : S = ∅
    · have e : psi q S X - psi q S Y = 0 := by rw [hE, psi_empty hX, psi_empty hY, sub_self]
      rw [e, abs_zero]
      exact Finset.sum_nonneg h0
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hE
      have h1 : 2 * siteInd x S ≤ ∑ x, 2 * siteInd x S :=
        Finset.single_le_sum (f := fun x => 2 * siteInd x S) h0 (Finset.mem_univ x)
      rw [infl_siteInd_one hx hS] at h1
      obtain ⟨a1, a2⟩ := abs_le.1 (abs_psi_le hq S hX)
      obtain ⟨b1, b2⟩ := abs_le.1 (abs_psi_le hq S hY)
      have h2 : |psi q S X - psi q S Y| ≤ 2 :=
        abs_le.2 ⟨by linarith only [a1, b2], by linarith only [a2, b1]⟩
      linarith only [h1, h2]

/-- **The predictions are close to a fixed number.** `u` is the value of `siteSum / h` at the state with one block and
the sign `X.sgn` (all labels equal to one label `k₀`, sign `true` at the other labels). Every gate fixes this state
(`edgeMean_of_const`), so its predictions are `u` for all `j`. The characters of `X` and of this state agree for `S = ∅`
and `S = univ` and differ by at most `2 ≤ 2 ∑ x, siteInd x S` for the other sets. -/
theorem exists_predict_bound (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {X : SLab n} (hX : X.h q ≠ 0) :
    ∃ u : ℝ, ∀ j : ℕ, |predict q w j X / X.h q - u| ≤ 2 * n * (1 - (1 - eta q) / E) ^ j := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨b, hb⟩ := exists_spin_eq_sgn X
  obtain ⟨Y, hYl, hYs, hY⟩ : ∃ Y : SLab n, (∀ i j, Y.l i = Y.l j) ∧ X.sgn = Y.sgn ∧ Y.h q ≠ 0 :=
    ⟨oneBlock ⟨0, by omega⟩ b, fun _ _ => rfl, by rw [sgn_oneBlock, hb], h_oneBlock_ne hn hq _ b⟩
  refine ⟨siteSum q Y / Y.h q, fun j => ?_⟩
  have hsum : ∑ _x : Fin n, (2 : ℝ) = 2 * n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hd : |singleSum q w j (fun S => psi q S X) - singleSum q w j (fun S => psi q S Y)| ≤
      (∑ _x : Fin n, (2 : ℝ)) * (1 - (1 - eta q) / E) ^ j :=
    abs_singleSum_sub_le (f := fun S => psi q S X) (f' := fun S => psi q S Y) (c := fun _ => (2 : ℝ)) hn hq h j
      (fun _ => zero_le_two) (abs_psi_sub_le_of_sgn hq hX hY hYs)
  rw [hsum] at hd
  rw [← predict_of_const h.sum_eq_one hYl j, predict_div hq1 w j X, predict_div hq1 w j Y]
  exact hd

end StrongDesign.SlowestGraphWeak

end
