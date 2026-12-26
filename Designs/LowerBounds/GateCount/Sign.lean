import Designs.CutBounds.SignChain
import Designs.LowerBounds.WeakRelative.Characters

/-!
# The sum of the swap signs of all sites

Setting and notation of `Designs/CutBounds/SignChain.lean`: the site swap test after a fixed list `r` of gates (latest
gate first) on the input `|0…0⟩`. Here the statistic is the sum of the `n` signs.

## Main results

* `le_evL_siteSum`: after `L` gates the mean of the sum of the `n` signs is at least
  `n/q + n (1 − 1/q) (2/(q²+1))^{2L/n}`.
* `exp_siteSum`: `e^{θX}` as a combination of products of signs, `X` the sum of the `n` signs.
* `siteDeg`: the number of gates at a site.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign.GateCount

open StrongKDesign.ScaleChain

variable {n : ℕ}

/-! ## Gates at a site -/

/-- The number of gates of `l` that act on the site `v`. -/
def siteDeg (l : List (Edge n)) (v : Fin n) : ℕ := l.countP fun e => decide (v = e.1.1 ∨ v = e.1.2)

theorem siteDeg_cons (e : Edge n) (l : List (Edge n)) (v : Fin n) :
    siteDeg (e :: l) v = siteDeg l v + if v = e.1.1 ∨ v = e.1.2 then 1 else 0 := by
  simp [siteDeg, List.countP_cons]

theorem siteDeg_reverse (l : List (Edge n)) (v : Fin n) : siteDeg l.reverse v = siteDeg l v := by
  simp [siteDeg]

/-! ## The mean of the sum of the signs -/

section Mean

open StrongDesign.WeakRelativeLower

theorem mem_pullback_iff (B : Finset (Fin n)) (u v i : Fin n) :
    i ∈ BlockEquilibration.pullback B u v ↔ BlockEquilibration.relabel u v i ∈ B :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

theorem pullback_of_mem {B : Finset (Fin n)} {u v : Fin n} (hv : v ∈ B) :
    BlockEquilibration.pullback B u v = insert u B := by
  ext i
  rw [mem_pullback_iff]
  by_cases h : i = u
  · subst h
    rw [BlockEquilibration.relabel, Function.update_self]
    exact iff_of_true hv (mem_insert_self _ _)
  · rw [BlockEquilibration.relabel, Function.update_of_ne h, id, mem_insert]
    exact (or_iff_right h).symm

theorem pullback_of_notMem {B : Finset (Fin n)} {u v : Fin n} (hv : v ∉ B) :
    BlockEquilibration.pullback B u v = B.erase u := by
  ext i
  rw [mem_pullback_iff]
  by_cases h : i = u
  · subst h
    rw [BlockEquilibration.relabel, Function.update_self]
    exact iff_of_false hv (notMem_erase _ _)
  · rw [BlockEquilibration.relabel, Function.update_of_ne h, id, mem_erase]
    exact (and_iff_right h).symm

/-- `gateOp` is the action of a gate on functions of a set of `WeakRelative/Characters.lean`. -/
theorem gateOp_eq_gateAct (q : ℝ) (e : Edge n) (F : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    gateOp (q / (q ^ 2 + 1)) e F B = gateAct q e F B := by
  unfold gateOp gateAct
  by_cases hx : e.1.1 ∈ B <;> by_cases hy : e.1.2 ∈ B
  · rw [ite_eq_right (show ¬IsConflict B e from fun h => h.elim (fun h => h.2 hy) fun h => h.1 hx),
      ite_eq_right (show ¬BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => h (iff_of_true hx hy)),
      pullback_of_mem hy, pullback_of_mem hx, insert_eq_of_mem hx, insert_eq_of_mem hy]
    ring
  · rw [ite_eq_left (show IsConflict B e from Or.inl ⟨hx, hy⟩),
      ite_eq_left (show BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => hy (h.1 hx)),
      pullback_of_notMem hy, pullback_of_mem hx, sdiff_pair_of_notMem hy, union_pair_of_mem hx, BlockEquilibration.eta]
    ring
  · rw [ite_eq_left (show IsConflict B e from Or.inr ⟨hx, hy⟩),
      ite_eq_left (show BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => hx (h.2 hy)),
      pullback_of_mem hy, pullback_of_notMem hx, pair_comm, sdiff_pair_of_notMem hx,
      union_pair_of_mem hy, BlockEquilibration.eta]
    ring
  · rw [ite_eq_right (show ¬IsConflict B e from fun h => h.elim (fun h => hx h.1) fun h => hy h.2),
      ite_eq_right (show ¬BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => h (iff_of_false hx hy)),
      pullback_of_notMem hy, pullback_of_notMem hx, erase_eq_of_notMem hx, erase_eq_of_notMem hy]
    ring

theorem pull_eq_schedAct (q : ℝ) (r : List (Edge n)) :
    pull (q / (q ^ 2 + 1)) r = schedAct q r fun _ => 1 := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    funext B
    rw [schedAct_cons, ← ih]
    exact gateOp_eq_gateAct q e _ B

/-- The arithmetic and geometric mean, with the geometric mean written as an exponential. -/
theorem card_mul_exp_le_sum {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) {s : ℝ} (h : Real.exp (n * s) ≤ ∏ i, z i) :
    n * Real.exp s ≤ ∑ i, z i := by
  have h1 : n * s ≤ ∑ i, Real.log (z i) := by
    have h2 := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp, Real.log_prod fun i _ => (hz i).ne'] at h2
  have h3 : ∀ i, Real.exp s * (1 + (Real.log (z i) - s)) ≤ z i := by
    intro i
    have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (z i) - s)) (Real.exp_pos s).le
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log (hz i), add_comm] at h4
    exact h4
  have h5 : ∑ i, Real.exp s * (1 + (Real.log (z i) - s)) =
      Real.exp s * (n + (∑ i, Real.log (z i) - n * s)) := by
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h6 : ∑ i, Real.exp s * (1 + (Real.log (z i) - s)) ≤ ∑ i, z i := sum_le_sum fun i _ => h3 i
  have h7 := mul_nonneg (Real.exp_pos s).le (sub_nonneg.2 h1)
  rw [h5, mul_add] at h6
  linarith only [h6, h7]

/-- The numbers of `chainVal` add up to at least `n/q + n (1 − 1/q) (2/(q²+1))^{2L/n}` after `L` gates. -/
theorem le_sum_chainVal {q : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (r : List (Edge n)) {x : ℝ}
    (hx : 4 * r.length * Real.log ((q ^ 2 + 1) / 2) ≤ n * x) :
    n / q + n * (1 - 1 / q) * Real.exp (-(x / 2)) ≤ ∑ i, chainVal q r i := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q - 1 := by linarith only [hq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := Real.log ((q ^ 2 + 1) / 2) with hlam
  set s : ℝ := Real.log (q - 1) - 2 * r.length / n * lam with hs
  have hns : (n : ℝ) * (2 * r.length / n) = 2 * r.length := mul_div_cancel₀ _ hn0.ne'
  have hprod : Real.exp (n * s) ≤ ∏ i, (q * chainVal q r i - 1) := by
    refine le_trans (le_of_eq ?_) (le_prod_chainVal_sub (by linarith only [hq]) r)
    have h1 : 2 / (q ^ 2 + 1) = Real.exp (-lam) := by
      rw [Real.exp_neg, hlam, Real.exp_log (by positivity), inv_div]
    have h2 : (q - 1) ^ n = Real.exp (n * Real.log (q - 1)) := by rw [Real.exp_nat_mul, Real.exp_log hq1]
    have h3 : ((2 / (q ^ 2 + 1)) ^ 2) ^ r.length = Real.exp (-(2 * r.length * lam)) := by
      rw [h1, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h2, h3, ← Real.exp_add]
    congr 1
    rw [hs]
    linear_combination (-lam) * hns
  have hz : ∀ i, 0 < q * chainVal q r i - 1 := by
    intro i
    refine lt_of_le_of_ne (sub_nonneg.2 (chainVal_bounds (by linarith only [hq]) r i).1) fun h => ?_
    have h1 := (Real.exp_pos _).trans_le hprod
    rw [prod_eq_zero (mem_univ i) h.symm] at h1
    exact lt_irrefl _ h1
  have h4 := card_mul_exp_le_sum hz hprod
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h4
  have h5 : (q - 1) * Real.exp (-(x / 2)) ≤ Real.exp s := by
    have h6 : 2 * r.length / n * lam ≤ x / 2 := by
      refine le_of_mul_le_mul_left ?_ hn0
      rw [← mul_assoc, hns]
      linarith only [hx]
    calc (q - 1) * Real.exp (-(x / 2)) = Real.exp (Real.log (q - 1) + -(x / 2)) := by
          rw [Real.exp_add, Real.exp_log hq1]
      _ ≤ Real.exp s := Real.exp_le_exp.2 (by rw [hs]; linarith only [h6])
  have h7 := mul_le_mul_of_nonneg_left h5 hn0.le
  have h8 : n / q + n * (1 - 1 / q) * Real.exp (-(x / 2)) = (n + n * ((q - 1) * Real.exp (-(x / 2)))) / q := by
    rw [eq_div_iff hq0.ne']
    linear_combination (n - n * Real.exp (-(x / 2))) * one_div_mul_cancel hq0.ne'
  rw [h8, div_le_iff₀ hq0]
  linarith only [h4, h7]

end Mean

/-! ## The sum of the `n` signs -/

/-- The sum of the signs of the `n` sites. -/
def siteSum (D : Finset (Fin n)) : ℝ := ∑ i, chiB {i} D

/-- **The mean after few gates.** If the list has `L` gates with `4 L log((q²+1)/2) ≤ n x`, the mean of the sum of the
signs is at least `n/q + n (1 − 1/q) e^{−x/2}`. -/
theorem le_evL_siteSum {q : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (r : List (Edge n)) {x : ℝ}
    (hx : 4 * r.length * Real.log ((q ^ 2 + 1) / 2) ≤ n * x) :
    n / q + n * (1 - 1 / q) * Real.exp (-(x / 2)) ≤ evL (q / (q ^ 2 + 1)) r siteSum := by
  refine (le_sum_chainVal hq hn r hx).trans ?_
  refine le_of_le_of_eq (sum_le_sum fun i _ => ?_) (evL_sum_chiB _ r fun i : Fin n => {i}).symm
  show _ ≤ pull (q / (q ^ 2 + 1)) r {i}
  rw [pull_eq_schedAct]
  have h := StrongDesign.WeakRelativeLower.prod_chainVal_le (show 1 < q by linarith only [hq]) r {i}
  rwa [prod_singleton] at h

/-- The exponential of the sum of the signs as a combination of products of signs. -/
theorem exp_siteSum (θ : ℝ) (D : Finset (Fin n)) :
    Real.exp (θ * siteSum D) =
      ∑ A : Finset (Fin n), Real.sinh θ ^ A.card * Real.cosh θ ^ (n - A.card) * chiB A D := by
  have h1 : ∀ i : Fin n, Real.exp (θ * chiB {i} D) = Real.sinh θ * sgn D i + Real.cosh θ := by
    intro i
    rw [chiB, prod_singleton, Real.sinh_eq, Real.cosh_eq, sgn]
    split_ifs
    · rw [mul_neg_one]
      ring
    · rw [mul_one]
      ring
  rw [siteSum, mul_sum, Real.exp_sum, prod_congr rfl fun i _ => h1 i, prod_add, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_mul_distrib, prod_const, prod_const, card_univ_sdiff, Fintype.card_fin, chiB]
  ring

end StrongKDesign.GateCount

end
