import Designs.Strong.Relative.FromTwoDesigns.Statement
import Designs.Strong.Relative.FromTwoDesigns.SwapDecay

/-!
# Order `k` strong 2-designs form a strong `k`-design: proof

The proofs of `StrongRelOfStrongTwoDesigns` and `StrongRelOfStrongTwoDesignsGeneral`.

1. A strong 2-design with relative error `a` reduces the purities by the factor `θ = n a / (q^n + 1 - n)`. The factors
   of independent circuits multiply (`purityDecay_concat`).
2. The purities control every number of copies: after `T` circuits, `‖Φ - E‖ ≤ θ^(0.42 T)` for all choices of queries to
   `U` and `Ū`, and the relative error is at most `q^(2nk) θ^(0.42 T)` (`isStrongRelativeDesign_scheduleLaw_of_decay`).
   It is at most `ε` if `T log (1/θ) ≥ 2.4 (2 n k log q + log (1/ε))`, because `0.42 · 2.4 ≥ 1`.
3. `θ` is exponentially small in `n`: `θ ≤ q^(-2n/3)` for `a = 1/2` (`rate_half_le`). So the number of circuits that
   compensates `q^(2nk)` is proportional to `k` and does not depend on `n`.

## Main results

* **`strongRelOfStrongTwoDesigns : StrongRelOfStrongTwoDesigns`**;
* `strongRelOfStrongTwoDesignsGeneral : StrongRelOfStrongTwoDesignsGeneral`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (scheduleLaw)

variable {n q : ℕ}

theorem lt_pow_add_one_sub (hq : 2 ≤ q) (n : ℕ) : (0 : ℝ) < (q : ℝ) ^ n + 1 - n := by
  have h1 : (n : ℝ) < (q : ℝ) ^ n := by exact_mod_cast Nat.lt_pow_self (by omega : 1 < q)
  linarith only [h1]

/-- **Strong 2-designs with relative error `a` form a strong `k`-design**: the proof of
`StrongRelOfStrongTwoDesignsGeneral`. -/
theorem strongRelOfStrongTwoDesignsGeneral : StrongRelOfStrongTwoDesignsGeneral := by
  intro q n k Bs a ε hq hn hk ha hna hε hε1 hB hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD := lt_pow_add_one_sub hq n
  have hd := purityDecay_concat hq (by omega) ha.le Bs hB
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = n * a / ((q : ℝ) ^ n + 1 - n) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hD]; exact hna
  have hinv : ((q : ℝ) ^ n + 1 - n) / (n * a) = θ⁻¹ := by rw [hθ, inv_div]
  rw [← hθ] at hd
  rw [hinv, Real.log_inv, div_le_iff₀ (neg_pos.2 (Real.log_neg hθ0 hθ1))] at hT
  have hδ0 : 0 < θ ^ Bs.length := pow_pos hθ0 _
  have hδ1 : θ ^ Bs.length ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  refine isStrongRelativeDesign_scheduleLaw_of_decay hq hn hδ0.le hδ1 hd
    (pow_mul_rpow_le_of_log_le (by omega) hδ0 hδ1 hε ?_)
  rw [one_div (θ ^ _), Real.log_inv, Real.log_pow]
  exact hT.trans_eq (mul_neg _ _)

/-- For `a = 1/2` the rate is at most `q^(-2n/3)`, in integers. -/
theorem cube_mul_sq_le (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (n : ℝ) ^ 3 * ((q : ℝ) ^ n) ^ 2 ≤ 8 * ((q : ℝ) ^ n + 1 - n) ^ 3 := by
  have hind : ∀ m : ℕ, 5 ≤ m → m ^ 3 + 24 * m ≤ 8 * 2 ^ m + 24 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h1 : m ^ 2 * 5 ≤ m ^ 3 := by
        rw [pow_succ m 2]
        exact Nat.mul_le_mul_left _ hm
      have h2 : m * 5 ≤ m ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left _ hm
      have h3 : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
      rw [h3, pow_succ 2 m]
      omega
  have hbig : n ^ 3 + 24 * n ≤ 8 * q ^ n + 24 →
      (n : ℝ) ^ 3 * ((q : ℝ) ^ n) ^ 2 ≤ 8 * ((q : ℝ) ^ n + 1 - n) ^ 3 := fun h => by
    have h1 : (n : ℝ) ^ 3 + 24 * n ≤ 8 * (q : ℝ) ^ n + 24 := by exact_mod_cast h
    have h2 : (n : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < q)).le
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    generalize (q : ℝ) ^ n = N at *
    generalize (n : ℝ) = m at *
    have h4 : 0 ≤ (m - 1) ^ 2 * (3 * N - (m - 1)) := mul_nonneg (sq_nonneg _) (by linarith only [h2, h3])
    have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg N)
    linear_combination h5 + 8 * h4
  have hmono : 2 ^ n ≤ q ^ n := Nat.pow_le_pow_left hq n
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · rcases hq.eq_or_lt with rfl | hq3
    · interval_cases n <;> norm_num
    · have h3 : 3 ^ n ≤ q ^ n := Nat.pow_le_pow_left hq3 n
      refine hbig ?_
      interval_cases n <;> omega
  · exact hbig ((hind n h5).trans (by omega))

/-- For `a = 1/2` the logarithm of the rate is at least `(2/3) n log q`. -/
theorem rate_half_le (hq : 2 ≤ q) (hn : 2 ≤ n) :
    2 / 3 * (n * Real.log q) ≤ Real.log (((q : ℝ) ^ n + 1 - n) / (n * (1 / 2))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD := lt_pow_add_one_sub hq n
  have h1 : ((q : ℝ) ^ n) ^ 2 ≤ (((q : ℝ) ^ n + 1 - n) / (n * (1 / 2))) ^ 3 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h2 := cube_mul_sq_le hq hn
    linear_combination (1 / 8 : ℝ) * h2
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith only [h2]

/-- **`7.2 k` strong 2-designs form a strong `k`-design**: the proof of `StrongRelOfStrongTwoDesigns`. -/
theorem strongRelOfStrongTwoDesigns : StrongRelOfStrongTwoDesigns := by
  intro q n k Bs ε hq hn hk hε hε1 hB hT
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < n * Real.log q := mul_pos (by linarith only [hn2]) (Real.log_pos hq1)
  have hr := rate_half_le hq hn
  have hpos : 0 < Real.log (((q : ℝ) ^ n + 1 - n) / (n * (1 / 2))) := lt_of_lt_of_le (by linarith only [hL]) hr
  have hD := lt_pow_add_one_sub hq n
  have hnp : (0 : ℝ) < n * (1 / 2) := by linarith only [hn2]
  refine strongRelOfStrongTwoDesignsGeneral q n k Bs (1 / 2) ε hq hn hk one_half_pos
    ((one_lt_div hnp).1 ((Real.log_pos_iff (div_pos hD hnp).le).1 hpos)) hε hε1 hB ?_
  rw [div_le_iff₀ hpos]
  refine le_trans (le_of_eq ?_) (mul_le_mul hT hr (by linarith only [hL]) (Nat.cast_nonneg _))
  have h1 : 3.6 * Real.log (1 / ε) / (n * Real.log q) * (n * Real.log q) = 3.6 * Real.log (1 / ε) :=
    div_mul_cancel₀ _ hL.ne'
  linear_combination (-(2 / 3) : ℝ) * h1

end StrongKDesign

end
