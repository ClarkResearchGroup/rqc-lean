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
3. `θ` is exponentially small in `n`: `log (1/θ) ≥ n log q / (1 + log_q n / n)` for `a = 1/2` (`rate_half_le`). So the
   number of circuits that compensates `q^(2nk)` is proportional to `k` and bounded in `n`.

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

/-! ### The rate for relative error `1/2`

With `u = n log q`, `l = log n` and `D = log (2 (q^n + 1 - n)/n)` the claim is `u ≤ (1 + l/u) D`. Here
`D = u - l + log (2 (1 - (n-1)/q^n))`, so it says `l² ≤ (u + l) log (2 (1 - (n-1)/q^n))`. The worst case is `q = 2`. -/

/-- `x² ≤ (7/8) (2^x + x)` for `x ≥ 1`. The power is bounded below by a square, `e^y ≥ (1 + y/2)²`, around `x = 3` and
around `x = 4`. -/
theorem sq_le_two_rpow {x : ℝ} (hx : 1 ≤ x) : x ^ 2 ≤ 7 / 8 * ((2 : ℝ) ^ x + x) := by
  have ha1 := Real.log_two_gt_d9
  have ha2 := Real.log_two_lt_d9
  have key : ∀ c : ℕ, 0 ≤ 1 + (x - c) * Real.log 2 / 2 →
      (2 : ℝ) ^ c * (1 + (x - c) * Real.log 2 / 2) ^ 2 ≤ (2 : ℝ) ^ x := by
    intro c hc
    have h1 : (2 : ℝ) ^ x = (2 : ℝ) ^ c * Real.exp ((x - c) * Real.log 2 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.rpow_natCast 2 c, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos,
        ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc ?_ 2) (by positivity)
    linarith only [Real.add_one_le_exp ((x - c) * Real.log 2 / 2)]
  generalize Real.log 2 = a at *
  have hsq1 : 0.48 ≤ a ^ 2 := by nlinarith only [ha1]
  have hsq2 : a ^ 2 ≤ 0.4806 := by nlinarith only [ha1, ha2]
  rcases le_total x 4 with h4 | h4
  · have h := key 3 (by push_cast; nlinarith only [hx, ha1, ha2])
    push_cast at h
    have p1 : 0 ≤ (4 - x) * (x - 1) * (1 - 7 / 4 * a ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith only [h4]) (by linarith only [hx])) (by linarith only [hsq2])
    have p2 : 0 ≤ (x - 1) * (7 * a - 45 / 8 + 7 / 4 * a ^ 2 + 1 / 8) :=
      mul_nonneg (by linarith only [hx]) (by linarith only [ha1, hsq1])
    have p3 : 0 ≤ (4 - x) * (15 / 2 * 1 + 13 / 8 - 14 * a + 7 * a ^ 2 - 5 / 4 - 1) :=
      mul_nonneg (by linarith only [h4]) (by linarith only [ha2, hsq1])
    nlinarith only [h, p1, p2, p3, hx, h4, ha1, ha2, hsq1, hsq2]
  · have h := key 4 (by push_cast; nlinarith only [h4, ha1, ha2])
    push_cast at h
    have p1 : 0 ≤ (x - 4) * (14 * a - 57 / 8) := mul_nonneg (by linarith only [h4]) (by linarith only [ha1])
    have p2 : 0 ≤ (x - 4) ^ 2 * (7 / 2 * a ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by linarith only [hsq1])
    linear_combination 7 / 8 * h + p1 + p2 + (3 / 2 : ℝ) * (zero_le_one (α := ℝ))

/-- From `log₂ n ≤ ρ` and `ρ² ≤ κ (n + ρ)` to the inequality for natural logarithms, `a = log 2`. -/
theorem sq_le_mul_of_le {a l m κ ρ : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hlρ : l ≤ ρ * a) (hκρ : κ ≤ ρ)
    (h : ρ ^ 2 ≤ κ * (m + ρ)) : l ^ 2 ≤ κ * a * (m * a + l) := by
  have h1 : 0 ≤ (ρ * a - l) * (l + (ρ - κ) * a) :=
    mul_nonneg (by linarith only [hlρ]) (add_nonneg hl (mul_nonneg (by linarith only [hκρ]) ha))
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg a)
  linear_combination h1 + h2

theorem log_le_mul_log_two {y : ℝ} (hy : 0 < y) (r s : ℕ) (hs : 0 < s) (h : y ^ s ≤ 2 ^ r) :
    Real.log y ≤ r / s * Real.log 2 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := Real.log_le_log (pow_pos hy s) h
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  linarith only [h1]

theorem mul_log_two_le_log {y : ℝ} (r s : ℕ) (hs : 0 < s) (h : 2 ^ r ≤ y ^ s) :
    r / s * Real.log 2 ≤ Real.log y := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
  linarith only [h1]

/-- The case `q = 2`, with a number `κ` between the two sides. -/
theorem exists_sq_log_le (hn : 2 ≤ n) : ∃ κ : ℝ, 0 < κ ∧
    Real.log n ^ 2 ≤ κ * Real.log 2 * (n * Real.log 2 + Real.log n) ∧
    κ * Real.log 2 ≤ Real.log (2 * (1 - (n - 1) / 2 ^ n)) := by
  have ha : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rcases Nat.lt_or_ge n 6 with h6 | h6
  · interval_cases n
    · refine ⟨1 / 2, by norm_num, sq_le_mul_of_le (ρ := 1) ha.le hl (by norm_num) (by norm_num) (by norm_num), ?_⟩
      convert mul_log_two_le_log (y := 3 / 2) 1 2 (by norm_num) (by norm_num) using 2 <;> norm_num
    · refine ⟨4 / 7, by norm_num, sq_le_mul_of_le (ρ := 8 / 5) ha.le hl ?_ (by norm_num) (by norm_num), ?_⟩
      · exact_mod_cast log_le_mul_log_two (by norm_num) 8 5 (by norm_num) (by norm_num)
      · convert mul_log_two_le_log (y := 3 / 2) 4 7 (by norm_num) (by norm_num) using 2
        norm_num
    · refine ⟨2 / 3, by norm_num, sq_le_mul_of_le (ρ := 2) ha.le hl ?_ (by norm_num) (by norm_num), ?_⟩
      · have h := log_le_mul_log_two (y := ((4 : ℕ) : ℝ)) (by norm_num) 2 1 (by norm_num) (by norm_num)
        simpa using h
      · convert mul_log_two_le_log (y := 13 / 8) 2 3 (by norm_num) (by norm_num) using 2
        norm_num
    · refine ⟨4 / 5, by norm_num, sq_le_mul_of_le (ρ := 7 / 3) ha.le hl ?_ (by norm_num) (by norm_num), ?_⟩
      · exact_mod_cast log_le_mul_log_two (by norm_num) 7 3 (by norm_num) (by norm_num)
      · convert mul_log_two_le_log (y := 7 / 4) 4 5 (by norm_num) (by norm_num) using 2
        norm_num
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    refine ⟨7 / 8, by norm_num, ?_, ?_⟩
    · have h2n : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
      have h1 := sq_le_two_rpow (x := Real.logb 2 n) ((one_le_div ha).2 h2n)
      rw [Real.rpow_logb two_pos (by norm_num) hn0] at h1
      have h2 : Real.logb 2 n * Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log 2))
      rw [← h2]
      linear_combination h3
    · have hind : ∀ m : ℕ, 6 ≤ m → 64 * m ≤ 5 * 2 ^ m + 64 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h1 : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm
          rw [pow_succ]
          omega
      have h1 : (64 : ℝ) * n ≤ 5 * 2 ^ n + 64 := by exact_mod_cast hind n h6
      have h2 : ((n : ℝ) - 1) / 2 ^ n ≤ 5 / 64 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [h1]
      have h3 : (7 / 8 : ℝ) * Real.log 2 ≤ Real.log (59 / 32) := by
        exact_mod_cast mul_log_two_le_log 7 8 (by norm_num) (by norm_num)
      exact h3.trans (Real.log_le_log (by norm_num) (by linarith only [h2]))

/-- For relative error `1/2` the logarithm of the rate is at least `n log q / (1 + log_q n / n)`. -/
theorem rate_half_le (hq : 2 ≤ q) (hn : 2 ≤ n) :
    n * Real.log q ≤ (1 + Real.logb q n / n) * Real.log (((q : ℝ) ^ n + 1 - n) / (n * (1 / 2))) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by linarith only [hq2]) n
  have ha : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hq2
  have hL0 : 0 < Real.log q := ha.trans_le hL
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨κ, hκ, h1, h2⟩ := exists_sq_log_le hn
  have hp2 : (0 : ℝ) < 2 * (1 - (n - 1) / 2 ^ n) := by
    have h3 : (n : ℝ) < 2 ^ n := by exact_mod_cast n.lt_two_pow_self
    have h4 : ((n : ℝ) - 1) / 2 ^ n < 1 := by
      rw [div_lt_one (by positivity)]
      linarith only [h3]
    linarith only [h4]
  have hp : 2 * (1 - ((n : ℝ) - 1) / 2 ^ n) ≤ 2 * (1 - (n - 1) / (q : ℝ) ^ n) := by
    have h3 : ((n : ℝ) - 1) / (q : ℝ) ^ n ≤ (n - 1) / 2 ^ n :=
      div_le_div_of_nonneg_left (by linarith only [hn2]) (by positivity) (pow_le_pow_left₀ two_pos.le hq2 n)
    linarith only [h3]
  have hD : Real.log (((q : ℝ) ^ n + 1 - n) / (n * (1 / 2))) =
      n * Real.log q - Real.log n + Real.log (2 * (1 - (n - 1) / (q : ℝ) ^ n)) := by
    rw [← Real.log_pow, ← Real.log_div hqn.ne' hn0.ne', ← Real.log_mul (by positivity) (hp2.trans_le hp).ne']
    congr 1
    field_simp
    ring
  have hκD := h2.trans (Real.log_le_log hp2 hp)
  have hu : 0 < n * Real.log q := mul_pos hn0 hL0
  have hlog : 1 + Real.logb q n / n = (n * Real.log q + Real.log n) / (n * Real.log q) := by
    rw [Real.logb]
    field_simp
  rw [hlog, div_mul_eq_mul_div, le_div_iff₀ hu, hD]
  have h3 := mul_le_mul_of_nonneg_left hκD (add_nonneg hu.le hl)
  have h4 : 0 ≤ κ * Real.log 2 * (n * (Real.log q - Real.log 2)) :=
    mul_nonneg (mul_pos hκ ha).le (mul_nonneg hn0.le (by linarith only [hL]))
  linear_combination h1 + h3 + h4

/-- **About `4.8 k` strong 2-designs form a strong `k`-design**: the proof of `StrongRelOfStrongTwoDesigns`. -/
theorem strongRelOfStrongTwoDesigns : StrongRelOfStrongTwoDesigns := by
  intro q n k Bs ε hq hn hk hε hε1 hB hT
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log q := Real.log_pos hq1
  have hr := rate_half_le hq hn
  have hc : 0 < 1 + Real.logb q n / n :=
    add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (div_nonneg (Real.log_natCast_nonneg n) hL.le) hn0.le)
  have hpos : 0 < Real.log (((q : ℝ) ^ n + 1 - n) / (n * (1 / 2))) :=
    pos_of_mul_pos_right ((mul_pos hn0 hL).trans_le hr) hc.le
  have hD := lt_pow_add_one_sub hq n
  have hnp : (0 : ℝ) < n * (1 / 2) := by linarith only [hn0]
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  refine strongRelOfStrongTwoDesignsGeneral q n k Bs (1 / 2) ε hq hn hk one_half_pos
    ((one_lt_div hnp).1 ((Real.log_pos_iff (div_pos hD hnp).le).1 hpos)) hε hε1 hB ?_
  rw [div_le_iff₀ hpos]
  have hx : 0 ≤ (k : ℝ) + Real.logb q (1 / ε) / (2 * n) :=
    add_nonneg (Nat.cast_nonneg _) (div_nonneg (div_nonneg hE hL.le) (by linarith only [hn0]))
  have h1 := mul_le_mul_of_nonneg_right hT hpos.le
  have h2 := mul_le_mul_of_nonneg_left hr hx
  have h3 : Real.logb q (1 / ε) / (2 * n) * (n * Real.log q) = Real.log (1 / ε) / 2 := by
    rw [Real.logb]
    field_simp
  linear_combination h1 + 4.8 * h2 - 4.8 * h3

end StrongKDesign

end
