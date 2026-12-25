import Designs.Weak.Relative.SecondMoments.SignChain.Algebra
import Misc.Designs.BlockEquilibration.RandomEdgeStatement

/-!
# Real inequalities for Theorem R: the constant `A_q` and the Bernoulli step

Scalar facts used in `Misc/Designs/BlockEquilibration/RandomEdge/Main.lean`: the comparison of `C^{x+1}` with
`A_q (C^x − 1)` (`base_const_le`), the Bernoulli step (`bernoulli_step`), bounds on `constA`, and `e^δ − 1 ≤ 1.72 δ` on
`[0, 1]` (`exp_sub_one_le`).
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-- Step 6: `((1 + q^{−n})/2) C^{x+1} ≤ A_q (C^x − 1)` for `x ≥ 1`. -/
theorem base_const_le {q : ℝ} (hq : 1 < q) (n : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    (1 + q⁻¹ ^ n) / 2 * (2 * q / (q - 1)) ^ (x + 1) ≤
      constA n q * ((2 * q / (q - 1)) ^ x - 1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set C : ℝ := 2 * q / (q - 1) with hC
  have hC1 : 1 ≤ C := by
    rw [hC, le_div_iff₀ hq1]; linarith
  have hY : C ≤ C ^ x := by simpa using pow_le_pow_right₀ hC1 hx
  have hqi0 : 0 < q⁻¹ := inv_pos.2 hq0
  have ha0 : 0 < q⁻¹ ^ n := pow_pos hqi0 n
  have hk : C / 2 * C ^ x ≤ 2 * q ^ 2 / (q ^ 2 - 1) * (C ^ x - 1) := by
    have hq2 : 0 < q ^ 2 - 1 := by nlinarith
    have hCq : C * (q - 1) = 2 * q := by rw [hC]; field_simp
    have hid : 2 * q ^ 2 / (q ^ 2 - 1) * (C ^ x - 1) - C / 2 * C ^ x
        = q / (q ^ 2 - 1) * ((q - 1) * C ^ x - 2 * q) := by
      rw [hC]; field_simp; ring
    have hpos : 0 ≤ (q - 1) * C ^ x - 2 * q := by nlinarith
    have : 0 ≤ q / (q ^ 2 - 1) * ((q - 1) * C ^ x - 2 * q) := by positivity
    linarith
  unfold constA
  have : 2 * q ^ 2 * (1 + q⁻¹ ^ n) / (q ^ 2 - 1) = (1 + q⁻¹ ^ n) * (2 * q ^ 2 / (q ^ 2 - 1)) := by ring
  rw [this, pow_succ]
  calc (1 + q⁻¹ ^ n) / 2 * (C ^ x * C) = (1 + q⁻¹ ^ n) * (C / 2 * C ^ x) := by ring
    _ ≤ (1 + q⁻¹ ^ n) * (2 * q ^ 2 / (q ^ 2 - 1) * (C ^ x - 1)) := by gcongr
    _ = _ := by ring

/-- Step 5, Bernoulli: `b^x − (b^x − b^{x−1}) κ x ≤ (b − κ(b−1))^x`. -/
theorem bernoulli_step {b κ : ℝ} (hb : 1 ≤ b) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℕ) :
    b ^ x - (b ^ x - b ^ (x - 1)) * (κ * x) ≤ (b - κ * (b - 1)) ^ x := by
  have _ := hκ0
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  have hb0 : 0 < b := by linarith
  have hge : -2 ≤ -(κ * (b - 1)) / b := by
    have h2 : -1 ≤ -(κ * (b - 1)) / b := by
      rw [le_div_iff₀ hb0]; nlinarith
    linarith
  have h := one_add_mul_le_pow hge (k + 1)
  have e : (1 + -(κ * (b - 1)) / b) = (b - κ * (b - 1)) / b := by field_simp; ring
  rw [e, div_pow] at h
  have hbk : 0 < b ^ (k + 1) := pow_pos hb0 _
  have h3 := mul_le_mul_of_nonneg_left h hbk.le
  rw [mul_div_cancel₀ _ hbk.ne'] at h3
  have e2 : b ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (-(κ * (b - 1)) / b)) =
      b ^ (k + 1) - (b ^ (k + 1) - b ^ (k + 1 - 1)) * (κ * ((k + 1 : ℕ) : ℝ)) := by
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  linarith

/-- `e^δ − 1 ≤ 1.72 δ` for `0 ≤ δ ≤ 1`. -/
theorem exp_sub_one_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.exp δ - 1 ≤ 1.72 * δ := by
  have h := Real.exp_bound (x := δ) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  rw [abs_of_nonneg h0] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have := (abs_le.1 h).2
  have h2 : δ ^ 2 ≤ δ := by nlinarith
  have h3 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have h4 : δ ^ 4 ≤ δ ^ 3 := by nlinarith [pow_nonneg h0 3]
  norm_num at this
  nlinarith

theorem constA_pos {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 < constA n q := by
  have hq2 : 0 < q ^ 2 - 1 := by nlinarith
  have hqi0 : 0 < q⁻¹ := inv_pos.2 (by linarith)
  unfold constA
  have : 0 < 1 + q⁻¹ ^ n := by have := pow_pos hqi0 n; linarith
  positivity

/-- `A_q ≥ 2`. -/
theorem two_le_constA {q : ℝ} (hq : 1 < q) (n : ℕ) : 2 ≤ constA n q := by
  have hq2 : 0 < q ^ 2 - 1 := by nlinarith
  have hqi0 : 0 < q⁻¹ := inv_pos.2 (by linarith)
  have : 0 < q⁻¹ ^ n := pow_pos hqi0 n
  unfold constA
  rw [le_div_iff₀ hq2]
  nlinarith [sq_nonneg q]

end BlockEquilibration
