import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters
import Designs.Weak.Relative.SecondMoments.SignChain.Statement

/-!
# Real inequalities for Theorem R

The merge bound of Step 4 of `Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md` (`merge_weight_ge`), the
per-part bound `C = 2q/(q−1)` of Step 6
(`part_ratio_le`), and bounds on `eta` and `pPrime`. The Bernoulli step and the bounds on `constA` are in
`Misc/Designs/BlockEquilibration/RandomEdge/Algebra.lean`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-- Step 4: the merge weight is at least `p'` times the product of the two part weights. -/
theorem merge_weight_ge {q : ℝ} (hq : 1 < q) {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') (t t' : Bool) :
    pPrime q * ((1 + spin t * q⁻¹ ^ m) * (1 + spin t' * q⁻¹ ^ m')) ≤
      (1 - eta q) * (1 + spin (t == t') * q⁻¹ ^ (m + m')) := by
  have hq0 : 0 < q := by linarith
  set a : ℝ := q⁻¹ ^ m with ha
  set a' : ℝ := q⁻¹ ^ m' with ha'
  have hqi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hqi0 : 0 < q⁻¹ := inv_pos.2 hq0
  have ha0 : 0 < a := pow_pos hqi0 m
  have ha'0 : 0 < a' := pow_pos hqi0 m'
  have haq : a * q ≤ 1 := by
    have : a ≤ q⁻¹ := by
      calc a = q⁻¹ ^ m := rfl
        _ ≤ q⁻¹ ^ 1 := pow_le_pow_of_le_one hqi0.le hqi hm
        _ = q⁻¹ := pow_one _
    calc a * q ≤ q⁻¹ * q := by gcongr
      _ = 1 := inv_mul_cancel₀ hq0.ne'
  have ha'q : a' * q ≤ 1 := by
    have : a' ≤ q⁻¹ := by
      calc a' = q⁻¹ ^ m' := rfl
        _ ≤ q⁻¹ ^ 1 := pow_le_pow_of_le_one hqi0.le hqi hm'
        _ = q⁻¹ := pow_one _
    calc a' * q ≤ q⁻¹ * q := by gcongr
      _ = 1 := inv_mul_cancel₀ hq0.ne'
  have hpow : q⁻¹ ^ (m + m') = a * a' := pow_add _ _ _
  rw [hpow]
  have h1 : 1 - eta q = (q - 1) ^ 2 / (q ^ 2 + 1) := by
    unfold eta; field_simp; ring
  have h2 : pPrime q = (q - 1) ^ 2 / (q + 1) ^ 2 := by
    unfold pPrime; rw [div_pow]
  rw [h1, h2]
  have hq1 : 0 < q + 1 := by linarith
  have hq2 : 0 < q ^ 2 + 1 := by positivity
  have hmain : ∀ N M : ℝ, N * (q ^ 2 + 1) ≤ M * (q + 1) ^ 2 →
      (q - 1) ^ 2 / (q + 1) ^ 2 * N ≤ (q - 1) ^ 2 / (q ^ 2 + 1) * M := by
    intro N M h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hq2]
    have := mul_nonneg (sq_nonneg (q - 1)) (sub_nonneg.2 h)
    nlinarith
  apply hmain
  cases t <;> cases t' <;> simp [spin] <;>
    nlinarith [mul_pos ha0 ha'0, mul_nonneg (sub_nonneg.2 haq) (sub_nonneg.2 ha'q),
      mul_nonneg ha0.le (sub_nonneg.2 ha'q), mul_nonneg ha'0.le (sub_nonneg.2 haq),
      mul_nonneg (mul_pos ha0 ha'0).le (sub_nonneg.2 haq), mul_nonneg (mul_pos ha0 ha'0).le (sub_nonneg.2 ha'q),
      sq_nonneg (q - 1), mul_pos hq0 hq0]

/-- Step 6: one part contributes at most `C = 2q/(q−1)` to `g/h`. -/
theorem part_ratio_le {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) (t : Bool) {χ : ℝ}
    (hχ : χ = 1 ∨ χ = -1) :
    1 + spin t * χ ≤ 2 * q / (q - 1) * (1 + spin t * q⁻¹ ^ m) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hqi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hqi0 : 0 < q⁻¹ := inv_pos.2 hq0
  have ha0 : 0 < q⁻¹ ^ m := pow_pos hqi0 m
  have ha : q⁻¹ ^ m ≤ q⁻¹ :=
    calc q⁻¹ ^ m ≤ q⁻¹ ^ 1 := pow_le_pow_of_le_one hqi0.le hqi hm
      _ = q⁻¹ := pow_one _
  have haq : q⁻¹ ^ m * q ≤ 1 := by
    calc q⁻¹ ^ m * q ≤ q⁻¹ * q := by gcongr
      _ = 1 := inv_mul_cancel₀ hq0.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hq1]
  generalize q⁻¹ ^ m = a at *
  rcases hχ with rfl | rfl <;> cases t <;> simp [spin] <;> nlinarith

theorem zero_lt_eta {q : ℝ} (hq : 1 < q) : 0 < eta q := by
  have hq0 : 0 < q := by linarith
  unfold eta; positivity

theorem eta_lt_one' {q : ℝ} (hq : 1 < q) : eta q < 1 := by
  have hq0 : 0 < q := by linarith
  unfold eta
  rw [div_lt_one (by positivity)]
  nlinarith

theorem pPrime_le_one {q : ℝ} (hq : 1 < q) : pPrime q ≤ 1 := by
  unfold pPrime
  have hq1 : 0 < q + 1 := by linarith
  have : (q - 1) / (q + 1) ≤ 1 := by
    rw [div_le_one hq1]; linarith
  exact pow_le_one₀ (div_nonneg (by linarith) hq1.le) this

end BlockEquilibration
