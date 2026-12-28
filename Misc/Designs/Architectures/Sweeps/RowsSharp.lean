import Designs.Strong.Additive.HigherMoments.Sweeps.Architectures
import Misc.Designs.Architectures.Sweeps.RowsSharpStatement

/-!
# Table rows for one fixed sweep, one `k`

`rowDiamFixedK`, `rowPathCycleFixedK`, `rowTreeFixedK`, `rowDaryTreeFixedK`, `rowExpanderFixedK`, `rowGridFixedK`, from
the theorems without the suffix (`Designs/Strong/Additive/HigherMoments/Sweeps/Architectures.lean`) and
`rowA k n ε ≤ rowK k · log (n/ε)`
(`rowA_le`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-- The factor that `k` costs when `A` is compared with `log (n/ε)`. -/
def rowK (k : ℕ) : ℝ := 1 + (k : ℝ) * Real.log (2 * k) * (1 + 2 * Real.log (2 * k))

theorem one_le_rowK {k : ℕ} (hk : 2 ≤ k) : 1 ≤ rowK k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have : 0 ≤ (k : ℝ) * Real.log (2 * k) * (1 + 2 * Real.log (2 * k)) := by positivity
  unfold rowK
  linarith

/-- `A ≤ rowK k · log (n/ε)`. -/
theorem rowA_le {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    rowA k n ε ≤ rowK k * Real.log ((n : ℝ) / ε) ∧ 0 ≤ Real.log ((n : ℝ) / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlx : 1 / 2 ≤ Real.log (n / ε) := by
    have := Real.log_le_log (by norm_num) hx
    linarith only [this, Real.log_two_gt_d9]
  have hsplit : Real.log (2 * n * k / ε) = Real.log (2 * k) + Real.log (n / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨?_, by linarith⟩
  unfold rowA rowK
  rw [hsplit]
  have b : (k : ℝ) * Real.log (2 * k) * (Real.log (2 * k) + Real.log (n / ε)) ≤
      (k : ℝ) * Real.log (2 * k) * ((1 + 2 * Real.log (2 * k)) * Real.log (n / ε)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hlx hlk
    linear_combination 2 * this
  have e : (0 : ℝ) ≤ Real.log (n / ε) := by linarith
  linear_combination b + e

/-- `C (X + A) ≤ C · rowK k · (X + log (n/ε))`. -/
theorem fixedK_bound {k n : ℕ} {ε C X : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    (hX : 0 ≤ X) : C * (X + rowA k n ε) ≤ C * rowK k * (X + Real.log ((n : ℝ) / ε)) := by
  have h := (rowA_le hk hn hε hε1).1
  have h' := le_mul_of_one_le_left hX (one_le_rowK hk)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linear_combination h + h'

/-- **`RowDiamFixedK` holds.** -/
theorem rowDiamFixedK : RowDiamFixedK := by
  intro q Δ χ k hq hΔ hk
  obtain ⟨C, hC, H⟩ := rowDiam q Δ χ hq hΔ
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]), fun n ε G _ B₀ R M S hn hε hε1 hconn hdeg hB hS hR =>
    (H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS (le_trans ?_ hR)).isStrongDesign⟩
  exact fixedK_bound hk hn hε hε1 hC.le (Nat.cast_nonneg _)

/-- **`RowPathCycleFixedK` holds.** -/
theorem rowPathCycleFixedK : RowPathCycleFixedK := by
  intro q χ k hq hk
  obtain ⟨C, hC, H⟩ := rowPathCycle q χ hq
  have hK := one_le_rowK hk
  refine ⟨C * rowK k * 2, by positivity, fun n ε G _ B₀ R M S hn hε hε1 hconn hdeg hB hS hR =>
    (H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS (le_trans ?_ hR)).isStrongDesign⟩
  refine (fixedK_bound hk hn hε hε1 hC.le (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc (C * rowK k) 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsplit : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
    rw [← Real.log_mul hn0.ne' (by positivity), mul_one_div]
  have hle := Real.log_le_self hn0.le
  have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  linarith

/-- **`RowTreeFixedK` holds.** -/
theorem rowTreeFixedK : RowTreeFixedK := by
  intro q Δ χ k hq hΔ hk
  obtain ⟨C, hC, H'⟩ := rowTree q Δ χ hq hΔ
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]),
    fun n H ε G _ r B₀ R M S hn hε hε1 hconn hdeg hr hB hS hR =>
      (H' k n H ε G r B₀ R M S hk hn hε hε1 hconn hdeg hr hB hS (le_trans ?_ hR)).isStrongDesign⟩
  exact fixedK_bound hk hn hε hε1 hC.le (Nat.cast_nonneg _)

/-- **`RowDaryTreeFixedK` holds.** -/
theorem rowDaryTreeFixedK : RowDaryTreeFixedK := by
  intro q b χ k hq hb hbq hk
  obtain ⟨C, hC, H'⟩ := rowDaryTree q b χ hq hb hbq
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]),
    fun n H ε root par ht B₀ R M S T hn hε hε1 hB hS hR =>
      (H' k n H ε root par ht B₀ R M S T hk hn hε hε1 hB hS (le_trans ?_ hR)).isStrongDesign⟩
  simpa using fixedK_bound (X := 0) hk hn hε hε1 hC.le le_rfl

/-- **`RowExpanderFixedK` holds.** -/
theorem rowExpanderFixedK : RowExpanderFixedK := by
  intro q Δ k h hq hk hh
  have hC : 0 < 96 * (Δ : ℝ) / h + sweepC q (2 * Δ + 1) :=
    add_pos_of_nonneg_of_pos (by positivity) (sweepC_pos (by omega) (by omega))
  have H := rowExpander q Δ h hq hh
  generalize 96 * (Δ : ℝ) / h + sweepC q (2 * Δ + 1) = C at hC H
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]),
    fun n χ ε G _ B₀ R M S hn hε hε1 hconn hdeg hexp hB hS hR =>
      (H k n χ ε G B₀ R M S hk hn hε hε1 hconn hdeg hexp hB hS (le_trans ?_ hR)).isStrongDesign⟩
  simpa using fixedK_bound (X := 0) hk hn hε hε1 hC.le le_rfl

/-- **`RowGridFixedK` holds.** -/
theorem rowGridFixedK : RowGridFixedK := by
  intro q D k hq hD hk
  obtain ⟨C, hC, H⟩ := rowGrid q D hq hD
  have hK := one_le_rowK hk
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  refine ⟨C * (1 + rowK k * (D + 1)), by positivity, fun L s M ε σ S hL hε hε1 hσ hS hs =>
    (H k L s M ε σ S hk hL hε hε1 hσ hS (le_trans ?_ hs)).isStrongDesign⟩
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h := (rowA_le hk hn hε hε1).1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hsplit : Real.log (((L ^ D : ℕ) : ℝ) / ε) = D * Real.log L + Real.log (1 / ε) := by
    rw [← Real.log_pow, ← Real.log_mul (pow_ne_zero _ hL0.ne') (by positivity), mul_one_div, Nat.cast_pow]
  have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hll : (D : ℝ) * Real.log L ≤ D * L := mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) hD0
  have a : rowK k * Real.log (((L ^ D : ℕ) : ℝ) / ε) ≤ rowK k * (D * L + Real.log (1 / ε)) :=
    mul_le_mul_of_nonneg_left (by rw [hsplit]; linarith) (by linarith)
  have x : 0 ≤ rowK k * L := mul_nonneg (by linarith) hL0.le
  have y : 0 ≤ rowK k * D * Real.log (1 / ε) := mul_nonneg (mul_nonneg (by linarith) hD0) h1
  linear_combination h + a + x + y + h1

end StrongKDesign

end
