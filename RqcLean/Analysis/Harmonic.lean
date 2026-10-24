import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Partial sums of the harmonic series

The harmonic number `H_n = Σ_{i=1}^n 1/i`, written as a `Finset.Icc` sum over `ℝ` (no new definition; the
`ExactEntropy` library names it `EulerMaclaurin.H`).

* `Rqc.sum_Icc_inv_le_one_add_log`: `H_n ≤ 1 + log n` (Mathlib's `harmonic_le_one_add_log`);
* `Rqc.sum_Ioc_inv_le_log`: `Σ_{i=k+1}^{m} 1/i ≤ log m − log k` for `1 ≤ k ≤ m` (tail of the harmonic series);
* `Rqc.sum_Icc_inv_mono`, `Rqc.sum_Icc_inv_add_le`: `H_N ≤ H_{N+j} ≤ H_N + j/(N+1)`;
* `Rqc.sum_fin_inv_add`: `Σ_{p<K} 1/(p + a + 1) = H_{K+a} − H_a`.
-/

open Finset

namespace Rqc

/-- `H_n ≤ 1 + log n` for the harmonic number `H_n = Σ_{i=1}^n 1/i` (Mathlib's `harmonic_le_one_add_log`). -/
theorem sum_Icc_inv_le_one_add_log (n : ℕ) : ∑ i ∈ Icc 1 n, (1 : ℝ) / i ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  simpa [one_div] using h

/-- Tail of the harmonic series: `Σ_{i=k+1}^{m} 1/i ≤ log m − log k` for `1 ≤ k ≤ m`
(telescoping `1/(m+1) ≤ log(m+1) − log m`, from `log x ≤ x − 1`). -/
theorem sum_Ioc_inv_le_log {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ i ∈ Ioc k m, (1 : ℝ) / i ≤ Real.log m - Real.log k := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [sum_Ioc_succ_top hkm]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hk.trans hkm
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
    rw [Real.log_div hm0.ne' hm1.ne'] at hlog
    have e : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      field_simp; push_cast; ring
    linarith

/-- `H_N ≤ H_{N+j}`. -/
theorem sum_Icc_inv_mono (N j : ℕ) :
    ∑ i ∈ Icc 1 N, (1 : ℝ) / i ≤ ∑ i ∈ Icc 1 (N + j), (1 : ℝ) / i :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega)) fun _ _ _ => by positivity

/-- `H_{N+j} ≤ H_N + j/(N+1)` (each added term is at most `1/(N+1)`). -/
theorem sum_Icc_inv_add_le (N j : ℕ) :
    ∑ i ∈ Icc 1 (N + j), (1 : ℝ) / i ≤ ∑ i ∈ Icc 1 N, (1 : ℝ) / i + j / ((N : ℝ) + 1) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega)]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 1 / (((N + n + 1 : ℕ)) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hN
      push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have e : ((n + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = n / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
      push_cast; ring
    rw [e]
    linarith

/-- `Σ_{p<K} 1/(p + a + 1) = H_{K+a} − H_a`. -/
theorem sum_fin_inv_add (K a : ℕ) :
    ∑ p : Fin K, 1 / ((p : ℝ) + a + 1) = ∑ i ∈ Icc 1 (K + a), (1 : ℝ) / i - ∑ i ∈ Icc 1 a, (1 : ℝ) / i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show K + 1 + a = (K + a) + 1 by ring, sum_Icc_succ_top (by omega)]
    push_cast
    ring

end Rqc
