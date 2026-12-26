import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The inequality on weights behind the Casimir bound

A weight is an integer function `lam = mu - nu` on a finite type, where `mu` and `nu` are its positive and negative
parts. If an eigenvector of the Casimir operator has a nonzero entry of weight `lam`, the eigenvalue is at least
`∑ a, lam a ^ 2 + ½ ∑ a, ∑ b, |lam a - lam b|` (`le_casimir_of_weight` in `Haar/Weingarten/CasimirBound`). This file bounds
that expression from below, uniformly in `t ≥ t₀`, if both parts have sum `t`.

## Main results

* `sum_abs_sub_ge`: `2 t (2 N - k - l) ≤ ∑ a, ∑ b, |lam a - lam b|`, where `N` is the size of the index type and `k`, `l`
  are the numbers of positive and negative entries of `lam`;
* `casimir_weight_ge`: if `1 ≤ t₀ ≤ t` and `2 t₀ ≤ N`, the expression is at least `2 t₀ N - 2 t₀ (t₀ - 1)`.
-/

namespace Rqc.Weingarten

/-- If `m n = 0` and `m' n' = 0`, then `|(m - n) - (m' - n')|` is at least `m + n + m' + n'`, except that the terms of
two entries of the same strict sign are left out. -/
theorem add_sub_same_sign_le {m n m' n' : ℕ} {d : ℤ} (h : m * n = 0) (h' : m' * n' = 0)
    (h₁ : (m : ℤ) - n - (m' - n') ≤ d) (h₂ : (m' : ℤ) - n' - (m - n) ≤ d) :
    (m : ℤ) + n + (m' + n') - (m * (if 0 < m' then 1 else 0) + (if 0 < m then 1 else 0) * m')
      - (n * (if 0 < n' then 1 else 0) + (if 0 < n then 1 else 0) * n') ≤ d := by
  rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> rcases Nat.mul_eq_zero.mp h' with rfl | rfl <;>
    simp only [lt_self_iff_false, ite_false, Nat.cast_zero] at * <;> split_ifs <;> omega

/-- For `lam = mu - nu` whose positive part `mu` and negative part `nu` both have sum `t`, the sum of `|lam a - lam b|`
over all ordered pairs is at least `2 t (2 N - k - l)`, where `k` and `l` count the positive and the negative entries. -/
theorem sum_abs_sub_ge {ι : Type*} [Fintype ι] {mu nu : ι → ℕ} {t : ℕ}
    (hmu : ∑ a, mu a = t) (hnu : ∑ a, nu a = t) (hdisj : ∀ a, mu a * nu a = 0) :
    2 * (t : ℤ) * (2 * Fintype.card ι - ∑ a, (if 0 < mu a then 1 else 0) - ∑ a, (if 0 < nu a then 1 else 0)) ≤
      ∑ a, ∑ b, |((mu a : ℤ) - nu a) - ((mu b : ℤ) - nu b)| := by
  have hmu' : ∑ a, (mu a : ℤ) = t := by exact_mod_cast hmu
  have hnu' : ∑ a, (nu a : ℤ) = t := by exact_mod_cast hnu
  have key := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    add_sub_same_sign_le (d := |((mu a : ℤ) - nu a) - ((mu b : ℤ) - nu b)|) (hdisj a) (hdisj b)
      (le_abs_self _) (by rw [abs_sub_comm]; exact le_abs_self _)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmu', hnu'] at key
  linarith

/-- **Lower bound for a Casimir eigenvalue from a weight.** Let `lam = mu - nu`, with positive part `mu` and negative
part `nu` both of sum `t`. If `1 ≤ t₀ ≤ t` and `2 t₀ ≤ N`, then
`2 t₀ N - 2 t₀ (t₀ - 1) ≤ ∑ a, lam a ^ 2 + ½ ∑ a, ∑ b, |lam a - lam b|`; the statement is twice this inequality, in the
integers. -/
theorem casimir_weight_ge {ι : Type*} [Fintype ι] {mu nu : ι → ℕ} {t t₀ : ℕ}
    (hmu : ∑ a, mu a = t) (hnu : ∑ a, nu a = t) (hdisj : ∀ a, mu a * nu a = 0)
    (h1 : 1 ≤ t₀) (ht : t₀ ≤ t) (hN : 2 * t₀ ≤ Fintype.card ι) :
    2 * (2 * (t₀ : ℤ) * Fintype.card ι - 2 * t₀ * (t₀ - 1)) ≤
      2 * ∑ a, ((mu a : ℤ) - nu a) ^ 2 + ∑ a, ∑ b, |((mu a : ℤ) - nu a) - ((mu b : ℤ) - nu b)| := by
  have hS := sum_abs_sub_ge hmu hnu hdisj
  have hmu' : ∑ a, (mu a : ℤ) = t := by exact_mod_cast hmu
  have hnu' : ∑ a, (nu a : ℤ) = t := by exact_mod_cast hnu
  have hsq : 2 * (t : ℤ) ≤ ∑ a, ((mu a : ℤ) - nu a) ^ 2 := by
    rw [two_mul]
    nth_rw 1 [← hmu']
    rw [← hnu', ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases Nat.mul_eq_zero.mp (hdisj a) with h | h <;> rw [h]
    · have := Int.le_self_sq (nu a); simpa using this
    · have := Int.le_self_sq (mu a); simpa using this
  have hk : ∑ a, (if 0 < mu a then (1 : ℤ) else 0) ≤ t := by
    rw [← hmu']; refine Finset.sum_le_sum fun a _ => ?_
    split_ifs <;> omega
  have hl : ∑ a, (if 0 < nu a then (1 : ℤ) else 0) ≤ t := by
    rw [← hnu']; refine Finset.sum_le_sum fun a _ => ?_
    split_ifs <;> omega
  have hkl : ∑ a, (if 0 < mu a then (1 : ℤ) else 0) + ∑ a, (if 0 < nu a then (1 : ℤ) else 0) ≤ Fintype.card ι := by
    rw [← Finset.sum_add_distrib, Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases Nat.mul_eq_zero.mp (hdisj a) with h | h <;> rw [h] <;> split_ifs <;> simp_all
  generalize ∑ a, (if 0 < mu a then (1 : ℤ) else 0) = k at *
  generalize ∑ a, (if 0 < nu a then (1 : ℤ) else 0) = l at *
  generalize Fintype.card ι = N at *
  have ht' : (t₀ : ℤ) ≤ t := by exact_mod_cast ht
  have hN' : 2 * (t₀ : ℤ) ≤ N := by exact_mod_cast hN
  suffices h : 2 * (t₀ : ℤ) * N - 2 * t₀ * (t₀ - 1) ≤ 2 * t + t * (2 * N - k - l) by linarith
  rcases le_or_gt (2 * (t : ℤ)) N with h | h
  · have e₁ : 0 ≤ (t : ℤ) * (2 * t - k - l) := mul_nonneg (by omega) (by omega)
    have e₂ : 0 ≤ ((t : ℤ) - t₀) * (N + 1 - t - t₀) := mul_nonneg (by omega) (by omega)
    linarith
  · have e₁ : 0 ≤ (t : ℤ) * (N - k - l) := mul_nonneg (by omega) (by omega)
    have e₂ : 0 ≤ (2 * (t : ℤ) - (N + 1)) * (N + 2) := mul_nonneg (by omega) (by omega)
    have e₃ : 0 ≤ ((N : ℤ) + 1 - 2 * t₀) ^ 2 := sq_nonneg _
    linarith

end Rqc.Weingarten
