import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Two-factor cascades: roots of unity

The phases used to twirl the finite laws of a two-factor cascade. Averaging over the `m`-th roots of unity kills every
product `ζ^a ζ̄^b` with `a ≠ b` below `m`, so a twirled law only sees the sectors of equal degree in `ζ` and `ζ̄`.

## Main definitions

* `rootPhase m j = exp(2πi j/m)`, the `j`-th `m`-th root of unity.

## Main results

* `star_rootPhase_mul_self`: `|ζⱼ|² = 1`.
* `rootPhase_sum_eq_zero`: `∑ⱼ ζⱼ^a ζ̄ⱼ^b = 0` for the `m`-th roots of unity and `a ≠ b < m`.
-/

noncomputable section

namespace Rqc.Cascade

/-- The `j`-th `m`-th root of unity `exp(2πi j/m)`. -/
def rootPhase (m : ℕ) (j : Fin m) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m) ^ (j : ℕ)

theorem star_mul_self_of_norm {ζ : ℂ} (h : ‖ζ‖ = 1) : star ζ * ζ = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

theorem star_rootPhase_mul_self (m : ℕ) [NeZero m] (j : Fin m) : star (rootPhase m j) * rootPhase m j = 1 := by
  have h := (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).norm'_eq_one (NeZero.ne m)
  rw [rootPhase, star_pow, ← mul_pow, star_mul_self_of_norm h, one_pow]

/-- `∑ⱼ ζⱼ^a ζ̄ⱼ^b = 0` for `b < a < m`. -/
theorem rootPhase_sum_lt {m : ℕ} [NeZero m] {a b : ℕ} (hab : b < a) (ham : a < m) :
    ∑ j, rootPhase m j ^ a * star (rootPhase m j) ^ b = 0 := by
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  have h1 : ω * star ω = 1 := by
    rw [mul_comm]; exact star_mul_self_of_norm (hω.norm'_eq_one (NeZero.ne m))
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  have e (j : ℕ) : (ω ^ j) ^ (b + d) * star (ω ^ j) ^ b = (ω ^ d) ^ j := by
    calc (ω ^ j) ^ (b + d) * star (ω ^ j) ^ b = ((ω * star ω) ^ j) ^ b * (ω ^ j) ^ d := by
          rw [star_pow]; ring
      _ = (ω ^ d) ^ j := by rw [h1, one_pow, one_pow, one_mul, ← pow_mul, ← pow_mul, mul_comm]
  simp only [rootPhase]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ j) ^ (b + d) * star (ω ^ j) ^ b) m]
  simp only [e]
  have hne : ω ^ d ≠ 1 := hω.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_div]

/-- `∑ⱼ ζⱼ^a ζ̄ⱼ^b = 0` for `a ≠ b`, both below `m`. -/
theorem rootPhase_sum_eq_zero {m : ℕ} [NeZero m] {a b : ℕ} (hab : a ≠ b) (ha : a < m) (hb : b < m) :
    ∑ j, rootPhase m j ^ a * star (rootPhase m j) ^ b = 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · have h' := congrArg star (rootPhase_sum_lt (m := m) h hb)
    rw [star_sum, star_zero] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul', star_pow, star_star]
    ring
  · exact rootPhase_sum_lt h ha

end Rqc.Cascade

end
