import Designs.KCopies.Step3RegionsToAll.Bisection
import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import Mathlib.Basic.Real.Basic
import Designs.Constants.Basic
import Designs.Constants.AnyGraph

/-!
# The block length `witM1`

`witM1 q k` is the length of a block of sites on which the pair projectors of a sector `(p, p')`, `p + p' ≤ k`, are
nearly orthogonal. No operators appear in this file.

* `witM1_spec`, `witM1_spec_pairs`: `(32 P)^P ≤ q^(2 witM1)` for `P = ⌊k²/4⌋` and for `P = (r + 1)(r' + 1)` with
  `r + 1 + (r' + 1) ≤ k` (`pairs_le`, `pow_pairs_le`).
* `two_le_witM1`, `two_mul_le_pow_witM1 : 2 k ≤ q^witM1`, `two_mul_pairs_le_pow_witM1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Sites per witness block: the least `m ≥ 2` with `(32 P)^P ≤ q^(2m)`, `P = ⌊k²/4⌋`. -/
def witM1 (q k : ℕ) : ℕ := max 2 ((Nat.clog q ((32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4)) + 1) / 2)

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The block size `witM1` -/

theorem two_le_witM1 : 2 ≤ witM1 q k := le_max_left _ _

/-- The defining property of `witM1`: `(32 P)^P ≤ q^(2 witM1)`, `P = ⌊k²/4⌋`. -/
theorem witM1_spec (hq : 2 ≤ q) : (32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4) ≤ q ^ (2 * witM1 q k) := by
  have h1 := Nat.le_pow_clog (show 1 < q by omega) ((32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4))
  have h3 : (Nat.clog q ((32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4)) + 1) / 2 ≤ witM1 q k := le_max_right _ _
  have h2 : Nat.clog q ((32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4)) ≤ 2 * witM1 q k := by omega
  exact h1.trans (Nat.pow_le_pow_right (by omega) h2)

/-- The number of pairs of a sector `(r + 1, r' + 1)` with `r + 1 + (r' + 1) ≤ k` is at most `⌊k²/4⌋`. -/
theorem pairs_le {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) : (r + 1) * (r' + 1) ≤ k ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (show 0 < 4 by norm_num)]
  have h1 : (r + 1) * (r' + 1) * 4 ≤ (r + 1 + (r' + 1)) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((r : ℤ) - r')]
  exact h1.trans (Nat.pow_le_pow_left h 2)

/-- `x ↦ (32 x)^x` is monotone on `ℕ`. -/
theorem pow_pairs_le {x y : ℕ} (h : x ≤ y) : (32 * x) ^ x ≤ (32 * y) ^ y := by
  rcases Nat.eq_zero_or_pos y with hy | hy
  · subst hy
    have hx : x = 0 := by omega
    subst hx
    exact le_rfl
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 h) x).trans (Nat.pow_le_pow_right (by omega) h)

/-- `(32 π)^π ≤ q^(2 witM1)` for the number `π = (r + 1)(r' + 1)` of pairs of a sector with
`r + 1 + (r' + 1) ≤ k`. -/
theorem witM1_spec_pairs (hq : 2 ≤ q) {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) :
    (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * witM1 q k) :=
  (pow_pairs_le (pairs_le h)).trans (witM1_spec hq)

/-- `2 k ≤ q^witM1`: for `k ≤ 2` from `witM1 ≥ 2`, for `k ≥ 3` from `(32 P)² ≤ (32 P)^P ≤ (q^witM1)²`. -/
theorem two_mul_le_pow_witM1 (hq : 2 ≤ q) : 2 * k ≤ q ^ witM1 q k := by
  rcases Nat.lt_or_ge k 3 with hk | hk
  · have h1 : q ^ 2 ≤ q ^ witM1 q k := Nat.pow_le_pow_right (by omega) two_le_witM1
    have h2 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
    omega
  · have hkk : 3 * k ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right k hk
    have hP : 2 ≤ k ^ 2 / 4 := by omega
    have h1 : (32 * (k ^ 2 / 4)) ^ 2 ≤ (q ^ witM1 q k) ^ 2 := by
      calc (32 * (k ^ 2 / 4)) ^ 2 ≤ (32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4) := Nat.pow_le_pow_right (by omega) hP
        _ ≤ q ^ (2 * witM1 q k) := witM1_spec hq
        _ = (q ^ witM1 q k) ^ 2 := by rw [← pow_mul, mul_comm]
    have h2 : 32 * (k ^ 2 / 4) ≤ q ^ witM1 q k :=
      (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).mp h1
    omega

/-- `2 (p + p') ≤ q^witM1` for a sector with `p + p' ≤ k`. -/
theorem two_mul_pairs_le_pow_witM1 (hq : 2 ≤ q) {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) :
    2 * (r + 1 + (r' + 1)) ≤ q ^ witM1 q k :=
  (Nat.mul_le_mul_left 2 h).trans (two_mul_le_pow_witM1 hq)

end StrongKDesign
