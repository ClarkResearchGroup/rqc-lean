import Designs.Model.MatchingStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Random matchings, strong relative error: the sharp depth at fixed `k`, and the order for large `k` (statements)

This file imports only Mathlib (through the Statement files it imports). A layer is a uniformly random perfect matching of
the `n` sites with independent Haar gates.

## Main statements

* `StrongRelMatchingSharp`: qubits, fixed `k ≥ 2`. As `n → ∞`, random perfect matchings become a strong `k`-design with
  relative error `ε` at the depth `sharpRate k · n (1 + o(1))`, and not earlier. The rate does not depend on `ε`. It is
  `2 log 2 / log (5/2) = 1.51` for `k ≤ 5` and `k log 2 / log ((k + 2)(k + 3)(k + 4) / 48)` for even `k ≥ 6`; an odd `k`
  has the rate of `k - 1`.
* `StrongRelMatchingSharpLower`: an explicit form of the necessary depth, for all `n`, `k` and `ε`.
* `StrongRelMatchingPairOrder`: for every `q`, `T ≥ (K ((2 n - 5) log q - log (4 K)) - log (1 + ε)) / (2 log n)` is
  necessary, `K = ⌊k/2⌋`.
* `StrongRelMatchingOrderLower`: for every `q`, the depth is at least of order `n k / log (1 + min n k)` as long as
  `4 k ≤ q ^ (n - 1)`. This is the order that suffices by `StrongRelMatchingOrder` (`Results/Strong/Relative.lean`).

A perfect matching exists only for even `n`, so the sufficient depth is stated for even `n`. The necessary depths hold for
odd `n` too, where one site is idle in every layer.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

/-- The depth per site at which random perfect matchings of qubits become strong `k`-designs with relative error. With
`K = ⌊k/2⌋` the second value is `2 K log 2 / log ((K + 1)(K + 2)(2 K + 3) / 12)`. -/
def sharpRate (k : ℕ) : ℝ :=
  if k ≤ 5 then 2 * Real.log 2 / Real.log (5 / 2)
  else ((2 * (k / 2) : ℕ) : ℝ) * Real.log 2 /
    Real.log ((((2 * (k / 2) : ℕ) : ℝ) + 2) * (((2 * (k / 2) : ℕ) : ℝ) + 3) * (((2 * (k / 2) : ℕ) : ℝ) + 4) / 48)

/-- **Random perfect matchings of qubits, strong relative error, fixed `k`.** Let `k ≥ 2`, `ε > 0` and `η > 0`. For all
large `n`:

* if `n` is even, `T ≥ (sharpRate k + η) n` random perfect matchings form a strong `k`-design with relative error `ε`;
* if `T` random matchings form a strong `k`-design with relative error `ε`, then `T ≥ (sharpRate k - η) n`. -/
def StrongRelMatchingSharp : Prop :=
  ∀ (k : ℕ) (η ε : ℝ), 2 ≤ k → 0 < η → 0 < ε → ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n →
    (Even n → (sharpRate k + η) * n ≤ T → IsStrongRelativeDesign (scheduleLaw 2 (matchingSchedule n T)) k ε) ∧
      (IsStrongRelativeDesign (scheduleLaw 2 (matchingSchedule n T)) k ε → (sharpRate k - η) * n ≤ T)

/-- **The necessary depth for qubits, explicitly.** If `T` random matchings form a strong `k`-design with relative error
`ε` and `2 K ≤ k`, then
`T ≥ (2 K n log 2 - log ((1 + ε) n (2 K + 1) 16^K K!)) / log ((K + 1)(K + 2)(2 K + 3) / 12)`. -/
def StrongRelMatchingSharpLower : Prop :=
  ∀ (n k K T : ℕ) (ε : ℝ), 1 ≤ n → 1 ≤ K → 2 * K ≤ k → 0 ≤ ε →
    IsStrongRelativeDesign (scheduleLaw 2 (matchingSchedule n T)) k ε →
      (2 * K * n * Real.log 2 - Real.log ((1 + ε) * (n * (2 * K + 1) * 16 ^ K * (K.factorial : ℝ)))) /
        Real.log (((K : ℝ) + 1) * (K + 2) * (2 * K + 3) / 12) ≤ T

/-- **Large `k`, explicitly.** A fixed pair of sites is matched in all `T` layers with probability at least `n^(-2T)`. If
the circuit is a strong `k`-design with relative error `ε` and `2 K ≤ k`, then
`K ((2 n - 5) log q - log (4 K)) - log (1 + ε) ≤ 2 T log n`. -/
def StrongRelMatchingPairOrder : Prop :=
  ∀ (n q k K T : ℕ) (ε : ℝ), 2 ≤ q → 3 ≤ n → 1 ≤ K → 2 * K ≤ k →
    IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε →
      K * ((2 * (n : ℝ) - 5) * Real.log q - Real.log (4 * K)) - Real.log (1 + ε) ≤ 2 * T * Real.log n

/-- **The order of the necessary depth.** For every `q` there is `c > 0` such that `T` random matchings which form a strong
`k`-design with relative error `ε ≤ 1`, `2 ≤ k` and `4 k ≤ q ^ (n - 1)`, satisfy `T ≥ c n k / log (1 + min n k)`. -/
def StrongRelMatchingOrderLower : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ c : ℝ, 0 < c ∧ ∀ (n k T : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ k → 4 * k ≤ q ^ (n - 1) → ε ≤ 1 →
    IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε →
      c * (n * k / Real.log (1 + ((min n k : ℕ) : ℝ))) ≤ T

end StrongKDesign

end
