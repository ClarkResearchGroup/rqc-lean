import Designs.Model.AllToAllStatement
import Designs.Model.MatchingStatement
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Strong designs from random matchings and random pairs: lower bounds with explicit constants

Strong additive error `ε`, `k ≥ 2`. For `k = 2` and fixed `q` the coefficient of `log n` for matchings and both
coefficients for random pairs are the best possible ones: `TwoDesignPerfectMatchingsLarge` and `TwoDesignPairsSharp`
(`Misc/Designs/Sharpenings/{MatchingsHoles, PairsStrong}/Statement.lean`) reach them. For qubits, and up to lower-order
terms, the bounds are

* `TwoDesignPerfectMatchingsLower`: `2.67 log n + 1.09 log (1/ε)` layers of random perfect matchings;
* `TwoDesignPairsLower`: `n (1.25 log n + 0.83 log (1/ε))` gates on random pairs of sites, which is
  `2.5 log n + 1.67 log (1/ε)` gates per site.

Both hold for `ε ≤ 1/8` and `log (2/ε) ≤ c n`. For matchings `n` is even and at least `n₀`, and the numbers `c > 0` and
`n₀` depend only on `q`. For random pairs `c = 1/432`, and there is no other condition on `n`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **Random perfect matchings, lower bound.** For `n ≥ n₀` even, `k ≥ 2`, `ε ≤ 1/8` and `log (2/ε) ≤ c n`, a circuit
of `T` independent uniformly random perfect matchings that is a strong `k`-design with additive error `ε` has
`T ≥ log n / log m + log n / (2 L) + (log (1/ε) − ½ log log (2/ε)) / L − C`, where `m = 2 q² / (q² + 1)` and
`L = log ((q² + 1) / 2)`. The numbers `C`, `c`, `n₀` depend only on `q`. For qubits this is
`2.67 log n + 1.09 log (1/ε)` to leading order. -/
def TwoDesignPerfectMatchingsLower : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (C c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ (n k T : ℕ) (ε : ℝ), n₀ ≤ n → Even n → 2 ≤ k →
    0 < ε → ε ≤ 1 / 8 → Real.log (2 / ε) ≤ c * n →
    IsStrongDesign (scheduleLaw q (matchingSchedule n T)) k ε →
    Real.log n / Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) +
        Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) +
        (Real.log (1 / ε) - Real.log (Real.log (2 / ε)) / 2) / Real.log (((q : ℝ) ^ 2 + 1) / 2) - C ≤ T

/-- **Random pairs of sites, lower bound.** For `q, k ≥ 2`, `ε ≤ 1/8` and `log (2/ε) ≤ n/432`, a circuit of `T` gates on
independent uniformly random pairs of sites that is a strong `k`-design with additive error `ε` has
`T ≥ (q² + 1) / (2 (q² − 1)) · n (3/2 log n + log (1/ε) − ½ log log (2/ε) − 8)`. The conditions on `ε` imply `n ≥ 1190`.
For qubits this is `2.5 log n + 1.67 log (1/ε)` gates per site to leading order. -/
def TwoDesignPairsLower : Prop :=
  ∀ (q n k T : ℕ) (ε : ℝ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1), 2 ≤ q → 2 ≤ k →
    0 < ε → ε ≤ 1 / 8 → Real.log (2 / ε) ≤ n / 432 →
    IsStrongDesign (scheduleLaw q (randomEdges (unifW n) h0 h1 T)) k ε →
    ((q : ℝ) ^ 2 + 1) / (2 * ((q : ℝ) ^ 2 - 1)) * n *
      (3 / 2 * Real.log n + Real.log (1 / ε) - Real.log (Real.log (2 / ε)) / 2 - 8) ≤ T

end StrongDesign

end
