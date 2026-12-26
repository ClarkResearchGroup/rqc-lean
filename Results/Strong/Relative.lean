import Designs.Model.MatchingStatement
import Designs.Model.PathGapStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.LowerBounds.RelativeError
import Results.Weak.Relative.HigherMoments

/-!
# Strong `k`-designs with relative error

Bob queries any of `U`, `Uᵀ`, `U†`, `Ū`, and every outcome of every experiment has the right probability up to a
factor `1 ± ε` (`ApproxDesign.IsStrongRelativeDesign`). For fixed `q`, `k ≥ 2` and `ε` the depth is of order `n`, for
upper and lower bounds.

* `BrickworkRelDesign`, `MatchingRelDesign`: one-dimensional brickwork and independent random matchings, with the main term
  `(n k log q + log (1/ε)) / rate` layers. `RandomPairsRelDesign`: gates on uniformly random pairs of sites, with the main
  term `n (n k log q + log (1/ε)) / (2 γ)` gates. The first part of the circuit is used as a burn-in: it forms a weak
  `k`-design with relative error `1`, which costs a multiple of `relCount k n 1 = k L log(1 + n/L)` layers, `L = log(2k)`.
  This is `o(n k)` if `log k = o(n)`; its explicit constant is far from optimal. The last two hold for many sites. Versions
  without a burn-in, with a larger main term for `k ≥ 3` and smaller counts for few sites, are in
  `Misc/Designs/Sharpenings/LayerMoment/`.
* `MatchingRelOrder`, `BrickworkRelOrder`: larger counts without a burn-in, for all `n ≥ 2` and `ε > 0`, together with the
  lower bound `mixedGateBound n q (1 + ε)`, which is of order `n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw circuitLaw randomEdgeLaw)

/-- **Strong relative-error `k`-designs from independent random matchings** in depth
`(n k log q + log (1/ε)) / log (1/r) + 10¹³ log(q) k L log(1 + n/L)`, where `L = log(2k)`, for every `r > 2 / (q² + 1)` and
all large `n`. How large `n` must be depends on `q` and `r` only, not on `k` or `ε`. -/
def MatchingRelDesign : Prop :=
  ∀ (q : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 →
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (n * k * Real.log q + Real.log (1 / ε)) / Real.log (1 / r) + 10 ^ 13 * Real.log q * relCount k n 1 ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Strong relative-error `k`-designs from uniformly random pairs of sites**: `T` gates with
`T ≥ n ((n k log q + log (1/ε)) / (2 γ) + 2 · 10¹² log(q) k L log(1 + n/L))`, where `L = log(2k)`, for every
`γ < (q² − 1) / (q² + 1)` and all large `n`. How large `n` must be depends on `q` and `γ` only, not on `k` or `ε`. -/
def RandomPairsRelDesign : Prop :=
  ∀ (q : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → γ < ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) →
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, n * ((n * k * Real.log q + Real.log (1 / ε)) / (2 * γ) + 2 * 10 ^ 12 * Real.log q * relCount k n 1) ≤ T →
        IsStrongRelativeDesign (randomEdgeLaw q (unifW n) T) k ε

/-- The edges `(i, i + 1)` of the open chain of `n` sites with `i % 2 = r`. -/
def chainLayer (n r : ℕ) : List (Edge n) :=
  ((List.finRange (n - 1)).filter fun i => i.1 % 2 = r).map (pathEdge n)

/-- Brickwork on the open chain: `T` layers in firing order; layer `t` consists of the edges `(i, i + 1)` with
`i % 2 = (s + t) % 2`. `s` decides whether the first layer has the even or the odd edges. -/
def chainBrickwork (n s T : ℕ) : List (Edge n) :=
  (List.range T).flatMap fun t => chainLayer n ((s + t) % 2)

/-- **Strong relative-error `k`-designs from one-dimensional brickwork** in depth
`(n k log q + log (1/ε)) / log ((q² + 1) / (2 q)) + 10¹² log(q) k L log(1 + n/L)`, where `L = log(2k)`, for `k ≥ 1`, `n ≥ 2`
and `ε ≤ 1`. -/
def BrickworkRelDesign : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    ∀ T : ℕ, (n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) +
        10 ^ 12 * Real.log q * relCount k n 1 ≤ T →
      IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

/-- **Linear depth from both sides, random matchings.** For `k ≥ 2` and `ε > 0`, `T` independent random matching layers
form a strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always
if `T ≥ (2 n k log q + log (1/ε)) / log (2 (q² + 1) / (q + 1)²)`. -/
def MatchingRelOrder : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε →
    (∀ T : ℕ, IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε → mixedGateBound n q (1 + ε) ≤ T) ∧
      ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) /
          Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2) ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Linear depth from both sides, one-dimensional brickwork.** For `k ≥ 2` and `ε > 0`, `T` layers of brickwork form a
strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always if
`T ≥ 1 + (2 n k log q + log (1/ε)) / log ((q² + 1) / (2 q))`. -/
def BrickworkRelOrder : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε →
    (∀ T : ℕ, IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε → mixedGateBound n q (1 + ε) ≤ T) ∧
      ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
        IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

end StrongKDesign

end
