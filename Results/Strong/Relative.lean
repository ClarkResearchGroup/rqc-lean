import Designs.Model.MatchingStatement
import Designs.Model.PathGapStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.LowerBounds.RelativeError

/-!
# Strong `k`-designs with relative error

Bob queries any of `U`, `Uᵀ`, `U†`, `Ū`, and every outcome of every experiment has the right probability up to a
factor `1 ± ε` (`ApproxDesign.IsStrongRelativeDesign`). For fixed `q`, `k ≥ 2` and `ε` the depth is of order `n`, for
upper and lower bounds.

* `MatchingRelDesign`, `BrickworkRelDesign`: independent random matchings and one-dimensional brickwork, order
  `n k + log (1/ε)` layers for fixed `q`. Both counts contain the moment `gateTraceMoment` of a two-site gate and hold for
  `ε ≤ 1`; the one for random matchings holds for many sites. The upper halves of `MatchingRelOrder` and
  `BrickworkRelOrder` have larger counts, for all `n ≥ 2` and `ε > 0`.
* `MatchingRelOrder`, `BrickworkRelOrder`: the same with the lower bound `mixedGateBound n q (1 + ε)`, which is of
  order `n`.
-/

open MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw circuitLaw)

/-- `m_k = ∫ |tr u|^k du` over the Haar two-site gates `u ∈ U(q²)`.

`m_2 = 1` (`gateTraceMoment_two`); `m_k ≤ q^(2 (k − 2))` for `k ≥ 2` (`gateTraceMoment_le_pow`); and
`m_k ≤ √(⌊k/2⌋! ⌈k/2⌉!)` for every `q` (`gateTraceMoment_le_factorial`). -/
def gateTraceMoment (q k : ℕ) : ℝ :=
  ∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ k ∂haar (Fin q × Fin q)

/-- **Strong relative-error `k`-designs from independent random matchings** in depth
`(n (k log q + (1/2) log m_k) + log (1/ε)) / log (1/r)`, for every `r > 2 / (q² + 1)` and all large `n`. How large `n`
must be depends on `q` and `r` only, not on `k` or `ε`.

The first term of the count is `2 n log q` for `k = 2`, at most `2 n (k − 1) log q` for every `k ≥ 2`
(`moment_count_le`), and at most `n (k log q + (1/4) log (⌊k/2⌋! ⌈k/2⌉!))`, which is `n k log q (1 + o(1))` for fixed `k` and
large `q`. -/
def MatchingRelDesign : Prop :=
  ∀ (q : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 →
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 2 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (n * (k * Real.log q + 1 / 2 * Real.log (gateTraceMoment q k)) + Real.log (1 / ε)) /
          Real.log (1 / r) ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- The edges `(i, i + 1)` of the open chain of `n` sites with `i % 2 = r`. -/
def chainLayer (n r : ℕ) : List (Edge n) :=
  ((List.finRange (n - 1)).filter fun i => i.1 % 2 = r).map (pathEdge n)

/-- Brickwork on the open chain: `T` layers in firing order; layer `t` consists of the edges `(i, i + 1)` with
`i % 2 = (s + t) % 2`. `s` decides whether the first layer has the even or the odd edges. -/
def chainBrickwork (n s T : ℕ) : List (Edge n) :=
  (List.range T).flatMap fun t => chainLayer n ((s + t) % 2)

/-- **Strong relative-error `k`-designs from one-dimensional brickwork** in depth
`1 + ((n + 2) k log q + ((n − 2) / 2) log m_k + log (1/ε)) / log ((q² + 1) / (2 q))`, for `k ≥ 2` and `ε ≤ 1`, where
`m_k = gateTraceMoment q k`.

The first two terms of the count are `(2 n + 4) log q` for `k = 2` and at most `(2 n (k − 1) + 4) log q` for every `k ≥ 2`
(`brickwork_count_le`). -/
def BrickworkRelDesign : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    ∀ T : ℕ, 1 + ((n + 2) * k * Real.log q + (n - 2) / 2 * Real.log (gateTraceMoment q k) + Real.log (1 / ε)) /
        Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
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
