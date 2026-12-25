import Results.Strong.Relative
import Results.Weak.Relative.HigherMoments

/-!
# Strong relative error after a burn-in (statements)

This file imports only Mathlib (through the Statement files of `Results`). The three theorems count the layers, or the gates,
for a strong `k`-design with relative error `ε`. The main term is `(n k log q + log (1/ε)) / rate`, for every `k`. The first
layers are used as a burn-in: they form a weak `k`-design with relative error `1`, and this costs
`C k L log(1 + n/L)` layers with `L = log(2k)` (`relCount k n 1`), which is `o(n k)` for `log k = o(n)`.

The main term is smaller than the one of `BrickworkRelDesign` and `MatchingRelDesign` by `(n/2) log m_k / rate`, where
`m_k = gateTraceMoment q k`. For `k = 2` this difference is zero. For `k → ∞` at fixed `q` it tends to one half of their count.

## Main statements

* `BrickworkBurnInDesign`: one-dimensional brickwork, rate `log ((q² + 1) / (2 q))` per layer;
* `MatchingBurnInDesign`: independent random matchings, any rate below `log ((q² + 1) / 2)` per layer, for many sites;
* `RandomPairsBurnInDesign`: uniformly random pairs, any rate below `(2/n) (q² − 1) / (q² + 1)` per gate, for many sites.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw circuitLaw randomEdgeLaw)

/-- **Strong relative-error `k`-designs from one-dimensional brickwork, with a burn-in**, in depth
`(n k log q + log (1/ε)) / log ((q² + 1) / (2 q)) + C k L log(1 + n/L)`, where `L = log(2k)`. The constant `C` depends on `q`
only. -/
def BrickworkBurnInDesign : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n s : ℕ) (ε : ℝ), 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) +
          C * relCount k n 1 ≤ T →
        IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

/-- **Strong relative-error `k`-designs from independent random matchings, with a burn-in**, in depth
`(n k log q + log (1/ε)) / log (1/r) + C k L log(1 + n/L)`, where `L = log(2k)`, for every `r > 2 / (q² + 1)` and all large `n`.
How large `n` must be, and the constant `C`, depend on `q` and `r` only. -/
def MatchingBurnInDesign : Prop :=
  ∀ (q : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 →
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (n * k * Real.log q + Real.log (1 / ε)) / Real.log (1 / r) + C * relCount k n 1 ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Strong relative-error `k`-designs from uniformly random pairs of sites**: `T` gates with
`T ≥ n ((n k log q + log (1/ε)) / (2 γ) + C k L log(1 + n/L))`, where `L = log(2k)`, for every
`γ < (q² − 1) / (q² + 1)` and all large `n`. How large `n` must be, and the constant `C`, depend on `q` and `γ` only. -/
def RandomPairsBurnInDesign : Prop :=
  ∀ (q : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → γ < ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) →
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, n * ((n * k * Real.log q + Real.log (1 / ε)) / (2 * γ) + C * relCount k n 1) ≤ T →
        IsStrongRelativeDesign (randomEdgeLaw q (reW (⊤ : SimpleGraph (Fin n))) T) k ε

end StrongKDesign

end
