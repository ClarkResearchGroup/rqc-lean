import StrongKDesign.StrongRelStatement
import StrongDesign.CoreStatement
import StrongDesign.LightconeStatement

/-!
# Strong relative error needs linear depth: statements

This file imports only Mathlib (through the Statement files it imports). The proofs are in `StrongRelLower.lean`. For
large `n` the bound has a better constant than `mixedRandomBound` (`LowerBounds/RelativeMixed/Statement.lean`), which
holds for circuits without layers as well.

The ensemble is a random circuit of two-site Haar gates. The schedule is random (`RandomSchedule`), and every schedule
of the sample space consists of `T` layers of disjoint gates (`IsLayered`). The geometry is arbitrary, and the layers
may be correlated. Relative error is two-sided (`StrongRelLe`).

The bound already holds in the sector `p = p' = 1`, so it applies to every order `k ≥ 2`. Start from a traceless
operator on one site. After `T` layers at least the fraction `(2 / (q² + 1))^T` of its weight is still on single sites.
Under a Haar unitary this fraction is `n (q² − 1) / (q^(2n) − 1)`. Relative error `ε` allows the first number to be at
most `1 + ε` times the second.

## Main definitions

* `scheduleAvgC X`: the complex expectation over the schedule and the gates.

## Main statements

* `StrongRelDepthLower`: strong relative error `ε` at order `k ≥ 2` implies
  `(2 / (q² + 1))^T ≤ (1 + ε) n (q² − 1) / (q^(2n) − 1)`.
* `StrongRelDepthHalf`: strong relative error `ε ≤ 1` at order `k ≥ 2` needs depth `T ≥ n / 2`, for `n ≥ 2`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The complex expectation of a random circuit: a random schedule with independent Haar gates. -/
def scheduleAvgC (q : ℕ) (X : RandomSchedule n) : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ :=
  fun F => ∑ ω, (X.prob ω : ℂ) * ∫ g, F (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length

/-- **Depth lower bound for strong relative error.** If a random circuit of `T` layers of disjoint two-site Haar gates
is a strong `k`-design with relative error `ε`, `k ≥ 2`, then
`(2 / (q² + 1))^T ≤ (1 + ε) n (q² − 1) / (q^(2n) − 1)`. -/
def StrongRelDepthLower : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (X : RandomSchedule n), 1 ≤ n → 2 ≤ q → 2 ≤ k → (∀ ω, IsLayered (X.sched ω).get T) →
    StrongRelLe (scheduleAvgC q X) k ε →
      (2 / ((q : ℝ) ^ 2 + 1)) ^ T ≤ (1 + ε) * (n * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1))

/-- **Linear depth**: strong relative error `ε ≤ 1` at order `k ≥ 2` needs at least `n / 2` layers, for every
geometry. -/
def StrongRelDepthHalf : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (X : RandomSchedule n), 2 ≤ n → 2 ≤ q → 2 ≤ k → ε ≤ 1 →
    (∀ ω, IsLayered (X.sched ω).get T) → StrongRelLe (scheduleAvgC q X) k ε → (n : ℝ) / 2 ≤ T

end StrongKDesign

end
