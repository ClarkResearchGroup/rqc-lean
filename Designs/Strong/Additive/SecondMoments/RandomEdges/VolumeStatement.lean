import Designs.Model.TwoQueries.SameTypeTimeStatement
import Results.ConstantsInternal

/-!
# Strong 2-designs from i.i.d. edges under a volume bound: statements

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface. The
proofs are in `Designs/Strong/Additive/SecondMoments/RandomEdges/Volume.lean`.

`TheoremUTau` and `StrongDesignRandomEdgeDeg` (both in `Misc/Designs/StrongDesign/`) assume
maximum degree `Δ` with `Δ − 1 < λ < q²`. The degree is used only to bound the weighted volume
`volW G λ o = ∑_z λ^{−dist(o, z)}` by `omegaDeg λ Δ`. Here a bound `Ω` on the volume is a hypothesis and there is no
condition on the degree. The thresholds are those of the degree versions with `Ω` in place of `omegaDeg λ Δ`:

* mixed types: `T ≥ (diam log λ + 2 log Ω + log(n/ε)) / (c κ)`, `κ = kappaB q λ w_min Ω = (w_min/Ω) min(1, λ/(m₀ + 1))`;
* same types: `T ≥ randSameTimeCut n q w_min ε`.

Since `1 ≤ λ`, `Ω = n` satisfies the hypothesis on every graph, but the mixed-type threshold is proportional to
`Ω (diam log λ + 2 log Ω + log(n/ε))/w_min`, so the statement is of the same order as the degree version only when
`Ω` is bounded. That holds when the number of sites at distance `r` from any site grows more slowly than `λ^r` for
some `λ < q²`. On the open `D`-dimensional grid the graph distance is the `ℓ¹` distance, so
`Ω = ((λ + 1)/(λ − 1))^D` works for every `λ > 1` (this bound is not formalized); for qubits with `D ≥ 3` the degree
`2D` exceeds `q² = 4` and the degree version does not apply.

## Main statements

* `TheoremUVolTau`: mixed-type advantage `≤ ε` above the mixed-type threshold.
* `StrongDesignRandomEdgeVol`: advantage `≤ ε` for every two-query experiment above both thresholds.
-/

noncomputable section

namespace StrongDesign

/-- Theorem U, explicit form with a volume bound: for `w` sampling the edges of a connected `G`, `1 ≤ λ < q²`,
`Ω ≥ volW G λ o` for every `o` and `w_min ≤ w(x, y) + w(y, x)` on every edge,
`T ≥ (diam log λ + 2 log Ω + log(n/ε))/(c κ)` with `κ = (w_min/Ω) min(1, λ/(m₀ + 1))` gives mixed-type advantage
`≤ ε`. -/
def TheoremUVolTau : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω wmin ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → 1 ≤ lam → lam < (q : ℝ) ^ 2 → (∀ o, volW G lam o ≤ Ω) →
    0 < wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (G.diam * Real.log lam + 2 * Real.log Ω + Real.log (n / ε)) / (cU q lam * kappaB q lam wmin Ω) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

/-- Strong 2-design from i.i.d. edges of a connected graph with a volume bound: under the hypotheses of
`TheoremUVolTau`, its threshold and `T ≥ randSameTimeCut n q w_min ε` give advantage `≤ ε` for every two-query
experiment. -/
def StrongDesignRandomEdgeVol : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω wmin ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → 1 ≤ lam → lam < (q : ℝ) ^ 2 → (∀ o, volW G lam o ≤ Ω) →
    0 < wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (G.diam * Real.log lam + 2 * Real.log Ω + Real.log (n / ε)) / (cU q lam * kappaB q lam wmin Ω) ≤ T →
    randSameTimeCut n q wmin ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign

end
