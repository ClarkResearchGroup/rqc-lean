import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.WeightStatement
import Misc.Designs.StrongDesign.Potential.Statement

/-!
# Gates on independently sampled edges: statements (part not on the main line)

Split off from `Designs/Model/TwoQueries/RandomEdgeStatement.lean`, which keeps what the main line uses.

## Main results

* `LemmaBa` (`λ = 1`): the sparsest cut `ĉ` gives `κ = ĉ (n + m₀)/(1 + m₀)` (`kappaA`). `LemmaBb` is in
  `Misc/Designs/StrongDesign/Potential/Statement.lean`.
* `TheoremUTau` (maximum degree `Δ`, `Δ − 1 < λ < q²`) and `TheoremUSparsestTau` (`λ = 1`): the advantage of every
  mixed-type experiment is at most `ε` once `T` exceeds an explicit threshold.
* `TheoremU`: for `w` supported on the edges of a connected `G`, `1 ≤ λ < q²`, `Ω ≥ volW o` for every `o`, and `κ`
  a lower bound for the isoperimetric ratio `B_o(V)(m₀ + Ω_o)/((m₀ + M_o(V)) D_o(V))` over centres `o` and
  non-absorbed `V` with `M_o(V) ≥ 1`: `abarFrom q w T V ≤ Ω² λ^{diam} (1 − c κ)^T`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The i.i.d. ensemble and the annealed voter model -/

/-- The bound of Lemma B(a), `κ = ĉ (n + m₀)/(1 + m₀)` (at `λ = 1`). -/
def kappaA (n q : ℕ) (chat : ℝ) : ℝ := chat * (n + m0U q 1) / (1 + m0U q 1)

/-! ## Statements -/

/-- Theorem U: `ᾱ_V(T) ≤ Ω² λ^{diam G} (1 − c κ)^T`. -/
def TheoremU : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω κ : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → 1 ≤ lam → lam < (q : ℝ) ^ 2 →
    (∀ o, volW G lam o ≤ Ω) → KappaBound G w q lam κ →
    ∀ (T : ℕ) (V : Finset (Fin n)), abarFrom q w T V ≤ Ω ^ 2 * lam ^ G.diam * (1 - cU q lam * κ) ^ T

/-- Lemma B(a): at `λ = 1`, a sparsest-cut bound `ĉ |A| (n − |A|) ≤ w(∂A)` gives `κ = ĉ (n + m₀)/(1 + m₀)`. -/
def LemmaBa : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (chat : ℝ), 2 ≤ q → 2 ≤ n → IsSampling G w → 0 ≤ chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    KappaBound G w q 1 (kappaA n q chat)

/-- Theorem U, explicit form for maximum degree `Δ`, `Δ − 1 < λ < q²`: with `Ω = 1 + Δ/(λ − Δ + 1)` and
`κ = (w_min/Ω) min(1, λ/(m₀ + 1))`, `T ≥ (diam log λ + 2 log Ω + log(n/ε))/(c κ)` gives mixed-type advantage
`≤ ε`. -/
def TheoremUTau : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Edge n → ℝ) (Δ : ℕ) (lam wmin ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam →
    lam < (q : ℝ) ^ 2 → 0 < wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        (cU q lam * kappaB q lam wmin (omegaDeg lam Δ)) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

/-- Theorem U at `λ = 1` (small lightcone): `T ≥ (2 log n + log(n/ε))/(c ĉ (n + m₀)/(1 + m₀))` gives mixed-type
advantage `≤ ε`, for any probability vector `w` with sparsest cut `ĉ > 0`. -/
def TheoremUSparsestTau : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (chat ε : ℝ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (2 * Real.log n + Real.log (n / ε)) / (cU q 1 * kappaA n q chat) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign
