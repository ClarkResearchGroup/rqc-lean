import Designs.Strong.Additive.SecondMoments.ArchitecturesStatement

/-!
# Random pairs, the star, and queries in the same direction: statements

Sharper constants than `RandomEdgesStatement.lean` for strong 2-designs from random edges.

## Main statements

* `TwoDesignAllToAllHalf`: `T ≥ (9/2) n log (8n/ε)` uniformly random pairs; `TwoDesignAllToAllSharp` has
  `9 n log (2n/ε)`.
* `TwoDesignStarHalf`: `T ≥ 9 (n − 1) log (5n/ε)` random edges of a star; `TwoDesignStarSharp` has
  `18 (n − 1) log (2n/ε)`.
* `TwoDesignSameSharp`: two queries in the same direction, any sampling law whose cuts have weight at least `c`:
  `T ≥ (9/c) log (n²/(2ε))`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real

/-- All-to-all: each gate acts on a uniformly random pair of sites. -/
def TwoDesignAllToAllHalf : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    9 / 2 * n * log (8 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (unifW n) T Q₁ Q₂ x ≤ ε

/-- Uniformly random edges of a star. -/
def TwoDesignStarHalf : Prop :=
  ∀ (n q : ℕ) [NeZero q] (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    9 * ((n : ℝ) - 1) * log (5 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (reW (starGraph c)) T Q₁ Q₂ x ≤ ε

/-- Two queries in the same direction, for i.i.d. edges with law `w` and every cut of weight at least `c`. -/
def TwoDesignSameSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (c ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    0 < c → (∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A) → 0 < ε → ε ≤ 1 →
    9 / c * log (n ^ 2 / (2 * ε)) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign

end
