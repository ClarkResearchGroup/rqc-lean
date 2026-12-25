import Designs.Strong.Additive.SecondMoments.ArchitecturesStatement

/-!
# Random edges, sharper constants: statements

Strong 2-designs from random edges with better constants than the main line
(`Designs/Strong/Additive/SecondMoments/ArchitecturesStatement.lean`). For mixed queries the proofs do not go through
the criteria of `Designs/Model/TwoQueries/CriteriaStatement.lean` and
`Designs/TwoCopies/ConflictCounts/BlockCriterionStatement.lean`; they use the supermartingale bound `ProfileAbar`.

## Main statements

* `TwoDesignRandomEdgesSharp`: `T ≥ 10 (E/h) (1 + log (h n/(2c))) + 18 (E/c) log (n/ε)`; sharpens `TwoDesignRandomEdges`
  (`16` and `log (2n/ε)`).
* `TwoDesignExpansionSharp`: `T ≥ 18 (E/h) log (2n/ε)`; the main line gives `34`.
* `TwoDesignAllToAllSharp`: `T ≥ 9 n log (2n/ε)`; sharpens `TwoDesignAllToAll` (`17`).
* `TwoDesignStarSharp`: `T ≥ 18 (n − 1) log (2n/ε)`; sharpens `TwoDesignStar` (`34`).
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real

/-- Uniformly random edges of a graph with edge expansion at least `h` and at least `c` edges across every cut. -/
def TwoDesignRandomEdgesSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ) (c : ℕ) (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 1 ≤ c → G.IsEdgeConnected c → 0 < ε → ε ≤ 1 →
    10 * ((reE G : ℝ) / h) * (1 + log (max 1 (h * n / (2 * c)))) + 18 * ((reE G : ℝ) / c) * log (n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε

/-- Uniformly random edges of a graph with edge expansion at least `h`. -/
def TwoDesignExpansionSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
    18 * ((reE G : ℝ) / h) * log (2 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε

/-- All-to-all: each gate acts on a uniformly random pair of sites. -/
def TwoDesignAllToAllSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    9 * n * log (2 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (unifW n) T Q₁ Q₂ x ≤ ε

/-- Uniformly random edges of a star. -/
def TwoDesignStarSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q] (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    18 * ((n : ℝ) - 1) * log (2 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (reW (starGraph c)) T Q₁ Q₂ x ≤ ε

end StrongDesign

end
