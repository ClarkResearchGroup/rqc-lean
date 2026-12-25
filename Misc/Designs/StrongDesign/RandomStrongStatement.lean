import Designs.Model.TwoQueries.SameTypeTimeStatement

/-!
# Strong 2-designs from i.i.d. edges of a bounded-degree graph: statement

This file imports only Mathlib (through the Statement files of `StrongDesign`). It holds the part of
`Misc/Designs/StrongDesign/RandomStrongStatement.lean` that was superseded: `StrongDesignRandomEdgeDeg` is
`StrongDesignRandomEdgeVol` (`RandomEdgeVolStatement.lean`) with `Ω = omegaDeg λ Δ`, which bounds every `volW o` by
`omegaDegree`, with the same thresholds. The proof is in `Misc/Designs/StrongDesign/ProofRandomStrong.lean`.

## Main statements

* `StrongDesignRandomEdgeDeg`: advantage `≤ ε` for every two-query experiment, for `w` sampling the edges of a
  connected graph `G` of maximum degree `Δ`, from the threshold of `TheoremUTau` (mixed types) and
  `randSameTimeCut n q w_min ε` (same types), where `w_min ≤ w(x, y) + w(y, x)` on the edges of `G`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- Strong 2-design from i.i.d. edges of a graph of maximum degree `Δ`: for `w` sampling the edges of a connected
`G` with `w_min ≤ w(x, y) + w(y, x)` on every edge, `Δ − 1 < λ < q²`, the threshold of `TheoremUTau` and
`T ≥ randSameTimeCut n q w_min ε` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignRandomEdgeDeg : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Edge n → ℝ) (Δ : ℕ) (lam wmin ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam →
    lam < (q : ℝ) ^ 2 → 0 < wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        (cU q lam * kappaB q lam wmin (omegaDeg lam Δ)) ≤ T →
    randSameTimeCut n q wmin ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign
