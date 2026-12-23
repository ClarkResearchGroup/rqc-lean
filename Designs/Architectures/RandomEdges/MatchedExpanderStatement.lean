import StrongKDesign.Graph.ExpanderDefs
import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Matched strong additive reduction from `k` to `2` on expanders: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

`G` is a graph on `n` sites, and each of `T` gates is an independent Haar gate on `U(q²)` acting on an ordered pair of
adjacent sites drawn uniformly (`iidLawW n q (reW G) T`). `G` has maximum degree at most `d` and edge expansion at least
`h > 0`, with `d ≤ A h`. Errors are strong additive errors in the half norm (`SErrLe`).

## Main statements

* `RandomEdgeMatchedExpanderEx`: if `T₂` gates have strong 2-error at most `1/4`, then `T ≥ C log (1/θ) T₂` gates have
  strong `k`-error at most `θ`, for every `θ ≤ 1/4`. In particular `C log 4 · T₂` gates have strong `k`-error at most
  `1/4`.
* `RandomEdgeMatchedAllToAllEx`: the case of gates on uniformly random pairs of sites (`iidLaw`).

The constants are existential. `C` depends on `q`, `k` and `A` only. The hypothesis on `T₂` is at accuracy `1/4`, which
is weaker than the hypothesis of `RandomEdgeMatchedLog` at accuracy `θ`. There is no path-gap hypothesis.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Matched reduction on expanders.** Let `G` have maximum degree at most `d` and edge expansion at least `h > 0`, with
`d ≤ A h`, and let `θ ≤ 1/4`. If `T₂` uniformly random edges have strong 2-error at most `1/4`, then `T ≥ C log (1/θ) T₂`
of them have strong `k`-error at most `θ`, with `C` depending on `q`, `k` and `A` only. -/
def RandomEdgeMatchedExpanderEx : Prop :=
  ∀ (q k : ℕ) (A : ℝ), 2 ≤ q → 3 ≤ k → 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (n d : ℕ) (h θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h → 0 < θ → θ ≤ 1 / 4 →
      SErrLe (iidLawW n q (reW G) T₂) 2 (1 / 4) → C * Real.log (1 / θ) * T₂ ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction for all-to-all random circuits**, with `C` depending on `q` and `k` only. -/
def RandomEdgeMatchedAllToAllEx : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (T₂ T : ℕ), 2 ≤ n → 0 < θ → θ ≤ 1 / 4 → SErrLe (iidLaw n q T₂) 2 (1 / 4) →
      C * Real.log (1 / θ) * T₂ ≤ T → SErrLe (iidLaw n q T) k θ

end StrongKDesign

end
