import Designs.Model.MinCutDefsStatement
import Results.Definitions.CoherentDesigns
import Results.Definitions.Laws

/-!
# Matched reduction from a 2-design of error `θ/n`, with a constant factor: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

The model is that of `Designs/Model/MinCutDefsStatement.lean`: `T` independent Haar gates on uniformly
random edges of a connected graph `G` on `n` sites. Of the strong 2-design the proof uses only its parallel error in
every sector `p + p' ≤ 2` (`AFwdLe`; see `matchedLog_of_le_inv` in the proof file).

## Main statements

* `RandomEdgeMatchedErrDivN`: if `T₂` gates form a strong `θ/n`-approximate 2-design, `θ ≤ 1/4`, then every `T ≥ C T₂`
  gates form a coherent `θ/n`-approximate `k`-design, with a constant `C` that depends on `q` and `k` only.

There is no condition on the degrees, the expansion or the edge connectivity of `G`, and no hypothesis on the path gap.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign IsStrongDesign randomEdgeLaw)

/-- **Matched reduction at 2-design error `θ/n`, random edges of any connected graph.** Let `θ ≤ 1/4`. If `T₂` uniformly
random edges of `G` form a strong `θ/n`-approximate 2-design, then `T ≥ C T₂` of them form a coherent `θ/n`-approximate
`k`-design, with `C` depending on `q` and `k` only. -/
def RandomEdgeMatchedErrDivN : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 (θ / n) → C * (T₂ : ℝ) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k (θ / n)

end StrongKDesign

end
