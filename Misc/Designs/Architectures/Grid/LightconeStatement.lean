import Designs.Model.TwoQueries.LightConeStatement
import Misc.Designs.Architectures.Grid.GridStatement

/-!
# Lightcone lower bound on the two-dimensional grid: statement

This file imports only Mathlib (through Statement files); the proof is in
`Misc/Designs/Architectures/Grid/LightconeProof.lean`.

## Main statements

* `LightconeGrid`: on the `L × L` grid of `Misc/Designs/Architectures/Grid/GridStatement.lean`, gates on grid edges in depth
  `R < 2(L − 1)` (`IsLayered`, `Designs/Model/TwoQueries/LightConeStatement.lean`) give `τ(S), τ(S^rev) ≥ 1 − q^{−2}`.
-/

noncomputable section

namespace StrongDesign

/-- The `L × L` grid (sites and edges of `Misc/Designs/Architectures/Grid/GridStatement.lean`): depth `R < 2(L − 1)` is too
shallow. -/
def LightconeGrid : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L * L)), 2 ≤ q →
    (∀ k, gridAdj L (S k).1.1 (S k).1.2) → IsLayered S R → R < 2 * (L - 1) →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

end StrongDesign
