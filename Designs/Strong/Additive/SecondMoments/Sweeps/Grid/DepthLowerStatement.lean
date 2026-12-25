import Designs.Graphs.GridDStatement

/-!
# Lower bounds on the depth of brickwork on a `D`-dimensional grid: statements

This file imports only Mathlib (through the Statement files of `StrongDesign`) and is an audit surface; the proofs
are in `MatchingIsoperimetry.lean` and `DepthLower.lean`. The sites, the
adjacency `gridDAdj`, the windows `IsGridDWindow` and the brickwork `brickwork L D T σ`, `IsBrickOrder` are defined in
`Designs/Graphs/GridDStatement.lean`. The matching upper bound is `TwoDesignBrickwork`
(`Designs/Strong/Additive/SecondMoments/ArchitecturesStatement.lean`); an earlier one (`GridDBrickwork`,
`GridDBrickworkDepthMeas`) is in `Misc/Designs/Architectures/Grid/GridDBrickworkStatement.lean`.

## Main statements

* `GridDLightcone`: gates on grid edges in depth `R < D (L − 1)` give `τ(S), τ(S^rev) ≥ 1 − q^{−2}`, so the linear
  dependence on `L = n^(1/D)` is necessary.
-/

noncomputable section

namespace StrongDesign

/-- The `D`-dimensional grid: depth `R < D (L − 1)` is too shallow. -/
def GridDLightcone : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)), 2 ≤ q →
    (∀ k, gridDAdj L D (S k).1.1 (S k).1.2) → IsLayered S R → R < D * (L - 1) →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

/-! ## Brickwork in depth -/

end StrongDesign
