import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.DepthLowerStatement
import Designs.Graphs.GridDStatement

/-!
# Explicit depth bound for brickwork on a `D`-dimensional grid: statements (part not on the main line)

Split off from `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLowerStatement.lean`, which keeps what the main
line uses. The lower bounds `GridDLightcone` and `GridDBrickworkDepthLower` are stated there.

This file imports only Mathlib (through the Statement files of `StrongDesign`); the proofs
are in `Misc/Designs/Architectures/Grid/GridDProof.lean` and `Misc/Designs/Architectures/Grid/GridDBrickworkProof.lean`. The sites, the
adjacency `gridDAdj`, the windows `IsGridDWindow` and the brickwork `brickwork L D T σ`, `IsBrickOrder` are defined in
`Designs/Graphs/GridDStatement.lean`.

## Main statements

* `GridDBrickwork`: if the schedule contains `R` `D`-grid windows (with arbitrary gates of any kind between them) and
  `R ≥ 78 D² L + 97 log(L^(2D)/ε) + 510`, then `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. The depth is linear in
  `L = n^(1/D)`.
* `GridDBrickworkMeas`: the same hypotheses give measurable error `≤ ε` (`MeasErrLe`,
  `Designs/TwoCopies/MeasurableError/Statement.lean`) for every two-query experiment, of any query types.

The same results in brickwork depth:

* `GridDBrickworkDepth`, `GridDBrickworkDepthMeas`: brickwork of depth
  `T ≥ 156 D³ L + 194 D log(L^(2D)/ε) + 1022 D` (that is, `2D` times the window bound plus one) gives
  `τ(S), τ(S^rev) ≤ ε`, and measurable error `≤ ε`.

Route (`Designs/Strong/Additive/SecondMoments/Sweeps/Grid/MatchingIsoperimetry.lean`): for `m = min(|A|, n − |A|)`, a
matching of `≥ (1 − 2^(−1/D)) m^((D−1)/D)` boundary edges, one on each line of a single direction that meets both `A`
and its
complement (`Designs/Strong/Additive/SecondMoments/Sweeps/Grid/Isoperimetry.lean`, from the discrete Loomis–Whitney
inequality,
`Designs/Strong/Additive/SecondMoments/Sweeps/Grid/LoomisWhitney.lean`); so `f(s) = max(1, (1 − 2^(−1/D)) s^((D−1)/D))`
and `Σ_f ≤ D L / (2^(1/D) − 1) ≤ D² L / log 2`, and `54 / log 2 ≤ 78`; then `StrongDesignTheorem` route (Corollary 3b
with `tol = ε/n` and Theorem 2).
-/

noncomputable section

namespace StrongDesign

/-- `D`-dimensional brickwork: `R ≥ 78 D² L + 97 log(L^(2D)/ε) + 510` grid windows give `τ(S) ≤ ε` and
`τ(S^rev) ≤ ε`. -/
def GridDBrickwork : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)) (ε : ℝ), 1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridDWindow L D) →
    78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ R →
    tau (q := q) S ≤ ε ∧ tau (q := q) (rev S) ≤ ε

/-- `GridDBrickwork` in measurable error: the same hypotheses give measurable error `≤ ε` for every two-query
experiment. -/
def GridDBrickworkMeas : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)) (ε : ℝ), 1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridDWindow L D) →
    78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ R →
    MeasErrLe (q := q) S ε

/-! ## Brickwork in depth -/

/-- `D`-dimensional brickwork in depth: `T ≥ 156 D³ L + 194 D log(L^(2D)/ε) + 1022 D` layers in a periodic order give
`τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. -/
def GridDBrickworkDepth : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T →
    tau (q := q) S ≤ ε ∧ tau (q := q) (rev S) ≤ ε

/-- `GridDBrickworkDepth` in measurable error. -/
def GridDBrickworkDepthMeas : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T →
    MeasErrLe (q := q) S ε

end StrongDesign
