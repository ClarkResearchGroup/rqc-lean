import Designs.Model.TwoQueries.WindowStatement

/-!
# Explicit depth bound for two-dimensional brickwork: statement

The sites `Fin (L * L)` are the `L × L` grid (open boundary), site `x` at row `x / L` and column `x % L`.
A grid window is a gate list of grid edges that fires every grid edge at least once (in any order, with repetitions);
one period of the standard four-layer 2D brickwork is a grid window.

`GridBrickwork`: if the schedule contains `R` grid windows (with arbitrary gates of any kind between them) and
`R ≥ 756 L + 97 log(L⁴/ε) + 510`, then `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`; by Theorem 1 (`Statement.lean`) every
two-query experiment with one forward and one backward query, in particular every OTOC, then distinguishes the
circuit from Haar with advantage at most `ε`.

Route (`GridProof.lean`): grid edge isoperimetry `|∂A| ≥ √(min(|A|, n−|A|)/2)`, a matching of `1/7` of any edge set
in a graph of maximum degree 4, so `f(s) = max(1, √s/(7√2))` and `Σ_f ≤ 14 L`; Corollary 3b with `tol = ε/L²`;
Theorem 2 (`τ ≤ ∑_y α_y`).
-/

noncomputable section

namespace StrongDesign

/-- Grid adjacency on `Fin (L * L)`: row `x / L`, column `x % L`, nearest neighbours. -/
def gridAdj (L : ℕ) (x y : Fin (L * L)) : Prop :=
  (x.1 / L = y.1 / L ∧ (x.1 % L + 1 = y.1 % L ∨ y.1 % L + 1 = x.1 % L)) ∨
    (x.1 % L = y.1 % L ∧ (x.1 / L + 1 = y.1 / L ∨ y.1 / L + 1 = x.1 / L))

/-- A grid window: only grid edges, and every grid edge occurs. -/
def IsGridWindow (L : ℕ) (B : List (Edge (L * L))) : Prop :=
  (∀ e ∈ B, gridAdj L e.1.1 e.1.2) ∧ ∀ x y, gridAdj L x y → ∃ e ∈ B, edgeSym e = s(x, y)

/-- 2D brickwork: `R ≥ 756 L + 97 log(L⁴/ε) + 510` grid windows give `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. -/
def GridBrickwork : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L * L)) (ε : ℝ), 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridWindow L) →
    756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε) + 510 ≤ R →
    tau (q := q) S ≤ ε ∧ tau (q := q) (rev S) ≤ ε

end StrongDesign
