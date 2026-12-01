import StrongDesign.MeasurableStatement
import StrongDesign.LightconeStatement

/-!
# Explicit depth bound for brickwork on a `D`-dimensional grid: statements

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface; the
proofs are in `StrongDesign/GridDProof.lean`.

The sites `Fin (L ^ D)` are the `L × ⋯ × L` grid in `D` dimensions (open boundary): site `x` has coordinates
`x / L ^ i % L` for `i < D` (base-`L` digits). Two sites are grid-adjacent if their coordinates agree except one,
which differs by `1`. A `D`-grid window is a gate list of grid edges that fires every grid edge at least once (in any
order, with repetitions); one period of the standard brickwork (two layers per axis) is a `D`-grid window. For
`D = 2` the encoding differs from `GridStatement.lean` only by the order of the two coordinates.

## Main statements

* `GridDBrickwork`: if the schedule contains `R` `D`-grid windows (with arbitrary gates of any kind between them) and
  `R ≥ 78 D² L + 97 log(L^(2D)/ε) + 510`, then `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. The depth is linear in
  `L = n^(1/D)`.
* `GridDBrickworkMeas`: the same hypotheses give measurable error `≤ ε` (`MeasErrLe`, `MeasurableStatement.lean`)
  for every two-query experiment, of any query types.
* `GridDLightcone`: gates on grid edges in depth `R < D (L − 1)` give `τ(S), τ(S^rev) ≥ 1 − q^{−2}`, so the linear
  dependence on `L` is necessary.

Route (`GridDProof.lean`): for `m = min(|A|, n − |A|)`, a matching of `≥ (1 − 2^(−1/D)) m^((D−1)/D)` boundary
edges, one on each line of a single direction that meets both `A` and its complement (`GridDIso.lean`, from the
discrete Loomis–Whitney inequality, `GridDLW.lean`); so `f(s) = max(1, (1 − 2^(−1/D)) s^((D−1)/D))` and
`Σ_f ≤ D L / (2^(1/D) − 1) ≤ D² L / log 2`, and `54 / log 2 ≤ 78`; then `StrongDesignTheorem` route (Corollary 3b
with `tol = ε/n` and Theorem 2).
-/

noncomputable section

namespace StrongDesign

/-- Adjacency on the `D`-dimensional grid `Fin (L ^ D)`: the base-`L` digits `x / L ^ i % L` (`i < D`) agree except
one, which differs by `1`. -/
def gridDAdj (L D : ℕ) (x y : Fin (L ^ D)) : Prop :=
  ∃ i : Fin D, (∀ j : Fin D, j ≠ i → x.1 / L ^ j.1 % L = y.1 / L ^ j.1 % L) ∧
    (x.1 / L ^ i.1 % L + 1 = y.1 / L ^ i.1 % L ∨ y.1 / L ^ i.1 % L + 1 = x.1 / L ^ i.1 % L)

/-- A `D`-grid window: only grid edges, and every grid edge occurs. -/
def IsGridDWindow (L D : ℕ) (B : List (Edge (L ^ D))) : Prop :=
  (∀ e ∈ B, gridDAdj L D e.1.1 e.1.2) ∧ ∀ x y, gridDAdj L D x y → ∃ e ∈ B, edgeSym e = s(x, y)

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

/-- The `D`-dimensional grid: depth `R < D (L − 1)` is too shallow. -/
def GridDLightcone : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)), 2 ≤ q →
    (∀ k, gridDAdj L D (S k).1.1 (S k).1.2) → IsLayered S R → R < D * (L - 1) →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

end StrongDesign
