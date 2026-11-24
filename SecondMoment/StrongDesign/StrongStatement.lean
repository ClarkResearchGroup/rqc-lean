import StrongDesign.UnifiedStatement
import StrongDesign.GridStatement

/-!
# Strong additive-error 2-designs, all experiments: statements

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface.

`Theorem1Same` (`Statement.lean`) bounds same-type experiments by the relative error. The relative-error bound for
`K` disjoint connected windows is `BlockEquilibration.DesignCorollary` (`SecondMoment/BlockEquilibration/Quantum`);
`SameTypeWindows` is its consequence for the experiments of `Statement.lean`. The other Props combine it with the
mixed-type bounds, so that every two-query experiment, whatever its query types, has advantage at most `ε`.

## Main statements

* `SameTypeWindows`: `R ≥ (2/log((q+1)²/(4q))) (log n + log(1/ε))` windows (connected gate lists) give advantage
  `≤ ε` for every experiment with two forward or two backward queries.
* `StrongDesignTheorem` (Theorem 3b route): `R` windows with matching bound `f`,
  `R ≥ 54 Σ_f + 97 log(n²/ε) + 510`.
* `StrongDesignUniversal` (Theorem 3a route, any architecture): `R ≥ 3.11 (n−2) + 4.49 log(n/ε)` and `R` at least the
  same-type count.
* `StrongDesignGrid`: the hypotheses of `GridBrickwork` (`L × L` grid, `R ≥ 756 L + 97 log(L⁴/ε) + 510`).
* `StrongDesignBoundedDegree` (Theorem W route): the hypotheses of `TheoremWTau` and `R` at least the same-type
  count.

In each, the conclusion is `advantage S Q₁ Q₂ x ≤ ε` for all `Q₁ Q₂ : Query`, every ancilla and every experiment.
-/

open Real

noncomputable section

namespace StrongDesign

/-- The number of windows that the relative-error bound needs: `(2/log((q+1)²/(4q))) (log n + log(1/ε))`. -/
def sameTypeCount (n q : ℕ) (ε : ℝ) : ℝ :=
  2 / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) * (Real.log n + Real.log (1 / ε))

/-- Same-type experiments: `R ≥ sameTypeCount n q ε` windows give advantage `≤ ε`. -/
def SameTypeWindows : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → sameTypeCount n q ε ≤ R →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- Strong 2-design, Theorem 3b route: `R ≥ 54 Σ_f + 97 log(n²/ε) + 510` windows with matching bound `f` give
advantage `≤ ε` for every two-query experiment. -/
def StrongDesignTheorem : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (f : ℕ → ℝ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    AdmissibleF n f → HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B) →
    54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- Strong 2-design for any architecture (Theorem 3a route): `R ≥ 3.11 (n − 2) + 4.49 log(n/ε)` and
`R ≥ sameTypeCount n q ε` windows give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignUniversal : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → 3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε) ≤ R → sameTypeCount n q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- Strong 2-design for 2D brickwork: the hypotheses of `GridBrickwork` give advantage `≤ ε` for every two-query
experiment. -/
def StrongDesignGrid : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L * L)) (ε : ℝ), 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridWindow L) →
    756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε) + 510 ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L * L) q α), advantage S Q₁ Q₂ x ≤ ε

/-- Strong 2-design on a graph of maximum degree `Δ` (Theorem W route): the hypotheses of `TheoremWTau` and
`R ≥ sameTypeCount n q ε` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignBoundedDegree : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (lam ε : ℝ) (L R : ℕ)
    (S : Fin L → Edge n),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam → lam < (q : ℝ) ^ 2 →
    0 < ε → ε ≤ 1 → (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) →
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        rhoW q lam Δ (omegaDeg lam Δ) ≤ R →
    sameTypeCount n q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign
