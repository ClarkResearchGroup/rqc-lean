import Designs.Model.TwoQueries.CriteriaStatement

/-!
# The connectivity criterion with a faster rate: statement

This file imports only Mathlib (through the Statement files of `StrongDesign`).

## Main statements

* `ConnectivityPairs`: the hypotheses of `ConnectivityTheorem` (`Results/Strong/Additive/SecondMoments/Criteria.lean`)
  give advantage at most `n(n - 1)/2 · (1 - c γ (1 - γ/4))^R` with `γ = ((q - 1)/(q + 1))²`. The main-line bound is
  `(n - 1)(1 - c γ'/2)^R` with the larger `γ' = (q - 1)²/(q² + 1)`. For qubits the two bounds need
  `(9.3/c) log (n²/(2ε))` and `(10/c) log (n/ε)` blocks: here the coefficient of `log (1/ε)` is about 7% smaller and
  that of `log n` larger, so the gain is only for `ε` much smaller than a power of `1/n`.
-/

noncomputable section

namespace StrongDesign

/-- **Connectivity criterion, faster rate.** With two queries in the same direction, `R` independent blocks that each
cross every cut with probability at least `c` suffice. The other blocks of `Bs` are arbitrary. A gate between two
classes of sites merges them with probability at least `γ = ((q - 1)/(q + 1))²`; the bound follows the number of pairs
of classes. -/
def ConnectivityPairs : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (Bs : List (RandomSchedule n)) (R : ℕ) (c : ℝ), 0 ≤ c →
    R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          (n : ℝ) * ((n : ℝ) - 1) / 2 *
            (1 - c * ((((q : ℝ) - 1) / ((q : ℝ) + 1)) ^ 2 * (1 - (((q : ℝ) - 1) / ((q : ℝ) + 1)) ^ 2 / 4))) ^ R

end StrongDesign
