import Results.Definitions.Designs

/-!
# Approximate unitary designs: two more operational definitions

`Results/Definitions/Designs.lean` defines two notions of approximate design by the experiments of a player, Bob, who
may query an unknown unitary `U` a number `t` of times. For `IsStrongDesign` every query may be to any of
`U, Uᵀ, U†, Ū`, and the probability that Bob tells the ensemble from Haar measure is bounded. For `IsRelativeDesign`
every query is to `U`, and the probability of every single outcome is bounded. This file has the two other
combinations:

* `IsWeakDesign ν t ε`: Bob queries only `U`, and is right with probability at most `1/2 + ε/2`.
* `IsStrongRelativeDesign ν t ε`: Bob queries any of `U, Uᵀ, U†, Ū`, and every outcome has the same probability under
  `ν` as under Haar up to a factor `1 ± ε`.

This file has definitions only.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Weak `ε`-approximate `t`-design**: with `t` queries to `U`, Bob is right with probability at most `1/2 + ε/2`. -/
def IsWeakDesign (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ x : Experiment ι t, x.QueriesOnlyU → ∀ guess : x.Outcome → Bool, x.successProb ν guess ≤ 1 / 2 + ε / 2

/-- **Strong relative-error `ε`-approximate `t`-design**: with `t` queries to any of `U, Uᵀ, U†, Ū`, every outcome of
every experiment has probability within a factor `1 ± ε` of its probability under Haar. -/
def IsStrongRelativeDesign (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ (x : Experiment ι t) (o : x.Outcome), |x.prob ν o - x.prob (haar ι) o| ≤ ε * x.prob (haar ι) o

end ApproxDesign
