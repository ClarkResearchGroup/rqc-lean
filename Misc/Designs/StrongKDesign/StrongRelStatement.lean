import Designs.Model.ErrorStatement

/-!
# Relative error against adaptive experiments: definition

This file imports only Mathlib (through `Designs/Model/ErrorStatement.lean`). It has one definition.

An ensemble of unitaries is given by its expectation functional `μ : Avg n q` (`Designs/Model/ErrorStatement.lean`).

* `StrongRelProbLe μ k ε`: in every adaptive experiment with at most `k` queries, each one of `U, Uᵀ, U†, Ū`, the
  probability of every outcome is within a factor `1 ± ε` of its Haar value. The operations between the queries may
  depend on earlier outcomes; the word of query types is fixed in advance, as in `SErrLe`.

Strong relative error of the Choi matrices, `StrongRelLe μ k ε` (`Designs/Model/RelativeErrorStatement.lean`), implies
it with the same `k` and `ε` (`strongRelProbLe_of_strongRelLe` in `Misc/Designs/StrongKDesign/StrongRelAdaptive.lean`).

Superseded by `ApproxDesign.IsStrongRelativeDesign` (`Designs/ApproxDesign/VariantStatement.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- **Relative error `ε` against adaptive experiments**: for every word of at most `k` queries `U, Uᵀ, U†, Ū`, every
experiment and every outcome, the probability is within a factor `1 ± ε` of its Haar value. -/
def StrongRelProbLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ r ≤ k, ∀ w : Word r, ∀ (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : KComb n q r α κ Ω) (o : Ω),
    |(μ fun U => kProb w c U o) - (haarLaw fun U => kProb w c U o)| ≤ ε * (haarLaw fun U => kProb w c U o)

end StrongKDesign

end
