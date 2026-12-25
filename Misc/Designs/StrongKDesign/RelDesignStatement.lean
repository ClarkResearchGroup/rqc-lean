import Designs.Weak.Relative.HigherMoments.Criteria.Statement
import Designs.Model.WeakStatement

/-!
# Weak additive `k`-error on every architecture: statement

This file imports only Mathlib (through the Statement files it imports). The proof is in
`Misc/Designs/StrongKDesign/RelDesign/Proof.lean`.

* `RelKDesignWeak`: under the hypotheses of `RelKDesign` the additive weak error `WeakErrLe` is at most `ε`.

Superseded: a relative-error design is a weak design (`ApproxDesign.IsRelativeDesign.isWeakDesign`), so `RelKDesign`
(`Designs/Weak/Relative/HigherMoments/Criteria/Statement.lean`) says more.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Weak additive error.** Under the same hypotheses the `p`-fold channel of the circuit is within `ε` of the Haar one
in half diamond norm, for every `p ≤ k`. -/
def RelKDesignWeak : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      HasWindows S K IsWindow → C * Real.log (n / ε) ≤ K → WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
