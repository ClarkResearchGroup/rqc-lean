import Misc.Designs.Sharpenings.SlowestGraphWeak.Statement

/-!
# From the collision probability to weak relative error: the hypothesis

`AnticoncentrationToRelative` is **not proved here**. It is a proposition that `weakRelConnected` and `slowestGraphWeak`
(`Proof.lean`) take as an argument; no axiom is declared. This file contains nothing else, so that the hypothesis can be
replaced by a theorem without changes in the other files. So far there is only a paper proof.
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (IsRelativeDesign randomEdgeLaw)
open StrongKDesign (reE reW)

/-- **Hypothesis: anticoncentration implies weak relative error after a few more gates.** For every `q ≥ 2` there is a
constant `C` such that on every connected graph with `E` edges: if after `T` random gates the mean collision probability
is at most `1 + M` times the value of Haar for every basis input, then `T + C E (1 + log⁺ (M/ε))` gates give a weak
2-design with relative error `ε ≤ 1`. Here `log⁺ t = max 0 (log t)`. -/
def AnticoncentrationToRelative : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ (T T' : ℕ) (M ε : ℝ), 0 ≤ M → 0 < ε → ε ≤ 1 →
      (∀ x : Reg n q, meanCollision (randomEdgeLaw q (reW G) T) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1))) →
        (T : ℝ) + C * reE G * (1 + max 0 (Real.log (M / ε))) ≤ T' →
          IsRelativeDesign (randomEdgeLaw q (reW G) T') 2 ε

end StrongDesign

end
