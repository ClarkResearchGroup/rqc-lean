import Designs.Model.GraphWeightStatement
import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement

/-!
# Collision probability and relative error, random edges: statement for the label chain

`CollisionRelativeRandomEdges`: `T` independent uniformly random edges of a connected graph with `E` edges act first,
then a fixed circuit `S`. If `T ≥ C E`, the relative deviation of the averaged label chain from Haar is at most
`C exp (- T/(C E))` times the deviation of `S` alone at the labels that are all `+`. The constant depends on `q` only.

`S` is fixed and only the first `T` gates are averaged. So the bound can be summed over `S` with any weights, which is
used for circuits that leave some sites untouched.
-/

noncomputable section

namespace BlockEquilibration

open StrongDesign StrongKDesign

/-- **Anticoncentration controls the relative error**, random edges, label chain. -/
def CollisionRelativeRandomEdges : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ C : ℝ, 1 ≤ C ∧ ∀ (n T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : List (Gate n)),
    2 ≤ n → G.Connected → C * reE G ≤ T → ∀ a b : Config n, parity a = parity b →
      |(∑ γ : Fin T → Edge n, schedWeight (reW G) γ *
            schedKernel q (((List.ofFn γ).map fun e => (⟨e.1.1, e.1.2, e.2⟩ : Gate n)) ++ S) a b) /
          sectorWeight q b - 1| ≤
        C * Real.exp (-(T / (C * reE G))) *
          (schedKernel q S (fun _ => true) (fun _ => true) / sectorWeight q (fun _ : Fin n => true) - 1)

end BlockEquilibration

end
