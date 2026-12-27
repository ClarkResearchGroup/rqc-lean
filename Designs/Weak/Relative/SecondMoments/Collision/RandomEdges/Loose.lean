import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Step

/-!
# Small blocks are rare: random edges

`looseRare_randomEdges` (Theorem C (ii) of `r4_labels.md`, small blocks split into single sites): for every `c` and
`η > 0` there is a constant `C` that depends on `q`, `c`, `η` only such that after `C E` independent uniformly random
edges of a connected graph with `E` edges, from every start, the averaged density is a mixture of unit states with parts
of at least `c` sites and rare single sites.
-/

open Finset StrongDesign StrongKDesign

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-- `T` independent edges of law `w` applied to the density `f`, averaged over the edges. -/
def meanAct (q : ℝ) (w : Edge n → ℝ) (T : ℕ) (f : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ γ : Fin T → Edge n, schedWeight w γ * act q ((List.ofFn γ).map toGate) f x

theorem looseRare_randomEdges {q : ℝ} (hq : 2 ≤ q) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected →
      C * reE G ≤ T → ∀ a : Config n, LooseRare q c η (meanAct q (reW G) T (pointDensity q a)) := by sorry

end BlockEquilibration.Collision

end
