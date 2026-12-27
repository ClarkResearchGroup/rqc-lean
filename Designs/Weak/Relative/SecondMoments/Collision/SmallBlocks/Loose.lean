import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# Small blocks are rare

`looseRare_words` (Theorem A of `r4_labels.md`, small blocks split into single sites): for every `c` and `η > 0` there is
a number `t` that depends on `q`, `c`, `η` only such that after `t` connected words, from every start, the density is a
mixture of unit states with parts of at least `c` sites and rare single sites.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

theorem looseRare_words {q : ℝ} (hq : 2 ≤ q) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ, ∀ (n : ℕ) (Ws : List (List (Gate n))), 2 ≤ n → Ws.length = t → (∀ W ∈ Ws, ConnectedWord W) →
      ∀ a : Config n, LooseRare q c η (act q Ws.flatten (pointDensity q a)) := by sorry

end BlockEquilibration.Collision

end
