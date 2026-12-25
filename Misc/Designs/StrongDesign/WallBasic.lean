import Designs.TwoCopies.ConflictCounts.WallCost
import Designs.TwoCopies.ConflictCounts.WallCostStatement
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.ConflictCounts.MatchingConflicts

/-!
# The wall profile: pathwise conflicts and elementary properties (part not on the main line)

Split off from `Designs/TwoCopies/ConflictCounts/WallCost.lean`, which keeps what the main line uses.

## Main results

* `minConf_le_runC`: `c + minConf B A ≤ (runC B (A, c) ξ).2`.
-/

open Finset StrongDesign.Coins StrongDesign.Thm3b

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem minConf_le_runC (B : List (Edge n)) (A : Finset (Fin n)) (c : ℕ) (ξ : ℕ → Bool) :
    c + minConf B A ≤ (runC B (A, c) ξ).2 := by
  induction B generalizing A c with
  | nil => simp [minConf]
  | cons e B ih =>
    rw [runC_cons]
    by_cases h : IsConflict A e
    · simp only [h, ↓reduceIte, minConf]
      have := ih (step A e (ξ c)) (c + 1)
      cases hx : ξ c
      · simp only [hx, step_false h] at this ⊢
        have := min_le_right (minConf B (insert e.1.1 (insert e.1.2 A))) (minConf B ((A.erase e.1.1).erase e.1.2))
        omega
      · simp only [hx, step_true h] at this ⊢
        have := min_le_left (minConf B (insert e.1.1 (insert e.1.2 A))) (minConf B ((A.erase e.1.1).erase e.1.2))
        omega
    · simp only [h, ↓reduceIte, minConf]
      exact ih A c

end StrongDesign
