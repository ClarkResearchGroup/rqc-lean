import Designs.TwoCopies.ConflictCounts.WallCost
import Designs.TwoCopies.ConflictCounts.WallCostStatement
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.ConflictCounts.Conflicts
import Misc.Designs.StrongDesign.Theorem3bRun

/-!
# Conflicts of a run with conflict-indexed coins

## Main results

* `minConf_le_runC`: `c + minConf B A ≤ (runC B (A, c) ξ).2`.
* `Thm3b.matching_le_conflicts` (Lemma 3 of `Designs/TwoCopies/note/depth_proofs.md`): a run makes at least as many
  conflicts as the list has pairwise disjoint gates that are conflicts at the starting set.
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

/-- Lemma 3: if the gates of `M` are pairwise disjoint, occur in `B` and are conflicts at `A`, then every run of `B`
from `A` has at least `|M|` conflicts. -/
theorem Thm3b.matching_le_conflicts (B : List (Edge n)) (A : Finset (Fin n)) (c : ℕ) (ξ : ℕ → Bool)
    (M : Finset (Edge n)) (hmem : ∀ e ∈ M, e ∈ B) (hconf : ∀ e ∈ M, IsConflict A e)
    (hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) :
    M.card + c ≤ (runC B (A, c) ξ).2 := by
  have h1 := matching_le_wallCost B A M hmem hconf hdisj
  have h2 := wallCost_le_minConf B A
  have h3 := minConf_le_runC B A c ξ
  omega

end StrongDesign
