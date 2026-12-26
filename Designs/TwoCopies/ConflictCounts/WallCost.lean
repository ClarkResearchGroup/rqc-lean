import Designs.TwoCopies.ConflictCounts.WallCostStatement
import Designs.TwoCopies.ConflictCounts.WindowTools

/-!
# Wall cost: pathwise conflicts and elementary properties

`minConf B A` is the least number of conflicts along a voter path through `B` from `A`. This module shows that `minConf`
and `wallCost` are `≥ 1` for windows at non-absorbed sets. That a run with coins makes at least `minConf B A` conflicts
(`minConf_le_runC`) is in `Misc/Designs/StrongDesign/WallBasic.lean`; the lemmas on the wall profile are in
`Misc/Designs/Sharpenings/Wall.lean`.

## Main results

* `minConf_pos`, `wallCost_pos`, `wallCost_reverse`, `wallCost_le_minConf`.
-/

open Finset StrongDesign.Coins

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem minConf_pos {B : List (Edge n)} (hB : IsWindow B) {A : Finset (Fin n)} (hA : ¬ Absorbed A) :
    1 ≤ minConf B A := by
  have key : ∀ (B : List (Edge n)) (A : Finset (Fin n)), minConf B A = 0 → ∀ e ∈ B, ¬ IsConflict A e := by
    intro B
    induction B with
    | nil => intro A _ e he; simp at he
    | cons e B ih =>
      intro A h0 e' he'
      by_cases h : IsConflict A e
      · simp [minConf, h] at h0
      · simp only [minConf, h, ↓reduceIte] at h0
        rcases List.mem_cons.1 he' with rfl | he'
        · exact h
        · exact ih A h0 e' he'
  by_contra hlt
  obtain ⟨e, he, hc⟩ := exists_conflict_of_isWindow hB hA
  exact key B A (by omega) e he hc

theorem wallCost_reverse (B : List (Edge n)) (A : Finset (Fin n)) : wallCost B.reverse A = wallCost B A := by
  unfold wallCost
  rw [List.reverse_reverse, min_comm]

theorem wallCost_pos {B : List (Edge n)} (hB : IsWindow B) {A : Finset (Fin n)} (hA : ¬ Absorbed A) :
    1 ≤ wallCost B A :=
  le_min (minConf_pos hB hA) (minConf_pos (isWindow_reverse hB) hA)

theorem wallCost_le_minConf (B : List (Edge n)) (A : Finset (Fin n)) : wallCost B A ≤ minConf B A :=
  min_le_left _ _

/-- A non-absorbed set has size strictly between `0` and `n`. -/
theorem not_absorbed_card {A : Finset (Fin n)} (hA : ¬ Absorbed A) : 1 ≤ A.card ∧ A.card + 1 ≤ n := by
  constructor
  · exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h))
  · have h1 : A.card ≤ n := by simpa using Finset.card_le_univ A
    have h2 : A.card ≠ n := fun h => hA (Or.inr (Finset.eq_univ_of_card A (by simpa using h)))
    omega

end StrongDesign
