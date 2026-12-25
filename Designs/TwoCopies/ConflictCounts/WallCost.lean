import Designs.TwoCopies.ConflictCounts.WallCostStatement
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.ConflictCounts.MatchingConflicts

/-!
# Wall cost: pathwise conflicts and elementary properties

`minConf B A` is the least number of conflicts along a voter path through `B` from `A`. This module shows that some
conflict-indexed run makes exactly that many conflicts, and that `minConf` and `wallCost` are `≥ 1` for windows at
non-absorbed sets. That every run makes at least that many conflicts (`minConf_le_runC`) is in
`Misc/Designs/StrongDesign/WallBasic.lean`; the lemmas on the wall profile are in `Misc/Designs/Sharpenings/Wall.lean`.

## Main results

* `exists_runC_eq_minConf`: some `ξ` attains `minConf B A`.
* `card_le_two_mul_minConf`: a matching of conflicts at `A` in `B` has at most `2 · minConf B A` gates.
* `minConf_pos`, `wallCost_pos`, `wallCost_reverse`, `wallCost_le_minConf`.
-/

open Finset StrongDesign.Coins StrongDesign.Thm3b

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem exists_runC_eq_minConf (B : List (Edge n)) (A : Finset (Fin n)) :
    ∃ ξ : ℕ → Bool, (runC B (A, 0) ξ).2 = minConf B A := by
  induction B generalizing A with
  | nil => exact ⟨fun _ => true, by simp [minConf]⟩
  | cons e B ih =>
    by_cases h : IsConflict A e
    · have key : ∀ β : Bool, ∃ ξ : ℕ → Bool, (runC B (step A e β, 0) ξ).2 = minConf B (step A e β) →
          True := fun _ => ⟨fun _ => true, fun _ => trivial⟩
      clear key
      have gen : ∀ β : Bool, ∃ ξ : ℕ → Bool, (runC (e :: B) (A, 0) ξ).2 = 1 + minConf B (step A e β) := by
        intro β
        obtain ⟨ξ', hξ'⟩ := ih (step A e β)
        set ξ : ℕ → Bool := fun i => match i with | 0 => β | i + 1 => ξ' i with hξdef
        have h1 : (fun i : ℕ => ξ (i + 1)) = ξ' := rfl
        have hr : runC (e :: B) (A, 0) ξ = runC B (step A e β, 1) ξ := by
          rw [runC_cons]; simp only [h, ↓reduceIte, zero_add]; rfl
        refine ⟨ξ, ?_⟩
        rw [hr, runC_shift, h1]
        simp only
        rw [hξ']; omega
      simp only [minConf, h, ↓reduceIte]
      rcases le_total (minConf B (insert e.1.1 (insert e.1.2 A))) (minConf B ((A.erase e.1.1).erase e.1.2)) with hl | hl
      · obtain ⟨ξ, hξ⟩ := gen true
        refine ⟨ξ, ?_⟩
        rw [hξ, step_true h, min_eq_left hl]
      · obtain ⟨ξ, hξ⟩ := gen false
        refine ⟨ξ, ?_⟩
        rw [hξ, step_false h, min_eq_right hl]
    · obtain ⟨ξ, hξ⟩ := ih A
      refine ⟨ξ, ?_⟩
      simp only [minConf, h, ↓reduceIte, runC_cons]
      exact hξ

theorem card_le_two_mul_minConf (B : List (Edge n)) (A : Finset (Fin n)) (M : Finset (Edge n))
    (hmem : ∀ e ∈ M, e ∈ B) (hconf : ∀ e ∈ M, IsConflict A e)
    (hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) :
    M.card ≤ 2 * minConf B A := by
  obtain ⟨ξ, hξ⟩ := exists_runC_eq_minConf B A
  have := matching_le_conflicts B A 0 ξ M hmem hconf hdisj
  rw [hξ] at this
  omega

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
