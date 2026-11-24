import StrongDesign.WallStatement
import StrongDesign.StrongAssembly
import StrongDesign.Theorem3bRun

/-!
# The wall profile: pathwise conflicts and elementary properties

`minConf B A` is the least number of conflicts along a voter path through `B` from `A`. This module shows that every
conflict-indexed run makes at least that many conflicts, that some run makes exactly that many, and that the wall
profile is monotone, `≥ 1` for windows, and bounded by the wall cost of every block.

## Main results

* `minConf_le_runC`: `c + minConf B A ≤ (runC B (A, c) ξ).2`.
* `exists_runC_eq_minConf`: some `ξ` attains `minConf B A`.
* `card_le_two_mul_minConf`: a matching of conflicts at `A` in `B` has at most `2 · minConf B A` gates.
* `wallProfile_pos`, `wallProfile_mono`, `wallProfile_le_wallCost`, `wallCost_reverse`.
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

theorem wallProfile_le_wallCost {R : ℕ} (Bw : Fin R → List (Edge n)) (k : Fin R) (A : Finset (Fin n)) :
    wallProfile n Bw (min A.card (n - A.card)) ≤ wallCost (Bw k) A := by
  apply Nat.sInf_le
  have h1 : A.card ≤ n := by simpa using Finset.card_le_univ A
  exact ⟨k, A, by omega, by omega, rfl⟩

theorem wallProfile_mem {R : ℕ} (Bw : Fin R → List (Edge n)) (hR : 1 ≤ R) {s : ℕ} (hs : s ≤ n / 2) :
    ∃ (k : Fin R) (A : Finset (Fin n)), s ≤ A.card ∧ A.card ≤ n - s ∧ wallCost (Bw k) A = wallProfile n Bw s := by
  have hne : {m | ∃ (k : Fin R) (A : Finset (Fin n)), s ≤ A.card ∧ A.card ≤ n - s ∧ wallCost (Bw k) A = m}.Nonempty := by
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := s) (by simp; omega)
    exact ⟨_, ⟨⟨0, hR⟩, A, by omega, by omega, rfl⟩⟩
  exact Nat.sInf_mem hne

theorem wallProfile_pos {R : ℕ} (Bw : Fin R → List (Edge n)) (hR : 1 ≤ R) (hW : ∀ k, IsWindow (Bw k)) {s : ℕ}
    (hs1 : 1 ≤ s) (hs : s ≤ n / 2) : 1 ≤ wallProfile n Bw s := by
  obtain ⟨k, A, h1, h2, h3⟩ := wallProfile_mem Bw hR hs
  rw [← h3]
  refine wallCost_pos (hW k) fun hA => ?_
  rcases hA with rfl | rfl
  · simp at h1; omega
  · simp at h2; omega

theorem wallProfile_mono {R : ℕ} (Bw : Fin R → List (Edge n)) (hR : 1 ≤ R) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ n / 2) : wallProfile n Bw s ≤ wallProfile n Bw t := by
  obtain ⟨k, A, h1, h2, h3⟩ := wallProfile_mem Bw hR ht
  rw [← h3]
  apply Nat.sInf_le
  exact ⟨k, A, by omega, by omega, rfl⟩

end StrongDesign
