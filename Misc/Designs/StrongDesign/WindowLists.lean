import Designs.Model.TwoQueries.WindowLists
import Designs.Model.TwoQueries.WindowStatement

/-!
# Windows as lists, voter-kernel rows, every site touched (part not on the main line)

Split off from `Designs/Model/TwoQueries/WindowLists.lean`, which keeps what the main line uses.

## Main results

* `StrongDesign.Grid.voterKernel_row_sum`: the rows of the voter kernel sum to `1`;
  `StrongDesign.Grid.alphaAt_eq_alphaFrom`: `alphaAt q S y = alphaFrom q S {y}`.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.Grid

/-! ## Voter kernel rows -/

theorem voterGate_sum {n : ℕ} (q : ℕ) (e : Edge n) (D : Finset (Fin n)) :
    ∑ D', voterGate q e D D' = 1 := by
  unfold voterGate
  split_ifs with hc
  · set a : Finset (Fin n) := insert e.1.1 (insert e.1.2 D) with ha
    set b : Finset (Fin n) := (D.erase e.1.1).erase e.1.2 with hb
    have hab : a ≠ b := by
      intro h
      have h1 : e.1.1 ∈ a := by simp [ha]
      rw [h] at h1
      simp [hb] at h1
    have : ∀ D' : Finset (Fin n), (if D' = a then coefP q else if D' = b then 1 - coefP q else 0) =
        (if D' = a then coefP q else 0) + (if D' = b then 1 - coefP q else 0) := by
      intro D'
      by_cases h1 : D' = a
      · simp [h1, hab]
      · simp [h1]
    simp_rw [this]
    rw [Finset.sum_add_distrib]
    simp
  · simp

theorem list_prod_row_sum {X : Type*} [Fintype X] [DecidableEq X] (l : List (Matrix X X ℝ))
    (h : ∀ m ∈ l, ∀ D, ∑ D', m D D' = 1) : ∀ D, ∑ D', l.prod D D' = 1 := by
  induction l with
  | nil => intro D; simp [Matrix.one_apply]
  | cons m l ih =>
    intro D
    simp only [List.prod_cons, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ D', l.prod k D' = 1 := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    simp_rw [this, mul_one]
    exact h m List.mem_cons_self D

theorem voterKernel_row_sum {n M : ℕ} (q : ℕ) (S : Fin M → Edge n) (D : Finset (Fin n)) :
    ∑ D', voterKernel q S D D' = 1 := by
  unfold voterKernel
  refine list_prod_row_sum _ ?_ D
  intro m hm D
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
  exact voterGate_sum q _ D

theorem alphaAt_eq_alphaFrom {n M : ℕ} (q : ℕ) (S : Fin M → Edge n) (y : Fin n) :
    alphaAt q S y = alphaFrom q S {y} := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : y ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ y
    simp at this
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : Finset (Fin n) => Absorbed D)
    (fun D => voterKernel q S {y} D)
  have h2 : (Finset.univ.filter fun D : Finset (Fin n) => Absorbed D) = {∅, Finset.univ} := by
    ext D; rw [Finset.mem_filter]; simp [Absorbed]
  rw [h2, Finset.sum_pair hne, voterKernel_row_sum] at h1
  unfold alphaAt alphaFrom
  linarith

end StrongDesign.Grid
