import Designs.KCopies.Averages.DisjointGates
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Instructions

/-!
# Gates without a common site can be exchanged

The gates of a window are read in an order that differs from the order in which they fire. The two orders are related
by exchanges of neighbouring gates without a common site, and so the circuit has the same channel.

## Main definitions and results

* `Reorder W W'`: `W'` arises from `W` by such exchanges. It is an equivalence relation (`Reorder.symm`) and respects
  concatenation (`Reorder.append`).
* `Reorder.append_comm`: two lists without a common site can be exchanged.
* **`Reorder.chanList_eq`**: reordered lists have the same channel.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- `W'` arises from `W` by exchanges of neighbouring gates without a common site. -/
inductive Reorder : List (Edge n) → List (Edge n) → Prop
  | refl (W : List (Edge n)) : Reorder W W
  | swap (U : List (Edge n)) {e f : Edge n} (V : List (Edge n)) (h : ¬ Touches e f) :
      Reorder (U ++ e :: f :: V) (U ++ f :: e :: V)
  | trans {W W' W'' : List (Edge n)} (h : Reorder W W') (h' : Reorder W' W'') : Reorder W W''

/-- The relation "without a common site" is symmetric. -/
theorem not_touches_symm {e f : Edge n} (h : ¬ Touches e f) : ¬ Touches f e := fun h' => h (by
  unfold Touches at h' ⊢
  rcases h' with h' | h' | h' | h'
  · exact Or.inl h'.symm
  · exact Or.inr (Or.inr (Or.inl h'.symm))
  · exact Or.inr (Or.inl h'.symm)
  · exact Or.inr (Or.inr (Or.inr h'.symm)))

/-- Two gates have no common site if no site is on both. -/
theorem not_touches_of_onGate {e f : Edge n} (h : ∀ x, OnGate e x → ¬ OnGate f x) : ¬ Touches e f := by
  unfold Touches
  rintro (h' | h' | h' | h')
  · exact h _ (Or.inl rfl) (Or.inl h')
  · exact h _ (Or.inl rfl) (Or.inr h')
  · exact h _ (Or.inr rfl) (Or.inl h')
  · exact h _ (Or.inr rfl) (Or.inr h')

namespace Reorder

variable {W W' : List (Edge n)}

theorem symm (h : Reorder W W') : Reorder W' W := by
  induction h with
  | refl W => exact .refl W
  | swap U V h => exact .swap U V (not_touches_symm h)
  | trans _ _ ih ih' => exact ih'.trans ih

theorem append_left (U : List (Edge n)) (h : Reorder W W') : Reorder (U ++ W) (U ++ W') := by
  induction h with
  | refl W => exact .refl _
  | swap U' V h => simpa only [List.append_assoc] using Reorder.swap (U ++ U') V h
  | trans _ _ ih ih' => exact ih.trans ih'

theorem append_right (V : List (Edge n)) (h : Reorder W W') : Reorder (W ++ V) (W' ++ V) := by
  induction h with
  | refl W => exact .refl _
  | swap U V' h => simpa only [List.append_assoc, List.cons_append] using Reorder.swap U (V' ++ V) h
  | trans _ _ ih ih' => exact ih.trans ih'

theorem append {V V' : List (Edge n)} (h : Reorder W W') (h' : Reorder V V') : Reorder (W ++ V) (W' ++ V') :=
  (h.append_right V).trans (h'.append_left W')

theorem cons (e : Edge n) (h : Reorder W W') : Reorder (e :: W) (e :: W') := h.append_left [e]

/-- A gate can be moved past a list without a common site. -/
theorem cons_append_comm {e : Edge n} : ∀ {V : List (Edge n)}, (∀ f ∈ V, ¬ Touches e f) →
    ∀ U : List (Edge n), Reorder (e :: (V ++ U)) (V ++ e :: U)
  | [], _, _ => .refl _
  | f :: V, h, U => (Reorder.swap [] (V ++ U) (h f (by simp))).trans
      (cons f (cons_append_comm (fun g hg => h g (List.mem_cons_of_mem _ hg)) U))

/-- **Two lists without a common site can be exchanged.** -/
theorem append_comm : ∀ {U V : List (Edge n)}, (∀ e ∈ U, ∀ f ∈ V, ¬ Touches e f) → Reorder (U ++ V) (V ++ U)
  | [], V, _ => by simpa using Reorder.refl V
  | e :: U, V, h => (cons e (append_comm fun g hg => h g (List.mem_cons_of_mem _ hg))).trans
      (cons_append_comm (h e (by simp)) U)

theorem perm (h : Reorder W W') : W.Perm W' := by
  induction h with
  | refl W => exact .refl W
  | swap U V _ => exact (List.Perm.swap _ _ _).append_left U
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Reordered lists touch the same sites. -/
theorem touched_iff (h : Reorder W W') (x : Fin n) : Touched W x ↔ Touched W' x := by
  simp only [Touched, h.perm.mem_iff]

/-- **Reordered lists have the same channel.** -/
theorem chanList_eq {q p p' : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (h : Reorder W W') :
    chanList (q := q) p p' α W = chanList (q := q) p p' α W' := by
  induction h with
  | refl W => rfl
  | swap U V h =>
    refine LinearMap.ext fun X => ?_
    rw [chanList_append, chanList_append, chanList_cons, chanList_cons, chanList_cons, chanList_cons,
      gateCE_comm p p' α h]
  | trans _ _ ih ih' => exact ih.trans ih'

end Reorder

end StrongKDesign

end
