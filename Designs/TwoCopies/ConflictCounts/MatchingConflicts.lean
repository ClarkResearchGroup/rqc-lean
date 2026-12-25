import Designs.TwoCopies.VoterReduction.Coins

/-!
# The conflict-indexed run and Lemma 3

Note `Designs/TwoCopies/note/depth_proofs.md`, Sections 2 and 4.

The conflict-indexed run `runC B (V, c) ξ` runs the gate list `B` from the set `V`; its state carries the number `c`
of coins used so far, and the `c`-th conflict uses the coin `ξ c`. Gates that are not conflicts use no coin. The rest of
the proof of Theorem 3b is in `Misc/Designs/StrongDesign/Theorem3b*.lean`.

## Main results (namespace `StrongDesign.Thm3b`)

* `matching_le_conflicts` (Lemma 3): `|Mt| ≤ 2 · #conflicts` for a set `Mt` of pairwise disjoint gates of `B` that are
  conflicts at the starting set.
-/

open Finset StrongDesign.Coins

noncomputable section

namespace StrongDesign.Thm3b

variable {n : ℕ}

/-- Conflict-indexed run: the state is (current set, number of coins used); the `c`-th conflict uses `ξ c`. -/
def runC : List (Edge n) → Finset (Fin n) × ℕ → (ℕ → Bool) → Finset (Fin n) × ℕ
  | [], s, _ => s
  | e :: B, s, ξ => if IsConflict s.1 e then runC B (step s.1 e (ξ s.2), s.2 + 1) ξ else runC B s ξ

@[simp] theorem runC_nil (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) : runC [] s ξ = s := rfl

theorem runC_cons (e : Edge n) (B : List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) :
    runC (e :: B) s ξ =
      if IsConflict s.1 e then runC B (step s.1 e (ξ s.2), s.2 + 1) ξ else runC B s ξ := rfl

/-- Shifting the coin counter: a run that starts with `c` coins used reads the coins `ξ (· + c)`. -/
theorem runC_shift (B : List (Edge n)) (V : Finset (Fin n)) (c : ℕ) (ξ : ℕ → Bool) :
    runC B (V, c) ξ = ((runC B (V, 0) fun i => ξ (i + c)).1, (runC B (V, 0) fun i => ξ (i + c)).2 + c) := by
  induction B generalizing V c ξ with
  | nil => simp
  | cons e B ih =>
    rw [runC_cons, runC_cons]
    split_ifs with h
    · rw [ih, ih _ (0 + 1)]
      simp only [zero_add]
      have hξ : (fun i => ξ (i + (c + 1))) = fun i => ξ (i + 1 + c) := by
        funext i; congr 1; omega
      rw [hξ]
      exact Prod.ext rfl (by simp only; omega)
    · rw [ih V c ξ]

/-! ## Lemma 3 -/

theorem isConflict_step_iff {V : Finset (Fin n)} {e g : Edge n} (β : Bool)
    (hd : Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))) :
    IsConflict (step V e β) g ↔ IsConflict V g := by
  have hx : ∀ x ∈ ({g.1.1, g.1.2} : Finset (Fin n)), x ≠ e.1.1 ∧ x ≠ e.1.2 := by
    intro x hx
    constructor
    · rintro rfl; exact Finset.disjoint_left.1 hd hx (by simp)
    · rintro rfl; exact Finset.disjoint_left.1 hd hx (by simp)
  have h1 := mem_step_iff (V := V) (e := e) β (Or.inr (hx g.1.1 (by simp)))
  have h2 := mem_step_iff (V := V) (e := e) β (Or.inr (hx g.1.2 (by simp)))
  unfold IsConflict
  rw [h1, h2]

/-- In a family of pairwise disjoint gates, at most one gate contains a given site. -/
theorem card_filter_mem_le_one {M : Finset (Edge n)}
    (hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) (x : Fin n) :
    (M.filter fun g => x ∈ ({g.1.1, g.1.2} : Finset (Fin n))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  by_contra hab
  exact Finset.disjoint_left.1 (hdisj a ha.1 b hb.1 hab) ha.2 hb.2

/-- Lemma 3: if the gates of `M` are pairwise disjoint, occur in `B` and are conflicts at `A`, then every run of `B`
from `A` has at least `|M|/2` conflicts. -/
theorem matching_le_conflicts (B : List (Edge n)) (A : Finset (Fin n)) (c : ℕ) (ξ : ℕ → Bool)
    (M : Finset (Edge n)) (hmem : ∀ e ∈ M, e ∈ B) (hconf : ∀ e ∈ M, IsConflict A e)
    (hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) :
    M.card + 2 * c ≤ 2 * (runC B (A, c) ξ).2 := by
  induction B generalizing A c M with
  | nil =>
    have : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by simpa using hmem e he
    subst this; simp
  | cons e B ih =>
    rw [runC_cons]
    split_ifs with h
    · simp only
      set M' := M.filter fun g =>
        Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n)) with hM'
      have hne : ∀ g ∈ M', g ≠ e := by
        intro g hg hge
        rw [hM', Finset.mem_filter, hge] at hg
        exact Finset.disjoint_left.1 hg.2 (by simp : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n))) (by simp)
      have hih := ih (step A e (ξ c)) (c + 1) M'
        (fun g hg => by
          have := hmem g (Finset.mem_filter.1 hg).1
          rcases List.mem_cons.1 this with h' | h'
          · exact absurd h' (hne g hg)
          · exact h')
        (fun g hg => (isConflict_step_iff (ξ c) (Finset.mem_filter.1 hg).2).2
          (hconf g (Finset.mem_filter.1 hg).1))
        (fun g hg g' hg' hgg' => hdisj g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1 hgg')
      have hsplit : M'.card + (M.filter fun g =>
          ¬ Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))).card = M.card :=
        Finset.card_filter_add_card_filter_not _
      have hrest : (M.filter fun g =>
          ¬ Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))).card ≤ 2 := by
        have hsub : (M.filter fun g =>
            ¬ Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))) ⊆
            (M.filter fun g => e.1.1 ∈ ({g.1.1, g.1.2} : Finset (Fin n))) ∪
              (M.filter fun g => e.1.2 ∈ ({g.1.1, g.1.2} : Finset (Fin n))) := by
          intro g hg
          rw [Finset.mem_filter] at hg
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rw [Finset.not_disjoint_iff] at hg
          obtain ⟨x, hx1, hx2⟩ := hg.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact Or.inl ⟨hg.1, hx1⟩
          · exact Or.inr ⟨hg.1, hx1⟩
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ 1 + 1 := add_le_add (card_filter_mem_le_one hdisj _) (card_filter_mem_le_one hdisj _)
      omega
    · have he : e ∉ M := fun he => h (hconf e he)
      exact ih A c M (fun g hg => by
          rcases List.mem_cons.1 (hmem g hg) with h' | h'
          · exact absurd (h' ▸ hg) he
          · exact h')
        hconf hdisj

end StrongDesign.Thm3b
