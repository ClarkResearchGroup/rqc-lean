import Designs.Model.MiddleStatement
import Designs.TwoCopies.ConflictCounts.WallCostStatement

/-!
# Wall cost from a crossing matching

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. If a gate list `B` contains `r` pairwise non-touching gates that are all
conflicts at `A` (exactly one endpoint in `A`), then every path of the voter model through `B`, and through the
reversed list, meets at least `r / 2` conflicts. A conflict gate changes the membership of two sites only, and each of
these sites lies in at most one gate of a matching; so one conflict removes at most two gates from the set of gates
that are still conflicts.

## Main results

* `card_touching_matching_le`: a gate touches at most two members of a pairwise non-touching set.
* `card_le_two_minConf`: `|M| ≤ 2 · minConf B V` for such a set `M` of conflicts at `V` among the gates of `B`.
* `card_le_two_wallCost`: `|M| ≤ 2 · wallCost B A` (`card_le_three_wallCost`: the weaker `|M| ≤ 3 · wallCost B A`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- A gate touches at most two members of a pairwise non-touching set. -/
theorem card_touching_matching_le (M : Finset (Edge n))
    (hM : ∀ f ∈ M, ∀ f' ∈ M, f ≠ f' → ¬ Touches f f') (e : Edge n) :
    (M.filter fun f => Touches e f).card ≤ 2 := by
  have hae : e.1.1 ≠ e.1.2 := e.2
  refine le_trans (Finset.card_le_card_of_injOn
    (fun f => if (e.1.1 = f.1.1 ∨ e.1.1 = f.1.2) then e.1.1 else e.1.2)
    (t := ({e.1.1, e.1.2} : Finset (Fin n))) ?_ ?_) Finset.card_le_two
  · intro f _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp
  · intro f hf f' hf' hff
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hf hf'
    by_contra hne
    apply hM f hf.1 f' hf'.1 hne
    have key : ∃ x, (x = f.1.1 ∨ x = f.1.2) ∧ (x = f'.1.1 ∨ x = f'.1.2) := by
      by_cases hc : (e.1.1 = f.1.1 ∨ e.1.1 = f.1.2)
      · have hc' : (e.1.1 = f'.1.1 ∨ e.1.1 = f'.1.2) := by
          by_contra hc'
          simp only [hc, hc', ↓reduceIte] at hff
          exact hae hff
        exact ⟨e.1.1, hc, hc'⟩
      · have hc' : ¬ (e.1.1 = f'.1.1 ∨ e.1.1 = f'.1.2) := by
          intro hc'
          simp only [hc, hc', ↓reduceIte] at hff
          exact hae hff.symm
        have h1 := hf.2
        have h2 := hf'.2
        unfold Touches at h1 h2
        exact ⟨e.1.2, by tauto, by tauto⟩
    obtain ⟨x, h1, h2⟩ := key
    unfold Touches
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp [h2]

theorem isConflict_congr {V V' : Finset (Fin n)} {e f : Edge n} (h : ¬ Touches e f)
    (hV : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ V' ↔ x ∈ V)) : IsConflict V' f ↔ IsConflict V f := by
  unfold Touches at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold IsConflict
  rw [hV f.1.1 (Ne.symm h1) (Ne.symm h3), hV f.1.2 (Ne.symm h2) (Ne.symm h4)]

theorem touches_self (e : Edge n) : Touches e e := Or.inl rfl

/-- If `M` is a set of pairwise non-touching gates of `B`, all conflicts at `V`, then every path of the voter model
through `B` from `V` meets at least `|M| / 2` conflicts. -/
theorem card_le_two_minConf : ∀ (B : List (Edge n)) (V : Finset (Fin n)) (M : Finset (Edge n)),
    (∀ f ∈ M, f ∈ B) → (∀ f ∈ M, IsConflict V f) → (∀ f ∈ M, ∀ f' ∈ M, f ≠ f' → ¬ Touches f f') →
    M.card ≤ 2 * minConf B V
  | [], V, M, hB, _, _ => by
    have : M = ∅ := Finset.eq_empty_of_forall_notMem (fun f hf => by simpa using hB f hf)
    simp [this, minConf]
  | e :: B, V, M, hB, hC, hP => by
    by_cases he : IsConflict V e
    · simp only [minConf, he, ↓reduceIte]
      have hsplit := Finset.card_filter_add_card_filter_not (s := M) (fun f => Touches e f)
      have htouch := card_touching_matching_le M hP e
      have hrest : ∀ V' : Finset (Fin n), (∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ V' ↔ x ∈ V)) →
          (M.filter fun f => ¬ Touches e f).card ≤ 2 * minConf B V' := by
        intro V' hV'
        refine card_le_two_minConf B V' _ ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          rcases List.mem_cons.1 (hB f hf.1) with rfl | h
          · exact absurd (touches_self _) hf.2
          · exact h
        · intro f hf
          rw [Finset.mem_filter] at hf
          exact (isConflict_congr hf.2 hV').2 (hC f hf.1)
        · intro f hf f' hf' hne
          exact hP f (Finset.mem_filter.1 hf).1 f' (Finset.mem_filter.1 hf').1 hne
      have h1 := hrest (insert e.1.1 (insert e.1.2 V)) (by
        intro x hx1 hx2; simp [Finset.mem_insert, hx1, hx2])
      have h2 := hrest ((V.erase e.1.1).erase e.1.2) (by
        intro x hx1 hx2; simp [Finset.mem_erase, hx1, hx2])
      rcases min_choice (minConf B (insert e.1.1 (insert e.1.2 V))) (minConf B ((V.erase e.1.1).erase e.1.2))
        with h | h <;> rw [h] <;> omega
    · simp only [minConf, he, ↓reduceIte]
      refine card_le_two_minConf B V M ?_ hC hP
      intro f hf
      rcases List.mem_cons.1 (hB f hf) with rfl | h
      · exact absurd (hC f hf) he
      · exact h

/-- A matching of conflicts at `A` among the gates of `B` costs at least half its size in wall cost. -/
theorem card_le_two_wallCost (B : List (Edge n)) (A : Finset (Fin n)) (M : Finset (Edge n))
    (hB : ∀ f ∈ M, f ∈ B) (hC : ∀ f ∈ M, IsConflict A f)
    (hP : ∀ f ∈ M, ∀ f' ∈ M, f ≠ f' → ¬ Touches f f') : M.card ≤ 2 * wallCost B A := by
  have h1 := card_le_two_minConf B A M hB hC hP
  have h2 := card_le_two_minConf B.reverse A M (fun f hf => List.mem_reverse.2 (hB f hf)) hC hP
  unfold wallCost
  omega

theorem card_le_three_wallCost (B : List (Edge n)) (A : Finset (Fin n)) (M : Finset (Edge n))
    (hB : ∀ f ∈ M, f ∈ B) (hC : ∀ f ∈ M, IsConflict A f)
    (hP : ∀ f ∈ M, ∀ f' ∈ M, f ≠ f' → ¬ Touches f f') : M.card ≤ 3 * wallCost B A := by
  have := card_le_two_wallCost B A M hB hC hP
  omega

end StrongKDesign
