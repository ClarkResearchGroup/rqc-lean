import StrongDesign.BlockFreeStatement
import StrongDesign.Wall

/-!
# Elementary facts about `crossTime`

`crossTime S s` is the least `ℓ` such that every `ℓ` consecutive gates of `S` cross every set `A` with
`s ≤ |A| ≤ n − s`.

## Main results

* `crossTime_mem`, `crossTime_le_succ`, `crossTime_anti`, `crossTime_pos`, `crossTime_rev`: it is attained, at most
  `L + 1`, nonincreasing in `s`, at least `1` for `2 s ≤ n`, and unchanged by reversing the schedule.
* `isWindow_of_conflicts`: a gate list that crosses every non-absorbed set is a window.
* `hasWindows_chunks`: if every `m` consecutive gates form a window, `⌊L/m⌋` windows fit into `S`.
-/

open Finset StrongDesign.Coins StrongDesign.Thm3b

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The set of `ℓ` whose infimum is `crossTime S s`. -/
def crossSet {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : Set ℕ :=
  {ℓ | ∀ t : ℕ, t + ℓ ≤ L → ∀ A : Finset (Fin n), s ≤ A.card → A.card ≤ n - s →
    ∃ i : Fin L, t ≤ i.1 ∧ i.1 < t + ℓ ∧ IsConflict A (S i)}

theorem crossTime_eq {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : crossTime S s = sInf (crossSet S s) := rfl

theorem succ_mem_crossSet {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : L + 1 ∈ crossSet S s := by
  intro t ht
  exact absurd ht (by omega)

theorem crossTime_mem {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : crossTime S s ∈ crossSet S s :=
  Nat.sInf_mem ⟨L + 1, succ_mem_crossSet S s⟩

theorem crossTime_le_succ {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : crossTime S s ≤ L + 1 :=
  Nat.sInf_le (succ_mem_crossSet S s)

theorem crossSet_mono {L : ℕ} (S : Fin L → Edge n) {s s' : ℕ} (h : s ≤ s') :
    crossSet S s ⊆ crossSet S s' := by
  intro ℓ hℓ t ht A h1 h2
  exact hℓ t ht A (by omega) (by omega)

theorem crossTime_anti {L : ℕ} (S : Fin L → Edge n) {s s' : ℕ} (h : s ≤ s') : crossTime S s' ≤ crossTime S s :=
  Nat.sInf_le (crossSet_mono S h (crossTime_mem S s))

theorem crossTime_pos {L : ℕ} (S : Fin L → Edge n) {s : ℕ} (hs : 2 * s ≤ n) : 1 ≤ crossTime S s := by
  by_contra h
  have h0 : crossTime S s = 0 := by omega
  have hm := crossTime_mem S s
  rw [h0] at hm
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := s)
    (by simp; omega)
  obtain ⟨i, h1, h2, -⟩ := hm 0 (by omega) A (by omega) (by omega)
  omega

theorem crossSet_rev {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : crossSet S s ⊆ crossSet (rev S) s := by
  intro ℓ hℓ t ht A h1 h2
  obtain ⟨i, hi1, hi2, hc⟩ := hℓ (L - t - ℓ) (by omega) A h1 h2
  refine ⟨Fin.rev i, ?_, ?_, ?_⟩
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; omega
  · simpa [rev] using hc

theorem rev_rev {L : ℕ} (S : Fin L → Edge n) : rev (rev S) = S := by
  funext i; simp [rev]

theorem crossTime_rev {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : crossTime (rev S) s = crossTime S s := by
  have h1 := crossSet_rev S s
  have h2 := crossSet_rev (rev S) s
  rw [rev_rev] at h2
  rw [crossTime_eq, crossTime_eq, Set.Subset.antisymm h1 h2]

theorem crossSum_rev {L : ℕ} (S : Fin L → Edge n) : crossSum (rev S) = crossSum S := by
  unfold crossSum
  simp only [crossTime_rev]

/-- A gate list that crosses every non-absorbed set is a window. -/
theorem isWindow_of_conflicts {B : List (Edge n)} (hn : 1 ≤ n)
    (h : ∀ A : Finset (Fin n), ¬ Absorbed A → ∃ e ∈ B, IsConflict A e) : IsWindow B := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun x y => ?_, inferInstance⟩
  by_contra hxy
  set A : Finset (Fin n) := Finset.univ.filter fun z => (gateGraph B).Reachable x z with hA
  have hxA : x ∈ A := by simp [hA]
  have hyA : y ∉ A := by simpa [hA] using hxy
  have hna : ¬ Absorbed A := by
    rintro (h0 | h0)
    · rw [h0] at hxA; simp at hxA
    · rw [h0] at hyA; simp at hyA
  obtain ⟨e, he, hc⟩ := h A hna
  have hadj : (gateGraph B).Adj e.1.1 e.1.2 := by
    unfold gateGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨e, he, rfl⟩, e.2⟩
  have hreach : ∀ z, z ∈ A ↔ (gateGraph B).Reachable x z := by intro z; simp [hA]
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 ((hreach _).2 (((hreach _).1 h1).trans hadj.reachable))
  · exact h1 ((hreach _).2 (((hreach _).1 h2).trans hadj.symm.reachable))

theorem mem_chunk {L : ℕ} (S : Fin L → Edge n) (t m : ℕ) (i : Fin L) (h1 : t ≤ i.1) (h2 : i.1 < t + m) :
    S i ∈ ((List.ofFn S).drop t).take m := by
  refine List.mem_iff_getElem.2 ⟨i.1 - t, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop, List.length_ofFn]; omega
  · simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    ext
    simp only
    omega

theorem hw_chunks {α : Type*} {P : List α → Prop} (m : ℕ) :
    ∀ (R : ℕ) (l : List α), (∀ t, t + m ≤ l.length → P ((l.drop t).take m)) → R * m ≤ l.length →
      Grid.HW l R P
  | 0, l, _, _ => ⟨fun _ => l, Fin.elim0, fun k => k.elim0, by simp⟩
  | R + 1, l, h, hl => by
    have hm : m ≤ l.length := by
      have : (R + 1) * m = R * m + m := by ring
      omega
    refine Grid.HW_succ.2 ⟨[], l.take m, l.drop m, by simp, ?_, hw_chunks m R (l.drop m) ?_ ?_⟩
    · simpa using h 0 (by omega)
    · intro t ht
      have := h (m + t) (by simp at ht; omega)
      simpa [List.drop_drop] using this
    · have : (R + 1) * m = R * m + m := by ring
      simp only [List.length_drop]; omega

/-- If every `m` consecutive gates of `S` form a window, `S` has `⌊L/m⌋` windows. -/
theorem hasWindows_chunks {L : ℕ} (S : Fin L → Edge n) (m : ℕ)
    (h : ∀ t, t + m ≤ L → IsWindow (((List.ofFn S).drop t).take m)) : HasWindows S (L / m) IsWindow := by
  have := hw_chunks (P := IsWindow) m (L / m) (List.ofFn S)
    (by intro t ht; exact h t (by simpa using ht)) (by simpa using Nat.div_mul_le_self L m)
  exact this

/-- Every `crossTime S 1` consecutive gates form a window. -/
theorem isWindow_chunk {L : ℕ} (S : Fin L → Edge n) (hn : 2 ≤ n) {t : ℕ} (ht : t + crossTime S 1 ≤ L) :
    IsWindow (((List.ofFn S).drop t).take (crossTime S 1)) := by
  refine isWindow_of_conflicts (by omega) fun A hA => ?_
  have := not_absorbed_card hA
  obtain ⟨i, h1, h2, hc⟩ := crossTime_mem S 1 t ht A this.1 (by omega)
  exact ⟨S i, mem_chunk S t _ i h1 h2, hc⟩

end StrongDesign
