import Designs.KCopies.Averages.DisjointGates
import Misc.Designs.Sharpenings.GridWeakThird.Defs

/-!
# Words of brickwork: light cones, layers and reversal

* `procK_cone_split`: the gates that touch the cone of a set `U` can be put at the end of the word.
* `coneIn_coneOut`: two sets with disjoint cones can be treated one after the other.
* `cone_mono`, `cone_eq_biUnion`, `cone_cone_split`, `cone_coneOut_subset`: how cones depend on the set and on the word.
* `cone_flatten_subset`, `exists_layers_coneOut`: layers of the grid.
* `chanList_slab_reverse`, `wt_slab_reverse`: a number of periods read backwards is brickwork with the order `revOrder`.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)
open BlockEquilibration (Crosses pullback relabel)
open StrongDesign.WeakRelativeLower (gateAct schedAct)

variable {n q L D : ℕ}

/-! ## The equations for a gate at the head -/

private theorem coneIn_pos {e : Edge n} {c : List (Edge n)} {U : Finset (Fin n)} (h : e.1.1 ∈ U ∨ e.1.2 ∈ U) :
    coneIn (e :: c) U = e :: coneIn c (lcStep e U) := by
  rw [coneIn, ite_eq_left h]

private theorem coneIn_neg {e : Edge n} {c : List (Edge n)} {U : Finset (Fin n)} (h : ¬(e.1.1 ∈ U ∨ e.1.2 ∈ U)) :
    coneIn (e :: c) U = coneIn c U := by
  rw [coneIn, ite_eq_right h]

private theorem coneOut_pos {e : Edge n} {c : List (Edge n)} {U : Finset (Fin n)} (h : e.1.1 ∈ U ∨ e.1.2 ∈ U) :
    coneOut (e :: c) U = coneOut c (lcStep e U) := by
  rw [coneOut, ite_eq_left h]

private theorem coneOut_neg {e : Edge n} {c : List (Edge n)} {U : Finset (Fin n)} (h : ¬(e.1.1 ∈ U ∨ e.1.2 ∈ U)) :
    coneOut (e :: c) U = e :: coneOut c U := by
  rw [coneOut, ite_eq_right h]

private theorem cone_nil (A : Finset (Fin n)) : cone [] A = A := rfl

private theorem subset_lcStep (e : Edge n) (A : Finset (Fin n)) : A ⊆ lcStep e A := fun _ h =>
  mem_lcStep.2 (Or.inl h)

private theorem fst_mem_lcStep {e : Edge n} {U : Finset (Fin n)} (h : e.1.1 ∈ U ∨ e.1.2 ∈ U) : e.1.1 ∈ lcStep e U :=
  mem_lcStep.2 (Or.inr ⟨h, Or.inl rfl⟩)

private theorem snd_mem_lcStep {e : Edge n} {U : Finset (Fin n)} (h : e.1.1 ∈ U ∨ e.1.2 ∈ U) : e.1.2 ∈ lcStep e U :=
  mem_lcStep.2 (Or.inr ⟨h, Or.inr rfl⟩)

/-! ## Light cones -/

theorem cone_mono (c : List (Edge n)) {A B : Finset (Fin n)} (h : A ⊆ B) : cone c A ⊆ cone c B := by
  induction c generalizing A B with
  | nil => exact h
  | cons e c ih => exact ih (lcStep_mono e h)

private theorem mem_cone_iff (c : List (Edge n)) (A : Finset (Fin n)) (x : Fin n) :
    x ∈ cone c A ↔ ∃ a ∈ A, x ∈ cone c {a} := by
  induction c generalizing A x with
  | nil =>
    simp only [cone_nil, Finset.mem_singleton]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨a, ha, hx⟩ => by rw [hx]; exact ha⟩
  | cons e c ih =>
    simp only [GridWeak.cone_cons]
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := (ih _ _).1 hx
      rcases mem_lcStep.1 hb with hb | ⟨h | h, hb⟩
      · exact ⟨b, hb, (ih _ _).2 ⟨b, subset_lcStep e _ (Finset.mem_singleton_self b), hxb⟩⟩
      · exact ⟨_, h, (ih _ _).2 ⟨b, mem_lcStep.2 (Or.inr ⟨Or.inl (Finset.mem_singleton_self _), hb⟩), hxb⟩⟩
      · exact ⟨_, h, (ih _ _).2 ⟨b, mem_lcStep.2 (Or.inr ⟨Or.inr (Finset.mem_singleton_self _), hb⟩), hxb⟩⟩
    · rintro ⟨a, ha, hx⟩
      exact cone_mono c (lcStep_mono e (Finset.singleton_subset_iff.2 ha)) hx

/-- The cone of a set is the union of the cones of its sites. -/
theorem cone_eq_biUnion (c : List (Edge n)) (A : Finset (Fin n)) : cone c A = A.biUnion fun x => cone c {x} := by
  ext x
  rw [Finset.mem_biUnion]
  exact mem_cone_iff c A x

theorem mem_of_mem_coneIn {c : List (Edge n)} {U : Finset (Fin n)} {e : Edge n} (h : e ∈ coneIn c U) : e ∈ c := by
  induction c generalizing U with
  | nil => exact h
  | cons f c ih =>
    by_cases hf : f.1.1 ∈ U ∨ f.1.2 ∈ U
    · rw [coneIn_pos hf] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · rw [coneIn_neg hf] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem mem_of_mem_coneOut {c : List (Edge n)} {U : Finset (Fin n)} {e : Edge n} (h : e ∈ coneOut c U) :
    e ∈ c := by
  induction c generalizing U with
  | nil => exact h
  | cons f c ih =>
    by_cases hf : f.1.1 ∈ U ∨ f.1.2 ∈ U
    · rw [coneOut_pos hf] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [coneOut_neg hf] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- The gates of `coneOut c U` have no end in `U`. -/
private theorem notMem_of_mem_coneOut {c : List (Edge n)} {U : Finset (Fin n)} {e : Edge n} (h : e ∈ coneOut c U) :
    e.1.1 ∉ U ∧ e.1.2 ∉ U := by
  induction c generalizing U with
  | nil => exact absurd h List.not_mem_nil
  | cons f c ih =>
    by_cases hf : f.1.1 ∈ U ∨ f.1.2 ∈ U
    · rw [coneOut_pos hf] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨fun h' => h1 (subset_lcStep f U h'), fun h' => h2 (subset_lcStep f U h')⟩
    · rw [coneOut_neg hf] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact not_or.1 hf
      · exact ih h

private theorem ne_of_mem_notMem {U : Finset (Fin n)} {a b : Fin n} (ha : a ∈ U) (hb : b ∉ U) : a ≠ b := fun h =>
  hb (by rw [← h]; exact ha)

/-- A gate that touches `U` is disjoint from the gates that do not touch the cone after it. -/
private theorem gateDisjoint_of_mem_coneOut {e : Edge n} {c : List (Edge n)} {U : Finset (Fin n)}
    (he : e.1.1 ∈ U ∨ e.1.2 ∈ U) {f : Edge n} (hf : f ∈ coneOut c (lcStep e U)) : GateDisjoint e f := by
  obtain ⟨h1, h2⟩ := notMem_of_mem_coneOut hf
  exact ⟨ne_of_mem_notMem (fst_mem_lcStep he) h1, ne_of_mem_notMem (fst_mem_lcStep he) h2,
    ne_of_mem_notMem (snd_mem_lcStep he) h1, ne_of_mem_notMem (snd_mem_lcStep he) h2⟩

/-- The gates of `coneIn c U` are inside the cone. -/
theorem coneIn_subset_cone {c : List (Edge n)} {U : Finset (Fin n)} {e : Edge n} (h : e ∈ coneIn c U) :
    e.1.1 ∈ cone c U ∧ e.1.2 ∈ cone c U := by
  induction c generalizing U with
  | nil => exact absurd h List.not_mem_nil
  | cons f c ih =>
    rw [GridWeak.cone_cons]
    by_cases hf : f.1.1 ∈ U ∨ f.1.2 ∈ U
    · rw [coneIn_pos hf] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact ⟨GridWeak.subset_cone c _ (fst_mem_lcStep hf), GridWeak.subset_cone c _ (snd_mem_lcStep hf)⟩
      · exact ih h
    · rw [coneIn_neg hf] at h
      rw [lcStep_neg hf]
      exact ih h

theorem cone_coneIn (c : List (Edge n)) (U : Finset (Fin n)) : cone (coneIn c U) U = cone c U := by
  induction c generalizing U with
  | nil => rfl
  | cons e c ih =>
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · rw [coneIn_pos hf, GridWeak.cone_cons, GridWeak.cone_cons]
      exact ih _
    · rw [coneIn_neg hf, GridWeak.cone_cons, lcStep_neg hf]
      exact ih _

theorem coneIn_append (c c' : List (Edge n)) (U : Finset (Fin n)) :
    coneIn (c ++ c') U = coneIn c U ++ coneIn c' (cone c U) := by
  induction c generalizing U with
  | nil => rfl
  | cons e c ih =>
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · rw [List.cons_append, coneIn_pos hf, coneIn_pos hf, ih, GridWeak.cone_cons, List.cons_append]
    · rw [List.cons_append, coneIn_neg hf, coneIn_neg hf, ih, GridWeak.cone_cons, lcStep_neg hf]

private theorem coneOut_append (c c' : List (Edge n)) (U : Finset (Fin n)) :
    coneOut (c ++ c') U = coneOut c U ++ coneOut c' (cone c U) := by
  induction c generalizing U with
  | nil => rfl
  | cons e c ih =>
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · rw [List.cons_append, coneOut_pos hf, coneOut_pos hf, ih, GridWeak.cone_cons]
    · rw [List.cons_append, coneOut_neg hf, coneOut_neg hf, ih, GridWeak.cone_cons, lcStep_neg hf, List.cons_append]

/-- **The gates in the cone of `U` act last.** A gate that does not touch the cone at its time is disjoint from all gates
of the cone before it. -/
theorem chanList_cone_split (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (c : List (Edge n)) (U : Finset (Fin n)) :
    chanList (q := q) t 0 α c = chanList t 0 α (coneOut c U ++ coneIn c U) := by
  induction c generalizing U with
  | nil => rfl
  | cons e c ih =>
    apply LinearMap.ext
    intro X
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · have hb : ∀ f ∈ coneOut c (lcStep e U), ¬ Touches e f := fun f h =>
        not_touches_iff.2 (gateDisjoint_of_mem_coneOut hf h)
      rw [coneIn_pos hf, coneOut_pos hf, chanList_cons, ih (lcStep e U), chanList_append, chanList_append, chanList_cons,
        gateCE_comm_chanList t 0 α hb]
    · rw [coneIn_neg hf, coneOut_neg hf, List.cons_append, chanList_cons, chanList_cons, ← ih U]

theorem procK_cone_split (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l c : List (Edge n)) (U : Finset (Fin n))
    (P : List (Finset (Fin n))) : procK t α Y (l ++ c) P = procK t α Y ((l ++ coneOut c U) ++ coneIn c U) P := by
  unfold procK
  rw [chanList_append, chanList_append, chanList_append, chanList_cone_split t α c U, chanList_append]

private theorem mem_lcStep_of_disjoint {e f : Edge n} (h : GateDisjoint e f) (A : Finset (Fin n)) :
    (f.1.1 ∈ lcStep e A ↔ f.1.1 ∈ A) ∧ (f.1.2 ∈ lcStep e A ↔ f.1.2 ∈ A) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨fun hx => ?_, fun hx => subset_lcStep e A hx⟩, ⟨fun hx => ?_, fun hx => subset_lcStep e A hx⟩⟩
  · rcases mem_lcStep.1 hx with hx | ⟨-, hx | hx⟩
    · exact hx
    · exact absurd hx.symm h1
    · exact absurd hx.symm h3
  · rcases mem_lcStep.1 hx with hx | ⟨-, hx | hx⟩
    · exact hx
    · exact absurd hx.symm h2
    · exact absurd hx.symm h4

private theorem gateDisjoint_symm {e f : Edge n} (h : GateDisjoint e f) : GateDisjoint f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

private theorem lcStep_comm {e f : Edge n} (h : GateDisjoint e f) (A : Finset (Fin n)) :
    lcStep f (lcStep e A) = lcStep e (lcStep f A) := by
  obtain ⟨h1, h2⟩ := mem_lcStep_of_disjoint h A
  obtain ⟨h3, h4⟩ := mem_lcStep_of_disjoint (gateDisjoint_symm h) A
  ext x
  rw [mem_lcStep (e := f) (T := lcStep e A), mem_lcStep (e := e) (T := lcStep f A), h1, h2, h3, h4,
    mem_lcStep (e := e) (T := A), mem_lcStep (e := f) (T := A)]
  exact or_right_comm

private theorem cone_lcStep_comm {e : Edge n} {b : List (Edge n)} (h : ∀ f ∈ b, GateDisjoint e f)
    (A : Finset (Fin n)) : cone b (lcStep e A) = lcStep e (cone b A) := by
  induction b generalizing A with
  | nil => rfl
  | cons f b ih =>
    rw [GridWeak.cone_cons, GridWeak.cone_cons, lcStep_comm (h f List.mem_cons_self)]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _

/-- The reordered word has the same cones. -/
theorem cone_cone_split (c : List (Edge n)) (U A : Finset (Fin n)) : cone (coneOut c U ++ coneIn c U) A = cone c A := by
  induction c generalizing U A with
  | nil => rfl
  | cons e c ih =>
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · have h1 : cone (coneOut c (lcStep e U)) (lcStep e A) = lcStep e (cone (coneOut c (lcStep e U)) A) :=
        cone_lcStep_comm (fun f h => gateDisjoint_of_mem_coneOut hf h) A
      rw [coneIn_pos hf, coneOut_pos hf, GridWeak.cone_append, GridWeak.cone_cons, GridWeak.cone_cons, ← h1,
        ← GridWeak.cone_append]
      exact ih _ _
    · rw [coneIn_neg hf, coneOut_neg hf, List.cons_append, GridWeak.cone_cons, GridWeak.cone_cons]
      exact ih _ _

/-- Fewer gates have a smaller cone. -/
theorem cone_coneOut_subset (c : List (Edge n)) (U A : Finset (Fin n)) : cone (coneOut c U) A ⊆ cone c A := by
  induction c generalizing U A with
  | nil => exact Finset.Subset.refl _
  | cons e c ih =>
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · rw [coneOut_pos hf, GridWeak.cone_cons]
      exact (ih _ A).trans (cone_mono c (subset_lcStep e A))
    · rw [coneOut_neg hf, GridWeak.cone_cons, GridWeak.cone_cons]
      exact ih _ _

/-- If the cones of `U` and `U'` are disjoint, then removing the gates of the first does not change the second. -/
theorem coneIn_coneOut {c : List (Edge n)} {U U' : Finset (Fin n)} (h : Disjoint (cone c U) (cone c U')) :
    coneIn (coneOut c U) U' = coneIn c U' ∧ cone (coneOut c U) U' = cone c U' := by
  induction c generalizing U U' with
  | nil => exact ⟨rfl, rfl⟩
  | cons e c ih =>
    have key : ∀ V : Finset (Fin n), (e.1.1 ∈ V ∨ e.1.2 ∈ V) → e.1.1 ∈ cone (e :: c) V := fun V hV => by
      rw [GridWeak.cone_cons]
      exact GridWeak.subset_cone c _ (fst_mem_lcStep hV)
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · have hf' : ¬(e.1.1 ∈ U' ∨ e.1.2 ∈ U') := fun h' => Finset.disjoint_left.1 h (key U hf) (key U' h')
      rw [GridWeak.cone_cons, GridWeak.cone_cons, lcStep_neg hf'] at h
      rw [coneOut_pos hf, coneIn_neg hf', GridWeak.cone_cons, lcStep_neg hf']
      exact ih h
    · rw [GridWeak.cone_cons, GridWeak.cone_cons, lcStep_neg hf] at h
      obtain ⟨h1, h2⟩ := ih h
      rw [coneOut_neg hf]
      by_cases hf' : e.1.1 ∈ U' ∨ e.1.2 ∈ U'
      · refine ⟨?_, ?_⟩
        · rw [coneIn_pos hf', coneIn_pos hf', h1]
        · rw [GridWeak.cone_cons, GridWeak.cone_cons, h2]
      · rw [lcStep_neg hf'] at h1 h2
        refine ⟨?_, ?_⟩
        · rw [coneIn_neg hf', coneIn_neg hf', h1]
        · rw [GridWeak.cone_cons, GridWeak.cone_cons, lcStep_neg hf', h2]

private theorem mem_pullback (A : Finset (Fin n)) (u v x : Fin n) :
    x ∈ pullback A u v ↔ (if x = u then v else x) ∈ A := by
  simp [pullback, relabel, Function.update_apply]

private theorem pullback_fst_subset (e : Edge n) (A : Finset (Fin n)) : pullback A e.1.1 e.1.2 ⊆ lcStep e A := by
  intro x hx
  rw [mem_pullback] at hx
  by_cases hxe : x = e.1.1
  · rw [ite_eq_left hxe] at hx
    exact mem_lcStep.2 (Or.inr ⟨Or.inr hx, Or.inl hxe⟩)
  · rw [ite_eq_right hxe] at hx
    exact subset_lcStep e A hx

private theorem pullback_snd_subset (e : Edge n) (A : Finset (Fin n)) : pullback A e.1.2 e.1.1 ⊆ lcStep e A := by
  intro x hx
  rw [mem_pullback] at hx
  by_cases hxe : x = e.1.2
  · rw [ite_eq_left hxe] at hx
    exact mem_lcStep.2 (Or.inr ⟨Or.inl hx, Or.inr hxe⟩)
  · rw [ite_eq_right hxe] at hx
    exact subset_lcStep e A hx

private theorem pullback_of_notMem {A : Finset (Fin n)} {u v : Fin n} (hu : u ∉ A) (hv : v ∉ A) :
    pullback A u v = A := by
  ext x
  rw [mem_pullback]
  by_cases hx : x = u
  · rw [ite_eq_left hx, hx]
    exact iff_of_false hv hu
  · rw [ite_eq_right hx]

/-- A gate with no end in `A` does nothing. -/
private theorem gateAct_of_notMem (r : ℝ) {e : Edge n} {A : Finset (Fin n)} (h1 : e.1.1 ∉ A) (h2 : e.1.2 ∉ A)
    (F : Finset (Fin n) → ℝ) : gateAct r e F A = F A := by
  have hc : ¬ Crosses A (e.1.1, e.1.2) := fun h => h (iff_of_false h1 h2)
  unfold gateAct
  rw [ite_eq_right hc, pullback_of_notMem h1 h2, pullback_of_notMem h2 h1]
  ring

/-- The weight of a set `A ⊆ U` depends only on the gates in the cone of `U`. -/
theorem wt_coneIn (r : ℝ) (c : List (Edge n)) {U A : Finset (Fin n)} (hA : A ⊆ U) :
    wt r (coneIn c U) A = wt r c A := by
  induction c generalizing U A with
  | nil => rfl
  | cons e c ih =>
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · have h1 : wt r (coneIn c (lcStep e U)) (pullback A e.1.1 e.1.2) = wt r c (pullback A e.1.1 e.1.2) :=
        ih ((pullback_fst_subset e A).trans (lcStep_mono e hA))
      have h2 : wt r (coneIn c (lcStep e U)) (pullback A e.1.2 e.1.1) = wt r c (pullback A e.1.2 e.1.1) :=
        ih ((pullback_snd_subset e A).trans (lcStep_mono e hA))
      rw [coneIn_pos hf, GridWeak.wt_cons, GridWeak.wt_cons]
      unfold gateAct
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := not_or.1 hf
      rw [coneIn_neg hf, GridWeak.wt_cons, gateAct_of_notMem r (fun h => h1 (hA h)) fun h => h2 (hA h)]
      exact ih hA

private theorem wt_append_congr (r : ℝ) (c : List (Edge n)) {w w' : List (Edge n)} {A : Finset (Fin n)}
    (h : ∀ B ⊆ cone c A, wt r w B = wt r w' B) : wt r (c ++ w) A = wt r (c ++ w') A := by
  induction c generalizing A with
  | nil => exact h A (Finset.Subset.refl A)
  | cons e c ih =>
    rw [GridWeak.cone_cons] at h
    have h1 : wt r (c ++ w) (pullback A e.1.1 e.1.2) = wt r (c ++ w') (pullback A e.1.1 e.1.2) :=
      ih fun B hB => h B (hB.trans (cone_mono c (pullback_fst_subset e A)))
    have h2 : wt r (c ++ w) (pullback A e.1.2 e.1.1) = wt r (c ++ w') (pullback A e.1.2 e.1.1) :=
      ih fun B hB => h B (hB.trans (cone_mono c (pullback_snd_subset e A)))
    rw [List.cons_append, List.cons_append, GridWeak.wt_cons, GridWeak.wt_cons]
    unfold gateAct
    rw [h1, h2]

private theorem cone_reverse_cons (e : Edge n) (c : List (Edge n)) (A : Finset (Fin n)) :
    cone (e :: c).reverse A = lcStep e (cone c.reverse A) := by
  rw [List.reverse_cons, GridWeak.cone_append, GridWeak.cone_cons, cone_nil]

private theorem wt_coneIn_reverse_append (r : ℝ) (c w : List (Edge n)) {U A : Finset (Fin n)}
    (hA : cone c.reverse A ⊆ U) : wt r ((coneIn c U).reverse ++ w) A = wt r (c.reverse ++ w) A := by
  induction c generalizing w U with
  | nil => rfl
  | cons e c ih =>
    rw [cone_reverse_cons] at hA
    have h2 : cone c.reverse A ⊆ U := (subset_lcStep e _).trans hA
    have e1 : (e :: c).reverse ++ w = c.reverse ++ (e :: w) := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [e1]
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · have e2 : (coneIn (e :: c) U).reverse ++ w = (coneIn c (lcStep e U)).reverse ++ (e :: w) := by
        rw [coneIn_pos hf, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [e2]
      exact ih (e :: w) (h2.trans (subset_lcStep e U))
    · obtain ⟨h3, h4⟩ := not_or.1 hf
      rw [coneIn_neg hf, ih w h2]
      refine wt_append_congr r c.reverse fun B hB => ?_
      rw [GridWeak.wt_cons, gateAct_of_notMem r (fun h => h3 (h2 (hB h))) fun h => h4 (h2 (hB h))]

private theorem cone_coneIn_reverse_subset (c : List (Edge n)) (U A : Finset (Fin n)) :
    cone (coneIn c U).reverse A ⊆ cone c.reverse A := by
  induction c generalizing U with
  | nil => exact Finset.Subset.refl _
  | cons e c ih =>
    rw [cone_reverse_cons e c A]
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · rw [coneIn_pos hf, cone_reverse_cons]
      exact lcStep_mono e (ih _)
    · rw [coneIn_neg hf]
      exact (ih U).trans (subset_lcStep e _)

/-- The same for the reversed word, if the cone of `A` along it stays in `U`. -/
theorem wt_coneIn_reverse (r : ℝ) (c : List (Edge n)) {U A : Finset (Fin n)} (hA : cone c.reverse A ⊆ U) :
    wt r (coneIn c U).reverse A = wt r c.reverse A ∧ cone (coneIn c U).reverse A ⊆ cone c.reverse A := by
  refine ⟨?_, cone_coneIn_reverse_subset c U A⟩
  have h := wt_coneIn_reverse_append r c [] hA
  rwa [List.append_nil, List.append_nil] at h

/-- The weight of two words, one after the other. -/
theorem wt_append_le {r : ℝ} (hr : 1 < r) (c c' : List (Edge n)) {A : Finset (Fin n)} {b : ℝ}
    (h : ∀ B ⊆ cone c A, wt r c' B ≤ b) : wt r (c ++ c') A ≤ wt r c A * b := by
  induction c generalizing A with
  | nil =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have h1 : wt r ([] ++ c') ∅ = wt r ([] : List (Edge n)) ∅ * b := by
        rw [GridWeak.wt_empty, GridWeak.wt_empty, zero_mul]
      exact h1.le
    · have h1 : wt r ([] : List (Edge n)) A = 1 := ite_eq_right hA.ne_empty
      rw [List.nil_append, h1, one_mul]
      exact h A (Finset.Subset.refl A)
  | cons e c ih =>
    rw [GridWeak.cone_cons] at h
    have h1 : wt r (c ++ c') (pullback A e.1.1 e.1.2) ≤ wt r c (pullback A e.1.1 e.1.2) * b :=
      ih fun B hB => h B (hB.trans (cone_mono c (pullback_fst_subset e A)))
    have h2 : wt r (c ++ c') (pullback A e.1.2 e.1.1) ≤ wt r c (pullback A e.1.2 e.1.1) * b :=
      ih fun B hB => h B (hB.trans (cone_mono c (pullback_snd_subset e A)))
    have hc : 0 ≤ if Crosses A (e.1.1, e.1.2) then eta r else 1 := by
      split_ifs
      exacts [(zero_lt_eta hr).le, zero_le_one]
    rw [List.cons_append, GridWeak.wt_cons, GridWeak.wt_cons]
    unfold gateAct
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    linarith only [h1, h2]

/-! ## Layers -/

theorem mem_thick {S : Finset (Fin (L ^ D))} {ρ : ℕ} {x : Fin (L ^ D)} : x ∈ thick S ρ ↔ ∃ z ∈ S, x ∈ box z ρ := by
  simp [thick]

theorem subset_thick (S : Finset (Fin (L ^ D))) (ρ : ℕ) : S ⊆ thick S ρ :=
  fun x hx => mem_thick.2 ⟨x, hx, GridWeak.mem_box.2 fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩

theorem thick_mono {S T : Finset (Fin (L ^ D))} {ρ ρ' : ℕ} (h : S ⊆ T) (hρ : ρ ≤ ρ') : thick S ρ ⊆ thick T ρ' := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_thick.1 hx
  exact mem_thick.2 ⟨z, h hz, GridWeak.box_mono z hρ hxz⟩

theorem thick_thick_subset (S : Finset (Fin (L ^ D))) (a b : ℕ) : thick (thick S a) b ⊆ thick S (a + b) := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_thick.1 hx
  obtain ⟨y, hy, hzy⟩ := mem_thick.1 hz
  refine mem_thick.2 ⟨y, hy, GridWeak.mem_box.2 fun i => ?_⟩
  have h1 := GridWeak.mem_box.1 hxz i
  have h2 := GridWeak.mem_box.1 hzy i
  omega

theorem card_thick_le (S : Finset (Fin (L ^ D))) (ρ : ℕ) : (thick S ρ).card ≤ (2 * ρ + 1) ^ D * S.card := by
  unfold thick
  refine (Finset.card_biUnion_le_card_mul S (fun z => box z ρ) ((2 * ρ + 1) ^ D)
    fun z _ => GridWeak.card_box_le z ρ).trans (le_of_eq ?_)
  exact Nat.mul_comm _ _

theorem isLayer_brickLayer (j : Fin D) (p : Fin 2) : IsLayer (brickLayer L D j p) :=
  ⟨GridDBrick.brickLayer_pairwise j p, fun _ he => GridDBrick.gridDAdj_of_mem_brickLayer he⟩

private theorem cone_layer_subset {c : List (Edge (L ^ D))} (hc : IsLayer c) (S : Finset (Fin (L ^ D))) (ρ : ℕ) :
    cone c (thick S ρ) ⊆ thick S (ρ + 1) := by
  intro x hx
  rcases GridWeak.mem_cone_layer hc.1 hx with h | ⟨e, he, ⟨h, hxe⟩ | ⟨h, hxe⟩⟩
  · exact thick_mono (Finset.Subset.refl S) (Nat.le_succ ρ) h
  · obtain ⟨z, hz, hez⟩ := mem_thick.1 h
    rw [hxe]
    exact mem_thick.2 ⟨z, hz, GridWeak.mem_box_of_adj (hc.2 e he) hez⟩
  · obtain ⟨z, hz, hez⟩ := mem_thick.1 h
    rw [hxe]
    exact mem_thick.2 ⟨z, hz, GridWeak.mem_box_of_adj (GridD.gridDAdj_symm (hc.2 e he)) hez⟩

private theorem cone_flatten_aux (S : Finset (Fin (L ^ D))) : ∀ Cs : List (List (Edge (L ^ D))),
    (∀ c ∈ Cs, IsLayer c) → ∀ ρ : ℕ, cone Cs.flatten (thick S ρ) ⊆ thick S (ρ + Cs.length)
  | [], _, _ => by
    intro x hx
    simpa [cone_nil] using hx
  | c :: Cs, hC, ρ => by
    rw [List.flatten_cons, GridWeak.cone_append, List.length_cons,
      show ρ + (Cs.length + 1) = ρ + 1 + Cs.length by omega]
    exact (cone_mono _ (cone_layer_subset (hC c List.mem_cons_self) S ρ)).trans
      (cone_flatten_aux S Cs (fun c' h => hC c' (List.mem_cons_of_mem _ h)) (ρ + 1))

/-- `s` layers extend a set at most by the distance `s`. -/
theorem cone_flatten_subset {Cs : List (List (Edge (L ^ D)))} (hC : ∀ c ∈ Cs, IsLayer c)
    (S : Finset (Fin (L ^ D))) (ρ : ℕ) : cone Cs.flatten (thick S ρ) ⊆ thick S (ρ + Cs.length) := by
  exact cone_flatten_aux S Cs hC ρ

theorem exists_layers_slab (σ : ℕ → Fin D × Fin 2) (a s : ℕ) :
    ∃ Cs : List (List (Edge (L ^ D))), slab L D σ a s = Cs.flatten ∧ Cs.length = s ∧ ∀ c ∈ Cs, IsLayer c :=
  ⟨(List.range' a s).map fun t => brickLayer L D (σ t).1 (σ t).2, by rw [slab, List.flatMap_def], by simp, by
    intro c hc
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
    exact isLayer_brickLayer _ _⟩

private theorem pairwise_coneOut : ∀ (c : List (Edge n)) (U : Finset (Fin n)), c.Pairwise GateDisjoint →
    (coneOut c U).Pairwise GateDisjoint
  | [], _, _ => List.Pairwise.nil
  | e :: c, U, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases hf : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · rw [coneOut_pos hf]
      exact pairwise_coneOut c _ h2
    · rw [coneOut_neg hf]
      exact List.pairwise_cons.2 ⟨fun f hf' => h1 f (mem_of_mem_coneOut hf'), pairwise_coneOut c _ h2⟩

private theorem exists_layers_coneOut_aux : ∀ (Cs : List (List (Edge (L ^ D)))) (U : Finset (Fin (L ^ D))),
    (∀ c ∈ Cs, IsLayer c) → ∃ Cs' : List (List (Edge (L ^ D))),
      coneOut Cs.flatten U = Cs'.flatten ∧ Cs'.length = Cs.length ∧ ∀ c ∈ Cs', IsLayer c
  | [], _, _ => ⟨[], rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | c :: Cs, U, hC => by
    obtain ⟨Cs', h1, h2, h3⟩ :=
      exists_layers_coneOut_aux Cs (cone c U) fun c' h => hC c' (List.mem_cons_of_mem _ h)
    have hc := hC c List.mem_cons_self
    refine ⟨coneOut c U :: Cs', ?_, ?_, fun c' hc' => ?_⟩
    · rw [List.flatten_cons, List.flatten_cons, coneOut_append, h1]
    · rw [List.length_cons, List.length_cons, h2]
    · rcases List.mem_cons.1 hc' with h | h
      · rw [h]
        exact ⟨pairwise_coneOut c U hc.1, fun e he => hc.2 e (mem_of_mem_coneOut he)⟩
      · exact h3 c' h

/-- Layers without the gates of a cone are layers. -/
theorem exists_layers_coneOut {Cs : List (List (Edge (L ^ D)))} (hC : ∀ c ∈ Cs, IsLayer c)
    (U : Finset (Fin (L ^ D))) : ∃ Cs' : List (List (Edge (L ^ D))),
      coneOut Cs.flatten U = Cs'.flatten ∧ Cs'.length = Cs.length ∧ ∀ c ∈ Cs', IsLayer c := by
  exact exists_layers_coneOut_aux Cs U hC

/-! ## Periods -/

private theorem slab_split (σ : ℕ → Fin D × Fin 2) (a m k : ℕ) :
    slab L D σ a (m + k) = slab L D σ a m ++ slab L D σ (a + m) k := by
  unfold slab
  rw [← List.range'_append_1, List.flatMap_append]

/-- The last layer. -/
private theorem slab_last (σ : ℕ → Fin D × Fin 2) (a m : ℕ) :
    slab L D σ a (m + 1) = slab L D σ a m ++ brickLayer L D (σ (a + m)).1 (σ (a + m)).2 := by
  unfold slab
  rw [List.range'_1_concat, List.flatMap_append, List.flatMap_singleton]

/-- The first layer. -/
private theorem slab_first (σ : ℕ → Fin D × Fin 2) (a m : ℕ) :
    slab L D σ a (m + 1) = brickLayer L D (σ a).1 (σ a).2 ++ slab L D σ (a + 1) m := by
  unfold slab
  rw [List.range'_succ, List.flatMap_cons]

private theorem slab_congr {σ σ' : ℕ → Fin D × Fin 2} {a a' m : ℕ} (h : ∀ k < m, σ (a + k) = σ' (a' + k)) :
    slab L D σ a m = slab L D σ' a' m := by
  induction m with
  | zero =>
    unfold slab
    rw [List.range'_zero, List.range'_zero, List.flatMap_nil, List.flatMap_nil]
  | succ m ih =>
    rw [slab_last σ a m, slab_last σ' a' m, ih fun k hk => h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)]

theorem slab_zero_add (σ : ℕ → Fin D × Fin 2) (a b : ℕ) :
    slab L D σ 0 (2 * D * (a + b)) = slab L D σ 0 (2 * D * a) ++ slab L D σ (2 * D * a) (2 * D * b) := by
  rw [Nat.mul_add, slab_split, Nat.zero_add]

/-- `T` layers are `a` periods and a rest. -/
theorem brickwork_eq_slab_append (σ : ℕ → Fin D × Fin 2) {T b : ℕ} (h : b ≤ T) :
    brickwork L D T σ = slab L D σ 0 b ++ slab L D σ b (T - b) := by
  have h1 : brickwork L D T σ = slab L D σ 0 T := by
    unfold brickwork slab
    rw [List.range_eq_range']
  have h2 := slab_split (L := L) σ 0 b (T - b)
  rw [Nat.add_sub_cancel' h, Nat.zero_add] at h2
  rw [h1, h2]

/-- The order has period `2 D`. -/
theorem slab_period {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (a s : ℕ) :
    slab L D σ (2 * D * a) s = slab L D σ 0 s := by
  refine slab_congr fun k _ => ?_
  rw [Nat.zero_add, Nat.add_comm (2 * D * a) k, GridDBrick.order_periodic hσ]

/-- Every site has a neighbour. -/
private theorem exists_adj (hD : 1 ≤ D) (hL : 2 ≤ L) (x : Fin (L ^ D)) : ∃ y, gridDAdj L D x y := by
  obtain ⟨j⟩ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hx := GridWeak.dg_lt x j
  by_cases h : dg x j + 1 < L
  · have h1 : dg x j + 1 = dg (GridWeak.st x j (dg x j + 1)) j := (GridWeak.dg_st_self x j h).symm
    exact ⟨GridWeak.st x j (dg x j + 1), j, fun i hi => (GridWeak.dg_st_ne x hi _).symm, Or.inl h1⟩
  · have h1 : dg (GridWeak.st x j (dg x j - 1)) j + 1 = dg x j := by
      rw [GridWeak.dg_st_self x j (by omega : dg x j - 1 < L)]
      omega
    exact ⟨GridWeak.st x j (dg x j - 1), j, fun i hi => (GridWeak.dg_st_ne x hi _).symm, Or.inr h1⟩

theorem slab_touches (hD : 1 ≤ D) (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {a : ℕ} (ha : 1 ≤ a)
    (x : Fin (L ^ D)) : ∃ e ∈ slab L D σ 0 (2 * D * a), e.1.1 = x ∨ e.1.2 = x := by
  obtain ⟨y, hy⟩ := exists_adj hD hL x
  obtain ⟨e, he, hs⟩ := (GridDBrick.isGridDWindow_period hσ 0).2 x y hy
  have he' : e ∈ slab L D σ (2 * D * 0) (2 * D) := he
  rw [Nat.mul_zero] at he'
  have h1 := slab_zero_add (L := L) σ 1 (a - 1)
  rw [Nat.add_sub_cancel' ha, Nat.mul_one] at h1
  refine ⟨e, ?_, ?_⟩
  · rw [h1]
    exact List.mem_append_left _ he'
  · rcases GridWeak.ends_of_edgeSym hs with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2

/-- Every edge of the grid occurs in a period. -/
theorem exists_mem_period {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (a : ℕ) {x y : Fin (L ^ D)}
    (h : gridDAdj L D x y) : ∃ e ∈ slab L D σ (2 * D * a) (2 * D), edgeSym e = s(x, y) := by
  exact (GridDBrick.isGridDWindow_period hσ a).2 x y h

theorem isBrickOrder_revOrder {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) : IsBrickOrder D (revOrder D σ) := by
  have hD : 0 < D := Fin.pos (σ 0).1
  refine ⟨fun t => ?_, fun a => ?_⟩
  · unfold revOrder
    rw [Nat.add_mod_right]
  · obtain ⟨t, ht, h⟩ := hσ.2 a
    refine ⟨2 * D - 1 - t, by omega, ?_⟩
    unfold revOrder
    rw [Nat.mod_eq_of_lt (by omega : 2 * D - 1 - t < 2 * D), show 2 * D - 1 - (2 * D - 1 - t) = t by omega]
    exact h

theorem revOrder_pair (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (s : ℕ) :
    (revOrder D σ (2 * s + 1)).1 = (revOrder D σ (2 * s)).1 := by
  have hr := Nat.mod_lt s hD
  have h0 : (2 * s) % (2 * D) = 2 * (s % D) := Nat.mul_mod_mul_left 2 s D
  have h1 : (2 * s + 1) % (2 * D) = 2 * (s % D) + 1 := by
    rw [Nat.add_mod, h0, Nat.mod_eq_of_lt (by omega : 1 < 2 * D), Nat.mod_eq_of_lt (by omega)]
  unfold revOrder
  rw [h0, h1, show 2 * D - 1 - (2 * (s % D) + 1) = 2 * (D - 1 - s % D) by omega,
    show 2 * D - 1 - 2 * (s % D) = 2 * (D - 1 - s % D) + 1 by omega]
  exact (hpair _).symm

/-- The layers of a whole number of periods, read backwards. -/
private theorem order_reverse {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {P t : ℕ} (ht : t < 2 * D * P) :
    σ (2 * D * P - 1 - t) = revOrder D σ t := by
  have hD : 0 < 2 * D := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at ht
    exact Nat.not_lt_zero _ ht
  have hr := Nat.mod_lt t hD
  have hk : t / (2 * D) < P := Nat.div_lt_of_lt_mul ht
  have hsum : 2 * D * P - 1 - t = (2 * D - 1 - t % (2 * D)) + 2 * D * (P - 1 - t / (2 * D)) := by
    have h1 := Nat.div_add_mod t (2 * D)
    have h2 : 2 * D * P = 2 * D * (P - 1 - t / (2 * D)) + 2 * D * (t / (2 * D)) + 2 * D := by
      conv_lhs => rw [show P = (P - 1 - t / (2 * D)) + t / (2 * D) + 1 by omega]
      ring
    omega
  rw [hsum, GridDBrick.order_periodic hσ]
  rfl

/-- A relation between words that is compatible with layers holds for a reversed slab and the slab with the layers in
reversed order. -/
private theorem slab_reverse_rel {R : List (Edge (L ^ D)) → List (Edge (L ^ D)) → Prop} (h0 : R [] [])
    (h1 : ∀ c l l' : List (Edge (L ^ D)), c.Pairwise GateDisjoint → R l l' → R (c.reverse ++ l) (c ++ l'))
    (σ τ : ℕ → Fin D × Fin 2) (a : ℕ) : ∀ N b : ℕ, (∀ t < N, τ (b + t) = σ (a + (N - 1 - t))) →
      R (slab L D σ a N).reverse (slab L D τ b N)
  | 0, _, _ => by simpa [slab] using h0
  | N + 1, b, h => by
    have h2 : τ b = σ (a + N) := by simpa using h 0 (Nat.succ_pos N)
    have h3 := slab_reverse_rel h0 h1 σ τ a N (b + 1) fun t ht => by
      have h4 := h (t + 1) (Nat.succ_lt_succ ht)
      rwa [show b + (t + 1) = b + 1 + t by omega, show N + 1 - 1 - (t + 1) = N - 1 - t by omega] at h4
    rw [slab_last σ a N, slab_first τ b N, List.reverse_append, h2]
    exact h1 _ _ _ (GridDBrick.brickLayer_pairwise _ _) h3

private theorem revOrder_eq {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (a : ℕ) {b t : ℕ} (ht : t < 2 * D * b) :
    revOrder D σ (0 + t) = σ (2 * D * a + (2 * D * b - 1 - t)) := by
  rw [Nat.zero_add, Nat.add_comm (2 * D * a) (2 * D * b - 1 - t), GridDBrick.order_periodic hσ]
  exact (order_reverse hσ ht).symm

theorem chanList_slab_reverse (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (a b : ℕ) : chanList (q := q) t 0 α (slab L D σ (2 * D * a) (2 * D * b)).reverse =
      chanList t 0 α (slab L D (revOrder D σ) 0 (2 * D * b)) := by
  refine slab_reverse_rel (R := fun l l' => chanList (q := q) t 0 α l = chanList (q := q) t 0 α l') rfl
    (fun c l l' hc hl => ?_) σ (revOrder D σ) (2 * D * a) (2 * D * b) 0 fun _ ht => revOrder_eq hσ a ht
  have hl' : chanList (q := q) t 0 α l = chanList (q := q) t 0 α l' := hl
  have hr : chanList (q := q) t 0 α c = chanList (q := q) t 0 α c.reverse :=
    BrickWalls.chanList_perm (List.reverse_perm c).symm (hc.imp fun h => not_touches_iff.2 h)
  change chanList (q := q) t 0 α (c.reverse ++ l) = chanList (q := q) t 0 α (c ++ l')
  apply LinearMap.ext
  intro X
  rw [chanList_append, chanList_append, hr, hl']

/-- Disjoint gates commute. -/
private theorem gateAct_comm (r : ℝ) {e e' : Edge n} (h : GateDisjoint e e') (F : Finset (Fin n) → ℝ) :
    gateAct r e (gateAct r e' F) = gateAct r e' (gateAct r e F) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : ∀ (A : Finset (Fin n)) (a b u v : Fin n), a ≠ u → b ≠ u →
      (Crosses (pullback A u v) (a, b) ↔ Crosses A (a, b)) := fun A a b u v ha hb => by
    simp only [Crosses, mem_pullback, ite_eq_right ha, ite_eq_right hb]
  have hp : ∀ (A : Finset (Fin n)) (a b u v : Fin n), a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      pullback (pullback A a b) u v = pullback (pullback A u v) a b := fun A a b u v hau hav hbu hbv => by
    ext x
    simp only [mem_pullback]
    refine iff_of_eq (congrArg (· ∈ A) ?_)
    by_cases hxa : x = a
    · have hxu : x ≠ u := hxa ▸ hau
      simp only [ite_eq_right hxu, ite_eq_left hxa, ite_eq_right hbu]
    · by_cases hxu : x = u
      · simp only [ite_eq_left hxu, ite_eq_right hxa, ite_eq_right hav.symm]
      · simp only [ite_eq_right hxu, ite_eq_right hxa]
  funext A
  unfold gateAct
  simp only [hc A _ _ _ _ h1 h3, hc A _ _ _ _ h2 h4, hc A _ _ _ _ h1.symm h2.symm, hc A _ _ _ _ h3.symm h4.symm]
  rw [hp A _ _ _ _ h1 h2 h3 h4, hp A _ _ _ _ h2 h1 h4 h3, hp A _ _ _ _ h3 h4 h1 h2,
    hp A _ _ _ _ h4 h3 h2 h1]
  ring

/-- A layer of disjoint gates acts in the same way in either order. -/
private theorem schedAct_reverse (r : ℝ) {G : List (Edge n)} (hG : G.Pairwise GateDisjoint)
    (F : Finset (Fin n) → ℝ) : schedAct r G.reverse F = schedAct r G F := by
  refine (List.reverse_perm G).foldr_eq' (fun e he e' he' z => ?_) F
  rcases eq_or_ne e e' with h | h
  · rw [h]
  · have hsym : Std.Symm (GateDisjoint (n := n)) := ⟨fun _ _ d => gateDisjoint_symm d⟩
    exact gateAct_comm r (hG.forall (List.mem_reverse.1 he') (List.mem_reverse.1 he) h.symm) z

private theorem wt_append (r : ℝ) (G H : List (Edge n)) : wt r (G ++ H) = schedAct r G (wt r H) := by
  unfold wt
  exact List.foldr_append

theorem wt_slab_reverse {r : ℝ} (_hr : 1 < r) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (a b : ℕ)
    (A : Finset (Fin (L ^ D))) : wt r (slab L D σ (2 * D * a) (2 * D * b)).reverse A =
      wt r (slab L D (revOrder D σ) 0 (2 * D * b)) A := by
  have h : wt r (slab L D σ (2 * D * a) (2 * D * b)).reverse = wt r (slab L D (revOrder D σ) 0 (2 * D * b)) := by
    refine slab_reverse_rel (R := fun l l' => wt r l = wt r l') rfl (fun c l l' hc hl => ?_) σ (revOrder D σ)
      (2 * D * a) (2 * D * b) 0 fun _ ht => revOrder_eq hσ a ht
    have hl' : wt r l = wt r l' := hl
    change wt r (c.reverse ++ l) = wt r (c ++ l')
    rw [wt_append, wt_append, hl', schedAct_reverse r hc]
  exact congrFun h A

end StrongKDesign.GridK

end
