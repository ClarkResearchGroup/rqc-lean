import RqcLean.Channel.TwirlCommute
import Designs.KCopies.Averages.Circuit
import Designs.Model.MiddleStatement
import Designs.KCopies.Averages.Region

/-!
# Gates and region twirls on disjoint sites commute; parallel rounds

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. Gates on disjoint sites commute, so the gate twirls of non-touching
edges commute and gate lists on disjoint site sets can be interleaved.

## Main results

* `embedGate_comm`: embedded gates on non-touching edges commute as matrices.
* `gateCE_comm`: the twirls `gateCE e` and `gateCE f` commute when `¬ Touches e f`.
* `embedRegion_comm_of_disjoint`, **`regionCE_comm_of_disjoint`**: unitaries on disjoint regions commute, and so do
  the region twirls.
* `chanList_append_comm`: `chanList (a ++ b) = chanList (b ++ a)` when no edge of `a` touches an edge of `b`.
* `chanList_parallel`: for blocks `i ∈ I` (no repeats) with round lists `R i` of common length `s` and pairwise
  non-touching blocks, running the rounds in parallel (round by round, all blocks) has the same channel as running
  the blocks one after the other.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

theorem Touches.symm' {e f : Edge n} (h : Touches e f) : Touches f e := by
  unfold Touches at *
  rcases h with h | h | h | h <;> simp [h]

theorem touches_comm (e f : Edge n) : Touches e f ↔ Touches f e := ⟨Touches.symm', Touches.symm'⟩

theorem not_touches_iff {e f : Edge n} :
    ¬ Touches e f ↔ e.1.1 ≠ f.1.1 ∧ e.1.1 ≠ f.1.2 ∧ e.1.2 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 := by
  unfold Touches; simp only [not_or]

/-- The product of two embedded gates on disjoint edges, as one matrix. -/
theorem embedGate_mul_embedGate {e f : Edge n} (h : ¬ Touches e f)
    (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    (embedGate e A * embedGate f B) x y =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k then
        A (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) * B (x f.1.1, x f.1.2) (y f.1.1, y f.1.2) else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := not_touches_iff.1 h
  rw [Matrix.mul_apply]
  simp only [embedGate_apply, ite_mul, zero_mul]
  rw [sum_agree_off x]
  simp only [upd_fst, upd_snd]
  have hc : ∀ a : Fin q × Fin q, (∀ k, k ≠ f.1.1 → k ≠ f.1.2 → upd e x a k = y k) ↔
      (a = (y e.1.1, y e.1.2) ∧ ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k) := by
    intro a
    constructor
    · intro hh
      refine ⟨?_, fun k hk1 hk2 hk3 hk4 => ?_⟩
      · have a1 := hh e.1.1 h1 h2
        have a2 := hh e.1.2 h3 h4
        simp only [upd_fst, upd_snd] at a1 a2
        exact Prod.ext a1 a2
      · have := hh k hk3 hk4
        rwa [upd_off x a hk1 hk2] at this
    · rintro ⟨rfl, hh⟩ k hk3 hk4
      by_cases hk1 : k = e.1.1
      · subst hk1; simp
      by_cases hk2 : k = e.1.2
      · subst hk2; simp
      rw [upd_off x _ hk1 hk2]
      exact hh k hk1 hk2 hk3 hk4
  have hB : ∀ a : Fin q × Fin q, (upd e x a f.1.1, upd e x a f.1.2) = (x f.1.1, x f.1.2) := by
    intro a
    rw [upd_off x a (Ne.symm h1) (Ne.symm h3), upd_off x a (Ne.symm h2) (Ne.symm h4)]
  simp only [hB]
  simp only [hc]
  by_cases hC : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k
  · simp only [ne_eq] at hC ⊢
    simp only [eq_true hC, and_true, ite_true]
    rw [Finset.sum_eq_single (y e.1.1, y e.1.2)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · simp only [ne_eq] at hC ⊢
    simp [hC]

theorem embedGate_comm {e f : Edge n} (h : ¬ Touches e f)
    (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e A * embedGate f B = embedGate f B * embedGate e A := by
  ext x y
  rw [embedGate_mul_embedGate h, embedGate_mul_embedGate (fun h' => h h'.symm')]
  have : (∀ k, k ≠ f.1.1 → k ≠ f.1.2 → k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) ↔
      (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k) :=
    ⟨fun H k a b c d => H k c d a b, fun H k a b c d => H k c d a b⟩
  simp only [this, mul_comm]

section CE

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Gate twirls on non-touching edges commute. -/
theorem gateCE_comm {e f : Edge n} (h : ¬ Touches e f)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (gateCE p p' α f X) = gateCE p p' α f (gateCE p p' α e X) := by
  unfold gateCE
  refine Rqc.groupTwirl_comm_of_commute _ _ ?_ X
  intro u v
  show parRep p p' (embedGate e _) ⊗ₖ (1 : Matrix α α ℂ) * (parRep p p' (embedGate f _) ⊗ₖ (1 : Matrix α α ℂ)) = _
  show _ = parRep p p' (embedGate f _) ⊗ₖ (1 : Matrix α α ℂ) * (parRep p p' (embedGate e _) ⊗ₖ (1 : Matrix α α ℂ))
  rw [← parRep_kron_one_mul, ← parRep_kron_one_mul, embedGate_comm h]

theorem gateCE_comm_chanList {e : Edge n} {b : List (Edge n)} (h : ∀ f ∈ b, ¬ Touches e f)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α b (gateCE p p' α e X) = gateCE p p' α e (chanList p p' α b X) := by
  induction b generalizing X with
  | nil => rfl
  | cons f b ih =>
    rw [chanList_cons, chanList_cons, ← gateCE_comm p p' α (h f (List.mem_cons_self ..)),
      ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]

/-- Gate lists on pairwise non-touching edges commute. -/
theorem chanList_append_comm {a b : List (Edge n)} (h : ∀ e ∈ a, ∀ f ∈ b, ¬ Touches e f) :
    chanList (q := q) p p' α (a ++ b) = chanList (q := q) p p' α (b ++ a) := by
  induction a with
  | nil => simp
  | cons e a ih =>
    apply LinearMap.ext
    intro X
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have hb : ∀ f ∈ b, ¬ Touches e f := h e (List.mem_cons_self ..)
    calc chanList p p' α (e :: a ++ b) X = chanList p p' α (a ++ b) (gateCE p p' α e X) := rfl
      _ = chanList p p' α (b ++ a) (gateCE p p' α e X) := by rw [ih']
      _ = chanList p p' α a (chanList p p' α b (gateCE p p' α e X)) := by rw [chanList_append]
      _ = chanList p p' α a (gateCE p p' α e (chanList p p' α b X)) := by
          rw [gateCE_comm_chanList p p' α hb]
      _ = chanList p p' α (b ++ e :: a) X := by
          rw [chanList_append]; rfl

theorem chanList_congr_append {a a' : List (Edge n)}
    (h : chanList (q := q) p p' α a = chanList (q := q) p p' α a') (b c : List (Edge n)) :
    chanList (q := q) p p' α (b ++ a ++ c) = chanList (q := q) p p' α (b ++ a' ++ c) := by
  apply LinearMap.ext
  intro X
  rw [chanList_append, chanList_append, List.append_assoc, chanList_append, chanList_append, h]

/-- Interleaving round by round two families of lists `A j`, `B j` (all of `A` commuting with all of `B`)
gives the same channel as running all of `A` and then all of `B`. -/
theorem chanList_flatMap_append (A B : ℕ → List (Edge n)) (h : ∀ j j', ∀ e ∈ A j, ∀ f ∈ B j', ¬ Touches e f)
    (s : ℕ) :
    chanList (q := q) p p' α ((List.range s).flatMap fun j => A j ++ B j) =
      chanList (q := q) p p' α ((List.range s).flatMap A ++ (List.range s).flatMap B) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc : chanList (q := q) p p' α ((List.range s).flatMap B ++ A s) =
        chanList (q := q) p p' α (A s ++ (List.range s).flatMap B) := by
      apply chanList_append_comm
      intro e he f hf
      obtain ⟨j', _, hj'⟩ := List.mem_flatMap.1 he
      exact h s j' f hf e hj' |> fun h' => fun ht => h' ht.symm'
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e1 := chanList_congr_append p p' α ih [] (A s ++ B s)
    have e2 := chanList_congr_append p p' α hc ((List.range s).flatMap A) (B s)
    simp only [List.nil_append] at e1
    rw [e1, ← List.append_assoc, ← List.append_assoc]
    simpa [List.append_assoc] using e2

theorem flatten_eq_flatMap_range (L : List (List (Edge n))) :
    (List.range L.length).flatMap (fun j => L.getD j []) = L.flatten := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simpa using ih

/-- **Parallel rounds**. Blocks `i ∈ I` (no repeats) have round lists `R i`, all of length `s`, and edges of different
blocks never touch. Running round `j` of all blocks, for `j = 0, …, s − 1`, has the same channel as running the blocks
one after the other. -/
theorem chanList_parallel {ι : Type*} (I : List ι) (hI : I.Nodup) (R : ι → List (List (Edge n))) (s : ℕ)
    (hlen : ∀ i ∈ I, (R i).length = s)
    (hdisj : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → ∀ e ∈ (R i).flatten, ∀ f ∈ (R i').flatten, ¬ Touches e f) :
    chanList (q := q) p p' α ((List.range s).flatMap fun j => I.flatMap fun i => (R i).getD j []) =
      chanList (q := q) p p' α (I.flatMap fun i => (R i).flatten) := by
  induction I with
  | nil =>
    have : (List.range s).flatMap (fun _ => ([] : List (Edge n))) = [] := by simp
    simp [this]
  | cons i I ih =>
    have hnd := List.nodup_cons.1 hI
    have hlen' : ∀ i' ∈ I, (R i').length = s := fun i' hi' => hlen i' (List.mem_cons_of_mem _ hi')
    have hdisj' : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → ∀ e ∈ (R i).flatten, ∀ f ∈ (R i').flatten, ¬ Touches e f :=
      fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have ih' := ih hnd.2 hlen' hdisj'
    have hmem : ∀ i' j, ∀ e ∈ (R i').getD j [], e ∈ (R i').flatten := by
      intro i' j e he
      by_cases hj : j < (R i').length
      · rw [List.getD_eq_getElem _ _ hj] at he
        exact List.mem_flatten.2 ⟨_, List.getElem_mem hj, he⟩
      · rw [List.getD_eq_default _ _ (not_lt.1 hj)] at he
        simp at he
    have key := chanList_flatMap_append (q := q) p p' α (fun j => (R i).getD j [])
      (fun j => I.flatMap fun i' => (R i').getD j []) (by
        intro j j' e he f hf
        obtain ⟨i', hi', hf'⟩ := List.mem_flatMap.1 hf
        exact hdisj i (List.mem_cons_self ..) i' (List.mem_cons_of_mem _ hi')
          (fun h => hnd.1 (h ▸ hi')) e (hmem i j e he) f (hmem i' j' f hf')) s
    simp only [List.flatMap_cons]
    have hl : (List.range s).flatMap (fun j => (R i).getD j []) = (R i).flatten := by
      rw [← hlen i (List.mem_cons_self ..)]; exact flatten_eq_flatMap_range _
    rw [key, hl]
    apply LinearMap.ext
    intro X
    rw [chanList_append, chanList_append, ← ih']

end CE

/-! ## Twirls on disjoint regions commute -/

section Regions

theorem embedRegion_mul_apply_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) (v : Matrix (↥T → Fin q) (↥T → Fin q) ℂ) (x y : Reg n q) :
    (embedRegion S u * embedRegion T v) x y = if AgreeOff (S ∪ T) x y then
      u (restrictB S x) (restrictB S y) * v (restrictB T x) (restrictB T y) else 0 := by
  set z₀ := extendB S x (restrictB S y) with hz₀
  have hz₀S : ∀ k, k ∈ S → z₀ k = y k := fun k hk => by simp [hz₀, extendB, hk, restrictB]
  have hz₀S' : ∀ k, k ∉ S → z₀ k = x k := fun k hk => by simp [hz₀, extendB, hk]
  rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
  · simp only [embedRegion, Matrix.of_apply]
    have hA : AgreeOff S x z₀ := agreeOff_extendB S x _
    have hB : AgreeOff T z₀ y ↔ AgreeOff (S ∪ T) x y := by
      constructor
      · intro h k hk
        rw [Finset.mem_union, not_or] at hk
        rw [← hz₀S' k hk.1]
        exact h k hk.2
      · intro h k hk
        by_cases hkS : k ∈ S
        · exact hz₀S k hkS
        · rw [hz₀S' k hkS]
          exact h k (by rw [Finset.mem_union, not_or]; exact ⟨hkS, hk⟩)
    have hrS : restrictB S z₀ = restrictB S y := restrictB_extendB S x _
    have hrT : restrictB T z₀ = restrictB T x := funext fun k =>
      hz₀S' k (Finset.disjoint_right.1 hST k.2)
    rw [ite_eq_left hA, hrS, hrT]
    by_cases h : AgreeOff (S ∪ T) x y
    · rw [ite_eq_left (hB.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hB.1 h')), ite_eq_right h, mul_zero]
  · intro z _ hz
    simp only [embedRegion, Matrix.of_apply]
    by_cases h1 : AgreeOff S x z
    · by_cases h2 : AgreeOff T z y
      · exfalso
        refine hz (funext fun k => ?_)
        by_cases hk : k ∈ S
        · rw [hz₀S k hk]; exact h2 k (Finset.disjoint_left.1 hST hk)
        · rw [hz₀S' k hk]; exact (h1 k hk).symm
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unitaries on disjoint regions commute. -/
theorem embedRegion_comm_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) (v : Matrix (↥T → Fin q) (↥T → Fin q) ℂ) :
    embedRegion S u * embedRegion T v = embedRegion T v * embedRegion S u := by
  ext x y
  rw [embedRegion_mul_apply_of_disjoint hST, embedRegion_mul_apply_of_disjoint hST.symm, Finset.union_comm,
    mul_comm]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem coe_parRepA_comp_regionRep (S : Finset (Fin n)) (u : UG (↥S → Fin q)) :
    ((parRepA (n := n) p p' α).comp (regionRep S) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedRegion S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
  rfl

/-- **Twirls on disjoint regions commute.** -/
theorem regionCE_comm_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T) :
    regionCE (q := q) p p' α S ∘ₗ regionCE p p' α T = regionCE p p' α T ∘ₗ regionCE p p' α S := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, regionCE, regionCE]
  refine Rqc.groupTwirl_comm_of_commute _ _ (fun u v => ?_) X
  rw [coe_parRepA_comp_regionRep, coe_parRepA_comp_regionRep, ← parRep_kron_one_mul, ← parRep_kron_one_mul,
    embedRegion_comm_of_disjoint hST]

end Regions

end StrongKDesign
