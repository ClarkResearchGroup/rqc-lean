import Designs.KCopies.Averages.GateRules
import Designs.Graphs.TiledSweeps
import Designs.KCopies.Step1EntropyGrows.SweepStates

/-!
# A gate list as a sequence of conditional expectations

The abstract sweep bounds of `Designs/KCopies/Step1EntropyGrows/Production.lean` are about a sequence `F_j` of
conditional expectations and the states `sweepState F ρ j` before each of them. Here `F_j` is the twirl of gate `j` of a
list `B`.

## Main definitions

* `gateSeq B`: the gate twirls of `B` as a sequence, the identity beyond the length of `B`.
* `winState Bs ρ₀ t`: the state after the first `t` of the windows `Bs 0, Bs 1, …`.

## Main results

* `isCondExp_gateSeq`; `sweepState_gateSeq`: `sweepState (gateSeq B) ρ |B| = chanList B ρ`; `sweepState_gateSeq_take`:
  the same for the first `i` gates.
* `card_later_sweepNonComm_le`, `card_earlier_sweepNonComm_le`: in a `g`-sweep each gate fails to commute with at most
  `g` later and at most `g` earlier gates.
* `winState_eq_chanList`: consecutive windows as one gate list (`winList`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The gate twirls of a list as a sequence -/

section Sweep

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The gate CEs of the edge list `B` as a sequence: `F_j = E_{B_j}` for `j < |B|`, the identity beyond. -/
def gateSeq (B : List (Edge n)) (j : ℕ) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  if h : j < B.length then gateCE p p' α B[j] else LinearMap.id

theorem gateSeq_of_lt {B : List (Edge n)} {j : ℕ} (h : j < B.length) :
    gateSeq (q := q) p p' α B j = gateCE p p' α B[j] := by
  simp only [gateSeq, h, ↓reduceDIte]

theorem gateSeq_cons_succ (e : Edge n) (B : List (Edge n)) :
    (fun j => gateSeq (q := q) p p' α (e :: B) (j + 1)) = gateSeq p p' α B := by
  funext j
  by_cases h : j < B.length
  · rw [gateSeq_of_lt p p' α (by simp; omega), gateSeq_of_lt p p' α h, List.getElem_cons_succ]
  · have h' : ¬j + 1 < (e :: B).length := by simp only [List.length_cons]; omega
    simp only [gateSeq, h, h', ↓reduceDIte]

theorem gateSeq_cons_zero (e : Edge n) (B : List (Edge n)) :
    gateSeq (q := q) p p' α (e :: B) 0 = gateCE p p' α e := by
  rw [gateSeq_of_lt p p' α (by simp), List.getElem_cons_zero]

theorem isCondExp_gateSeq (B : List (Edge n)) (j : ℕ) : Rqc.IsCondExp (gateSeq (q := q) p p' α B j) := by
  unfold gateSeq
  split_ifs
  · exact isCondExp_gateCE p p' α _
  · exact Rqc.isCondExp_linearMap_id

omit [Fintype α] [DecidableEq α] in
/-- Shifting a sweep by one step. -/
theorem sweepState_succ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℕ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (m : ℕ) :
    sweepState F ρ (m + 1) = sweepState (fun j => F (j + 1)) (F 0 ρ) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (F (m + 1)) ih

/-- The sweep of the gate CEs of `B` ends in `chanList B ρ`. -/
theorem sweepState_gateSeq (B : List (Edge n)) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sweepState (gateSeq p p' α B) ρ B.length = chanList p p' α B ρ := by
  induction B generalizing ρ with
  | nil => rfl
  | cons e B ih =>
    rw [List.length_cons, sweepState_succ_eq, gateSeq_cons_succ, gateSeq_cons_zero, ih, chanList_cons]

/-- Gate CEs at positions whose edges share no site commute. -/
theorem gateSeq_comm {B : List (Edge n)} {i j : ℕ} (hi : i < B.length) (hj : j < B.length)
    (hT : ¬Touches B[i] B[j]) :
    gateSeq (q := q) p p' α B i ∘ₗ gateSeq p p' α B j = gateSeq p p' α B j ∘ₗ gateSeq p p' α B i := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gateSeq_of_lt p p' α hi, gateSeq_of_lt p p' α hj]
  exact gateCE_comm_of_not_touches p p' α hT X

theorem touches_of_mem_sweepNonComm {B : List (Edge n)} {i j : ℕ} (hi : i < B.length)
    (hj : j ∈ sweepNonComm (gateSeq (q := q) p p' α B) B.length i) :
    ∃ hj' : j < B.length, Touches B[i] B[j] := by
  rw [mem_sweepNonComm] at hj
  refine ⟨hj.1, ?_⟩
  by_contra hT
  exact hj.2 (gateSeq_comm p p' α hi hj.1 hT)

/-- In a `g`-sweep, each gate CE fails to commute with at most `g` later ones. -/
theorem card_later_sweepNonComm_le {g : ℕ} {B : List (Edge n)} (hB : IsGSweep g B) {i : ℕ} (hi : i < B.length) :
    ((sweepNonComm (gateSeq (q := q) p p' α B) B.length i).filter (i < ·)).card ≤ g := by
  have hsub : (sweepNonComm (gateSeq (q := q) p p' α B) B.length i).filter (i < ·) ⊆
      (Finset.univ.filter fun j : Fin B.length =>
        (⟨i, hi⟩ : Fin B.length) < j ∧ Touches (B.get ⟨i, hi⟩) (B.get j)).map Fin.valEmbedding := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjB, hT⟩ := touches_of_mem_sweepNonComm p p' α hi hj.1
    refine Finset.mem_map.2 ⟨⟨j, hjB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 hj.2, ?_⟩, rfl⟩
    simpa only [List.get_eq_getElem] using hT
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_map]
  exact (hB.2 ⟨i, hi⟩).1

/-- In a `g`-sweep, each gate CE fails to commute with at most `g` earlier ones. -/
theorem card_earlier_sweepNonComm_le {g : ℕ} {B : List (Edge n)} (hB : IsGSweep g B) {j : ℕ}
    (hj : j < B.length) :
    ((sweepNonComm (gateSeq (q := q) p p' α B) B.length j).filter (· < j)).card ≤ g := by
  have hsub : (sweepNonComm (gateSeq (q := q) p p' α B) B.length j).filter (· < j) ⊆
      (Finset.univ.filter fun i : Fin B.length =>
        i < (⟨j, hj⟩ : Fin B.length) ∧ Touches (B.get ⟨j, hj⟩) (B.get i)).map Fin.valEmbedding := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiB, hT⟩ := touches_of_mem_sweepNonComm p p' α hj hi.1
    refine Finset.mem_map.2 ⟨⟨i, hiB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 hi.2, ?_⟩, rfl⟩
    simpa only [List.get_eq_getElem] using hT
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_map]
  exact (hB.2 ⟨j, hj⟩).2

end Sweep

section Prefix

variable {n q : ℕ}

/-- The state before gate `i` of the list `B` is the state after the first `i` gates. -/
theorem sweepState_gateSeq_take {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (B : List (Edge n))
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) {i : ℕ} (hi : i ≤ B.length) :
    sweepState (gateSeq p p' α B) ρ i = chanList p p' α (B.take i) ρ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < B.length := hi
    rw [List.take_succ_eq_append_getElem h, chanList_append, ← ih h.le]
    show gateSeq p p' α B i _ = _
    rw [gateSeq_of_lt p p' α h]
    rfl

end Prefix

/-! ## The states along consecutive windows -/

section States

variable {n : ℕ} {q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The state after `t` windows. -/
def winState (Bs : ℕ → List (Edge n)) (ρ₀ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ
  | 0 => ρ₀
  | t + 1 => chanList p p' α (Bs t) (winState Bs ρ₀ t)

end States

section Windows

variable {n q : ℕ}

theorem winState_eq_chanList {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (Bs : ℕ → List (Edge n))
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (t : ℕ) :
    winState p p' α Bs ρ t = chanList p p' α (winList Bs t) ρ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [winList, chanList_append, ← ih]; rfl

end Windows

end StrongKDesign

end
