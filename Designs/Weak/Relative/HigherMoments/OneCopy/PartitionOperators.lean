import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.Merging.Potential
import Designs.Weak.Relative.HigherMoments.OneCopy.RegionCasimir
import RqcLean.Matrix.Projections.WeightedChain

/-!
# Averages over the blocks of a partition, as operators

The averages over blocks and the projections to low degree act on the Hilbert space `OpSpace` of operators. This file
says which of them commute, and proves the merging inequality for one gate in the presence of a further operator.

## Main definitions and results

* `lowOp`, `lowOps`, `avgOp`, `partOp`: the projections as operators on `OpSpace`;
* `norm_lowOps_le_sdiff`: sites can be removed from the closed groups;
* **`norm_sq_gate_merge_le`**: the merging inequality for an operator that commutes with the gate and with the averages.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM vecE)

variable {n : ℕ} (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α]

/-! ## The operators -/

/-- The projection to degree at most `s` on `S`. -/
def lowOp (s : ℕ) (S : Finset (Fin n)) : OpSpace n q t α →L[ℂ] OpSpace n q t α := hsCLM (regionLow s t S α)

/-- The average over `S`. -/
def avgOp (S : Finset (Fin n)) : OpSpace n q t α →L[ℂ] OpSpace n q t α := hsCLM (regionCE t 0 α S)

/-- The projections to degree at most `s` on all sets of the list. -/
def lowOps (s : ℕ) (G : List (Finset (Fin n))) : OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  (G.map (lowOp q t α s)).prod

/-- The averages over all blocks of the list. -/
def partOp (P : List (Finset (Fin n))) : OpSpace n q t α →L[ℂ] OpSpace n q t α := hsCLM (partCE t α P)

variable {q t α}

omit [DecidableEq α] in
/-- Commuting operators can be exchanged when they are applied to a vector. -/
theorem commute_clm_apply {S T : OpSpace n q t α →L[ℂ] OpSpace n q t α} (h : Commute S T) (v : OpSpace n q t α) :
    S (T v) = T (S v) := DFunLike.congr_fun h.eq v

theorem avgOp_eq_lowOp (S : Finset (Fin n)) : avgOp q t α S = lowOp q t α 0 S := hsCLM_regionCE_eq S

theorem avgOp_vecE (S : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    avgOp q t α S (vecE X) = vecE (regionCE t 0 α S X) := Rqc.hsCLM_vecE _ _

theorem partOp_vecE (P : List (Finset (Fin n))) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    partOp q t α P (vecE X) = vecE (partCE t α P X) := Rqc.hsCLM_vecE _ _

theorem avgOp_pair_vecE (e : Edge n) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    avgOp q t α {e.1.1, e.1.2} (vecE X) = vecE (gateCE t 0 α e X) := by
  rw [avgOp_vecE, gateCE_eq_regionCE_pair]

theorem isStarProjection_lowOp (s : ℕ) (S : Finset (Fin n)) : IsStarProjection (lowOp q t α s S) :=
  Rqc.IsHSProjection.isStarProjection_hsCLM isHSProjection_regionLow

theorem isStarProjection_avgOp (S : Finset (Fin n)) : IsStarProjection (avgOp q t α S) := by
  rw [avgOp_eq_lowOp]
  exact isStarProjection_lowOp 0 S

theorem partOp_nil : partOp (n := n) q t α [] = 1 := Rqc.clm_ext_vecE fun X => partOp_vecE [] X

theorem partOp_cons (S : Finset (Fin n)) (P : List (Finset (Fin n))) :
    partOp q t α (S :: P) = partOp q t α P * avgOp q t α S := Rqc.clm_ext_vecE fun X => by
  rw [mul_apply_eq_comp, partOp_vecE, avgOp_vecE, partOp_vecE, siteTw_partCE_cons]

theorem lowOps_cons (s : ℕ) (S : Finset (Fin n)) (G : List (Finset (Fin n))) :
    lowOps q t α s (S :: G) = lowOp q t α s S * lowOps q t α s G := by
  rw [lowOps, List.map_cons, List.prod_cons, lowOps]

/-! ## Which projections commute -/

theorem commute_lowOp {A S : Finset (Fin n)} (h : A ⊆ S ∨ Disjoint A S) (s s' : ℕ) :
    Commute (lowOp q t α s A) (lowOp q t α s' S) := by
  have h1 : lowOp q t α s A * lowOp q t α s' S = lowOp q t α s' S * lowOp q t α s A := Rqc.clm_ext_vecE fun X => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, lowOp, lowOp, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE,
      Rqc.hsCLM_vecE, regionLow_regionLow_comm h]
  exact h1

theorem commute_avgOp_lowOp {A S : Finset (Fin n)} (h : A ⊆ S ∨ Disjoint A S) (s : ℕ) :
    Commute (avgOp q t α A) (lowOp q t α s S) := by
  rw [avgOp_eq_lowOp]
  exact commute_lowOp h 0 s

theorem commute_lowOps {s : ℕ} {T : OpSpace n q t α →L[ℂ] OpSpace n q t α} {G : List (Finset (Fin n))}
    (h : ∀ S ∈ G, Commute T (lowOp q t α s S)) : Commute T (lowOps q t α s G) := Rqc.commute_list_map_prod h

theorem commute_partOp {T : OpSpace n q t α →L[ℂ] OpSpace n q t α} {P : List (Finset (Fin n))}
    (h : ∀ A ∈ P, Commute T (avgOp q t α A)) : Commute T (partOp q t α P) := by
  induction P with
  | nil =>
    rw [partOp_nil]
    exact Commute.one_right T
  | cons A P ih =>
    rw [partOp_cons]
    exact (ih fun C hC => h C (List.mem_cons_of_mem _ hC)).mul_right (h A List.mem_cons_self)

theorem isStarProjection_partOp {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) :
    IsStarProjection (partOp q t α P) := by
  induction P with
  | nil =>
    rw [partOp_nil]
    exact .one _
  | cons A P ih =>
    rw [List.pairwise_cons] at hP
    rw [partOp_cons]
    refine (ih hP.2).mul (isStarProjection_avgOp A) (commute_partOp fun C hC => ?_).symm
    rw [avgOp_eq_lowOp, avgOp_eq_lowOp]
    exact commute_lowOp (Or.inr (hP.1 C hC)) 0 0

/-! ## Norms -/

omit [DecidableEq α] in
/-- An orthogonal projection and its complement split the squared norm. -/
theorem norm_sq_eq_add_of_isStarProjection {Q : OpSpace n q t α →L[ℂ] OpSpace n q t α} (hQ : IsStarProjection Q)
    (v : OpSpace n q t α) : ‖v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖(1 - Q) v‖ ^ 2 := by
  have h1 : IsStarProjection (1 - Q) := hQ.one_sub
  rw [Rqc.norm_sq_eq_re_inner_of_isStarProjection hQ, Rqc.norm_sq_eq_re_inner_of_isStarProjection h1,
    ← Complex.add_re, ← inner_add_left]
  have h2 : Q v + (1 - Q) v = v := by
    rw [_root_.sub_apply, one_apply_eq_self, add_sub_cancel]
  rw [h2]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm

/-- A projection to low degree on `S` fixes what already has low degree on a larger set. -/
theorem lowOp_lowOp_of_subset (hq : 1 ≤ q) (s : ℕ) {S T : Finset (Fin n)} (h : S ⊆ T) (v : OpSpace n q t α) :
    lowOp q t α s S (lowOp q t α s T v) = lowOp q t α s T v := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
  rw [lowOp, lowOp, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, regionLow_of_subset hq h]

/-- **Sites can be removed from the closed groups**: the norm does not decrease. -/
theorem norm_lowOps_le_sdiff (hq : 1 ≤ q) (s : ℕ) (D : Finset (Fin n)) {G : List (Finset (Fin n))}
    (hG : G.Pairwise Disjoint) (v : OpSpace n q t α) :
    ‖lowOps q t α s G v‖ ≤ ‖lowOps q t α s (G.map fun S => S \ D) v‖ := by
  induction G generalizing v with
  | nil => exact le_rfl
  | cons S G ih =>
    rw [List.pairwise_cons] at hG
    have hc : ∀ C ∈ G, Commute (lowOp q t α s (S \ D)) (lowOp q t α s C) := fun C hC =>
      commute_lowOp (Or.inr ((hG.1 C hC).mono_left Finset.sdiff_subset)) s s
    have hc' : ∀ C ∈ G.map fun S => S \ D, Commute (lowOp q t α s (S \ D)) (lowOp q t α s C) := by
      intro C hC
      obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
      exact commute_lowOp (Or.inr ((hG.1 C' hC').mono Finset.sdiff_subset Finset.sdiff_subset)) s s
    rw [List.map_cons, lowOps_cons, lowOps_cons, mul_apply_eq_comp, mul_apply_eq_comp]
    calc ‖lowOp q t α s S (lowOps q t α s G v)‖
        = ‖lowOp q t α s S (lowOp q t α s (S \ D) (lowOps q t α s G v))‖ := by
          rw [← commute_clm_apply (commute_lowOp (Or.inl Finset.sdiff_subset) s s), lowOp_lowOp_of_subset hq s
            Finset.sdiff_subset]
      _ ≤ ‖lowOp q t α s (S \ D) (lowOps q t α s G v)‖ :=
          Rqc.norm_apply_le_of_isStarProjection (isStarProjection_lowOp s S) _
      _ = ‖lowOps q t α s G (lowOp q t α s (S \ D) v)‖ := by rw [commute_clm_apply (commute_lowOps hc)]
      _ ≤ ‖lowOps q t α s (G.map fun S => S \ D) (lowOp q t α s (S \ D) v)‖ := ih hG.2 _
      _ = ‖lowOp q t α s (S \ D) (lowOps q t α s (G.map fun S => S \ D) v)‖ := by
          rw [commute_clm_apply (commute_lowOps hc')]

/-- If `regionV g ≤ τ < s + 1`, then the degree is at most `s` on every part of `g`. -/
theorem regionVLow_lowOp (hq : 1 ≤ q) {s : ℕ} {τ : ℝ} (hτ : τ < s + 1) {S g : Finset (Fin n)} (h : S ⊆ g)
    (v : OpSpace n q t α) : regionVLow q t α g τ (lowOp q t α s S v) = regionVLow q t α g τ v := by
  have h1 : lowOp q t α s g (regionVLow q t α g τ v) = regionVLow q t α g τ v :=
    DFunLike.congr_fun (regionLow_mul_regionVLow (t := t) (α := α) hq g hτ) v
  have h2 : Commute (regionVLow q t α g τ) (lowOp q t α s S) := commute_regionVLow_regionLow (Or.inl h) τ s
  rw [commute_clm_apply h2, ← h1, lowOp_lowOp_of_subset hq s h]

/-- The average over a block does nothing after the averages over all blocks. -/
theorem avgOp_partOp {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) {A C : Finset (Fin n)} (hC : C ∈ P)
    (h : A ⊆ C) (v : OpSpace n q t α) : avgOp q t α A (partOp q t α P v) = partOp q t α P v := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
  rw [partOp_vecE, avgOp_vecE, regionCE_partCE t α hP hC h]

theorem partOp_avgOp {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) {A C : Finset (Fin n)} (hC : C ∈ P)
    (h : A ⊆ C) (v : OpSpace n q t α) : partOp q t α P (avgOp q t α A v) = partOp q t α P v := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
  rw [avgOp_vecE, partOp_vecE, partOp_vecE, partCE_regionCE t α hP hC h]

/-- An averaged block has degree zero. -/
theorem lowOp_partOp (hq : 1 ≤ q) (s : ℕ) {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) {C : Finset (Fin n)}
    (hC : C ∈ P) (v : OpSpace n q t α) : lowOp q t α s C (partOp q t α P v) = partOp q t α P v := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
  rw [partOp_vecE, lowOp, Rqc.hsCLM_vecE, ← regionCE_partCE t α hP hC (Finset.Subset.refl C) X,
    regionLow_regionCE hq]

theorem regionVLow_zero_eq_avgOp (hq : 1 ≤ q) (S : Finset (Fin n)) : regionVLow q t α S 0 = avgOp q t α S :=
  regionVLow_zero hq S

/-! ## The merging inequality -/

/-- The squared norm of the averages, as a value of `procK`. -/
theorem norm_sq_partOp_vecE (P : List (Finset (Fin n))) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    ‖partOp q t α P (vecE X)‖ ^ 2 = hsN (partCE t α P X) := by
  rw [partOp_vecE, norm_vecE_sq]

/-- **The merging inequality with an operator.** The operator `T` commutes with the gate and with the averages. Bounds
for the partition in which the two blocks are merged, and for the one in which only the gate is kept, give a bound
before the gate, with the gain `a / 29`. -/
theorem norm_sq_gate_merge_le (hq : 2 ≤ q) {T : OpSpace n q t α →L[ℂ] OpSpace n q t α} {e : Edge n}
    {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B)
    (hTe : Commute T (avgOp q t α {e.1.1, e.1.2})) (hT : Commute T (partOp q t α (A :: B :: R)))
    (hT₁ : Commute T (partOp q t α ((A ∪ B) :: R))) (hT₂ : Commute T (partOp q t α (keepGateP e A B R))) {a β : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (v : OpSpace n q t α)
    (hx : ‖T (partOp q t α ((A ∪ B) :: R) v)‖ ^ 2 ≤ Real.exp (β + a * potPhi ((A ∪ B) :: R)))
    (hy : ‖T (partOp q t α (keepGateP e A B R) v)‖ ^ 2 ≤ Real.exp (β + a * potPhi (keepGateP e A B R))) :
    ‖T (partOp q t α (A :: B :: R) (avgOp q t α {e.1.1, e.1.2} v))‖ ^ 2 ≤
      Real.exp (β + a * potPhi (A :: B :: R) - a / 29) := by
  obtain ⟨X, hX⟩ := (vecE (ι := PReg n q t 0 × α)).surjective (T v)
  rw [commute_clm_apply hT₁, ← hX, norm_sq_partOp_vecE] at hx
  rw [commute_clm_apply hT₂, ← hX, norm_sq_partOp_vecE] at hy
  rw [commute_clm_apply hT, commute_clm_apply hTe, ← hX, avgOp_pair_vecE, norm_sq_partOp_vecE]
  have h := iter_merge_step (b := β) (u := 2) (u' := 0) ha ha' hP h₁ h₂
    ((mergeRec_procK t α hq X).merge [] e A B R hP h₁ h₂) (hx.trans_eq (by rw [mul_zero, sub_zero]))
    (hy.trans_eq (by rw [mul_zero, sub_zero])) (by norm_num)
  refine h.trans_eq (congrArg Real.exp ?_)
  ring

end StrongKDesign

end
