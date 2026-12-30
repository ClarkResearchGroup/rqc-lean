import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.Merging.Potential
import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.JoinByGate

/-!
# One gate at an open group

In the proof for the star one group of sites, the *open* group `g`, carries the bound `regionV g ≤ τ`; the other
groups are *closed* and have degree at most `s`; and one averages over the blocks of a partition `P`. This file
contains the inequalities for the operator `openOp` that applies all these projections, for one further gate.

## Main definitions and results

* `lowOp`, `lowOps`, `avgOp`, `partOp`, `openOp`: the projections as operators on `OpSpace`;
* `norm_lowOps_le_sdiff`: sites can be removed from the closed groups;
* `norm_openOp_close_le`: the open group is replaced by one of its blocks, and the rest becomes closed groups;
* `norm_sq_gate_merge_le`: the merging inequality for an operator that commutes with the gate and with the averages;
* **`norm_sq_gate_tail_le`, `norm_sq_gate_break_le`**: a gate joins the open group `g` with a block `D`. The part of
  the result with `regionV (g ∪ D) > w` is small. The first bound keeps `g ∪ D` as the open group with a larger
  threshold, the second one closes `g` and `D` without their ends of the gate.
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

/-- The averages over the blocks `P`, then the projection to `regionV g ≤ τ` on the open group `g` and the projections
to degree at most `s` on the closed groups `G`. -/
def openOp (s : ℕ) (P : List (Finset (Fin n))) (g : Finset (Fin n)) (τ : ℝ) (G : List (Finset (Fin n))) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α := lowOps q t α s G * (regionVLow q t α g τ * partOp q t α P)

variable {q t α}

/-- Commuting operators can be exchanged when they are applied to a vector. -/
theorem commute_clm_apply {S T : OpSpace n q t α →L[ℂ] OpSpace n q t α} (h : Commute S T) (v : OpSpace n q t α) :
    S (T v) = T (S v) := DFunLike.congr_fun h.eq v

theorem openOp_apply (s : ℕ) (P : List (Finset (Fin n))) (g : Finset (Fin n)) (τ : ℝ) (G : List (Finset (Fin n)))
    (v : OpSpace n q t α) :
    openOp q t α s P g τ G v = lowOps q t α s G (regionVLow q t α g τ (partOp q t α P v)) := rfl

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

/-- An orthogonal projection and its complement split the squared norm. -/
theorem norm_sq_eq_add_of_isStarProjection {Q : OpSpace n q t α →L[ℂ] OpSpace n q t α} (hQ : IsStarProjection Q)
    (v : OpSpace n q t α) : ‖v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖(1 - Q) v‖ ^ 2 := by
  have h1 : IsStarProjection (1 - Q) :=
    ⟨hQ.isIdempotentElem.one_sub, (IsSelfAdjoint.one _).sub hQ.isSelfAdjoint⟩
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

/-- **Closing the open group.** A block `C ⊆ g` becomes the new open group with threshold `0`, and two parts of `g`
become closed groups. The norm does not decrease. -/
theorem norm_openOp_close_le (hq : 1 ≤ q) {s : ℕ} {τ : ℝ} (hτ : τ < s + 1) {P G : List (Finset (Fin n))}
    (hP : P.Pairwise Disjoint) {g C S₁ S₂ : Finset (Fin n)} (hC : C ∈ P) (h₁ : S₁ ⊆ g) (h₂ : S₂ ⊆ g)
    (hG : ∀ S ∈ G, Disjoint S g) (v : OpSpace n q t α) :
    ‖openOp q t α s P g τ G v‖ ≤ ‖openOp q t α s P C 0 (S₁ :: S₂ :: G) v‖ := by
  have hcg : Commute (regionVLow q t α g τ) (lowOps q t α s G) :=
    commute_lowOps fun S hS => commute_regionVLow_regionLow (Or.inr (hG S hS)) τ s
  rw [openOp_apply, openOp_apply, regionVLow_zero_eq_avgOp hq, avgOp_partOp hP hC (Finset.Subset.refl C), lowOps_cons,
    lowOps_cons, mul_apply_eq_comp, mul_apply_eq_comp]
  generalize partOp q t α P v = w
  calc ‖lowOps q t α s G (regionVLow q t α g τ w)‖
      = ‖regionVLow q t α g τ (lowOp q t α s S₁ (lowOp q t α s S₂ (lowOps q t α s G w)))‖ := by
        rw [regionVLow_lowOp hq hτ h₁, regionVLow_lowOp hq hτ h₂, commute_clm_apply hcg]
    _ ≤ _ := Rqc.norm_apply_le_of_isStarProjection (isStarProjection_regionVLow g τ) _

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

/-- **The merging inequality with an open group and closed groups.** The gate and the blocks that it merges are in the
open group. -/
theorem norm_sq_openOp_gate_merge_le (hq : 2 ≤ q) {s : ℕ} {W : Finset (Fin n)} {τ : ℝ} {G : List (Finset (Fin n))}
    {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A)
    (h₂ : e.1.2 ∈ B) (heW : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ W) (hG : ∀ S ∈ G, Disjoint W S)
    (hn : ∀ C, C ∈ A :: B :: R ∨ C ∈ (A ∪ B) :: R ∨ C ∈ keepGateP e A B R →
      (C ⊆ W ∨ Disjoint C W) ∧ ∀ S ∈ G, C ⊆ S ∨ Disjoint C S) {a β : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (v : OpSpace n q t α)
    (hx : ‖openOp q t α s ((A ∪ B) :: R) W τ G v‖ ^ 2 ≤ Real.exp (β + a * potPhi ((A ∪ B) :: R)))
    (hy : ‖openOp q t α s (keepGateP e A B R) W τ G v‖ ^ 2 ≤ Real.exp (β + a * potPhi (keepGateP e A B R))) :
    ‖openOp q t α s (A :: B :: R) W τ G (avgOp q t α {e.1.1, e.1.2} v)‖ ^ 2 ≤
      Real.exp (β + a * potPhi (A :: B :: R) - a / 29) := by
  have key : ∀ C : Finset (Fin n), (C ⊆ W ∨ Disjoint C W) → (∀ S ∈ G, C ⊆ S ∨ Disjoint C S) →
      Commute (lowOps q t α s G * regionVLow q t α W τ) (avgOp q t α C) := fun C h h' =>
    (commute_lowOps fun S hS => commute_avgOp_lowOp (h' S hS) s).symm.mul_left
      (commute_regionVLow_regionCE (h.imp_right Or.inr) τ)
  have hT : ∀ P', openOp q t α s P' W τ G v =
      (lowOps q t α s G * regionVLow q t α W τ) (partOp q t α P' v) := fun _ => rfl
  have hT' : openOp q t α s (A :: B :: R) W τ G (avgOp q t α {e.1.1, e.1.2} v) =
      (lowOps q t α s G * regionVLow q t α W τ) (partOp q t α (A :: B :: R) (avgOp q t α {e.1.1, e.1.2} v)) := rfl
  rw [hT] at hx hy
  rw [hT']
  exact norm_sq_gate_merge_le hq (T := lowOps q t α s G * regionVLow q t α W τ) hP h₁ h₂
    (key _ (Or.inl heW) fun S hS => Or.inr ((hG S hS).mono_left heW))
    (commute_partOp fun C hC => key C (hn C (Or.inl hC)).1 (hn C (Or.inl hC)).2)
    (commute_partOp fun C hC => key C (hn C (Or.inr (Or.inl hC))).1 (hn C (Or.inr (Or.inl hC))).2)
    (commute_partOp fun C hC => key C (hn C (Or.inr (Or.inr hC))).1 (hn C (Or.inr (Or.inr hC))).2) ha ha' v hx hy

/-- The projection of a larger open group replaces that of a smaller one. -/
theorem norm_regionVLow_openOp_le {s : ℕ} {P G : List (Finset (Fin n))} {g W : Finset (Fin n)} (h : g ⊆ W)
    (hG : ∀ S ∈ G, Disjoint W S) (τ w : ℝ) (v : OpSpace n q t α) :
    ‖regionVLow q t α W w (openOp q t α s P g τ G v)‖ ≤ ‖openOp q t α s P W w G v‖ := by
  have c1 : Commute (regionVLow q t α W w) (lowOps q t α s G) := commute_lowOps fun S hS =>
    commute_regionVLow_regionLow (Or.inr (hG S hS).symm) w s
  have c2 : Commute (regionVLow q t α g τ) (lowOps q t α s G) := commute_lowOps fun S hS =>
    commute_regionVLow_regionLow (Or.inr ((hG S hS).mono_left h).symm) τ s
  have c3 : Commute (regionVLow q t α W w) (regionVLow q t α g τ) := commute_regionVLow (Or.inr (Or.inl h)) w τ
  rw [openOp_apply, openOp_apply]
  generalize partOp q t α P v = y
  calc ‖regionVLow q t α W w (lowOps q t α s G (regionVLow q t α g τ y))‖
      = ‖regionVLow q t α g τ (lowOps q t α s G (regionVLow q t α W w y))‖ := by
        rw [commute_clm_apply c1, commute_clm_apply c3, commute_clm_apply c2]
    _ ≤ _ := Rqc.norm_apply_le_of_isStarProjection (isStarProjection_regionVLow g τ) _

/-! ## A gate between the open group and a block -/

section Join

variable {C₀ c : ℝ} {s : ℕ} {e : Edge n} {g D : Finset (Fin n)}

/-- The hypothesis of this section: the bound of `exists_norm_gate_block_le` for the operators on `t` copies with the
reference `α`. -/
def BlockGateBound (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) (C₀ c : ℝ) : Prop :=
  ∀ {R S : Finset (Fin n)} {e : Edge n}, Disjoint R S → (e.1.1 ∈ R ∧ e.1.2 ∈ S ∨ e.1.2 ∈ R ∧ e.1.1 ∈ S) →
    ∀ τ w : ℝ, 0 ≤ τ → 0 ≤ w →
      ‖hsCLM (gateCE t 0 α e) * regionVLow q t α R τ * hsCLM (regionCE t 0 α S) *
        (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤ C₀ * ((1 + τ) / (1 + w)) ^ c

/-- The gate, the average over the block `D`, the projection of the open group, and the projection to
`regionV (g ∪ D) > w`, in this order. -/
def joinOp (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (e : Edge n) (g D : Finset (Fin n)) (τ w : ℝ) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  (1 - regionVLow q t α (g ∪ D) w) * (regionVLow q t α g τ * (avgOp q t α D * avgOp q t α {e.1.1, e.1.2}))

theorem joinOp_apply (τ w : ℝ) (v : OpSpace n q t α) : joinOp q t α e g D τ w v =
    (1 - regionVLow q t α (g ∪ D) w) (regionVLow q t α g τ (avgOp q t α D (avgOp q t α {e.1.1, e.1.2} v))) := rfl

theorem pair_subset_union (he : e.1.1 ∈ g ∧ e.1.2 ∈ D ∨ e.1.2 ∈ g ∧ e.1.1 ∈ D) :
    ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ g ∪ D := by
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases he with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hx with rfl | rfl
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h'
  · exact Finset.mem_union_right _ h'
  · exact Finset.mem_union_left _ h

theorem norm_sq_joinOp_le (hgate : BlockGateBound q t α n C₀ c) (hgD : Disjoint g D)
    (he : e.1.1 ∈ g ∧ e.1.2 ∈ D ∨ e.1.2 ∈ g ∧ e.1.1 ∈ D) {τ w : ℝ} (hτ : 0 ≤ τ) (hw : 0 ≤ w) :
    ‖joinOp q t α e g D τ w‖ ^ 2 ≤ C₀ * ((1 + τ) / (1 + w)) ^ c := by
  have h1 := hgate hgD he τ w hτ hw
  have h2 : Commute (avgOp q t α D) (regionVLow q t α g τ) :=
    (commute_regionVLow_regionCE (Or.inr (Or.inr hgD.symm)) τ).symm
  have h3 : star (joinOp q t α e g D τ w) = avgOp q t α {e.1.1, e.1.2} * regionVLow q t α g τ * avgOp q t α D *
      (1 - regionVLow q t α (g ∪ D) w) := by
    rw [joinOp, star_mul, star_mul, star_mul, star_sub, star_one,
      (isStarProjection_regionVLow (g ∪ D) w).isSelfAdjoint.star_eq,
      (isStarProjection_regionVLow g τ).isSelfAdjoint.star_eq, (isStarProjection_avgOp D).isSelfAdjoint.star_eq,
      (isStarProjection_avgOp {e.1.1, e.1.2}).isSelfAdjoint.star_eq, mul_assoc (avgOp q t α {e.1.1, e.1.2}), h2.eq,
      ← mul_assoc (avgOp q t α {e.1.1, e.1.2})]
  rw [← norm_star, h3]
  rw [gateCE_eq_regionCE_pair] at h1
  exact h1

variable {A B : Finset (Fin n)} {R G : List (Finset (Fin n))}

/-- **The gate and the averages before and after it.** All closed groups are outside `g ∪ D`. The averages over the
blocks can be done after `joinOp`, if before the gate one averages over the partition in which only the gate is kept. -/
theorem one_sub_regionVLow_gate_eq (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) (hD : D ∈ A :: B :: R)
    (heW : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ g ∪ D) (hG : ∀ S ∈ G, Disjoint (g ∪ D) S)
    (hPg : ∀ C ∈ A :: B :: R, C ⊆ g ∨ Disjoint C g) (hPW : ∀ C ∈ A :: B :: R, C ⊆ g ∪ D ∨ Disjoint C (g ∪ D))
    (hPG : ∀ C ∈ A :: B :: R, ∀ S ∈ G, C ⊆ S ∨ Disjoint C S) (τ w : ℝ) (v : OpSpace n q t α) :
    (1 - regionVLow q t α (g ∪ D) w) (openOp q t α s (A :: B :: R) g τ G (avgOp q t α {e.1.1, e.1.2} v)) =
      partOp q t α (A :: B :: R)
        (joinOp q t α e g D τ w (lowOps q t α s G (partOp q t α (keepGateP e A B R) v))) := by
  have hP1 := hP.1
  have hAB : Disjoint A B := (List.pairwise_cons.1 hP1).1 B (by simp)
  have hAR : ∀ S ∈ R, Disjoint A S := fun S hS => (List.pairwise_cons.1 hP1).1 S (by simp [hS])
  have hBR : ∀ S ∈ R, Disjoint B S := (List.pairwise_cons.1 (List.pairwise_cons.1 hP1).2).1
  have n₁ : e.1.1 ∉ B := Finset.disjoint_left.1 hAB h₁
  have n₂ : e.1.2 ∉ A := Finset.disjoint_right.1 hAB h₂
  -- before the gate one can average over the partition in which only the gate is kept
  have hkeep : partOp q t α (A :: B :: R) (avgOp q t α {e.1.1, e.1.2} v) = partOp q t α (A :: B :: R)
      (avgOp q t α D (avgOp q t α {e.1.1, e.1.2} (partOp q t α (keepGateP e A B R) v))) := by
    rw [partOp_avgOp hP1 hD (Finset.Subset.refl D)]
    obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
    rw [partOp_vecE (keepGateP e A B R), avgOp_pair_vecE, avgOp_pair_vecE, partOp_vecE, partOp_vecE,
      partCE_gateCE_partCE t α (L := keepGateP e A B R) hP1 e fun S hS => ?_]
    simp only [keepGateP, List.mem_cons] at hS
    rcases hS with rfl | rfl | rfl | hS
    · exact Or.inr ⟨by simp [n₂], A, by simp, Finset.erase_subset _ _⟩
    · exact Or.inl subset_rfl
    · exact Or.inr ⟨by simp [n₁], B, by simp, Finset.erase_subset _ _⟩
    · exact Or.inr ⟨by simp [Finset.disjoint_left.1 (hAR S hS) h₁, Finset.disjoint_left.1 (hBR S hS) h₂],
        S, by simp [hS], subset_rfl⟩
  -- what commutes
  have hgW : g ⊆ g ∪ D := Finset.subset_union_left
  have c1 : Commute (regionVLow q t α g τ) (partOp q t α (A :: B :: R)) := commute_partOp fun C hC =>
    commute_regionVLow_regionCE ((hPg C hC).imp_right Or.inr) τ
  have c2 : Commute (lowOps q t α s G) (partOp q t α (A :: B :: R)) := commute_partOp fun C hC =>
    (commute_lowOps fun S hS => commute_avgOp_lowOp (hPG C hC S hS) s).symm
  have c3 : Commute (1 - regionVLow q t α (g ∪ D) w) (partOp q t α (A :: B :: R)) :=
    (Commute.one_left _).sub_left (commute_partOp fun C hC =>
      commute_regionVLow_regionCE ((hPW C hC).imp_right Or.inr) w)
  have c4 : Commute (1 - regionVLow q t α (g ∪ D) w) (lowOps q t α s G) :=
    (Commute.one_left _).sub_left (commute_lowOps fun S hS =>
      commute_regionVLow_regionLow (Or.inr (hG S hS).symm) w s)
  have c5 : Commute (lowOps q t α s G) (joinOp q t α e g D τ w) := by
    refine c4.symm.mul_right (Commute.mul_right ?_ (Commute.mul_right ?_ ?_))
    · exact (commute_lowOps fun S hS =>
        commute_regionVLow_regionLow (Or.inr ((hG S hS).mono_left hgW).symm) τ s).symm
    · exact (commute_lowOps fun S hS =>
        commute_avgOp_lowOp (Or.inr ((hG S hS).mono_left Finset.subset_union_right)) s).symm
    · exact (commute_lowOps fun S hS => commute_avgOp_lowOp (Or.inr ((hG S hS).mono_left heW)) s).symm
  rw [openOp_apply, hkeep, commute_clm_apply c1, commute_clm_apply c2, commute_clm_apply c3, commute_clm_apply c4,
    ← joinOp_apply, commute_clm_apply c5]

/-- **The part with a larger threshold.** After the projection to `regionV (g ∪ D) ≤ w'`, the part with
`regionV (g ∪ D) > w` is bounded by the open group `g ∪ D` with the threshold `w'`. -/
theorem norm_sq_gate_tail_le (hgate : BlockGateBound q t α n C₀ c) (hgD : Disjoint g D)
    (he : e.1.1 ∈ g ∧ e.1.2 ∈ D ∨ e.1.2 ∈ g ∧ e.1.1 ∈ D)
    (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) (hD : D ∈ A :: B :: R)
    (hG : ∀ S ∈ G, Disjoint (g ∪ D) S)
    (hPg : ∀ C ∈ A :: B :: R, C ⊆ g ∨ Disjoint C g) (hPW : ∀ C ∈ A :: B :: R, C ⊆ g ∪ D ∨ Disjoint C (g ∪ D))
    (hPG : ∀ C ∈ A :: B :: R, ∀ S ∈ G, C ⊆ S ∨ Disjoint C S) {τ w w' : ℝ} (hτ : 0 ≤ τ) (hw : 0 ≤ w)
    (v : OpSpace n q t α) :
    ‖regionVLow q t α (g ∪ D) w' ((1 - regionVLow q t α (g ∪ D) w)
        (openOp q t α s (A :: B :: R) g τ G (avgOp q t α {e.1.1, e.1.2} v)))‖ ^ 2 ≤
      C₀ * ((1 + τ) / (1 + w)) ^ c * ‖openOp q t α s (keepGateP e A B R) (g ∪ D) w' G v‖ ^ 2 := by
  have heW := pair_subset_union he
  have c1 : Commute (regionVLow q t α (g ∪ D) w') (partOp q t α (A :: B :: R)) := commute_partOp fun C hC =>
    commute_regionVLow_regionCE ((hPW C hC).imp_right Or.inr) w'
  have c2 : Commute (regionVLow q t α (g ∪ D) w') (joinOp q t α e g D τ w) := by
    refine ((Commute.one_right _).sub_right
      (commute_regionVLow (Or.inl (Finset.Subset.refl _)) w' w)).mul_right
      (Commute.mul_right ?_ (Commute.mul_right ?_ ?_))
    · exact commute_regionVLow (Or.inr (Or.inl Finset.subset_union_left)) w' τ
    · exact commute_regionVLow_regionCE (Or.inl Finset.subset_union_right) w'
    · exact commute_regionVLow_regionCE (Or.inl heW) w'
  have c3 : Commute (regionVLow q t α (g ∪ D) w') (lowOps q t α s G) := commute_lowOps fun S hS =>
    commute_regionVLow_regionLow (Or.inr (hG S hS).symm) w' s
  rw [one_sub_regionVLow_gate_eq hP h₁ h₂ hD heW hG hPg hPW hPG, commute_clm_apply c1, commute_clm_apply c2,
    commute_clm_apply c3, ← openOp_apply]
  generalize openOp q t α s (keepGateP e A B R) (g ∪ D) w' G v = u
  have h1 := Rqc.norm_apply_le_of_isStarProjection (isStarProjection_partOp (q := q) (t := t) (α := α) hP.1)
    (joinOp q t α e g D τ w u)
  have h2 := (joinOp q t α e g D τ w).le_opNorm u
  calc _ ≤ (‖joinOp q t α e g D τ w‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = ‖joinOp q t α e g D τ w‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_sq_joinOp_le hgate hgD he hτ hw) (sq_nonneg _)

/-- **The part with a large Casimir operator.** The gate becomes the open group with threshold `0`; `g` and `D`
without the ends of the gate become closed groups. -/
theorem norm_sq_gate_break_le (hq : 1 ≤ q) (hgate : BlockGateBound q t α n C₀ c) (hgD : Disjoint g D)
    (he : e.1.1 ∈ g ∧ e.1.2 ∈ D ∨ e.1.2 ∈ g ∧ e.1.1 ∈ D)
    (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) (hD : D ∈ A :: B :: R)
    (hG : ∀ S ∈ G, Disjoint (g ∪ D) S)
    (hPg : ∀ C ∈ A :: B :: R, C ⊆ g ∨ Disjoint C g) (hPW : ∀ C ∈ A :: B :: R, C ⊆ g ∪ D ∨ Disjoint C (g ∪ D))
    (hPG : ∀ C ∈ A :: B :: R, ∀ S ∈ G, C ⊆ S ∨ Disjoint C S) {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁ ⊆ g)
    (hS₁e : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) S₁) (hS₂ : S₂ ∈ keepGateP e A B R) (hS₂D : S₂ ⊆ D) {τ w : ℝ}
    (hτ : 0 ≤ τ) (hτs : τ < s + 1) (hw : 0 ≤ w) (v : OpSpace n q t α) :
    ‖(1 - regionVLow q t α (g ∪ D) w)
        (openOp q t α s (A :: B :: R) g τ G (avgOp q t α {e.1.1, e.1.2} v))‖ ^ 2 ≤
      C₀ * ((1 + τ) / (1 + w)) ^ c *
        ‖openOp q t α s (keepGateP e A B R) {e.1.1, e.1.2} 0 (S₁ :: S₂ :: G) v‖ ^ 2 := by
  have heW := pair_subset_union he
  have hK := (hP.keepGate h₁ h₂).1
  -- the closed groups `S₁` and `S₂`
  have hopen : openOp q t α s (keepGateP e A B R) {e.1.1, e.1.2} 0 (S₁ :: S₂ :: G) v =
      lowOp q t α s S₁ (lowOps q t α s G (partOp q t α (keepGateP e A B R) v)) := by
    have c1 : Commute (lowOp q t α s S₂) (lowOps q t α s G) := commute_lowOps fun S hS =>
      commute_lowOp (Or.inr ((hG S hS).mono_left (hS₂D.trans Finset.subset_union_right))) s s
    rw [openOp_apply, regionVLow_zero_eq_avgOp hq, avgOp_partOp hK (by simp [keepGateP]) (Finset.Subset.refl _),
      lowOps_cons, lowOps_cons, mul_apply_eq_comp, mul_apply_eq_comp, commute_clm_apply c1, lowOp_partOp hq s hK hS₂]
  have hjoin : ∀ u : OpSpace n q t α, joinOp q t α e g D τ w (lowOp q t α s S₁ u) = joinOp q t α e g D τ w u := by
    intro u
    rw [joinOp_apply, joinOp_apply, commute_clm_apply (commute_avgOp_lowOp (Or.inr hS₁e) s),
      commute_clm_apply (commute_avgOp_lowOp (Or.inr (hgD.symm.mono_right hS₁)) s), regionVLow_lowOp hq hτs hS₁]
  rw [one_sub_regionVLow_gate_eq hP h₁ h₂ hD heW hG hPg hPW hPG, ← hjoin, ← hopen]
  generalize openOp q t α s (keepGateP e A B R) {e.1.1, e.1.2} 0 (S₁ :: S₂ :: G) v = u
  have h1 := Rqc.norm_apply_le_of_isStarProjection (isStarProjection_partOp (q := q) (t := t) (α := α) hP.1)
    (joinOp q t α e g D τ w u)
  have h2 := (joinOp q t α e g D τ w).le_opNorm u
  calc _ ≤ (‖joinOp q t α e g D τ w‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = ‖joinOp q t α e g D τ w‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_sq_joinOp_le hgate hgD he hτ hw) (sq_nonneg _)

end Join

end StrongKDesign

end
