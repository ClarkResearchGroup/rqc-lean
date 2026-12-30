import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.KCopies.Averages.RandomEdge
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap

/-!
# Relative-error `k`-designs from random edges: one random gate

## Main results

* `annK_succ_le_exp`: one random gate improves an exponential bound by the factor `exp (-a / 2000 · G)`, where `G` is
  the average number of blocks in conflict with the gate.
* `stepGain_annK`: one random gate improves an exponential bound at the rate `c / 2` for partitions with at least `M`
  blocks, if on average at least `c` times the number of blocks are in conflict with the gate for all such partitions.
* `card_conflictBlocks_le`: a gate is in conflict with at most two blocks of a partition.
* `sum_conflictBlocks_eq`: the average number of blocks in conflict is the sum of the cut weights of the blocks.
* `mul_nBlocks_le_sum_conflictBlocks`: it is at least `c` times the number of nonempty blocks, if all cuts have weight
  at least `c` and there are at least two blocks.
* `annK_succ_le`: the squared norm after one more random gate is at most the average over the fixed gates.

**Proof idea.** By convexity of the squared norm, one random gate is at most the average over its pair of sites of the
bound for a fixed gate. A fixed gate gains a constant factor for each of the (at most two) blocks that it is in conflict
with, and the average number of blocks in conflict is the sum of the cut weights of the blocks.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The squared norm of `Y` after `s` random gates with law `w` and the twirls of the blocks of `P`. -/
def annK {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) (P : List (Finset (Fin n))) : ℝ :=
  hsN (partCE t α P (annChanW t 0 α w s Y))

open Classical in
/-- The set of nonempty blocks of `P` that are in conflict with the gate `e`. -/
def conflictBlocks {n : ℕ} (P : List (Finset (Fin n))) (e : Edge n) : Finset (Finset (Fin n)) :=
  (P.toFinset.filter fun A => A ≠ ∅).filter fun A => IsConflict A e

/-- A gate is in conflict with at most two blocks of a partition. -/
theorem card_conflictBlocks_le {n : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) (e : Edge n) :
    (conflictBlocks P e).card ≤ 2 := by
  classical
  obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
  obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
  refine (Finset.card_le_card (t := {A, B}) fun C hC => ?_).trans Finset.card_le_two
  obtain ⟨hC, hc⟩ := Finset.mem_filter.1 hC
  have hCP := List.mem_toFinset.1 (Finset.mem_filter.1 hC).1
  by_contra h
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact iter_not_conflict_other hP hA hB h₁ h₂ hCP h.1 h.2 hc

/-- The average number of blocks in conflict with a random gate is the sum of the cut weights of the blocks. -/
theorem sum_conflictBlocks_eq {n : ℕ} (w : Edge n → ℝ) (P : List (Finset (Fin n))) :
    ∑ e, w e * ((conflictBlocks P e).card : ℝ) =
      ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
  classical
  have h : ∀ e, w e * ((conflictBlocks P e).card : ℝ) =
      ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := fun e => by
    rw [conflictBlocks, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h₁ : e.1.1 ∈ A <;> by_cases h₂ : e.1.2 ∈ A <;> simp [IsConflict, h₁, h₂]
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_comm]

/-- If all cuts have weight at least `c`, then the average number of blocks in conflict with a random gate is at least
`c` times the number of nonempty blocks, for a partition with at least two of them. -/
theorem mul_nBlocks_le_sum_conflictBlocks {n : ℕ} {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c)
    {P : List (Finset (Fin n))} (hP : ValidP P) (h₂ : 2 ≤ nBlocks P) :
    c * nBlocks P ≤ ∑ e, w e * (conflictBlocks P e).card := by
  classical
  rw [sum_conflictBlocks_eq, ← hP.card_blocks, mul_comm, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun A hA => ?_
  obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
  have hne := Finset.nonempty_iff_ne_empty.2 hne
  exact hw.2.2.2 A hne fun hu => hP.not_absorbed h₂ (List.mem_toFinset.1 hA) hne (Or.inr hu)

/-- One random gate followed by the twirls of the blocks has at most the average of the squared norms for fixed
gates. -/
theorem annK_succ_le {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) (P : List (Finset (Fin n))) :
    annK t α w Y (s + 1) P ≤ ∑ e, w e * procK t α (annChanW t 0 α w s Y) [e] P := by
  unfold annK procK
  simp only [annChanW_succ, avgGateCEw_apply, map_sum, LinearMap.map_smul, chanList_cons, chanList_nil]
  exact hsN_sum_smul_le hw0 hw1 _

/-- One random gate improves an exponential bound in the potential by the factor `exp (-a / 2000 · G)`, where `G` is the
average number of blocks of the partition in conflict with the gate. -/
theorem annK_succ_le_exp {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    {w : Edge n → ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ)
    {x y a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000)
    (hf : ∀ P, ValidP P → x * annK t α w Y s P + y ≤ Real.exp (b + a * potPhi P)) {P : List (Finset (Fin n))}
    (hP : ValidP P) :
    x * annK t α w Y (s + 1) P + y ≤
      Real.exp (b + a * potPhi P - a / 2000 * ∑ e, w e * (conflictBlocks P e).card) := by
  set V := annChanW t 0 α w s Y with hV
  have hK := (mergeRec_procK t α hq V).affine hx y
  have hg : ∀ e, x * procK t α V [e] P + y ≤ Real.exp (b + a * potPhi P - a / 1000 * (conflictBlocks P e).card) :=
    fun e => by
    refine window_claim hK ha ha' [] (fun P hP => hf P hP) [e] P hP _ fun A hA => ?_
    obtain ⟨hA, hc⟩ := Finset.mem_filter.1 hA
    obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
    exact ⟨List.mem_toFinset.1 hA, Finset.nonempty_iff_ne_empty.2 hne, e, List.mem_singleton_self e, hc⟩
  have hs0 : 0 ≤ a / 1000 := by positivity
  have hs1 : a / 1000 ≤ 1 / 4 := by linarith only [ha']
  have hz : a / 2000 = a / 1000 / 2 := by ring
  rw [hz]
  generalize a / 1000 = z at *
  generalize b + a * potPhi P = X at *
  have hg' : ∀ e, x * procK t α V [e] P + y ≤ Real.exp X * (1 - z / 2 * (conflictBlocks P e).card) := fun e => by
    have h2 : ((conflictBlocks P e).card : ℝ) ≤ 2 := by exact_mod_cast card_conflictBlocks_le hP e
    have h0 : (0 : ℝ) ≤ (conflictBlocks P e).card := Nat.cast_nonneg _
    refine (hg e).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ((Rqc.exp_neg_le_one_sub_half (mul_nonneg hs0 h0) ?_).trans_eq (by ring))
      (Real.exp_pos X).le
    linarith [mul_le_mul hs1 h2 h0 (by norm_num)]
  calc x * annK t α w Y (s + 1) P + y ≤ x * ∑ e, w e * procK t α V [e] P + y :=
        add_le_add_left (mul_le_mul_of_nonneg_left (annK_succ_le t α hw0 hw1 Y s P) hx) y
    _ = ∑ e, w e * (x * procK t α V [e] P + y) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ e, w e * (Real.exp X * (1 - z / 2 * (conflictBlocks P e).card)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hg' e) (hw0 e)
    _ = Real.exp X * (∑ e, w e - z / 2 * ∑ e, w e * (conflictBlocks P e).card) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ ≤ Real.exp X * Real.exp (-(z / 2 * ∑ e, w e * (conflictBlocks P e).card)) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos X).le
        rw [hw1]
        exact le_of_eq (by ring)
    _ = _ := by rw [← Real.exp_add, ← sub_eq_add_neg]

/-- One random gate improves an exponential bound in the potential at the rate `c / 2` for partitions with at least `M`
blocks, if for all of them the average number of blocks in conflict with the gate is at least `c` times the number of
blocks. -/
theorem stepGain_annK {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) {w : Edge n → ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ} {M : ℕ}
    (hcut : ∀ P : List (Finset (Fin n)), ValidP P → M ≤ nBlocks P →
      c * nBlocks P ≤ ∑ e, w e * (conflictBlocks P e).card)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) :
    StepGain (c / 2) M (annK t α w Y s) (annK t α w Y (s + 1)) := by
  intro x y a b hx ha ha' hf P hP h₂
  refine (annK_succ_le_exp t α hq hw0 hw1 Y s hx ha ha' hf hP).trans (Real.exp_le_exp.2 ?_)
  have h := mul_le_mul_of_nonneg_left (hcut P hP h₂) (by positivity : 0 ≤ a / 2000)
  linarith only [h]

end StrongKDesign

end
