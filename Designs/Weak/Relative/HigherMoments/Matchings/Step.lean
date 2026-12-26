import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.MatchingLabels
import RqcLean.Analysis.ExpLog

/-!
# Relative-error `k`-designs from random matchings: one layer

A step of a random circuit may be a whole block of gates, which are not independent. It improves an
exponential bound in the potential (`StepGain`) if the number `G` of blocks of a partition that are
in conflict with some gate of the step has a small exponential moment `E exp (−z G)`. A lower bound
on the mean of `G` would not be enough, because `G` can be as large as the number of blocks.

## Main results

* **`stepGain_of_mean`**: a step with a random schedule `B` has gain at rate `r`, if `E exp (−z G) ≤
  exp (−r z N)` for `0 ≤ z ≤ 1/4` and all partitions with `N ≥ M` nonempty blocks. The law of `B`
  enters only through this bound.
* `mean_exp_conflictSet_le`: this holds for one random matching, with `r = 1/8` and `M = 2`.
* **`stepGain_matchOut`**: one more layer of the averaged channel `matchOut` has gain at rate `1/8`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

open Classical in
/-- The set of nonempty blocks of `P` that are in conflict with some gate of `S`. -/
def conflictSet (P : List (Finset (Fin n))) (S : List (Edge n)) : Finset (Finset (Fin n)) :=
  (P.toFinset.filter fun A => A ≠ ∅).filter fun A => ∃ e ∈ S, IsConflict A e

/-! ## The gain of a random block of gates -/

/-- **A random block of gates improves an exponential bound**, if the number of blocks of a
partition that are in conflict with it has a small exponential moment. -/
theorem stepGain_of_mean (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (B : RandomSchedule n) {r : ℝ}
    {M : ℕ} (hexp : ∀ P : List (Finset (Fin n)), ValidP P → M ≤ nBlocks P →
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 4 →
      B.mean (fun S => Real.exp (-(z * (conflictSet P S).card))) ≤ Real.exp (-(r * z * nBlocks P)))
    (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {f' : List (Finset (Fin n)) → ℝ}
    (hf' : ∀ P, f' P ≤ B.mean fun S => procK t α V S P) :
    StepGain r M (fun P => hsN (partCE t α P V)) f' := by
  intro x y a b hx ha ha' hf P hP hM
  have hK := (mergeRec_procK t α hq V).affine hx y
  -- a fixed value of the block
  have hg : ∀ S : List (Edge n), x * procK t α V S P + y ≤
      Real.exp (b + a * potPhi P) * Real.exp (-(a / 1000 * (conflictSet P S).card)) := by
    intro S
    have h1 := window_claim hK ha ha' [] (fun P' hP' => hf P' hP') S P hP
        (conflictSet P S) fun A hA => by
      obtain ⟨hA, e, he, hc⟩ := mem_filter.1 hA
      obtain ⟨hA, hne⟩ := mem_filter.1 hA
      exact ⟨List.mem_toFinset.1 hA, nonempty_iff_ne_empty.2 hne, e, he, hc⟩
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact h1
  have hz0 : 0 ≤ a / 1000 := by positivity
  have hz1 : a / 1000 ≤ 1 / 4 := by linarith only [ha']
  have hE := hexp P hP hM (a / 1000) hz0 hz1
  calc x * f' P + y ≤ x * B.mean (fun S => procK t α V S P) + y := by
        linarith only [mul_le_mul_of_nonneg_left (hf' P) hx]
    _ = B.mean fun S => x * procK t α V S P + y := by
        rw [RandomSchedule.mean_add, RandomSchedule.mean_const, RandomSchedule.mean_const_mul]
    _ ≤ B.mean fun S => Real.exp (b + a * potPhi P) *
          Real.exp (-(a / 1000 * (conflictSet P S).card)) :=
        B.mean_mono hg
    _ = Real.exp (b + a * potPhi P) * B.mean fun S =>
        Real.exp (-(a / 1000 * (conflictSet P S).card)) :=
        B.mean_const_mul _ _
    _ ≤ Real.exp (b + a * potPhi P) * Real.exp (-(r * (a / 1000) * nBlocks P)) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ = Real.exp (b + a * potPhi P - r * (a / 1000) * nBlocks P) := by
        rw [← Real.exp_add, ← sub_eq_add_neg]

/-! ## The exponential moment for one random matching -/

/-- **One random matching.** The number `G` of blocks of a partition in `N ≥ 2` nonempty blocks that
are in conflict with a gate of the layer satisfies `E exp (−z G) ≤ exp (−z N / 8)` for `0 ≤ z ≤
1/4`. -/
theorem mean_exp_conflictSet_le {P : List (Finset (Fin n))} (hP : ValidP P) (h2 : 2 ≤ nBlocks P)
    {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1 / 4) :
    (matchingBlock n).mean (fun S => Real.exp (-(z * (conflictSet P S).card))) ≤
      Real.exp (-(1 / 8 * z * nBlocks P)) := by
  classical
  -- the label of a site is its block
  have hcov := hP.2
  choose l hl1 hl2 using hcov
  have huniq : ∀ A ∈ P, ∀ i ∈ A, l i = A := fun A hA i hi => iter_eq_of_mem hP (hl1 i) hA (hl2 i) hi
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Finset (Fin n)), Q = P.toFinset.filter fun A => A ≠ ∅ := ⟨_, rfl⟩
  have hQcard : Q.card = nBlocks P := by
    rw [hQ]
    exact hP.card_blocks
  have hQP : ∀ A ∈ Q, A ∈ P ∧ A ≠ ∅ := by
    intro A hA
    rw [hQ] at hA
    exact ⟨List.mem_toFinset.1 (mem_filter.1 hA).1, (mem_filter.1 hA).2⟩
  have himg : Q ⊆ univ.image l := by
    intro A hA
    obtain ⟨hAP, hne⟩ := hQP A hA
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
    exact mem_image.2 ⟨i, mem_univ i, huniq A hAP i hi⟩
  -- a block that a gate joins to another one is in conflict with this gate
  have hsub : ∀ σ : Equiv.Perm (Fin n), Rqc.hitLabels n (l ∘ σ) Q ⊆ conflictSet P
      (matchLayer σ) := by
    intro σ A hA
    have hAQ := Rqc.hitLabels_subset n _ _ hA
    have hAP := (hQP A hAQ).1
    obtain ⟨e, he, hne, h⟩ := exists_edge_of_mem_hitLabels l σ _ hA
    have hc : IsConflict A e := by
      rcases h with h | h
      · have h1 : e.1.1 ∈ A := by
          rw [h]
          exact hl2 _
        exact Or.inl ⟨h1, fun h' => hne (h.symm.trans (huniq A hAP _ h').symm)⟩
      · have h1 : e.1.2 ∈ A := by
          rw [h]
          exact hl2 _
        exact Or.inr ⟨fun h' => hne ((huniq A hAP _ h').trans h), h1⟩
    rw [hQ] at hAQ
    exact mem_filter.2 ⟨hAQ, e, he, hc⟩
  have hx1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hz0])
  have h := mean_matchingBlock_le l himg (Real.exp_pos (-z)).le hx1
    (fun S => Real.exp (-(z * (conflictSet P S).card))) fun σ => by
      have hcard : ((Rqc.hitLabels n (l ∘ σ) Q).card : ℝ) ≤
          (conflictSet P (matchLayer σ)).card := by
        exact_mod_cast card_le_card (hsub σ)
      have hm := mul_le_mul_of_nonneg_left hcard hz0
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith only [hm])
  rw [hQcard] at h
  refine h.trans ?_
  -- `(1 + exp (-z)) / 2 ≤ exp (-z / 4)`
  have hb : (1 + Real.exp (-z)) / 2 ≤ Real.exp (-(z / 4)) := by
    have h3 := Rqc.exp_neg_le_one_sub_half hz0 (by linarith only [hz1])
    have h4 := Real.add_one_le_exp (-(z / 4))
    linarith only [h3, h4]
  have hb0 : 0 ≤ (1 + Real.exp (-z)) / 2 := by
    have := Real.exp_pos (-z)
    linarith only [this]
  have hN : (nBlocks P : ℝ) ≤ 2 * ((nBlocks P - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : nBlocks P ≤ 2 * (nBlocks P - 1))
  have hNz := mul_le_mul_of_nonneg_right hN hz0
  calc ((1 + Real.exp (-z)) / 2) ^ (nBlocks P - 1) ≤ Real.exp (-(z / 4)) ^ (nBlocks P - 1) :=
        pow_le_pow_left₀ hb0 hb _
    _ = Real.exp (((nBlocks P - 1 : ℕ) : ℝ) * -(z / 4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(1 / 8 * z * nBlocks P)) := Real.exp_le_exp.2 (by linarith only [hNz])

/-! ## The averaged layer -/

/-- After the averaged layer, a linear map has at most the average of the squared norms for the
fixed matchings. -/
theorem hsN_map_layerAvg_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (E : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (E (layerAvg t 0 α V)) ≤ (matchingBlock n).mean fun S => hsN (E (chanList t 0 α S V)) := by
  have hw1 : ∑ _σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) = 1 := (matchingBlock n).sum_prob
  have hc : ((1 / (n.factorial : ℝ) : ℝ) : ℂ) = (n.factorial : ℂ)⁻¹ := by
    rw [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  have e : E (layerAvg t 0 α V) = ∑ σ : Equiv.Perm (Fin n),
      ((1 / (n.factorial : ℝ) : ℝ) : ℂ) • E (chanList t 0 α (matchLayer σ) V) := by
    unfold layerAvg
    rw [map_smul, map_sum, smul_sum, hc]
  have h := hsN_sum_smul_le (w := fun _ : Equiv.Perm (Fin n) => 1 / (n.factorial : ℝ))
    (fun _ => by positivity) hw1
    fun σ => E (chanList t 0 α (matchLayer σ) V)
  rw [e]
  exact h

/-- **One more random matching** improves an exponential bound at the rate `1/8`, for partitions
with at least two nonempty blocks. -/
theorem stepGain_matchOut (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) :
    StepGain (1 / 8) 2 (fun P => hsN (partCE t α P (matchOut t 0 α n s Y)))
      fun P => hsN (partCE t α P (matchOut t 0 α n (s + 1) Y)) := by
  refine stepGain_of_mean t α hq (matchingBlock n)
    (fun P hP h2 z hz0 hz1 => mean_exp_conflictSet_le hP h2 hz0 hz1) (matchOut t 0 α n s Y)
    fun P => ?_
  show hsN (partCE t α P (matchOut t 0 α n (s + 1) Y)) ≤ _
  rw [matchOut_succ]
  exact hsN_map_layerAvg_le t α (partCE t α P) _

end StrongKDesign

end
