import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.StepLoads

/-!
# Error term and stops of the one-gate step

## Main results

* `phi`: the error term of the one-gate step.
* `stopS_le`: the stops from one active set are at most the stops that fill a class plus those at the size cut-off.
* `shift_arith`: the arithmetic of splitting off one gate.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## Assembly of the one-gate step -/

/-- The error term of the one-gate step: the number of classes, and `n² ρ^K` at the cut level `c`. -/
def phi (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c κ K : ℕ) (ρ : ℝ) : ℝ :=
  if κ = c then (n : ℝ) ^ 2 * ρ ^ K else (classes G κ).card

/-- `phi0` is at most `phi`. -/
theorem phi0_le_phi (c κ K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : phi0 G c κ ≤ phi G c κ K ρ := by
  unfold phi0 phi
  split_ifs
  · positivity
  · exact le_rfl

/-- The stops at one active set are at most a constant times `stopClass` plus `stopSize`; at the cut level `c` only
`stopSize` occurs. -/
theorem stopS_le (hd : d.Valid) (Y : DecayData d G) {c κ K : ℕ} {b₁ C₁ : ℝ} (hgeo : Geo d G c K) (hb₁ : 1 ≤ b₁)
    (hC₁ : 0 ≤ C₁) (hH : ∀ t A, Y.H t A ≤ C₁ * b₁ ^ A.card) (t : ℕ) {s : State (Fin n)} (hs : Act G κ K s.1) :
    stopS Y κ K t s ≤ C₁ * ((if κ = c then 0 else 1) * stopClass d G κ K b₁ s + stopSize d G κ K b₁ s) := by
  classical
  have hE := hgeo.E_pos
  have hc0 : 0 ≤ d.lam / (2 * G.edgeFinset.card) := div_nonneg hd.lam_pos.le (by positivity)
  obtain ⟨hne, hK, z, hz⟩ := hs
  have key : ∀ p ∈ bd G s.1, (if Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 s.1) then Y.H t (insert p.2 s.1) else 0)
      ≤ C₁ * ((if κ = c then 0 else 1) *
          (if insert p.2 s.1 ∈ classes G κ ∧ (insert p.2 s.1).card ≤ K then b₁ ^ (insert p.2 s.1).card else 0) +
        (if Linked G κ p.1 p.2 ∧ (insert p.2 s.1).card = K then b₁ ^ (insert p.2 s.1).card else 0)) := by
    intro p hp
    obtain ⟨hp1, hp2, -⟩ := mem_bd.1 hp
    have hcard : (insert p.2 s.1).card = s.1.card + 1 := card_insert_of_notMem hp2
    have hpow : 0 ≤ b₁ ^ (insert p.2 s.1).card := pow_nonneg (by linarith) _
    have hH' := hH t (insert p.2 s.1)
    have hH0 : 0 ≤ C₁ * b₁ ^ (insert p.2 s.1).card := mul_nonneg hC₁ hpow
    by_cases hL : Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 s.1)
    · rw [ite_eq_left hL]
      by_cases hk : (insert p.2 s.1).card = K
      · have hs2 : (if Linked G κ p.1 p.2 ∧ (insert p.2 s.1).card = K then b₁ ^ (insert p.2 s.1).card else 0) =
            b₁ ^ (insert p.2 s.1).card := ite_eq_left ⟨hL.1, hk⟩
        rw [hs2, mul_add]
        have : 0 ≤ C₁ * ((if κ = c then (0 : ℝ) else 1) * (if insert p.2 s.1 ∈ classes G κ ∧
            (insert p.2 s.1).card ≤ K then b₁ ^ (insert p.2 s.1).card else 0)) := by
          split_ifs <;> simp [hH0]
        linarith
      · have hlt : (insert p.2 s.1).card < K := by omega
        have hsub : insert p.2 s.1 ⊆ cls G κ z := by
          refine insert_subset ?_ hz.1
          exact mem_cls.2 ((linked_equivalence G κ).trans (mem_cls.1 (hz.1 hp1)) hL.1)
        have heq : insert p.2 s.1 = cls G κ z := by
          by_contra hne'
          exact hL.2 ⟨insert_nonempty _ _, hlt, z, lt_of_le_of_ne hsub hne'⟩
        have hκ : κ ≠ c := by
          rintro rfl
          have h := hgeo.Kn
          rw [heq, cls_eq_univ hgeo.cut, card_univ, Fintype.card_fin] at hlt
          omega
        rw [ite_eq_right hκ, ite_eq_left ⟨heq ▸ cls_mem_classes κ z, hlt.le⟩, ite_eq_right (fun h => hk h.2)]
        linarith
    · rw [ite_eq_right hL]
      refine mul_nonneg hC₁ ?_
      split_ifs <;> simp [hpow]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum key) hc0
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter, ← sum_filter] at h
  rw [stopS, stopClass, stopSize]
  refine h.trans (le_of_eq ?_)
  ring

/-- Arithmetic for `LS_shift`: solve `L = Z + (1 + x) Q` for an upper bound on `Q`. -/
theorem shift_arith {x L Z Q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (h : L = Z + (1 + x) * Q) : Q ≤ (1 - x / 2) * L - Z / 2 := by
  have h1 : 0 ≤ L * (x * (1 - x)) := mul_nonneg hL (mul_nonneg hx0 (by linarith))
  have h2 : 0 ≤ Z * (1 - x) := mul_nonneg hZ (by linarith)
  have h3 : (1 + x) * Q ≤ (1 + x) * ((1 - x / 2) * L - Z / 2) := by linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

end StrongKDesign.ScaleChain
