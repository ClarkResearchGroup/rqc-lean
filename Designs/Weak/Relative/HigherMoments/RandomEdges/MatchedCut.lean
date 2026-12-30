import Designs.CutBounds.OneCut
import Designs.Operational.Graph
import Designs.Weak.Relative.HigherMoments.BoundaryExamples
import Designs.Weak.Relative.HigherMoments.RandomEdges.Boundary

/-!
# Random gates: from weak `2`-designs to weak `k`-designs with relative error, for every distribution

The statement `RelRandomEdgeMatchedCut` is in `Results/Weak/Relative/HigherMomentsBoundary.lean`.

## Main results

* `log_le_of_isWeakDesign`: if `T` random gates form a weak `2`-design with additive error `ε ≤ 1/4`, then
  `log (1/ε) ≤ 4 T · cutW w A` for every nonempty proper set `A`.
* **`relRandomEdgeMatchedCut : RelRandomEdgeMatchedCut`**.

**Proof idea.** By the lemma `c = log (1/ε) / (4 T₂)` is a lower bound for the weight across every set. With this
`c` the term `log (1/ε) / c` in `relRandomEdgeBoundary` is `4 T₂`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- If `T` random gates on `n ≥ 3` sites form a weak `2`-design with additive error `ε ≤ 1/4`, then
`log (1/ε) ≤ 4 T · cutW w A` for every nonempty proper set `A` of sites. -/
theorem log_le_of_isWeakDesign (hq : 2 ≤ q) (hn : 3 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {T : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4) (h : ApproxDesign.IsWeakDesign (ApproxDesign.randomEdgeLaw q w T) 2 ε)
    {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) : Real.log (1 / ε) ≤ 4 * T * cutW w A := by
  have h1 := log_le_of_parErrLe hq hn hw0 hw1 hA hA' hε
    (ApproxDesign.parErrLe_iidLawW_of_isWeakDesign (by omega) hw0 h)
  linarith only [h1]

/-- The proof of `RelRandomEdgeMatchedCut`. -/
theorem relRandomEdgeMatchedCut : RelRandomEdgeMatchedCut := by
  intro q hq
  obtain ⟨C, hC, hmain⟩ := relRandomEdgeBoundary q hq
  refine ⟨4 * C, by positivity, ?_⟩
  intro n k T₂ T w h ε hn hk hkn hε hε4 hw0 hw1 hh hcut h₂ hT
  have hcutT := fun A hA hA' => log_le_of_isWeakDesign (A := A) hq hn hw0 hw1 hε4 h₂ hA hA'
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (by
    rw [one_lt_div hε]
    linarith only [hε4])
  have hT₂ : (0 : ℝ) < T₂ := by
    rcases Nat.eq_zero_or_pos T₂ with h0 | h0
    · have hne : ({⟨0, by omega⟩} : Finset (Fin n)) ≠ Finset.univ := fun h => by
        have := congrArg Finset.card h
        simp at this
        omega
      have h1 := hcutT _ (Finset.singleton_nonempty _) hne
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at h1
      exact absurd h1 (not_le.2 hl)
    · exact_mod_cast h0
  have hc : 0 < Real.log (1 / ε) / (4 * T₂) := by positivity
  refine hmain n k T w (Real.log (1 / ε) / (4 * T₂)) h ε (by omega) hk hkn hε (by linarith only [hε4]) hc
    (isCutBoundE_of_cutW hw0 hw1 hc.le fun A hA hA' => ?_) hh hcut (le_trans ?_ hT)
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact hcutT A hA hA'
  · rw [div_div_cancel₀ hl.ne', mul_comm 4 C, mul_assoc]
    have hU : 0 ≤ (k + Real.log n) / h :=
      div_nonneg (add_nonneg k.cast_nonneg (Real.log_natCast_nonneg n)) hh.le
    exact mul_le_mul_of_nonneg_left (by linarith only [hU]) hC.le

end StrongKDesign

end
