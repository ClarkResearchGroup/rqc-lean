import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.TwoCopies.WeightFunction.CutConstants
import Designs.Strong.Additive.SecondMoments.RandomEdges.VolumeStatement

/-!
# Strong 2-designs from i.i.d. edges under a volume bound: proofs

Proves the Props of `VolumeStatement.lean` through the core criteria.

## Main results

* `theoremUVolTau : TheoremUVolTau`: the influence criterion for a mixed pair. The potential of Theorem U, with
  Lemma B(b) (`lemmaBb`), bounds the expected number of inactive sites (`theoremU_inactive`).
* `strongDesignRandomEdgeVol : StrongDesignRandomEdgeVol`: `theoremUVolTau` for a mixed pair, and the connectivity
  criterion with the cut constant `w_min` (`wmin_le_cutW`, `Boundary.same_le_rate`) for two queries in the same
  direction.
-/

noncomputable section

namespace StrongDesign

/-- Theorem U, explicit form with a volume bound `Ω`. -/
theorem theoremUVolTau : TheoremUVolTau := by
  intro n q _ G w lam Ω wmin ε hq hn hG hs hl1 hl2 hΩ hwmin hwe hε hε1 T hT Q₁ Q₂ hQ α _ _ x
  have hl0 : 0 < lam := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
  have hΩpos : 0 < Ω := by linarith
  have hκB := lemmaBb n q G w lam Ω wmin hq hn hG hs hl1 hl2 hΩ hwmin.le hwe
  have hr := Fw_rate_nonneg hq hn hG hs hl1 hl2 hκB
  have hm0 := m0U_pos q lam hl2
  have hc := cU_pos q lam hl2
  have hκpos : 0 < kappaB q lam wmin Ω := by
    unfold kappaB
    have : 0 < min 1 (lam / (m0U q lam + 1)) := lt_min one_pos (by positivity)
    positivity
  set x' := cU q lam * kappaB q lam wmin Ω with hx'
  have hx0 : 0 < x' := mul_pos hc hκpos
  have hx1 : x' ≤ 1 := by linarith
  have hT' : (G.diam : ℝ) * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) ≤ x' * T := by
    have := (div_le_iff₀ hx0).1 hT
    linarith
  rw [Boundary.annAdvantage_eq_concat w hs.1 hs.2.1]
  refine (RandomSchedule.advantage_mixed_le_inactive hq hn _ Q₁ Q₂ hQ x).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => Ω ^ 2 * lam ^ G.diam * (1 - x') ^ T) fun y _ => ?_).trans ?_
  · rw [Boundary.mean_ex_edgeBlock hs.1 hs.2.1]
    exact theoremU_inactive hq hn hG hs hl1 hl2 hΩ hκB T {y}
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact tail_le hn0 hΩpos hl0 G.diam hx0 hx1 hε T hT'

/-- Strong 2-design from i.i.d. edges of a connected graph with a volume bound `Ω`: the threshold of
`TheoremUVolTau` and `T ≥ randSameTimeCut n q w_min ε` give advantage `≤ ε` for every two-query experiment. -/
theorem strongDesignRandomEdgeVol : StrongDesignRandomEdgeVol := by
  intro n q _ G w lam Ω wmin ε hq hn hG hS hlam1 hlamq hΩ hwmin hwe hε hε1 T hTm hTs Q₁ Q₂ α _ _ x
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine Boundary.same_le_rate hq hn w hS.1 hS.2.1 hwmin (fun A hA => wmin_le_cutW hG w hS.1 hwe hA) hε hε1 T
      (le_trans ?_ hTs) Q₁ Q₂ hQ x
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h35 : Real.log (n / ε) ≤ Real.log (35 * n / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith only [hn0]) hε.le)
    unfold randSameTimeCut
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h35 (by positivity)) hwmin.le
  · exact theoremUVolTau n q G w lam Ω wmin ε hq hn hG hS hlam1 hlamq hΩ hwmin hwe hε hε1 T hTm Q₁ Q₂ hQ α x

end StrongDesign

end
