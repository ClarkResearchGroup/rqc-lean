import StrongDesign.RandomEdge.ProofStrong
import StrongDesign.RandomEdge.VolStatement

/-!
# Strong 2-designs from i.i.d. edges under a volume bound: proofs

Proves the Props of `RandomEdgeVolStatement.lean`. The proofs are those of `theoremUTau_of` (`Misc/StrongDesign/RandomEdge/TheoremU.lean`) and
`strongDesignRandomEdgeDeg` (`ProofRandomStrong.lean`) with the volume bound `Ω` as a hypothesis in place of
`omegaDegree`.

## Main results

* `theoremUVolTau : TheoremUVolTau`: Theorem U (`theoremU_aux`) with Lemma B(b) (`lemmaBb`) and `tail_le`.
* `strongDesignRandomEdgeVol : StrongDesignRandomEdgeVol`: `theoremUVolTau` for mixed types; for same types
  `annAdvantage_same_le` with Theorem R at cut constant `w_min` (`wmin_le_cutW`).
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
  obtain ⟨hr, hbar⟩ := theoremU_aux n q G w lam Ω _ hq hn hG hs hl1 hl2 hΩ hκB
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
  have hsum := annAdvantage_le_sum_abar hq hn w hs.1 hs.2.1 T Q₁ Q₂ hQ α x
  refine hsum.trans ?_
  calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, Ω ^ 2 * lam ^ G.diam * (1 - x') ^ T :=
        Finset.sum_le_sum fun y _ => hbar T _
    _ = (n : ℝ) * (Ω ^ 2 * lam ^ G.diam * (1 - x') ^ T) := by simp
    _ ≤ ε := tail_le hn0 hΩpos hl0 G.diam hx0 hx1 hε T hT'

/-- Strong 2-design from i.i.d. edges of a connected graph with a volume bound `Ω`: the threshold of
`TheoremUVolTau` and `T ≥ randSameTimeCut n q w_min ε` give advantage `≤ ε` for every two-query experiment. -/
theorem strongDesignRandomEdgeVol : StrongDesignRandomEdgeVol := by
  intro n q _ G w lam Ω wmin ε hq hn hG hS hlam1 hlamq hΩ hwmin hwe hε hε1 T hTm hTs Q₁ Q₂ α _ _ x
  have hw0 : ∀ e, 0 ≤ w e := hS.1
  have hw1 : ∑ e, w e = 1 := hS.2.1
  have hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → wmin ≤ cutW w A := fun A hA => wmin_le_cutW hG w hw0 hwe hA
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hcb := isCutBound_gateW_of_le w hw0 hw1 hwmin.le hcut
    have hK : ∀ σ τ, BlockEquilibration.parity σ = BlockEquilibration.parity τ →
        (BlockEquilibration.avgKernel (q : ℝ) (gateW w) ^ T) σ τ ≤
          (1 + ε / 2) * BlockEquilibration.sectorWeight (q : ℝ) τ := by
      intro σ τ h
      have hR := BlockEquilibration.theoremRDepth n (q : ℝ) (gateW w) wmin (ε / 2) hn hq' hcb hwmin
        (by positivity) (by linarith) T ((theoremR_threshold_le_cut hq hn hwmin hε).trans hTs) σ τ h
      have h1 := (abs_le.1 hR).2
      have hs := BlockEquilibration.sectorWeight_pos hq' τ
      rw [← div_le_iff₀ hs]
      linarith
    have := annAdvantage_same_le hq hn w hw0 hw1 T (by positivity) hK
      (sum_offSite_pow_le_cut hq hn w hw0 hw1 hwmin (fun v => hcut {v} (not_absorbed_singleton hn v)) hε hε1 hTs)
      Q₁ Q₂ hQ x
    linarith
  · exact theoremUVolTau n q G w lam Ω wmin ε hq hn hG hS hlam1 hlamq hΩ hwmin hwe hε hε1 T hTm Q₁ Q₂ hQ α x

end StrongDesign

end
