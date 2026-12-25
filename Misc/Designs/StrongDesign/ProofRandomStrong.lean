import Designs.TwoCopies.WeightFunction.CutConstants
import Misc.Designs.StrongDesign.RandomEdge.ProofStrong
import Misc.Designs.StrongDesign.RandomStrongStatement
import Misc.Designs.StrongDesign.RandomEdge.Proof

/-!
# Strong 2-designs from i.i.d. edges of a bounded-degree graph: proof

Proves `strongDesignRandomEdgeDeg : StrongDesignRandomEdgeDeg` (`Misc/Designs/StrongDesign/RandomStrongStatement.lean`) with
Theorem U at `Δ − 1 < λ < q²` (`theoremUTau`) for mixed types and the cut constant `c_G = w_min` for same types: on a
connected graph every non-absorbed set is crossed by an edge, whose two orientations carry weight `≥ w_min`
(`wmin_le_cutW`). The helpers are in `Misc/Designs/StrongDesign/ProofRandomStrong.lean`.

## Main results

* `strongDesignRandomEdgeDeg : StrongDesignRandomEdgeDeg`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- Strong 2-design from i.i.d. edges of a graph of maximum degree `Δ`: the threshold of `TheoremUTau` and
`T ≥ randSameTimeCut n q w_min ε` give advantage `≤ ε` for every two-query experiment. -/
theorem strongDesignRandomEdgeDeg : StrongDesignRandomEdgeDeg := by
  intro n q _ G _ w Δ lam wmin ε hq hn hG hS hdeg hlam1 hlamΔ hlamq hwmin hwe hε hε1 T hTm hTs Q₁ Q₂ α _ _ x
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
  · exact theoremUTau n q G w Δ lam wmin ε hq hn hG hS hdeg hlam1 hlamΔ hlamq hwmin hwe hε hε1 T hTm Q₁ Q₂ hQ α x

end StrongDesign
