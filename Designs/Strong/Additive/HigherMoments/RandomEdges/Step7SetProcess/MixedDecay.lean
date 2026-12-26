import Designs.Graphs.IntervalBlocks
import Designs.KCopies.Step6DefectShrinks.StartValue
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Decay
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneGate

/-!
# The step hypothesis of the set process for random edges

`setChain_decay_cut` (`Decay.lean`) is applied to the trajectory `σ t = Φ^t σ₀` of the random-edge channel on a connected
graph `G` in `PolynomialInK/MixedDecay.lean`. This file has the hypothesis on one step. The numbers `sdR`, `sdB0`,
`sdCS`, `sdB` are in `Designs/Constants/PairDefectBasic.lean`.

## Main results

* `sd_hstep`: the step hypothesis along the shifted trajectory.
-/

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The step hypothesis of `setChain_decay_cut` along `t ↦ Φ^{a+t} ρ0`. -/
theorem sd_hstep (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : 0 < reE G) {ρ0 : LatM} (hρ0 : ρ0.PosDef) (a L : ℕ) (H D : ℕ → Finset (Fin n) → ℝ)
    (hH : ∀ s A, H s A =
      bellHq α sdR (stepBeta (sdB0 q k) 36) A (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρ0))
    (hD : ∀ s S, D s S = Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρ0)
      (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρ0))) :
    ∀ s A, 1 ≤ A.card → A.card < L →
      H (s + 1) A ≤ (1 - (SetChain.bd G A).card / (reE G : ℝ)) * H s A
        + stepLam q (1 / 8) / (2 * (reE G : ℝ)) *
            ∑ p ∈ SetChain.bd G A, (H s (A.erase p.1) + H s (insert p.2 A))
        + sdCS q k r r' / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, D s (insert p.2 A) := by
  have hpd := posDef_annChanW (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) a hρ0
  have hK : bellK0 r r' ≤ k := by
    unfold bellK0
    exact_mod_cast hrk
  have hlog := log_nonneg_of_two_le hq
  have hB0 : 16 * bellK0 r r' * Real.log q ≤ 1 / 8 * sdB0 q k := by
    unfold sdB0
    nlinarith
  refine bellHq_hstep hq (by linarith [one_le_sdR]) (m := 96) (by norm_num) (by unfold sdR; norm_num)
    (t := 1 / 65) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB0 G hE
    hpd H D (fun s A => by rw [hH, annChanW_add]) (fun s S => by rw [hD, annChanW_add]) L

end StrongKDesign

end
