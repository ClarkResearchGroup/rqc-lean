import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.MatchingIsoperimetry
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.Isoperimetry
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.DepthLowerStatement
import Designs.TwoCopies.MeasurableError.Proof
import Designs.TwoCopies.VoterReduction.LightConeProof
import Misc.Designs.Architectures.Grid.GridDBrickworkStatement
import Misc.Designs.StrongDesign.ProofMeasurable
import Misc.Designs.StrongDesign.StrongAssembly

/-!
# Explicit depth bound for brickwork on a `D`-dimensional grid: proof (part not on the main line)

Split off from `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/MatchingIsoperimetry.lean`, which keeps what the main
line uses.

## Main results

* `StrongDesign.GridD.hasWindows_gridD`: `D`-grid windows are windows (`isWindow_of_gridD`,
  `Designs/Graphs/GridDAdj.lean`) with the matching bound of `fD D`.
* `StrongDesign.gridDBrickwork : GridDBrickwork`, `StrongDesign.gridDBrickworkMeas : GridDBrickworkMeas`: through
  `tau_le_3b` and `strongDesignTheoremMeas` with `f = fD D`.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.GridD

variable {D L : ℕ}

/-! ## Assembly -/

theorem hasWindows_gridD (hD : 1 ≤ D) (hL : 2 ≤ L) {M R : ℕ} (S : Fin M → Edge (L ^ D))
    (h : HasWindows S R (IsGridDWindow L D)) :
    HasWindows S R (fun B => IsWindow B ∧ MatchingBound (L ^ D) (fD D) B) :=
  hasWindows_mono (fun B hB => ⟨isWindow_of_gridD (by omega) hB, matchingBound_gridD hD hL B hB⟩) h

theorem bound_gridD (hD : 1 ≤ D) {R : ℕ} {ε : ℝ}
    (hR : 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ R) :
    54 * sigmaF (L ^ D) (fD D) + 97 * Real.log (((L ^ D : ℕ) : ℝ) ^ 2 / ε) + 510 ≤ R := by
  have h1 := sigma_le (L := L) hD
  have hlog := Real.log_two_gt_d9
  have h2 : 54 * ((D : ℝ) ^ 2 * L / Real.log 2) ≤ 78 * (D : ℝ) ^ 2 * L := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ (D : ℝ) ^ 2 * L := by positivity
    nlinarith
  have e : ((L ^ D : ℕ) : ℝ) ^ 2 = (L : ℝ) ^ (2 * D) := by push_cast; ring
  rw [e]
  linarith

end StrongDesign.GridD

namespace StrongDesign

open GridD

/-- `D`-dimensional brickwork: `R ≥ 78 D² L + 97 log(L^(2D)/ε) + 510` grid windows give `τ(S), τ(S^rev) ≤ ε`. -/
theorem gridDBrickwork : GridDBrickwork := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR
  have hn := two_le_pow hD hL
  have hW' := hasWindows_gridD hD hL S hW
  have hR' := bound_gridD hD hR
  refine ⟨tau_le_3b S (fD D) ε hn hq hε hε1 (admissible_fD _ hD) hW' hR',
    tau_le_3b (rev S) (fD D) ε hn hq hε hε1 (admissible_fD _ hD) ?_ hR'⟩
  exact hasWindows_rev_of (fun B hB => ⟨isWindow_reverse hB.1, matchingBound_reverse hB.2⟩) hW'

/-- `D`-dimensional brickwork in measurable error. -/
theorem gridDBrickworkMeas : GridDBrickworkMeas := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR
  exact strongDesignTheoremMeas (L ^ D) q M R S (fD D) ε (two_le_pow hD hL) hq hε hε1 (admissible_fD _ hD)
    (hasWindows_gridD hD hL S hW) (bound_gridD hD hR)

end StrongDesign
