import Designs.TwoCopies.MeasurableError.Proof
import Misc.Designs.Architectures.Grid.GridProof
import Misc.Designs.Architectures.Grid.StrongStatement
import Misc.Designs.Architectures.Grid.GridStatement
import Misc.Designs.StrongDesign.StrongAssembly

/-!
# Strong additive-error 2-designs on the two-dimensional grid: proofs

Proofs of the statements of `Misc/Designs/Architectures/Grid/StrongStatement.lean`.

## Main results

* `StrongDesign.strongDesignGrid_of`: `SameTypeWindows → StrongDesignGrid`. Same-type pairs: a grid window is a window
  (`Grid.isWindow_of_grid`) and `sameTypeCount_le` bounds the window count; mixed pairs: `gridBrickwork`
  (`Misc/Designs/Architectures/Grid/GridProof.lean`) and `mixed_le`
  (`Designs/TwoCopies/ConflictCounts/WindowTools.lean`).
* `StrongDesign.strongDesignGrid : StrongDesignGrid` (with `sameTypeWindows`,
  `Designs/TwoCopies/VoterReduction/ConnectedBlocksBridge.lean`).
* `StrongDesign.strongDesignGridMeas : StrongDesignGridMeas` (`measErrLe_of_advantage`,
  `Designs/TwoCopies/MeasurableError/Proof.lean`).
-/

open Real

noncomputable section

namespace StrongDesign

theorem strongDesignGrid_of (h : SameTypeWindows) : StrongDesignGrid := by
  intro L q M R _ S ε hL hq hε hε1 hW hR Q₁ Q₂ α _ _ x
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLL : 2 ≤ L * L := by nlinarith
  have hWin : HasWindows S R IsWindow := hasWindows_mono (fun B hB => Grid.isWindow_of_grid (by omega) hB) hW
  have hb : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  have e : Real.log ((L : ℝ) ^ 4 / ε) = 4 * Real.log L + Real.log (1 / ε) := by
    rw [Real.log_div (by positivity) hε.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  by_cases hfw : Q₁.forward = Q₂.forward
  · refine h (L * L) q M R S ε hLL hq hε hε1 hWin ?_ Q₁ Q₂ hfw α x
    refine (sameTypeCount_le (L * L) q ε (by omega) hq hε hε1).trans ?_
    have e2 : Real.log ((L * L : ℕ) : ℝ) = 2 * Real.log L := by
      push_cast; rw [Real.log_mul (by positivity) (by positivity)]; ring
    rw [e] at hR
    rw [e2]
    linarith
  · have hlog : 0 ≤ Real.log ((L : ℝ) ^ 4 / ε) := by rw [e]; linarith
    have hR1 := one_le_of_ge_510 (a := 756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε)) (by positivity) hR
    have hT := Grid.everyTouched_of hLL S hR1 hWin
    obtain ⟨h1, h2⟩ := gridBrickwork L q M R S ε hL hq hε hε1 hW hR
    exact mixed_le hq S hT ε h1 h2 Q₁ Q₂ hfw α x

/-- Strong 2-design for 2D brickwork. -/
theorem strongDesignGrid : StrongDesignGrid := strongDesignGrid_of sameTypeWindows

theorem strongDesignGridMeas : StrongDesignGridMeas := by
  intro L q M R _ S ε h1 h2 h3 h4 h5 h6
  exact measErrLe_of_advantage (strongDesignGrid L q M R S ε h1 h2 h3 h4 h5 h6)

end StrongDesign
