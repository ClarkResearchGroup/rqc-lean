import StrongDesign.BridgeBE
import StrongDesign.Core.Windows
import StrongDesign.StrongAssembly

/-!
# Proofs of the statements of `StrongDesign/StrongStatement.lean`

`sameTypeWindows` (`BridgeBE.lean`) is `theorem1Same` with the relative-error bound of
`BlockEquilibration.designCorollary`. `strongDesignTheorem` and `strongDesignBoundedDegree` combine it with the
mixed-type bounds (`StrongAssembly.lean`). `strongDesignUniversal` is `wallBlocks` with the wall function `f = 1`: a
connected window meets at least one conflict from every non-absorbed set (`wallCost_pos`).
-/

namespace StrongDesign

/-- Strong 2-design, Theorem 3b route. -/
theorem strongDesignTheorem : StrongDesignTheorem := strongDesignTheorem_of sameTypeWindows

/-- Strong 2-design for any architecture, from the block criterion. -/
theorem strongDesignUniversal : StrongDesignUniversal := by
  intro n q _ L R S ε hn hq hε hε1 hW hR Q₁ Q₂ α _ _ x
  have hf : AdmissibleF n fun _ => (1 : ℝ) := ⟨fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩
  have hsig : sigmaF n (fun _ => (1 : ℝ)) = ((n / 2 : ℕ) : ℝ) := by
    simp [sigmaF]
  refine FixedSchedule.advantage_le_of_windows hq hn S _ hf hε hε1
    (hasWindows_mono (fun B hB A hA => ?_) hW) (by rw [hsig]; exact hR) Q₁ Q₂ x
  exact_mod_cast wallCost_pos hB hA

/-- Strong 2-design on graphs of bounded degree, Theorem W route. -/
theorem strongDesignBoundedDegree : StrongDesignBoundedDegree := strongDesignBoundedDegree_of sameTypeWindows

end StrongDesign
