import Misc.Designs.Sharpenings.Expansion
import Misc.Designs.Sharpenings.HypercubeStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeWall

/-!
# Theorem V: the strong 2-design on the hypercube

Sharpens (in the constants, when `q` is large) the main-line theorem `StrongDesign.twoDesignHypercube`
(`Designs/Strong/Additive/SecondMoments/Architectures.lean`). Statements in
`Misc/Designs/Sharpenings/HypercubeStatement.lean`. `strongDesignHypercube_of` applies
`strongDesignExpansion` (`Misc/Designs/Sharpenings/Expansion.lean`) with wall expansion `h = 1`; with Lemma C(d),
`hypercubeWall` (`Designs/Strong/Additive/SecondMoments/Sweeps/HypercubeWall.lean`), it gives `strongDesignHypercube`.
The measurable-error version follows from `measErrLe_of_advantage` (`Designs/TwoCopies/MeasurableError/Proof.lean`).

## Main results

* `strongDesignHypercube_of : HypercubeWall → StrongDesignHypercube`.
* `strongDesignHypercube : StrongDesignHypercube`.
* `strongDesignHypercubeMeas : StrongDesignHypercubeMeas`.
-/

noncomputable section

namespace StrongDesign

section Cor

open Finset
open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof StrongDesign.VProof

/-- Strong 2-design on the hypercube (from Lemma C(d)). -/
theorem strongDesignHypercube_of (hH : HypercubeWall) : StrongDesignHypercube := by
  intro d q _ L R S ε hd hq hε hε1 hW hR hcnt Q₁ Q₂ α _ _ x
  have hn : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  refine strongDesignExpansion (2 ^ d) q L R S 1 ε hn hq one_pos le_rfl hε hε1 ?_ ?_ hcnt Q₁ Q₂ α x
  · refine hasWindows_mono (fun B hB A _ => ?_) hW
    obtain ⟨σ, rfl⟩ := hB
    rw [one_mul]; exact_mod_cast hH d σ A
  · push_cast; rw [mul_one]; exact hR

end Cor

theorem strongDesignHypercube : StrongDesignHypercube := strongDesignHypercube_of hypercubeWall

section Meas

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

theorem strongDesignHypercubeMeas : StrongDesignHypercubeMeas := by
  intro d q _ L R S ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignHypercube d q L R S ε h1 h2 h3 h4 h5 h6 h7)

end Meas

end StrongDesign
