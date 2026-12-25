import Misc.Designs.Sharpenings.UniversalStatement
import Designs.TwoCopies.MeasurableError.Proof
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.StrongAssembly
import Misc.Designs.StrongDesign.Theorem3a

/-!
# Any architecture with connected windows: the sharper window count

Sharpens the main-line theorem `StrongDesign.strongDesignUniversal`
(`Designs/TwoCopies/WeightFunction/WindowDesigns.lean`): `3.11 (n − 2) + 4.49 log (n/ε)` windows in place of about
`11.6 n + 26 log (2n/ε)`, with a separate proof (mixed pairs from Theorem 3a, `corollary3aNumeric`; same-type pairs from
`sameTypeWindows`).

## Main results

* `StrongDesign.strongDesignUniversalSharp`, `strongDesignUniversalSharpMeas`.
-/

open Real

noncomputable section

namespace StrongDesign

theorem tau_le_3a {n q L R : ℕ} [NeZero q] (S : Fin L → Edge n) (ε : ℝ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : HasWindows S R IsWindow) (hT : EveryTouched S)
    (hR : 3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε) ≤ R) : tau (q := q) S ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
  refine corollary3aNumeric n q L R S y (ε / n) hq hn (by positivity) ?_ hW ?_
  · rw [div_le_one hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  · rw [one_div_div]; exact hR

theorem strongDesignUniversalSharp_of (h : SameTypeWindows) : StrongDesignUniversalSharp := by
  intro n q _ L R S ε hn hq hε hε1 hW hR hcnt Q₁ Q₂ α _ _ x
  by_cases hfw : Q₁.forward = Q₂.forward
  · exact h n q L R S ε hn hq hε hε1 hW hcnt Q₁ Q₂ hfw α x
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log (n / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    have hR1 : 1 ≤ R := by
      have : (0 : ℝ) < R := by nlinarith
      exact_mod_cast this
    have hT := Grid.everyTouched_of hn S hR1 hW
    have hW' := hasWindows_rev_of (fun B hB => isWindow_reverse hB) hW
    refine mixed_le hq S hT ε (tau_le_3a S ε hn hq hε hε1 hW hT hR) ?_ Q₁ Q₂ hfw α x
    exact tau_le_3a (rev S) ε hn hq hε hε1 hW' (Grid.everyTouched_of hn (rev S) hR1 hW') hR

theorem strongDesignUniversalSharp : StrongDesignUniversalSharp := strongDesignUniversalSharp_of sameTypeWindows

theorem strongDesignUniversalSharpMeas : StrongDesignUniversalSharpMeas := by
  intro n q _ L R S ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignUniversalSharp n q L R S ε h1 h2 h3 h4 h5 h6 h7)

end StrongDesign
