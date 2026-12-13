import StrongKDesign.Rows.Path

/-!
# Strong `k`-designs: the expander row

The `k = 2` input of the expander row for `arbWindowsK` (`StrongKDesign/NoOS.lean`) with the window type
`ExpanderSweep n g h` (a `g`-sweep with wall-cost expansion `h`): `strongDesignExpansionMeas`. The row statement
itself (`expanderRowK`) is in `Misc/StrongKDesign/Rows/Proof.lean`.

## Main results

* `k2Windows_expander`: `K2Windows n q (ExpanderSweep n g h) (expanderR₂ n q h)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem k2Windows_expander {n q g : ℕ} {h : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (h0 : 0 < h) (h1 : h ≤ 1) :
    K2Windows n q (ExpanderSweep n g h) (expanderR₂ n q h) := by
  intro ε' hε0 hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  have hm := strongDesignExpansionMeas n q M R S h ε' hn hq h0 h1 hε0 hε1
    (hasWindows_mono hS fun _ hB => hB.2) ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hR)
  exact ⟨sErrLe_two_of_measErrLe hm, mErrLe_of_measErrLe hm⟩

end StrongKDesign
