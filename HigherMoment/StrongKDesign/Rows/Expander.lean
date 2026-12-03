import StrongKDesign.Rows.Path

/-!
# Strong `k`-designs: the expander row

Proof of `ExpanderRowK` (`StrongKDesign/Rows/Statement.lean`) from `arbWindowsK` (`StrongKDesign/NoOS.lean`) with the window type
`ExpanderSweep n g h` (a `g`-sweep with wall-cost expansion `h`) and the `k = 2` input `strongDesignExpansionMeas`.

## Main results

* `k2Windows_expander`: `K2Windows n q (ExpanderSweep n g h) (expanderR₂ n q h)`.
* `expanderRowK : ExpanderRowK`.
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

theorem expanderRowK : ExpanderRowK := by
  intro n q k g h κ ε N η R M S hn hq hg hk h0 h1 hκ hε0 hε1 hMid hη hS hR
  obtain ⟨hE0, hE1⟩ := kEpsL_mem hκ hε0 hε1 hη
  exact arbWindowsK n q k g (ExpanderSweep n g h) (expanderR₂ n q h) κ ε N η R M S hn hq hg hk hκ hε0 hε1
    hMid (k2Windows_expander hn hq h0 h1) (fun _ hB => hB.1) hη
    ((sameTypeCount_nonneg (by omega) hq hE0 hE1).trans (le_max_right _ _)) hS hR

end StrongKDesign
