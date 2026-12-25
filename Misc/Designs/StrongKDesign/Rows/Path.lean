import Designs.Graphs.Staircase
import Designs.TwoCopies.MeasurableError.Proof
import Designs.Model.Windows
import Designs.Model.TwoCopies
import Designs.Operational.Strong
import Misc.Designs.StrongKDesign.NoOS
import Designs.Graphs.StaircaseStatement
import Misc.Designs.StrongKDesign.Rows.Statement

/-!
# Strong `k`-designs: the `k = 2` input of the path/cycle row

The part of `Designs/Graphs/Staircase.lean` that the main line does not use.

The `k = 2` input of the path/cycle row for `arbWindowsK` (`Misc/Designs/StrongKDesign/NoOS.lean`) with the window type
`IsGSweep g`: `strongDesignUniversalMeas` (the block criterion with connected windows, in measurable error), turned
into strong 2-error by `sErrLe_two_of_measErrLe` (`Designs/Model/TwoCopies.lean`). The
row statements themselves (`pathRowK`, `pathStairK`) are in `Misc/Designs/StrongKDesign/Rows/Proof.lean`.

## Main results

* **`k2Windows_path`**: `K2Windows n q (IsGSweep g) (pathR₂ n q)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem sameTypeCount_nonneg {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ sameTypeCount n q ε := by
  unfold sameTypeCount
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    nlinarith
  have h2 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h3 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  positivity

theorem pathR₂_nonneg {n q : ℕ} (hn : 1 ≤ n) (_hq : 2 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ pathR₂ n q ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ Real.log (2 * n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith only [hn', hε1])
  unfold pathR₂
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  positivity

theorem k2Windows_path {n q g : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    K2Windows n q (IsGSweep g) (pathR₂ n q) := by
  intro ε' hε0 hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  unfold pathR₂ at hR
  rw [div_le_iff₀' (Real.log_pos one_lt_two)] at hR
  have h := strongDesignUniversalMeas n q M R S ε' hn hq hε0 hε1 (hasWindows_mono hS fun _ hB => hB.1) hR
  exact (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S 2 ε').2 (sErrLe_two_of_measErrLe h)

end StrongKDesign
