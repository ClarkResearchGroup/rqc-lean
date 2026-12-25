import Misc.Designs.Sharpenings.Universal
import Misc.Designs.Sharpenings.UniversalLineStatement
import Designs.Graphs.GridDAdj
import Designs.Graphs.GridDBrick

/-!
# One-dimensional brickwork: the sharper depth

Sharpens the main-line theorem `StrongDesign.twoDesignBrickworkLine`
(`Designs/Strong/Additive/SecondMoments/Architectures.lean`), using `strongDesignUniversalSharp` in place of
`strongDesignUniversal`.

## Main results

* `StrongDesign.twoDesignBrickworkLineSharp`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- **One-dimensional brickwork**, the sharper depth. -/
theorem twoDesignBrickworkLineSharp : TwoDesignBrickworkLineSharp := by
  intro L q T M _ σ S ε hL hq hε hε1 hσ hS hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ 1 := by rwa [pow_one]
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hW : HasWindows S (T / (2 * 1)) IsWindow :=
    hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB) (GridDBrick.hasWindows_brickwork hσ hS)
  have h1 : T < 2 * (T / (2 * 1) + 1) := by omega
  have h2 : (T : ℝ) < 2 * (((T / (2 * 1) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have h3 : max (3.11 * ((L : ℝ) - 2) + 4.49 * log (L / ε)) (17 * log (L / ε)) ≤ ((T / (2 * 1) : ℕ) : ℝ) := by
    linarith only [h2, hT]
  have hlog : 0 ≤ log (L / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hL'])
  have hcount : sameTypeCount (L ^ 1) q ε ≤ 17 * log (L / ε) := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hx : 1 + 1 / 8 ≤ ((q : ℝ) + 1) ^ 2 / (4 * q) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hq']
    have h4 : 2 / 17 ≤ log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
      refine le_trans ?_ (log_le_log (by norm_num) hx)
      have := le_log_one_add_of_nonneg (x := 1 / 8) (by norm_num)
      norm_num at this ⊢
      exact this
    have e : log ((L ^ 1 : ℕ) : ℝ) + log (1 / ε) = log (L / ε) := by
      rw [pow_one, ← log_mul (by positivity) (by positivity), mul_one_div]
    unfold sameTypeCount
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hlog
    rw [div_le_iff₀ (by linarith only [h4])]
    linarith only [h4]
  refine strongDesignUniversalSharp (L ^ 1) q M _ S ε hn hq hε hε1 hW ?_ (hcount.trans ((le_max_right _ _).trans h3))
    Q₁ Q₂ α x
  rw [pow_one]
  exact (le_max_left _ _).trans h3

end StrongDesign
