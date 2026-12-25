import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.DepthLower
import Designs.Graphs.GridDBrick
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.MatchingIsoperimetry
import Misc.Designs.Architectures.Grid.GridDBrickworkStatement
import Misc.Designs.Architectures.Grid.GridDProof

/-!
# Brickwork on a `D`-dimensional grid in depth: proof (part not on the main line)

Split off from `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLower.lean`, which keeps what the main line uses.

## Main results

* `StrongDesign.gridDBrickworkDepth : GridDBrickworkDepth`,
  `StrongDesign.gridDBrickworkDepthMeas : GridDBrickworkDepthMeas`.
* `StrongDesign.GridDBrick.depth_bound`: `T ≥ 2D (78 D² L + 97 log(L^(2D)/ε) + 511)` gives
  `⌊T/(2D)⌋ ≥ 78 D² L + 97 log(L^(2D)/ε) + 510`.
-/

noncomputable section

namespace StrongDesign.GridDBrick

variable {L D : ℕ}

/-! ## Arithmetic -/

theorem depth_bound (hD : 1 ≤ D) {T : ℕ} {ε : ℝ}
    (hT : 156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T) :
    78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ ((T / (2 * D) : ℕ) : ℝ) := by
  have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  have h2 : (T : ℝ) < 2 * D * (((T / (2 * D) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set R : ℝ := ((T / (2 * D) : ℕ) : ℝ)
  set thr : ℝ := 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510
  have he : 156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D =
      2 * D * (thr + 1) := by
    simp only [thr]
    ring
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_left (show R + 1 < thr + 1 by linarith) (show (0 : ℝ) < 2 * D by linarith)
  linarith

end StrongDesign.GridDBrick

namespace StrongDesign

open GridDBrick

/-- `D`-dimensional brickwork in depth: `T ≥ 156 D³ L + 194 D log(L^(2D)/ε) + 1022 D` gives `τ(S), τ(S^rev) ≤ ε`. -/
theorem gridDBrickworkDepth : GridDBrickworkDepth := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT
  exact gridDBrickwork L D q M (T / (2 * D)) S ε hD hL hq hε hε1 (hasWindows_brickwork hσ hS) (depth_bound hD hT)

/-- `D`-dimensional brickwork in depth, in measurable error. -/
theorem gridDBrickworkDepthMeas : GridDBrickworkDepthMeas := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT
  exact gridDBrickworkMeas L D q M (T / (2 * D)) S ε hD hL hq hε hε1 (hasWindows_brickwork hσ hS)
    (depth_bound hD hT)

end StrongDesign
