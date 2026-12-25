import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.ConstantsStatement
import Designs.Model.MinCutStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# The constants of the matched reduction for random edges: superseded part

The part of `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/ConstantsStatement.lean` that the main line does not
use.

## Main declarations

* `maK`, `mlM`, `mlAM`, `mlMidC q k Δ`, **`matchedLogC q k`**: the constant of `RandomEdgeMatchedLogConst` and its parts;
* **`matchedDegC q k D`**: the constant of `RandomEdgeMatchedDegAnyConst`.
-/

noncomputable section

namespace StrongKDesign

section

open StrongDesign

/-! ## Coefficients of the counts -/

/-- `log (1/kTheta 136 θ k) ≤ maK k · log (1/θ)` for `θ ≤ 1/4`. -/
def maK (k : ℕ) : ℝ := 5 * 2 ^ (k - 3)

/-- `log (1/mlDel) ≤ mlM k · log (1/θ)`. -/
def mlM (k : ℕ) : ℝ := 1 + 2 ^ midJ k * (4 + maK k)

/-! ## The constants of the theorems -/

/-- `mlA · mlM` at the rate `mlKap q k` and the prefactor `9` of the filters. -/
def mlAM (q k : ℕ) (Δ : ℝ) : ℝ := mlA q k Δ (mlKap q k) 9 * mlM k

/-- The constant of the middle blocks. The four terms count the seed, the growth step with the entropy decay, the
spectral gap, and small systems. -/
def mlMidC (q k : ℕ) (Δ : ℝ) : ℝ :=
  (2 * (mlExp k * (Real.log 64 + mlM k)) + 1) + mlAM q k Δ + midJ k * (4 / Δ ^ 2 * mlM k + 1) +
    mlSmallC q k Δ * (2 * mlAM q k Δ * (2 + Real.log (2 * mlAM q k Δ)) + 1) * maK k

/-- **The constant of the matched reduction with an additive `log n`.** -/
def matchedLogC (q k : ℕ) : ℝ := k * (11 * 2 ^ k + 25 * (mlMidC q k (pathGap q k) + 1))

end

open StrongDesign

/-! ## The constants of the theorems -/

/-- **The constant of the matched reduction at maximum degree at most `D`.** -/
def matchedDegC (q k D : ℕ) : ℝ := matchedLogC q k * (1 + (16 * ((D : ℝ) + 1) + 209))

end StrongKDesign

end
