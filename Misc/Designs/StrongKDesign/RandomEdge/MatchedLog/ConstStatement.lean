import Designs.Model.MinCutStatement
import Misc.Designs.StrongKDesign.Middle.PathGap
import Misc.Designs.StrongKDesign.RandomEdge.CutStatement

/-!
# The constants of the matched reduction for random edges

## Main declarations

* `mlAK`, `mlA`, `mlAMK`, `mlMidCK q k Δ K`: the constant of `matchedLog_middleK` (`MiddleAt.lean`) and its parts;
* `maK`, `mlM`, `mlAM`, `mlMidC q k Δ`, **`matchedLogC q k`**: the constant of `RandomEdgeMatchedLogConst` and its parts;
* **`matchedDegC q k D`**: the constant of `RandomEdgeMatchedDegAnyConst`.
-/

noncomputable section

namespace StrongKDesign

section

open StrongDesign

/-! ## Constants for every accuracy exponent `K` -/

/-- Coefficient of `log n + log (1/θ)` in the bound of `mlK`
(`Arith.lean`), the number `K` of sites from which on
`C₀ κ^K ≤ q^(−2 rsL)`. -/
def mlAK (q k : ℕ) (Δ κ C₀ : ℝ) : ℝ := (Real.log C₀ + 2 * maCY q k Δ * Real.log q) / Real.log (1 / κ) + 1

/-- The constant of the cutoffs and of the gates after the seed. -/
def mlA (q k : ℕ) (Δ κ C₀ : ℝ) : ℝ :=
  maCY q k Δ + mlAK q k Δ κ C₀ +
    (2 * (mlAK q k Δ κ C₀ + 2 * maCY q k Δ) * Real.log q / (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) + 1) +
    (4 * rsMuInv q k Δ * maCQ q k Δ + (1 + 2 * randTreeC q k Δ) * maCL q k + 2)

/-- The constant of the cutoffs and of the gates after the seed (`mlA`), times the block exponent `mlMK k K`. -/
def mlAMK (q k : ℕ) (Δ K : ℝ) : ℝ := mlA q k Δ (mlKap q k) 9 * mlMK k K

/-- **The constant of the middle blocks at accuracy exponent `K`.** The four terms count the seed, the growth step with
the entropy decay, the spectral gap, and small systems. -/
def mlMidCK (q k : ℕ) (Δ K : ℝ) : ℝ :=
  (2 * (mlExp k * (Real.log 64 + mlMK k K)) + 1) + mlAMK q k Δ K + midJ k * (4 / Δ ^ 2 * mlMK k K + 1) +
    mlSmallC q k Δ * (2 * mlAMK q k Δ K * (2 + Real.log (2 * mlAMK q k Δ K)) + 1) * K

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
