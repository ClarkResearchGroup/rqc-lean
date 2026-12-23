import StrongKDesign.RandomEdge.CutStatement

/-!
# The constants of the matched reduction for random edges: definitions

This file imports only Mathlib (through the Statement file it imports) and is part of the audit surface. It holds the
constants of the theorems of `StrongKDesign/RandomEdge/MatchedLog/Statement.lean`. They are explicit in `q`, `k`, the
maximum degree `D` and `pathGap q k`. The path gap is positive (`pathGap_pos`); no numerical lower bound for it is
claimed.

* **`matchedLogC q k`**: the constant of `RandomEdgeMatchedLogConst`.
* **`matchedDegC q k D`**: the constant of `RandomEdgeMatchedDegAnyConst`.
* `mlMidC q k Δ`: the constant of the middle blocks, for a path gap at least `Δ`.
* `mlA q k Δ κ C₀`: the constant of the cutoffs and of the gates after the seed.
* `filRate p l`, `mlKap q k`, `mlExp k`: the decay rate and the accuracy exponent of the pattern filters. The gap
  `1 − filRate p l` is roughly squared at each of the `l ≤ k²/4` steps, so `matchedLogC` grows doubly exponentially in
  `k²`.
* `maCQ`, `maCL`, `maCY`, `maK`, `mlM`, `mlSmallC`: coefficients of the logarithms in the gate counts.
* `mcLm`, `mcS`: the linear bound of the 2-design count on a graph of maximum degree at most `q²`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Coefficients of the counts -/

/-- Coefficient of the logarithm in `rcNQ`. -/
def maCQ (q k : ℕ) (Δ : ℝ) : ℝ := |Real.log (2 * rsZ0 1 q k Δ / midTmin k 1)| + 4

/-- Coefficient of `arbLam`. -/
def maCL (q k : ℕ) : ℝ := |arbLam 1 q k 1| + 2

/-- Coefficient of `rsL`. -/
def maCY (q k : ℕ) (Δ : ℝ) : ℝ := 2 * |Real.logb q (rsY 1 q k Δ 1)| + 10 * rsM q k Δ + 20

/-- `log (1/kTheta 136 θ k) ≤ maK k · log (1/θ)` for `θ ≤ 1/4`. -/
def maK (k : ℕ) : ℝ := 5 * 2 ^ (k - 3)

/-- The rate parameter of the bounded-degree seed for maximum degree `q²`. -/
def mcLm (q : ℕ) : ℝ := (q : ℝ) ^ 2 - 1 / 2

/-- The bounded-degree seed takes at most `mcS · E · (diam G + log (n/η))` gates. -/
def mcS (q : ℕ) : ℝ :=
  (Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) + 1) /
      (cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2))) +
    8 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 + 1

/-- `log (1/mlDel) ≤ mlM k · log (1/θ)`. -/
def mlM (k : ℕ) : ℝ := 1 + 2 ^ midJ k * (4 + maK k)

/-- The constant of the count on small systems. -/
def mlSmallC (q k : ℕ) (Δ : ℝ) : ℝ := 4 * (4 * k * Real.log q + 2) / Δ ^ 2

/-! ## The pattern filters -/

/-- The rate of one smoothed filter with smoothing parameter `s`, `√((1 + u p)(1 + u (1 − s'))/(1 + u))` with
`u = s (1/p − 1)/2` and `s' = s + (1 − s) p`. It equals `Rqc.bitKap p s` by `rfl`. -/
def filBit (p s : ℝ) : ℝ :=
  √((1 + s * (1 / p - 1) / 2 * p) * (1 + s * (1 / p - 1) / 2 * (1 - (s + (1 - s) * p))) / (1 + s * (1 / p - 1) / 2))

/-- The rate after the filters of `l` labels: the next smoothing parameter is `(1 − filRate p l) / 2`. -/
def filRate (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => max ((1 + filRate p l) / 2) √(filBit p ((1 - filRate p l) / 2))

/-- The rate `κ = filRate (1/q²) (k²/4)²` at which the Bell weights decay after the filters of all labels. -/
def mlKap (q k : ℕ) : ℝ := filRate ((q : ℝ) ^ 2)⁻¹ (k * k / 4) ^ 2

/-- The accuracy exponent: the seed needs accuracy `(δ/64) ^ mlExp k`. -/
def mlExp (k : ℕ) : ℕ := 2 ^ (k * k / 4 + 1)

/-! ## The constants of the theorems -/

/-- The part of `mlA` that comes from the pattern size `mlK`. -/
def mlAK (q k : ℕ) (Δ κ C₀ : ℝ) : ℝ := (Real.log C₀ + 2 * maCY q k Δ * Real.log q) / Real.log (1 / κ) + 1

/-- The constant of the cutoffs and of the gates after the seed. -/
def mlA (q k : ℕ) (Δ κ C₀ : ℝ) : ℝ :=
  maCY q k Δ + mlAK q k Δ κ C₀ +
    (2 * (mlAK q k Δ κ C₀ + 2 * maCY q k Δ) * Real.log q / (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) + 1) +
    (4 * rsMuInv q k Δ * maCQ q k Δ + (1 + 2 * randTreeC q k Δ) * maCL q k + 2)

/-- `mlA · mlM` at the rate `mlKap q k` and the prefactor `9` of the filters. -/
def mlAM (q k : ℕ) (Δ : ℝ) : ℝ := mlA q k Δ (mlKap q k) 9 * mlM k

/-- The constant of the middle blocks. The four terms count the seed, the growth step with the entropy decay, the
spectral gap, and small systems. -/
def mlMidC (q k : ℕ) (Δ : ℝ) : ℝ :=
  (2 * (mlExp k * (Real.log 64 + mlM k)) + 1) + mlAM q k Δ + midJ k * (4 / Δ ^ 2 * mlM k + 1) +
    mlSmallC q k Δ * (2 * mlAM q k Δ * (2 + Real.log (2 * mlAM q k Δ)) + 1) * maK k

/-- **The constant of the matched reduction with an additive `log n`.** -/
def matchedLogC (q k : ℕ) : ℝ := k * (11 * 2 ^ k + 25 * (mlMidC q k (pathGap q k) + 1))

/-- **The constant of the matched reduction at maximum degree at most `D`.** -/
def matchedDegC (q k D : ℕ) : ℝ := matchedLogC q k * (1 + (16 * ((D : ℝ) + 1) + 209))

end StrongKDesign

end
