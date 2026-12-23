import StrongKDesign.RandomEdge.CutStatement

/-!
# Coefficients of the gate counts in the matched reduction

Definitions only. The theorem `randomEdgeMatchedLog` (`StrongKDesign/RandomEdge/MatchedLog/Main.lean`) has an unspecified
constant `C(q,k)`; these explicit expressions are what its proof uses.

* `rcN0`: gates for the ordinary and `Q` sectors on a `c`-edge-connected graph.
* `rgT2Deg`, `mcLm`, `mcS`: the 2-design count on a graph of bounded degree and given diameter, and its linear bound.
* `maCQ`, `maCL`, `maCY`, `maK`: coefficients of the logarithms in those counts.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Gates for the ordinary and `Q` sectors on a `c`-edge-connected graph. -/
def rcN0 (n q k E c : ℕ) (Δ θ : ℝ) : ℕ :=
  max (rcNQ n q k E c Δ θ) ⌈(1 + rcAord q k E c Δ) * arbLam n q k θ⌉₊

/-- Gates of the bounded-degree `k = 2` seed at accuracy `η` for uniform edges (`w_min = 1/E`) on a graph of
maximum degree `d` and diameter `D`: the threshold of `StrongDesignRandomEdgeDeg`. -/
def rgT2Deg (n q d E D : ℕ) (lam η : ℝ) : ℕ :=
  ⌈max (((D : ℝ) * Real.log lam + 2 * Real.log (omegaDeg lam d) + Real.log ((n : ℝ) / η)) /
      (cU q lam * kappaB q lam (1 / (E : ℝ)) (omegaDeg lam d)))
    (randSameTimeCut n q (1 / (E : ℝ)) η)⌉₊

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

end StrongKDesign

end
