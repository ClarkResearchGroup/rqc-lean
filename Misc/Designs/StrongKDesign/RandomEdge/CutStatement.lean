import Designs.Model.MinCutStatement
import Misc.Designs.StrongKDesign.RandomEdge.SingleStatement

/-!
# Random edges of a `c`-edge-connected graph: counts of the first middle theorem

Definitions only. They are the counts and constants of `qsec_cut_of_cap` and `matchedLog_middleK`
(`Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/`) and of the theorems in `Misc/Designs/Architectures/RandomEdges/`.

* `rcNQ n q k E c Δ θ`: gates for the mixed sectors (`p, p' ≥ 1`). It is `rsNQ` with the number of edges `E` replaced by
  `E / rcSigma c`, of order `(E/c) k² rsM² Δ⁻² log (n k/(θ Δ))`.
* `rcN0`: gates for the ordinary and the mixed sectors.
* `maCQ`, `maCL`, `maCY`: coefficients of `log n + log (1/θ)` in the bounds of the logarithms.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Gates for the `Q` sectors on a `c`-edge-connected graph with `E` edges:
`⌈2 (E / rcSigma c) rsMuInv log (2 rsZ0 / midTmin k θ)⌉₊`. -/
def rcNQ (n q k E c : ℕ) (Δ θ : ℝ) : ℕ :=
  ⌈2 * ((E : ℝ) / rcSigma c) * rsMuInv q k Δ * Real.log (2 * rsZ0 n q k Δ / midTmin k θ)⌉₊

/-- Gates for the ordinary and `Q` sectors on a `c`-edge-connected graph. -/
def rcN0 (n q k E c : ℕ) (Δ θ : ℝ) : ℕ :=
  max (rcNQ n q k E c Δ θ) ⌈(1 + rcAord q k E c Δ) * arbLam n q k θ⌉₊

/-- Coefficient of `log n + log (1/θ)` in the bound of the logarithm in `rcNQ`. -/
def maCQ (q k : ℕ) (Δ : ℝ) : ℝ := |Real.log (2 * rsZ0 1 q k Δ / midTmin k 1)| + 4

/-- Coefficient of `log n + log (1/θ)` in the bound of `arbLam`. -/
def maCL (q k : ℕ) : ℝ := |arbLam 1 q k 1| + 2

/-- Coefficient of `log n + log (1/θ)` in the bound of the cutoff `rsL`. -/
def maCY (q k : ℕ) (Δ : ℝ) : ℝ := 2 * |Real.logb q (rsY 1 q k Δ 1)| + 10 * rsM q k Δ + 20

end StrongKDesign

end
