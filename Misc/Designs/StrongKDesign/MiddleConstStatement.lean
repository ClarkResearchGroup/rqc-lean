import StrongKDesign.MiddleConstStatement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit constants of the middle theorem on `D`-dimensional brickwork: rates and sweep counts

The part of `Designs/Lift/StrongKDesign/MiddleConstStatement.lean` that the main line does not use. `Nmid` and `etaMid`
(in that file) are the constants of the brickwork strong `k`-design in
`Misc/Designs/Architectures/Brickwork/BrickworkGapStatement.lean`.

## Main definitions

* `midG D = 4D − 2` (gate overlap of a brickwork sweep);
* `midPsweep D q k = 4 (5 + (104/5) k log q) g²` (`g = midG D`; entropy produced per sweep);
* `midA0 = midKblk · midPsweep`, `midA = 2 midA0` (sweep rates);
* `midNord = ⌈(1 + midA) midLam⌉₊`, `midNq = ⌈(1 + midA0) midLam⌉₊`;
* **`Nmid L D q k Δ θ = midNord + midJ k · midNq`**.
-/

noncomputable section

namespace StrongKDesign

/-- Overlap of a brickwork sweep: each gate fails to commute with at most `4D − 2` others. -/
def midG (D : ℕ) : ℕ := 4 * D - 2

/-- Entropy produced per sweep, `4 (5 + (104/5) k ln q) g²` with `g = 4D − 2` (Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ`, `Rqc.Drel_le_log_mul_qjs`, at the index constant `c = q^{4k}`, `ln c = 4 k ln q`). -/
def midPsweep (D q k : ℕ) : ℝ := 4 * (5 + 104 / 5 * (k : ℝ) * Real.log q) * (midG D : ℝ) ^ 2

/-- Rate of one level without gluing (small system, coherence blocks): `Kblk · Psweep`.
The factor `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
def midA0 (L D q k : ℕ) (Δ θ : ℝ) : ℝ := midKblk L D q k Δ θ * midPsweep D q k

/-- Rate of the ordinary and `Q` sectors on a large system: `2 a0` (each path edge lies in at most two blocks).
The factor `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
def midA (L D q k : ℕ) (Δ θ : ℝ) : ℝ := 2 * midA0 L D q k Δ θ

/-- Sweeps for the ordinary sector: `⌈(1 + a) Λ⌉₊`. -/
def midNord (L D q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + midA L D q k Δ θ) * midLam L D q k θ⌉₊

/-- Sweeps per pair-removal level: `⌈(1 + a0) Λ⌉₊`. -/
def midNq (L D q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + midA0 L D q k Δ θ) * midLam L D q k θ⌉₊

/-- The number of sweeps `N(θ)` of the middle theorem on `D`-dimensional brickwork:
`⌈(1 + a) Λ⌉₊ + (k/2) ⌈(1 + a0) Λ⌉₊`. Here `Δ` is a lower bound on the path gap for paths of ALL lengths.
The sweep factor in `a0` and `a` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
def Nmid (L D q k : ℕ) (Δ : ℝ) (θ : ℝ) : ℕ := midNord L D q k Δ θ + midJ k * midNq L D q k Δ θ

end StrongKDesign
