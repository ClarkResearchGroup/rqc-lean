import Designs.ApproxDesign.LawStatement
import Designs.Model.WindowsStatement
import Designs.Model.GraphWindowStatement
import Mathlib.Basic.Real.Basic
import Designs.Model.PathGapStatement
import Designs.Constants.PairDefectStatement

/-!
# Consecutive sweeps of any connected graph: definitions

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## Window classes

* `GraphSweep G g B`: `B` is a `g`-sweep that fires every edge of `G` and has no other gates;
* `Tiled N Pw B`: `B` is the concatenation of `N` lists of the class `Pw`, with no gates between them.

The sweep parameter `g` bounds the number of gates that share a site with a given gate, so `G` has degree at most
`g + 1`.

## The input for `k = 2`

* `K2Tiled n q Pw R₂`: `R ≥ R₂ ε'` consecutive sweeps of the class `Pw`, with no other gates, are a strong
  `ε'`-approximate 2-design (`ApproxDesign.IsStrongDesign`, `Designs/ApproxDesign/Statement.lean`).

## Constants

`q` is the local dimension, `k` the moment order, `g` the sweep parameter and `Δ > 0` a lower bound on the path gap
(`PathGapGe q k Δ`). The constants do not depend on the number of sites or on the graph.

* Block scale: `gsM = max (32 pfW) ⌈log₂ gsP1⌉`; blocks have between `2 gsM` and `9 gsM + 1` sites.

The other constants (`gsMuInv`, `gsL`, `gsEtaQ`, `gsNQ`, `gsNord`, `gsN`) and the theorems stated with them are in
`Misc/Designs/StrongKDesign/SweepStatement.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- A graph sweep: a `g`-sweep in which every edge of `G` is a gate and every gate is on an edge of `G`. -/
def GraphSweep {n : ℕ} (G : SimpleGraph (Fin n)) (g : ℕ) (B : List (Edge n)) : Prop :=
  GraphWin G g B ∧ ∀ e ∈ B, G.Adj e.1.1 e.1.2

/-- `B = B₁ B₂ ⋯ B_N` with every `B_k` in the class `Pw`. -/
def Tiled {n : ℕ} (N : ℕ) (Pw : List (Edge n) → Prop) (B : List (Edge n)) : Prop :=
  ∃ Bw : Fin N → List (Edge n), (∀ k, Pw (Bw k)) ∧ B = (List.ofFn Bw).flatten

/-! ## The block scale -/

/-- The threshold whose base-2 logarithm sets the block scale. -/
def gsP1 (q k g : ℕ) (Δ : ℝ) : ℝ :=
  13200 * (k : ℝ) ^ 3 * Real.log q * (rsCSk q k * lcF q k Δ * (10 + 208 / 5 * k * Real.log q)) *
    (1 + 2 * ((g : ℝ) + 1) ^ 2) * 1026000

/-- The block scale `M = max (32 pfW q k) ⌈log₂ gsP1⌉`. -/
def gsM (q k g : ℕ) (Δ : ℝ) : ℕ := max (32 * pfW q k) ⌈Real.logb 2 (gsP1 q k g Δ)⌉₊

/-! ## The input for `k = 2` -/

/-- The `k = 2` input for consecutive sweeps: a schedule of `R ≥ R₂ ε'` sweeps of the class `Pw`, with no other gates,
is a strong `ε'`-approximate 2-design. It follows from `K2Windows n q Pw R₂`. -/
def K2Tiled (n q : ℕ) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) : Prop :=
  ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∀ (R M : ℕ) (S : Fin M → Edge n), Tiled R Pw (List.ofFn S) → R₂ ε' ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε'

end StrongKDesign

end
