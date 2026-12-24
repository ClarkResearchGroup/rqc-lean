import StrongKDesign.ArbStatement
import StrongKDesign.Graph.ExpanderSingleLogStatement
import StrongKDesign.LadderStatement
import StrongKDesign.Middle.PathGap
import StrongKDesign.RandomEdge.SingleStatement

/-!
# Consecutive sweeps of any connected graph: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## Window classes

* `GraphSweep G g B`: `B` is a `g`-sweep that fires every edge of `G` and has no other gates;
* `Tiled N Pw B`: `B` is the concatenation of `N` lists of the class `Pw`, with no gates between them.

## Constants

`q` is the local dimension, `k` the moment order, `g` the sweep parameter, `θ` the half-norm target and `Δ > 0` a
lower bound on the path gap (`PathGapGe q k Δ`). The constants without `n` in their arguments do not depend on the
number of sites or on the graph.

* Block scale: `gsM = max (32 pfW) ⌈log₂ gsP1⌉`; blocks have between `2 gsM` and `9 gsM + 1` sites.
* Rate: the relative entropy to the global twirl decays by a factor `1 + 1/gsMuInv` per window.
* Cutoff and seed: `gsL = 2 max ⌈log_q gsY⌉ (5 gsM + 1)`, of order `log (n/θ)`; the seed for the `Q` sectors has
  `(1,1)` error at most `gsEtaQ = q^{−2 gsL}`.
* Count: `gsNQ` windows for the `Q` sectors, `gsNord` for the ordinary sectors, `gsN` for all sectors, each of
  order `log (n/θ)`.

## Statements

The graph `G` is any connected graph. There is no expansion hypothesis, no lower bound on the local dimension beyond
`q ≥ 2` and no spectral hypothesis (`pathGap q k > 0` is a theorem). The sweep parameter `g` bounds the number of
gates that share a site with a given gate, so `G` has degree at most `g + 1`. The sweeps follow each other without
gates in between.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- A graph sweep: a `g`-sweep in which every edge of `G` is a gate and every gate is on an edge of `G`. -/
def GraphSweep {n : ℕ} (G : SimpleGraph (Fin n)) (g : ℕ) (B : List (Edge n)) : Prop :=
  GraphWin G g B ∧ ∀ e ∈ B, G.Adj e.1.1 e.1.2

/-- `B = B₁ B₂ ⋯ B_N` with every `B_k` in the class `Pw`. -/
def Tiled {n : ℕ} (N : ℕ) (Pw : List (Edge n) → Prop) (B : List (Edge n)) : Prop :=
  ∃ Bw : Fin N → List (Edge n), (∀ k, Pw (Bw k)) ∧ B = (List.ofFn Bw).flatten

/-! ## Constants of the `Q` sectors -/

/-- The threshold whose base-2 logarithm sets the block scale. -/
def gsP1 (q k g : ℕ) (Δ : ℝ) : ℝ :=
  13200 * (k : ℝ) ^ 3 * Real.log q * (rsCSk q k * lcF q k Δ * (10 + 208 / 5 * k * Real.log q)) *
    (1 + 2 * ((g : ℝ) + 1) ^ 2) * 1026000

/-- The block scale `M = max (32 pfW q k) ⌈log₂ gsP1⌉`. -/
def gsM (q k g : ℕ) (Δ : ℝ) : ℕ := max (32 * pfW q k) ⌈Real.logb 2 (gsP1 q k g Δ)⌉₊

/-! ## Statements -/

/-- The `k = 2` input for consecutive sweeps: a schedule of `R ≥ R₂ ε'` sweeps of the class `Pw`, with no other gates,
has strong 2-error at most `ε'` and mixed `(1,1)` error at most `ε'`. It follows from `K2Windows n q Pw R₂`. -/
def K2Tiled (n q : ℕ) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) : Prop :=
  ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∀ (R M : ℕ) (S : Fin M → Edge n), Tiled R Pw (List.ofFn S) → R₂ ε' ≤ R →
    SErrLe (lawAvg (q := q) S) 2 ε' ∧ MErrLe (q := q) S ε'

end StrongKDesign

end
