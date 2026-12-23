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
* `SweepLarge`: the condition `n ≳ log (n/θ)` under which `gsN` is used; `gsNmid` is the count for every `n`.

## Statements

The graph `G` is any connected graph. There is no expansion hypothesis, no lower bound on the local dimension beyond
`q ≥ 2` and no spectral hypothesis (`pathGap q k > 0` is a theorem). The sweep parameter `g` bounds the number of
gates that share a site with a given gate, so `G` has degree at most `g + 1`. The sweeps follow each other without
gates in between.

* `MiddleSweep`: after a seed, `gsNmid` consecutive sweeps bring every sector within `θ`.
* `MiddleSweepLog`: for fixed `q, k, g, θ`, `gsNmid` and the logarithm of the inverse seed accuracy are `O(log n)`.
* `SweepDesignK`: if `R₂ ε'` sweeps give a strong 2-design with error `ε'`, then `sweepR` consecutive sweeps give a
  strong `k`-design with error `ε`. The count is `(k − 1) R₂ + (k − 2) gsNmid`. On a path `R₂` is linear in `n`
  (light cones); on expanders it is logarithmic.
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

/-- The constant of the static bound: `6 lcE` on `9 M + 1` sites, times the entropy production per window. -/
def gsAS (q k g : ℕ) (Δ : ℝ) : ℝ := 6 * lcE q k Δ (9 * gsM q k g Δ + 1) * arbPsweep q k g

/-- The coefficient of the entropy production, `2 gsAS + (g + 1)²`. -/
def gsB (q k g : ℕ) (Δ : ℝ) : ℝ := 2 * gsAS q k g Δ + ((g : ℝ) + 1) ^ 2

/-- The constant of the gluing over blocks, `e^{33/32} · 3 M`. -/
def gsC0 (q k g : ℕ) (Δ : ℝ) : ℝ := pfGamma * (3 * gsM q k g Δ)

/-- The inverse rate per window. -/
def gsMuInv (q k g : ℕ) (Δ : ℝ) : ℝ := 4 * gsB q k g Δ * gsC0 q k g Δ + 40

/-- Upper bound on the initial value of the decaying quantity. -/
def gsZ0 (n q k g : ℕ) (Δ : ℝ) : ℝ :=
  2 * gsC0 q k g Δ * (n : ℝ) ^ 4 * (2 * gsB q k g Δ * k * Real.log q +
    14 * rsC7k q k (gsM q k g Δ) * rsBk q k + k * ((9 * gsM q k g Δ + 1 : ℕ) : ℝ) * Real.log q)

/-- The quantity whose base-`q` logarithm sets the cutoff `gsL`. -/
def gsY (n q k g : ℕ) (Δ θ : ℝ) : ℝ :=
  80 * gsC0 q k g Δ * rsC7k q k (gsM q k g Δ) * (n : ℝ) ^ 4 * gsMuInv q k g Δ * rsBk q k / midTmin k θ

/-- The cutoff `2 max ⌈log_q gsY⌉ (5 M + 1)`. -/
def gsL (n q k g : ℕ) (Δ θ : ℝ) : ℕ := 2 * max ⌈Real.logb q (gsY n q k g Δ θ)⌉₊ (5 * gsM q k g Δ + 1)

/-- The accuracy of the seed for the `Q` sectors, `q^{−2 gsL}`. -/
def gsEtaQ (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 1 / (q : ℝ) ^ (2 * gsL n q k g Δ θ)

/-- Windows for the `Q` sectors: `⌈2 gsMuInv log (2 gsZ0 / midTmin k θ)⌉`. -/
def gsNQ (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈2 * gsMuInv q k g Δ * Real.log (2 * gsZ0 n q k g Δ / midTmin k θ)⌉₊

/-! ## Constants of the middle theorem -/

/-- The constant of the comparison along a path for the ordinary sectors, `((256 k pfW log q + 8)/Δ + 4) e^{33/32}`. -/
def gsCpath (q k : ℕ) (Δ : ℝ) : ℝ :=
  ((32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8) / Δ + 4) * pfGamma

/-- Windows for the ordinary sectors. -/
def gsNord (n q k g : ℕ) (Δ θ : ℝ) : ℕ :=
  ⌈(1 + 66 * gsCpath q k Δ * arbPsweep q k g) * Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ)⌉₊

/-- Windows of the middle on a large system. -/
def gsN (n q k g : ℕ) (Δ θ : ℝ) : ℕ :=
  max (gsNord n q k g Δ θ) (gsNQ n q k g Δ θ) + midJ k * lvlN (lvlAc q k g Δ) k θ

/-- Seed accuracy of the middle on a large system. -/
def gsEta (n q k g : ℕ) (Δ θ : ℝ) : ℝ := min (gsEtaQ n q k g Δ θ) (etaLvl k θ)

/-- The large-system condition: `gsL ≤ n` and `lvlS · lvlM ≤ n`. -/
def SweepLarge (n q k g : ℕ) (Δ θ : ℝ) : Prop := gsL n q k g Δ θ ≤ n ∧ lvlS k θ * lvlM q k ≤ n

open Classical in
/-- Windows of the middle for every `n`: `gsN` on a large system, else the count `NarbR` for arbitrary sweeps. -/
def gsNmid (n q k g : ℕ) (Δ θ : ℝ) : ℕ := if SweepLarge n q k g Δ θ then gsN n q k g Δ θ else NarbR n q k g Δ θ

open Classical in
/-- Seed accuracy of the middle for every `n`, matching `gsNmid`. -/
def gsEtaMid (n q k g : ℕ) (Δ θ : ℝ) : ℝ := if SweepLarge n q k g Δ θ then gsEta n q k g Δ θ else etaArb n q k θ

/-! ## Statements -/

/-- Sweeps for a strong `k`-design from a count `R₂` for `k = 2`: `(k − 1) ⌈R₂ ε_L⌉ + (k − 2) gsNmid` at
`θ = kTheta 136 ε k`, `ε_L = min (kEpsTwo 136 ε k) gsEtaMid`. -/
def sweepR (R₂ : ℝ → ℝ) (n q k g : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * ⌈R₂ (min (kEpsTwo 136 ε k) (gsEtaMid n q k g Δ (kTheta 136 ε k)))⌉₊ +
    (k - 2) * gsNmid n q k g Δ (kTheta 136 ε k)

/-- **Middle theorem for consecutive sweeps of any connected graph.** -/
def MiddleSweep : Prop :=
  ∀ (n q k g : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → G.Connected →
    MiddleWinAt n q k (Tiled (gsNmid n q k g (pathGap q k) θ) (GraphSweep G g)) θ 1
      (gsEtaMid n q k g (pathGap q k) θ)

/-- **The count is logarithmic**: for fixed `q, k, g, θ`, the number of sweeps of `MiddleSweep` and the logarithm of
the inverse seed accuracy are at most `C log n`, with `C` independent of `n` and of the graph. -/
def MiddleSweepLog : Prop :=
  ∀ (q k g : ℕ) (θ : ℝ), 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (gsNmid n q k g (pathGap q k) θ : ℝ) ≤ C * Real.log n ∧
      0 < gsEtaMid n q k g (pathGap q k) θ ∧
      Real.log (1 / gsEtaMid n q k g (pathGap q k) θ) ≤ C * Real.log n

/-- The `k = 2` input for consecutive sweeps: a schedule of `R ≥ R₂ ε'` sweeps of the class `Pw`, with no other gates,
has strong 2-error at most `ε'` and mixed `(1,1)` error at most `ε'`. It follows from `K2Windows n q Pw R₂`. -/
def K2Tiled (n q : ℕ) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) : Prop :=
  ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∀ (R M : ℕ) (S : Fin M → Edge n), Tiled R Pw (List.ofFn S) → R₂ ε' ≤ R →
    SErrLe (lawAvg (q := q) S) 2 ε' ∧ MErrLe (q := q) S ε'

/-- **Strong `k`-designs from strong 2-designs on any connected graph.** Let `Pw` be a class of graph sweeps of `G`. If
`R₂ ε'` consecutive sweeps in `Pw` give strong 2-error `ε'` for every `ε'`, then a schedule that contains
`R ≥ sweepR` consecutive sweeps in `Pw` has strong `k`-error `≤ ε`. -/
def SweepDesignK : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (R M : ℕ)
    (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected → (∀ B, Pw B → GraphSweep G g B) →
    K2Tiled n q Pw R₂ → HasWindows S 1 (Tiled R Pw) → sweepR R₂ n q k g (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
