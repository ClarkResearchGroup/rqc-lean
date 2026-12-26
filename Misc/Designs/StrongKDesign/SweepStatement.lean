import Designs.Model.SweepStatement
import Designs.Model.WindowsStatement
import Designs.Model.GraphWindowStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Designs.Model.PathGapStatement
import Misc.Designs.StrongKDesign.RandomEdge.SingleStatement
import Misc.Designs.StrongKDesign.MiddleArbRouteStatement
import Misc.Designs.StrongKDesign.Middle.PathGap
import Misc.Designs.StrongKDesign.PairLevels.ConstantsStatement

/-!
# Consecutive sweeps of any connected graph: statements: superseded part

The part of `Designs/Model/SweepStatement.lean` that the main line does not use.

## Main declarations

* `SweepLarge`: the condition `n ≳ log (n/θ)` under which `gsN` is used; `gsNmid` is the count for every `n`.
* `MiddleSweep`: after a seed, `gsNmid` consecutive sweeps bring every sector within `θ`.
* `MiddleSweepLog`: for fixed `q, k, g, θ`, `gsNmid` and the logarithm of the inverse seed accuracy are `O(log n)`.
* `SweepDesignK`: if `R₂ ε'` sweeps give a strong 2-design with error `ε'`, then `sweepR` consecutive sweeps give a
  strong `k`-design with error `ε`. The count is `(k − 1) R₂ + (k − 2) gsNmid`. On a path `R₂` is linear in `n`
  (light cones); on expanders it is logarithmic.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Constants of the `Q` sectors -/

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
