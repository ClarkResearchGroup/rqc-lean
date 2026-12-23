import Architectures.RandomEdges.RandomEdgeGraphStatement
import Architectures.RandomEdges.RandomEdgeSingleStatement

/-!
# Matched strong additive reduction from `k` to `2`, every accuracy `θ ≤ 1/4`, bounded degree: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The
proofs are in
`Architectures/RandomEdges/MatchedConstArith.lean`; the plan is `Notes/wip/matched/LEAN_PLAN_CONST.md`.

## The model

As in `RandomEdgeGraphStatement.lean`: `G` is a connected graph on `n` sites with `E = reE G` edges, and each of `T`
gates is an independent Haar gate on `U(q²)` acting on an ordered pair of adjacent sites drawn uniformly
(`iidLawW n q (reW G) T`). Errors are strong additive errors in the half norm (`SErrLe`). The only non-arithmetic
assumption is `0 < pathGap q k`.

## Main statements

* `RandomEdgeMatchedDeg`: for maximum degree at most `q²` and every `0 < θ ≤ 1/4`, if `T₂` gates have strong 2-error
  at most `θ`, then every `T ≥ mcF q k (pathGap q k) · T₂` has strong `k`-error at most `θ`. The factor `mcF` does
  not depend on `n`, `G` or `θ`, and the accuracy is the same on both sides.
* `RandomEdgeUpperDeg`: the upper bound behind it, `T ≥ mcUp · E · (diam G + log (1/θ))` gates suffice.

The matching lower bound on `T₂` has two parts, at maximum degree `d`: the light cone, `E diam G ≤ 12 d T₂`
(`StrongKDesign/RandomEdge/Matched/ConeLower.lean`), and the cut around one site, `E log (1/θ) ≤ 24 d T₂` for `n ≥ 3`
(`StrongKDesign/RandomEdge/Matched/CutLower.lean`). No separate `E log n` bound is needed, because a graph of maximum
degree `d` has `n ≤ (d + 1)^(diam G)`. On two sites one gate is already Haar on the whole system.

## Constants

`s` stands for `log n + log (1/θ)`, `Δ` for the lower bound on the path gap. Every `mc*` constant depends on
`q`, `k`, `Δ` only.
* `mcT`, `mcLam`, `mcZ`, `mcL`, `mcEll`, `mcK`: `log (2/tmin) ≤ mcT log (1/θ)`, `arbLam ≤ mcLam s`,
  `log (2 rsZ0/tmin) ≤ mcZ s`, `rsL ≤ mcL s`, `arbEll ≤ mcEll s`, `arbKblk ≤ mcK s`.
* `mcR`: if `mcR s ≤ n`, then the system is large (`RsLarge`) and the cells of the pair-removal levels fit.
* `mcN`: in that case `rsNstar ≤ mcN E s`. `mcA`: on every system `reNarb ≤ mcA E s²`.
* `mcEta`: the seed accuracies are at least `exp (−mcEta s)`. `mcS`: the seed takes at most
  `mcS E (diam G + log (n/η))` gates.
* `mcMid`: `mcMid E (diam G + log (1/θ))` gates give the forward error `AFwdLe … k θ` at every `n` and `θ ≤ 1/2`.
* `mcUp`, `mcF = 36 q² mcUp`: the constants of the two headline statements.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `log (2/midTmin k θ) ≤ mcT k · log (1/θ)` for `θ ≤ 1/2`. -/
def mcT (k : ℕ) : ℝ := 2 * (1 + (midJ k : ℝ))

/-- `arbLam ≤ mcLam · s`. -/
def mcLam (q k : ℕ) : ℝ := 2 * (k : ℝ) * q + 1 + mcT k

/-- `log (2 rsZ0/midTmin) ≤ mcZ · s`. -/
def mcZ (q k : ℕ) (Δ : ℝ) : ℝ := mcT k + 4 + |Real.log (rsZ0 1 q k Δ)|

/-- The factor of `rsY` that does not depend on `n` and `θ`: `rsY = mcY1 · n⁴ / midTmin`. -/
def mcY1 (q k : ℕ) (Δ : ℝ) : ℝ :=
  80 * rsC0 q k Δ * rsC7k q k (rsM q k Δ) * rsMuInv q k Δ * rsBk q k

/-- `rsL ≤ mcL · s`. -/
def mcL (q k : ℕ) (Δ : ℝ) : ℝ := 4 * (4 + mcT k + |Real.log (mcY1 q k Δ)|) + 10 * (rsM q k Δ : ℝ) + 4

/-- `arbEll ≤ mcEll · s`. -/
def mcEll (k : ℕ) : ℝ := 2 * (6 + 2 * (k : ℝ) + mcT k) + 1

/-- `arbKblk ≤ mcK · s`. -/
def mcK (q k : ℕ) (Δ : ℝ) : ℝ := (12 * (k : ℝ) * mcEll k * q + 3) / Δ + 4

/-- If `mcR · s ≤ n`, the system is large enough for the single-log middle and the level cells fit. -/
def mcR (q k : ℕ) (Δ : ℝ) : ℝ := mcL q k Δ + 2 * mcEll k + 2 * mcT k * lvlM q k

/-- `rsNstar ≤ mcN · E · s` if `mcR · s ≤ n`. -/
def mcN (q k : ℕ) (Δ : ℝ) : ℝ :=
  2 * rsMuInv q k Δ * mcZ q k Δ + (1 + randTreeC q k Δ) * mcLam q k + 1 +
    midJ k * ((1 + 33 * sleKJ q k * lvlK q k Δ) * mcT k + 1)

/-- `reNarb ≤ mcA · E · s²` on every system. -/
def mcA (q k : ℕ) (Δ : ℝ) : ℝ :=
  (1 + 66 * sleKJ q k * mcK q k Δ + randTreeC q k Δ) * mcLam q k + 1 +
    midJ k * ((1 + 33 * sleKJ q k * mcK q k Δ) * mcT k + 1)

/-- The seed accuracies are at least `exp (−mcEta · s)`. -/
def mcEta (q k : ℕ) (Δ : ℝ) : ℝ :=
  2 * mcT k * ((k : ℝ) ^ 2 + 1) + 5 * k + q + 12 + 2 * q * mcL q k Δ

/-- The rate parameter of the bounded-degree seed for maximum degree `q²`. -/
def mcLm (q : ℕ) : ℝ := (q : ℝ) ^ 2 - 1 / 2

/-- The bounded-degree seed takes at most `mcS · E · (diam G + log (n/η))` gates. -/
def mcS (q : ℕ) : ℝ :=
  (Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) + 1) /
      (cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2))) +
    8 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 + 1

/-- Seed and middle on large systems: `mcU1 · E · (diam G + s)` gates. -/
def mcU1 (q k : ℕ) (Δ : ℝ) : ℝ := mcS q * (1 + mcEta q k Δ) + mcN q k Δ

/-- Seed and middle on every system: `mcU2 · E · (diam G + s²)` gates. -/
def mcU2 (q k : ℕ) (Δ : ℝ) : ℝ := mcS q * (1 + mcEta q k Δ) + mcA q k Δ

/-- Systems with `n > mcN0` have `2 mcR (log n + 2 log 2) ≤ n`. -/
def mcN0 (q k : ℕ) (Δ : ℝ) : ℝ := 4 * mcR q k Δ * (Real.log (4 * mcR q k Δ) + 1)

/-- Forward error `θ ≤ 1/2` at every `n`: `mcMid · E · (diam G + log (1/θ))` gates. -/
def mcMid (q k : ℕ) (Δ : ℝ) : ℝ :=
  (1 + (q : ℝ) ^ 2) * mcU1 q k Δ + 12 * mcR q k Δ * mcU1 q k Δ + 3 * mcU2 q k Δ * (mcN0 q k Δ + 2) ^ 2

/-- Strong `k`-error `θ ≤ 1/4` at every `n`: `mcUp · E · (diam G + log (1/θ))` gates. -/
def mcUp (q k : ℕ) (Δ : ℝ) : ℝ :=
  k * (mcS q * (1 + (q : ℝ) ^ 2 + 5 * 2 ^ k) + 5 * 2 ^ k * mcMid q k Δ + 1)

/-- The factor of the matched reduction, `36 q² mcUp`. -/
def mcF (q k : ℕ) (Δ : ℝ) : ℝ := 36 * (q : ℝ) ^ 2 * mcUp q k Δ

/-- **Matched strong additive reduction, every accuracy `θ ≤ 1/4`, maximum degree at most `q²`.** If `T₂` uniformly
random edges of `G` give strong 2-error at most `θ`, then every `T ≥ mcF q k (pathGap q k) · T₂` gives strong
`k`-error at most `θ`. -/
def RandomEdgeMatchedDeg : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < pathGap q k → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < θ → θ ≤ 1 / 4 →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ → mcF q k (pathGap q k) * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

/-- **Upper bound at every accuracy `θ ≤ 1/4`, maximum degree at most `q²`**: `mcUp · E · (diam G + log (1/θ))`
gates give strong `k`-error at most `θ`. -/
def RandomEdgeUpperDeg : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < pathGap q k → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < θ → θ ≤ 1 / 4 →
    mcUp q k (pathGap q k) * reE G * (G.diam + Real.log (1 / θ)) ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

end StrongKDesign

end
