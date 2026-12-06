import StrongKDesign.ExpanderSingleLogStatement
import StrongKDesign.WeakRandomEdgeStatement

/-!
# Single-log strong `k`-designs from random edges of a bounded-degree expander: statements

Note: `Notes/wip/witness/random_edge_expander.md` (Theorem RE, Theorem RE′); the Lean form of the argument is
section 2 of `Notes/wip/witness/random_edge_blueprint.md`. This file imports only Mathlib (through the Statement
files `StrongKDesign/ExpanderSingleLogStatement.lean`, `StrongKDesign/WeakRandomEdgeStatement.lean` and those they
import) and is part of the audit surface. The proofs are in `StrongKDesign/RandomEdgeExpanderFree.lean`.

## The model

`G` is a connected graph on the `n` sites with max degree `≤ d` (`MaxDegLe`) and edge expansion `≥ h`
(`EdgeExpansionGe`); it has `E = reE G` edges (`reEdges G`, each once). Each of `T` gates is an independent Haar
gate on `U(q²)` acting on an ordered pair of adjacent sites drawn uniformly (`reW G`, weight `1/(2E)` on each of the
`2E` ordered adjacent pairs), all choices independent: the law `iidLawW n q (reW G) T`. Errors are in the half norm
(`SErrLe`). Besides the conditions on the graph `G` (connected, maximum degree `d`, edge expansion `h`), the only
non-arithmetic assumption of the two headline Props is `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`); the
middle bound `MiddleRandomEdgeGapS` also assumes the `(1,1)` accuracy of the seed.

## Constants

With `θ = kTheta 136 ε k`, `tmin = midTmin k θ`, `Λ = arbLam n q k θ`, `κ_J = sleKJ q k`, `C_M = sleCM q k d h Δ`
(the constant of Theorem M, `ExpanderSingleLogStatement.lean`):
* `reAQ = E C_M / 2` and `reAord = E · randTreeC`: per-gate rates of the `Q` and ordinary sectors;
  `reNQ = ⌈(1 + max reAQ reAord) Λ⌉₊`;
* `reL = n / (lvlS · lvlM)` disjoint families of cells, `reAlvl = 33 κ_J lvlK E / reL`: per-gate rate of one
  pair-removal level; `reNstar = reNQ + ⌊k/2⌋ · lvlN reAlvl k θ` gates of the middle;
* `reChat = h / (n E)`: sparsest-cut constant of `reW G`; `reT2 n q E h η` gates of one strong 2-design block at
  accuracy `η`;
* **`reDepth = (k − 1) reT2(ε_L) + (k − 2) reNstar`**, `ε_L = min (kEpsTwo 136 ε k) (sleEta … θ)`;
* for every `n`: `reAreg = 33 κ_J arbKblk E` (region level rate), `reAarb = E max (66 κ_J arbKblk) randTreeC`,
  `reAlvlArb` (the smaller of `reAlvl` and `reAreg` when the cells fit, else `reAreg`),
  `reNarb = ⌈(1 + reAarb) Λ⌉₊ + ⌊k/2⌋ · lvlN reAlvlArb k θ = O(n log² n)`,
  `reNmid = if SleLarge then min reNstar reNarb else reNarb`, the matching seed accuracy `reEtaMid`, and
  **`reDepthAll = (k − 1) reT2(min (kEpsTwo 136 ε k) reEtaMid) + (k − 2) reNmid`**.

So `reDepth = O_{q,k,d,h,Δ}(n (log n + 2^{k−2} log (1/ε)))` once `SleLarge` holds. The threshold `SleLarge` is the
one of `ExpanderGraphKGapS` (it does not involve `h`). Numbers (`q = 2`, `k = 3`, `d = 3`, `h = 1/2`, `Δ = 1`,
`ε = 0.01`, `E = 3n/2`): `SleLarge` from `n = 235 960`; at `n = 10⁶`, `sleCM = 1.63·10³¹`, `reAlvl = 1.38·10⁷`,
`lvlN reAlvl = 1.65·10⁸`, `reT2 = 2.33·10¹⁰`, `reDepth = 3.3·10³⁸`, `reNarb = 3.0·10¹⁴`,
`reDepthAll = 3.0·10¹⁴`. The value `h = 1/2` is for illustration only: large graphs of maximum degree 3 have
edge expansion at most about `1/3`, random cubic graphs about `0.18`; at `h = 0.18`, `sleCM = 4.5·10³¹`,
`reT2 = 6.5·10¹⁰`, `reDepth = 9.2·10³⁸`, with `reNarb` and `reDepthAll` unchanged. The single-log count is a scaling statement.

## Main statements

* `MiddleRandomEdgeGapS`: the middle theorem: after a seed of `a` gates with `(1,1)` error `≤ sleEta`, under
  `SleLarge`, `b ≥ reNstar` further random gates give `AFwdLe … k θ`.
* `RandomEdgeExpanderKGapS` (Theorem RE): under `SleLarge`, `T ≥ reDepth` random gates have strong `k`-error
  `≤ ε`.
* `RandomEdgeExpanderKGapAll` (Theorem RE′): for every `n ≥ 2`, the same with `T ≥ reDepthAll`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The edges of `G`, each once, oriented from the smaller site (same body as `gEdges`). -/
def reEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2

/-- The number of edges of `G`. -/
def reE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ := (reEdges G).card

/-- The uniform weight on the ordered edges of `G`: `1/(2E)` on each of the `2E` ordered adjacent pairs. -/
def reW {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Edge n → ℝ :=
  fun e => if G.Adj e.1.1 e.1.2 then 1 / (2 * (reE G : ℝ)) else 0

/-- Per-gate rate of the `Q` sectors: `E · sleCM / 2`. -/
def reAQ (q k d E : ℕ) (h Δ : ℝ) : ℝ := (E : ℝ) * sleCM q k d h Δ / 2

/-- Per-gate rate of the ordinary sectors: `E · randTreeC`. -/
def reAord (q k E : ℕ) (Δ : ℝ) : ℝ := (E : ℝ) * randTreeC q k Δ

/-- Gates for the ordinary and `Q` sectors: `⌈(1 + max reAQ reAord) arbLam⌉₊`. -/
def reNQ (n q k d E : ℕ) (h Δ θ : ℝ) : ℕ :=
  ⌈(1 + max (reAQ q k d E h Δ) (reAord q k E Δ)) * arbLam n q k θ⌉₊

/-- Number of disjoint families of `lvlS` cells of `lvlM` sites. -/
def reL (n q k : ℕ) (θ : ℝ) : ℕ := n / (lvlS k θ * lvlM q k)

/-- Per-gate rate of one pair-removal level (cell pinching averaged over `reL` families):
`33 κ_J lvlK E / reL`. -/
def reAlvl (n q k E : ℕ) (Δ θ : ℝ) : ℝ := 33 * sleKJ q k * lvlK q k Δ * (E : ℝ) / (reL n q k θ : ℝ)

/-- Gates of a middle block: `reNQ + ⌊k/2⌋ · lvlN reAlvl k θ`. -/
def reNstar (n q k d E : ℕ) (h Δ θ : ℝ) : ℕ :=
  reNQ n q k d E h Δ θ + midJ k * lvlN (reAlvl n q k E Δ θ) k θ

/-- Sparsest-cut constant of the uniform ordered-edge weight: `h / (n E)`. -/
def reChat (n E : ℕ) (h : ℝ) : ℝ := h / ((n : ℝ) * (E : ℝ))

/-- Gates of one strong 2-design block at accuracy `η`. -/
def reT2 (n q E : ℕ) (h η : ℝ) : ℕ :=
  ⌈max (randMixedTime n q (reChat n E h) η) (randSameTime n q (reChat n E h) η)⌉₊

/-- **The gate count of Theorem RE**: `(k − 1) reT2(ε_L) + (k − 2) reNstar` at `θ = kTheta 136 ε k`, with
`ε_L = min (kEpsTwo 136 ε k) (sleEta … θ)`. -/
def reDepth (n q k d E : ℕ) (h Δ ε : ℝ) : ℕ :=
  (k - 1) * reT2 n q E h (min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k))) +
    (k - 2) * reNstar n q k d E h Δ (kTheta 136 ε k)

/-- Every-`n` level rate of the region step: `33 κ_J arbKblk E`. -/
def reAreg (n q k E : ℕ) (Δ θ : ℝ) : ℝ := 33 * sleKJ q k * arbKblk n q k Δ θ * (E : ℝ)

/-- Every-`n` rate of the ordinary and `Q` sectors: `E · max (66 κ_J arbKblk) randTreeC`. -/
def reAarb (n q k E : ℕ) (Δ θ : ℝ) : ℝ :=
  (E : ℝ) * max (66 * sleKJ q k * arbKblk n q k Δ θ) (randTreeC q k Δ)

/-- Every-`n` level rate: the smaller of the cell and region rates when the cells fit, else the region rate. -/
def reAlvlArb (n q k E : ℕ) (Δ θ : ℝ) : ℝ :=
  if lvlS k θ * lvlM q k ≤ n then min (reAlvl n q k E Δ θ) (reAreg n q k E Δ θ) else reAreg n q k E Δ θ

/-- Every-`n` gates for the ordinary and `Q` sectors: `⌈(1 + reAarb) arbLam⌉₊`. -/
def reNarbQ (n q k E : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + reAarb n q k E Δ θ) * arbLam n q k θ⌉₊

/-- The every-`n` middle count, `reNarbQ + ⌊k/2⌋ · lvlN reAlvlArb k θ = O(n log² n)`. -/
def reNarb (n q k E : ℕ) (Δ θ : ℝ) : ℕ :=
  reNarbQ n q k E Δ θ + midJ k * lvlN (reAlvlArb n q k E Δ θ) k θ

/-- Gates of the middle for every `n`: `min reNstar reNarb` under `SleLarge`, else `reNarb`. -/
def reNmid (n q k d E : ℕ) (h Δ θ : ℝ) : ℕ := by
  classical
  exact if SleLarge n q k d Δ θ then min (reNstar n q k d E h Δ θ) (reNarb n q k E Δ θ) else reNarb n q k E Δ θ

/-- Seed accuracy of the middle for every `n`, matching `reNmid`. -/
def reEtaMid (n q k d : ℕ) (Δ θ : ℝ) : ℝ := by
  classical
  exact if SleLarge n q k d Δ θ then min (sleEta n q k d Δ θ) (etaArbP n q k θ) else etaArbP n q k θ

/-- **The gate count of Theorem RE′**: as `reDepth` with `reNmid` and `reEtaMid`. -/
def reDepthAll (n q k d E : ℕ) (h Δ ε : ℝ) : ℕ :=
  (k - 1) * reT2 n q E h (min (kEpsTwo 136 ε k) (reEtaMid n q k d Δ (kTheta 136 ε k))) +
    (k - 2) * reNmid n q k d E h Δ (kTheta 136 ε k)

/-- **Middle theorem for random edges of an expander, given the path gap.** On a connected graph with max degree
`≤ d` and edge expansion `≥ h`, under `SleLarge`, after a seed of `a` random gates with `(1,1)` error `≤ sleEta`,
`b ≥ reNstar` further random gates bring every sector within the middle target `θ`. -/
def MiddleRandomEdgeGapS : Prop :=
  ∀ (n q k d : ℕ) (h θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ q → 3 ≤ k → 1 ≤ d → 0 < h → 0 < θ → θ ≤ 1 / 2 → 0 < pathGap q k →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) θ →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (sleEta n q k d (pathGap q k) θ) →
    reNstar n q k d (reE G) h (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Theorem RE (single log for random edges of an expander).** On a connected graph with max degree `≤ d` and
edge expansion `≥ h`, under `SleLarge`, `T ≥ reDepth` i.i.d. Haar gates on uniformly random ordered edges of the
graph have strong `k`-error `≤ ε`. -/
def RandomEdgeExpanderKGapS : Prop :=
  ∀ (n q k d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ q → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) (kTheta 136 ε k) →
    reDepth n q k d (reE G) h (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Theorem RE′ (every `n ≥ 2`).** As Theorem RE without `SleLarge`, with `T ≥ reDepthAll`. -/
def RandomEdgeExpanderKGapAll : Prop :=
  ∀ (n q k d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h →
    reDepthAll n q k d (reE G) h (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
