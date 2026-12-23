import Architectures.RandomEdges.RandomEdgeCutStatement

/-!
# Strong `k`-design time against strong 2-design time for random edges of any connected graph: statements

This file imports only Mathlib (through the Statement file `Architectures/RandomEdges/RandomEdgeCutStatement.lean`
and those it imports) and is part of the audit surface. The arithmetic of the constants is in
`Architectures/RandomEdges/MatchedArith.lean`.

## The model

As in `Architectures/RandomEdges/RandomEdgeCutStatement.lean`: `G` is a connected graph on `n` sites with `E` edges,
and each of `T` gates is an independent Haar gate on `U(q²)` acting on an ordered pair of adjacent sites drawn
uniformly, all choices independent (`iidLawW n q (reW G) T`). `c` is the edge connectivity of `G` (`IsMinCut G c`).
Both sides of the comparison use the strong additive error `SErrLe` (half trace norm, adaptive words in
`U, Uᵀ, U†, Ū`), at the same accuracy `θ`. The only non-arithmetic assumption is `0 < pathGap q k`.

## Main statements

* `RandomEdgeStrongMatched`: if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, then every
  `T ≥ F · loss · (1 + log n / log (1/θ)) · T₂` has strong `k`-error at most `θ`, with `F = maF q k (pathGap q k)`
  and `loss = maLoss n c θ = 1 + √(c log (1/θ) / n) + log (1/θ) / n`. There is no condition relating `n, c, θ`.
* `RandomEdgeStrongMatchedRange`: if `c log (1/θ) ≤ n` then `loss ≤ 3`, and
  `T ≥ 3 F (1 + log n / log (1/θ)) T₂` suffices.
* `RandomEdgeStrongMatchedPoly`: if in addition `θ ≤ 1/n`, then `T ≥ 6 F T₂` suffices.

The factor `loss` comes from the pair-removal levels of the middle theorem, which take `O(E log² (1/θ) / n)` gates
in one block of accuracy `θ`, against `(E / c) log (n/θ)` for the other parts, and from the cap on the accuracy of
one block that keeps the system in the range of the single-log count.

## Constants

`F = maF q k Δ` is a closed form in `q`, `k` and `Δ`. Its ingredients are values at `n = 1`, `θ = 1` of the constants
of the middle theorem, plus numbers:
* `maCQ`, `maCL`, `maCT`, `maCS`, `maCE`, `maCY`: with `U = log n + log (1/θ)` and `log (1/θ) ≥ 1`, the logarithm in
  `rcNQ` is at most `maCQ · U`, `arbLam ≤ maCL · U`, `log (2/tmin) ≤ maCT log (1/θ)`, `lvlS ≤ maCS log (1/θ)`,
  `arbEll ≤ maCE · U`, `rsL ≤ maCY · U`;
* `maA`: the system is in the range of the single-log count and the cells fit whenever `maA · U ≤ n`;
* `maKB`: bound on `arbKblk` when they do not and `log (1/θ) ≤ 2 + n / (2 maA)` (then `n ≤ 16 maA²`);
* `maB = maB1 + maB2 + maB3`: the middle takes at most `maB ((E/c) U + E log² (1/θ) / n)` gates;
* `maCeta`: the seed accuracy of the middle is at least `(θ/n)^maCeta`;
* `maK = 5 · 2^(k−3)`: `log (1/kTheta 136 θ k) ≤ maK log (1/θ)` for `θ ≤ 1/4`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `c` is the edge connectivity of `G`: removing fewer than `c` edges leaves `G` connected, and some nonempty
proper set `A` of sites has exactly `c` edges leaving it. -/
def IsMinCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℕ) : Prop :=
  G.IsEdgeConnected c ∧ ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧
    ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = c

/-! ## Constants -/

/-- Coefficient of the logarithm in `rcNQ`. -/
def maCQ (q k : ℕ) (Δ : ℝ) : ℝ := |Real.log (2 * rsZ0 1 q k Δ / midTmin k 1)| + 4

/-- Coefficient of `arbLam`. -/
def maCL (q k : ℕ) : ℝ := |arbLam 1 q k 1| + 2

/-- Coefficient of `log (2 / midTmin)`. -/
def maCT (k : ℕ) : ℝ := |Real.log (2 / midTmin k 1)| + 2

/-- Coefficient of `lvlS`. -/
def maCS (k : ℕ) : ℝ := |Real.logb 16 (8 / midTmin k 1 ^ 2)| + 3

/-- Coefficient of `arbEll`. -/
def maCE (q k : ℕ) : ℝ := |Real.logb q (64 * (k : ℝ) ^ 2 / midTmin k 1)| + 5

/-- Coefficient of `rsL`. -/
def maCY (q k : ℕ) (Δ : ℝ) : ℝ := 2 * |Real.logb q (rsY 1 q k Δ 1)| + 10 * rsM q k Δ + 20

/-- Size threshold: the single-log count applies and the cells fit when `maA (log n + log (1/θ)) ≤ n`. -/
def maA (q k : ℕ) (Δ : ℝ) : ℝ := maCY q k Δ + 2 * maCE q k + maCS k * lvlM q k

/-- Bound on `arbKblk` on the systems below the threshold. -/
def maKB (q k : ℕ) (Δ : ℝ) : ℝ := (12 * (k : ℝ) * (maCE q k * (16 * maA q k Δ)) * Real.log q + 3) / Δ + 4

/-- Middle count: the `(E/c) log (n/θ)` part above the threshold. -/
def maB1 (q k : ℕ) (Δ : ℝ) : ℝ :=
  4 * rsMuInv q k Δ * maCQ q k Δ + (1 + 2 * randTreeC q k Δ) * maCL q k + 2 + midJ k * (maCT k + 1)

/-- Middle count: the `E log² (1/θ) / n` part above the threshold. -/
def maB2 (q k : ℕ) (Δ : ℝ) : ℝ :=
  66 * sleKJ q k * lvlK q k Δ * lvlM q k * maCS k * maCT k * midJ k

/-- Middle count below the threshold. -/
def maB3 (q k : ℕ) (Δ : ℝ) : ℝ :=
  (1 + 16 * maA q k Δ ^ 2 * (66 * sleKJ q k * maKB q k Δ + randTreeC q k Δ)) * maCL q k + 1 +
    midJ k * ((1 + 16 * maA q k Δ ^ 2 * (33 * sleKJ q k * maKB q k Δ)) * maCT k + 1)

/-- The coefficient of the middle count. -/
def maB (q k : ℕ) (Δ : ℝ) : ℝ := maB1 q k Δ + maB2 q k Δ + maB3 q k Δ

/-- The exponent of the seed accuracy. -/
def maCeta (q k : ℕ) (Δ : ℝ) : ℝ :=
  2 * Real.log q * maCY q k Δ + (|Real.log (etaArb 1 q k 1)| + 4) +
    (7 + maCS k * Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) + 2 * |Real.log (midTmin k 1)|)

/-- `log (1/kTheta 136 θ k) ≤ maK k · log (1/θ)` for `θ ≤ 1/4`. -/
def maK (k : ℕ) : ℝ := 5 * 2 ^ (k - 3)

/-- **The constant of the matched reduction.** -/
def maF (q k : ℕ) (Δ : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (11 * 2 ^ k) +
    ((k : ℝ) - 2) * (6 * maA q k Δ * maK k * (maK k + 1) * (2 * maCeta q k Δ + 24 * maB q k Δ) +
      144 * maB q k Δ * maK k)

/-- The loss of the matched reduction; at most `3` when `c log (1/θ) ≤ n`. -/
def maLoss (n c : ℕ) (θ : ℝ) : ℝ := 1 + √((c : ℝ) * Real.log (1 / θ) / n) + Real.log (1 / θ) / n

/-! ## Statements -/

/-- **Matched reduction for the strong additive error, random edges of any connected graph.** Let `c` be the edge
connectivity of `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` have strong 2-error at most `θ`, then
`T ≥ maF · maLoss · (1 + log n / log (1/θ)) · T₂` of them have strong `k`-error at most `θ`. -/
def RandomEdgeStrongMatched : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < θ → θ ≤ 1 / 4 → 0 < pathGap q k → G.Connected → IsMinCut G c →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    maF q k (pathGap q k) * maLoss n c θ * (1 + Real.log n / Real.log (1 / θ)) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction in the range `c log (1/θ) ≤ n`**, without the loss factor:
`T ≥ 3 maF (1 + log n / log (1/θ)) T₂`. -/
def RandomEdgeStrongMatchedRange : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < θ → θ ≤ 1 / 4 → 0 < pathGap q k → G.Connected → IsMinCut G c →
    (c : ℝ) * Real.log (1 / θ) ≤ n →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    3 * maF q k (pathGap q k) * (1 + Real.log n / Real.log (1 / θ)) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction at accuracy `θ ≤ 1/n` in the range `c log (1/θ) ≤ n`**: `T ≥ 6 maF T₂`. -/
def RandomEdgeStrongMatchedPoly : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < θ → θ ≤ 1 / 4 → θ ≤ 1 / n → 0 < pathGap q k → G.Connected → IsMinCut G c →
    (c : ℝ) * Real.log (1 / θ) ≤ n →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    6 * maF q k (pathGap q k) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW G) T) k θ

end StrongKDesign

end
