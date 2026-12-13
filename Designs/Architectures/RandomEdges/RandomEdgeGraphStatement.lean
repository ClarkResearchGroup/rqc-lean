import StrongKDesign.RandomEdge.ExpanderStatement

/-!
# Strong `k`-designs from random edges of any connected graph: statements

This file imports only Mathlib (through the Statement file `StrongKDesign/RandomEdgeExpanderStatement.lean` and
those it imports) and is part of the audit surface. The proofs are in `StrongKDesign/RandomEdgeGraphFree.lean`.

## The model

`G` is a connected graph on the `n` sites with `E = reE G` edges. Each of `T` gates is an independent Haar gate on
`U(q²)` acting on an ordered pair of adjacent sites drawn uniformly (`reW G`), all choices independent: the law
`iidLawW n q (reW G) T`, as in `RandomEdgeExpanderStatement.lean`, but with no expansion or degree condition on the
middle. Errors are in the half norm (`SErrLe`). The only non-arithmetic assumption is `0 < pathGap q k`.

## The argument

The middle theorem for random edges on every system size (`middleRE_arb`, `RandomEdgeExp/ArbMiddle.lean`) needs
only `G.Connected`; its count `reNarb n q k E Δ θ = O(E log² n)` does not depend on the shape of `G`. So any `k = 2`
seed lifts: if `T₂` gates (and every larger number) give strong 2-error at most `rgEta`, and `T₂` gates give
`(1,1)` parallel error at most `rgEta`, then `(k − 1) T₂ + (k − 2) reNarb` gates give strong `k`-error at most `ε`
(`RandomEdgeGraphKLift`). Two `k = 2` seeds from `StrongDesign` fill this in:

* sparsest cut (`StrongDesignRandomEdge`, any connected graph): `rgT2Cut`, about `log(n/η)/(ĉ n)` gates
  for a cut constant `ĉ` with `ĉ |A| (n − |A|) ≤ cutW (reW G) A`;
* bounded degree (`StrongDesignRandomEdgeDeg`, maximum degree `d < λ + 1`, `λ < q²`, so `d ≤ q²`): `rgT2Deg`,
  about `E (diam G + log(n/η))` gates up to factors depending on `q, d, λ`.

## Constants

With `θ = kTheta 136 ε k`:
* `rgEta n q k ε = min (kEpsTwo 136 ε k) (etaArbP n q k θ)`: the accuracy of the `k = 2` seed;
* `rgDepthLift n q k E T₂ Δ ε = (k − 1) T₂ + (k − 2) reNarb n q k E Δ θ`;
* `rgDepthCut = rgDepthLift` with `T₂ = rgT2Cut n q ĉ rgEta`;
* `rgDepthDeg = rgDepthLift` with `T₂ = rgT2Deg n q d E (diam G) λ rgEta`.

On a `D`-dimensional lattice of side `L` (`n = L^D`, degree `2D ≤ q²`) `rgDepthDeg` is `O(n (L + log n) + n log² n)`
gates, i.e. parallel depth `O(L + log² n)`: linear in `L`, the order of the light-cone lower bound for strong
2-designs from layered schedules (`LightconeGraph`, `StrongDesign/LightconeStatement.lean`). On a complete binary or ternary tree it is
`O(n log² n)` (all for fixed `q`, `k`, `ε`, `Δ`).

## Main statements

* `RandomEdgeGraphKLift`: a `k = 2` seed with error `rgEta` lifts to strong `k`-error `ε` after
  `rgDepthLift` gates.
* `RandomEdgeGraphKGapCut`: `T ≥ rgDepthCut` gates on any connected graph with cut constant `ĉ`.
* `RandomEdgeGraphKGapDeg`: `T ≥ rgDepthDeg` gates on any connected graph of maximum degree `d`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Accuracy of the `k = 2` seed: `min (kEpsTwo 136 ε k) (etaArbP n q k θ)`, `θ = kTheta 136 ε k`. -/
def rgEta (n q k : ℕ) (ε : ℝ) : ℝ := min (kEpsTwo 136 ε k) (etaArbP n q k (kTheta 136 ε k))

/-- Gates for strong `k`-error `ε` from a `k = 2` seed of `T₂` gates: `(k − 1) T₂ + (k − 2) reNarb`. -/
def rgDepthLift (n q k E T₂ : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * T₂ + (k - 2) * reNarb n q k E Δ (kTheta 136 ε k)

/-- Gates of the sparsest-cut `k = 2` seed at accuracy `η`: `⌈max (randMixedTime) (randSameTime)⌉₊`. -/
def rgT2Cut (n q : ℕ) (chat η : ℝ) : ℕ := ⌈max (randMixedTime n q chat η) (randSameTime n q chat η)⌉₊

/-- Gates for strong `k`-error `ε` on a connected graph with cut constant `ĉ`. -/
def rgDepthCut (n q k E : ℕ) (chat Δ ε : ℝ) : ℕ := rgDepthLift n q k E (rgT2Cut n q chat (rgEta n q k ε)) Δ ε

/-- Gates of the bounded-degree `k = 2` seed at accuracy `η` for uniform edges (`w_min = 1/E`) on a graph of
maximum degree `d` and diameter `D`: the threshold of `StrongDesignRandomEdgeDeg`. -/
def rgT2Deg (n q d E D : ℕ) (lam η : ℝ) : ℕ :=
  ⌈max (((D : ℝ) * Real.log lam + 2 * Real.log (omegaDeg lam d) + Real.log ((n : ℝ) / η)) /
      (cU q lam * kappaB q lam (1 / (E : ℝ)) (omegaDeg lam d)))
    (randSameTimeCut n q (1 / (E : ℝ)) η)⌉₊

/-- Gates for strong `k`-error `ε` on a connected graph of maximum degree `d` and diameter `D`. -/
def rgDepthDeg (n q k d E D : ℕ) (lam Δ ε : ℝ) : ℕ :=
  rgDepthLift n q k E (rgT2Deg n q d E D lam (rgEta n q k ε)) Δ ε

/-- **Lifting a `k = 2` seed on any connected graph.** If every `m ≥ T₂` uniformly random edges of `G` give strong
2-error at most `rgEta` and `T₂` of them give `(1,1)` parallel error at most `rgEta`, then `T ≥ rgDepthLift` of
them give strong `k`-error at most `ε`. -/
def RandomEdgeGraphKLift : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k → G.Connected →
    (∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rgEta n q k ε)) →
    ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rgEta n q k ε) →
    rgDepthLift n q k (reE G) T₂ (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Strong `k`-designs from random edges of any connected graph, sparsest-cut form.** If
`ĉ |A| (n − |A|) ≤ cutW (reW G) A` for every non-absorbed `A`, then `T ≥ rgDepthCut` uniformly random edges of
`G` give strong `k`-error at most `ε`. -/
def RandomEdgeGraphKGapCut : Prop :=
  ∀ (n q k : ℕ) (chat ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < chat → 0 < ε → ε ≤ 1 → 0 < pathGap q k → G.Connected →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW (reW G) A) →
    rgDepthCut n q k (reE G) chat (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Strong `k`-designs from random edges of any connected graph of bounded degree.** For maximum degree `d`
with `d − 1 < λ < q²`, `1 ≤ λ`, `T ≥ rgDepthDeg` uniformly random edges of `G` give strong `k`-error at most
`ε`. -/
def RandomEdgeGraphKGapDeg : Prop :=
  ∀ (n q k d : ℕ) (lam ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 1 ≤ lam → (d : ℝ) - 1 < lam → lam < (q : ℝ) ^ 2 → 0 < ε → ε ≤ 1 →
    0 < pathGap q k → G.Connected → (∀ v, G.degree v ≤ d) →
    rgDepthDeg n q k d (reE G) G.diam lam (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
