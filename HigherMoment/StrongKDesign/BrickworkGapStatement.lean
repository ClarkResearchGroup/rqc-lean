import StrongKDesign.BrickworkStatement
import StrongKDesign.MiddleConstStatement
import StrongKDesign.Middle.PathGap

/-!
# Strong `k`-designs from `D`-dimensional brickwork in terms of the path gap: statements

The headline of `StrongKDesign`. This file imports only Mathlib (through `StrongKDesign/BrickworkStatement.lean`,
`StrongKDesign/MiddleConstStatement.lean`, `StrongKDesign/Middle/PathGap.lean` and the Statement files of
`StrongDesign`). The proofs are in `StrongKDesign/BrickworkFree.lean`.

The circuit is brickwork on the box `{0, …, L−1}^D` (`n = L^D` sites, `brickwork`, `GridDStatement.lean`) in any
periodic layer order (`IsBrickOrder`); a sweep is one period of `2D` layers. The depth is explicit:
`T ≥ (k − 1)(156 D³ L + 194 D log(L^{2D}/ε_L) + 1024 D) + 2D(k − 2) Nmid(Δ, θ)` layers with `Δ = pathGap q k`,
`θ = kTheta κ ε k = κ (ε/κ)^(2^(k−3)) / 2`, `ε_L = kEpsL κ ε k (etaMid L D q k) = min(κ (ε/κ)^(2^(k−2)), etaMid θ)`
and `κ ≥ 136` a free parameter. `Nmid`, `etaMid` are the closed forms of `StrongKDesign/MiddleConstStatement.lean`;
`Nmid` grows like `1/Δ`.

`pathGap q k` (`StrongKDesign/Middle/PathGap.lean`) is the largest `Δ` such that the path Hamiltonian
`∑_{i<b−1} (id − E^{(r)}_{i,i+1})` is at least `Δ (id − E^{(r)}_{[b]})` for ALL orders `1 ≤ r ≤ k` and ALL path
lengths `b ≥ 2`. The statements assume `0 < pathGap q k`, which is not proved in Lean. The sweep constant inside
`Nmid` is `16 (q^{4k} + 1) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence and
Virosztek's metric theorem.

## Main statements

* `BrickworkKDepthGap`: brickwork of depth `T ≥ (k − 1)(156 D³ L + 194 D log(L^{2D}/ε_L) + 1024 D)
  + 2D(k − 2) Nmid(pathGap q k, θ)` has strong `k`-error `≤ ε`.
* `BrickworkKSweepsGap`: the same counted in sweeps,
  `s ≥ (k − 1)(78 D² L + 97 log(L^{2D}/ε_L) + 512) + (k − 2) Nmid(pathGap q k, θ)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in layers.** If `0 < pathGap q k`, brickwork of depth
`T ≥ (k − 1)(156 D³ L + 194 D log(L^{2D}/ε_L) + 1024 D) + 2D(k − 2) Nmid L D q k (pathGap q k) θ` in a brick order
has strong `k`-error at most `ε`. -/
def BrickworkKDepthGap : Prop :=
  ∀ (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L +
        194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 1024 * D) +
        2 * D * ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta κ ε k) ≤ T →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps** (periods of `2D` layers). If
`0 < pathGap q k`, brickwork of `s ≥ (k − 1)(78 D² L + 97 log(L^{2D}/ε_L) + 512) + (k − 2) Nmid L D q k (pathGap q k) θ`
sweeps in a brick order has strong `k`-error at most `ε`. -/
def BrickworkKSweepsGap : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L +
        97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 512) +
        ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta κ ε k) ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
