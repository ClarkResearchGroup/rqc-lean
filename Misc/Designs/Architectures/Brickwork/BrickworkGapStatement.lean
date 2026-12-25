import Misc.Designs.Architectures.Brickwork.BrickworkStatement
import Designs.Constants.BasicStatement
import Designs.Model.PathGapStatement
import Misc.Designs.StrongKDesign.MiddleConstStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Strong `k`-designs from `D`-dimensional brickwork in terms of the path gap: statements

The brickwork headline of the strong `k`-designs. This file imports only Mathlib (through
`Misc/Designs/Architectures/Brickwork/BrickworkStatement.lean`, `Designs/Constants/BasicStatement.lean`,
`Designs/Model/PathGapStatement.lean` and the Statement files of `StrongDesign`). The proofs are in
`Misc/Designs/Architectures/Brickwork/BrickworkFree.lean`.

The circuit is brickwork on the box `{0, …, L−1}^D` (`n = L^D` sites, `brickwork`, `Designs/Graphs/GridDStatement.lean`)
in any periodic layer order (`IsBrickOrder`); a sweep is one period of `2D` layers. The depth is explicit:
`T ≥ (k − 1) T₂ + 2D(k − 2) Nmid(Δ, θ)` layers with `Δ = pathGap q k`, `θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))`
and `T₂ = 156 D³ L + 194 D log(L^{2D}/etaMid θ) + 1024 D`, the depth at which brickwork is a strong 2-design with
error `etaMid θ = θ⁴/(64 · 4^k k³ L^D log q)`. `Nmid`, `etaMid` are the closed forms of
`Designs/Constants/BasicStatement.lean`; `Nmid` grows like `1/Δ`. The proofs also give the same bound with a free
parameter `κ ≥ 136` in place of `136` and `min(κ (ε/κ)^(2^(k−2)), etaMid θ)` in place of `etaMid θ`
(`brickworkKDepth_pathGap`); at `κ = 136` the minimum is its second argument (`kEpsL_136`).

`pathGap q k` (`Designs/Model/PathGapStatement.lean`) is the largest `Δ` such that the path Hamiltonian
`∑_{i<b−1} (id − E^{(r)}_{i,i+1})` is at least `Δ (id − E^{(r)}_{[b]})` for ALL orders `1 ≤ r ≤ k` and ALL path
lengths `b ≥ 2`. It is positive for `q ≥ 2`, `k ≥ 1` (`pathGap_pos`,
`Misc/Designs/StrongKDesign/Middle/PathGapPos.lean`), so the statements have no hypothesis on it. The sweep constant
inside `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`).

## Main statements

* `BrickworkKDepthGap`: brickwork of depth `T ≥ (k − 1) T₂ + 2D(k − 2) Nmid(pathGap q k, θ)` has strong `k`-error
  `≤ ε`.
* `BrickworkKSweepsGap`: the same counted in sweeps,
  `s ≥ (k − 1)(78 D² L + 97 log(L^{2D}/etaMid θ) + 512) + (k − 2) Nmid(pathGap q k, θ)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in layers.** Brickwork of depth
`T ≥ (k − 1) T₂ + 2D(k − 2) Nmid L D q k (pathGap q k) θ` in a brick order has strong `k`-error at most `ε`, where
`θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))` and `T₂ = 156 D³ L + 194 D log(L^{2D}/etaMid L D q k θ) + 1024 D` is the
depth at which brickwork is a strong 2-design with error `etaMid θ = θ⁴/(64 · 4^k k³ L^D log q)`. -/
def BrickworkKDepthGap : Prop :=
  ∀ (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L +
        194 * D * Real.log ((L : ℝ) ^ (2 * D) / etaMid L D q k (kTheta 136 ε k)) + 1024 * D) +
        2 * D * ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta 136 ε k) ≤ T →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps** (periods of `2D` layers).
Brickwork of
`s ≥ (k − 1)(78 D² L + 97 log(L^{2D}/etaMid L D q k θ) + 512) + (k − 2) Nmid L D q k (pathGap q k) θ` sweeps,
`θ = kTheta 136 ε k`, in a brick order has strong `k`-error at most `ε`. -/
def BrickworkKSweepsGap : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L +
        97 * Real.log ((L : ℝ) ^ (2 * D) / etaMid L D q k (kTheta 136 ε k)) + 512) +
        ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta 136 ε k) ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
