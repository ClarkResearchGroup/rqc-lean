import StrongKDesign.Hyp

/-!
# Strong `k`-designs from `D`-dimensional brickwork: statements

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Theorem 9; plan `Notes/plans/ANALYSIS.md` §2.1
(E1). This file imports only Mathlib (through `StrongKDesign/Hyp.lean`, `StrongKDesign/Defs.lean` and the Statement
files of `StrongDesign`). The proofs are in `StrongKDesign/BrickworkProof.lean`, `StrongKDesign/Numeric.lean` and
`StrongKDesign/NoOS.lean`.

The circuit is brickwork on the box `{0, …, L−1}^D` (`n = L^D` sites, `brickwork`, `GridDStatement.lean`) in any
periodic layer order (`IsBrickOrder`). A *sweep* is one period of `2D` layers. Its sweeps are cut into the interval
layout `L₀ M₁ L₂ … L_{2k−4}` (`StrongKDesign/Interval.lean`): `k − 1` blocks `L` of `s_L` sweeps each and `k − 2`
blocks `M` of `s_M` sweeps each; extra sweeps or layers after them are allowed. Each `L` block is an approximate
strong 2-design with small `m` (`GridDBrickworkDepthMeas`, proved); each pair `L M` and `M L` has small `a→_k`
(the hypothesis `MiddleBrickwork`, TEX Theorem 7); the interval induction uses `OneSidedSandwich` (TEX
Proposition 6) at the levels `3, …, k`, which is proved for all `n, q, k` (`oneSidedSandwich`,
`StrongKDesign/Sandwich/Assembly3.lean`) and is therefore not a hypothesis of the statements.

## Constants

The accuracy ladder `ε_{r−1} = ε_r² / κ` (`κ ≥ 136`; TEX uses `κ = 512`) starting from `ε_k = ε` has the closed form
`ε_r = κ (ε/κ)^(2^(k−r))`. The `L` blocks need `s_2 ≤ ε_2 = κ (ε/κ)^(2^(k−2))` (`kEpsTwo`); the middle target is
`θ = ε_3 / 2 = κ (ε/κ)^(2^(k−3)) / 2` (`kTheta`); the `L` blocks also need `m ≤ η θ`, the target of TEX Theorem 7.
With `ε_L = min(ε_2, η θ)` (`kEpsL`), the `L` blocks have `s_L ≥ 78 D² L + 97 log(L^(2D)/ε_L) + 512` sweeps (the
window bound of `GridDBrickworkMeas`, one extra sweep for the integer part and one for the rounding up), and the
`M` blocks `s_M ≥ N θ` sweeps. All errors are in the half norm (`StrongKDesign/Defs.lean`).

## Main statements

* `BrickworkKSweeps`: brickwork of `s` sweeps with
  `s ≥ (k − 1) (78 D² L + 97 log(L^(2D)/ε_L) + 512) + (k − 2) N θ` has strong `k`-error `≤ ε`.
* `BrickworkKDepth`: brickwork of depth (number of layers)
  `T ≥ (k − 1) (156 D³ L + 194 D log(L^(2D)/ε_L) + 1024 D) + 2 D (k − 2) N θ` has strong `k`-error `≤ ε`.

Both are conditional on `MiddleBrickwork L D q k N η`, a hypothesis of the statement, and require `0 < η θ`. The
proofs are completed in `StrongKDesign/NoOS.lean`. For the explicit `N = Nmid`, `η = etaMid`, `MiddleBrickwork` is
discharged under the path gap: see `StrongKDesign/BrickworkGapStatement.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The accuracy of the `L` blocks for the strong 2-error: `ε_2 = κ (ε/κ)^(2^(k−2))`. -/
def kEpsTwo (κ ε : ℝ) (k : ℕ) : ℝ := κ * (ε / κ) ^ 2 ^ (k - 2)

/-- The middle target: `θ = ε_3 / 2 = κ (ε/κ)^(2^(k−3)) / 2`. -/
def kTheta (κ ε : ℝ) (k : ℕ) : ℝ := κ * (ε / κ) ^ 2 ^ (k - 3) / 2

/-- The accuracy of the `L` blocks: `ε_L = min(ε_2, η θ)`. -/
def kEpsL (κ ε : ℝ) (k : ℕ) (η : ℝ → ℝ) : ℝ := min (kEpsTwo κ ε k) (η (kTheta κ ε k))

/-- Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps (periods of `2D` layers). -/
def BrickworkKSweeps : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleBrickwork L D q k N η →
    0 < η (kTheta κ ε k) → IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) + 512) +
        ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

/-- Strong `k`-designs from `D`-dimensional brickwork, counted in layers. -/
def BrickworkKDepth : Prop :=
  ∀ (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleBrickwork L D q k N η →
    0 < η (kTheta κ ε k) → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) +
        1024 * D) + 2 * D * ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ T →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
