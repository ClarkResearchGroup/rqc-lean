import Misc.Designs.Architectures.Brickwork.NoOS
import Designs.Strong.Additive.HigherMoments.Criteria.StartValues
import Designs.KCopies.Step2GatesToRegion.PathGapBasic
import Misc.Designs.Architectures.Brickwork.BrickworkGapStatement
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Middle.MixedDischarge
import Misc.Designs.StrongKDesign.Middle.SectorInduction
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# Strong `k`-designs from `D`-dimensional brickwork without `OneSidedSandwich` and `MiddleBrickwork`

The brickwork theorems of `Misc/Designs/Architectures/Brickwork/BrickworkStatement.lean` (`BrickworkKSweeps`,
`BrickworkKDepth`),
proved in `Misc/Designs/Architectures/Brickwork/BrickworkProof.lean` /
`Misc/Designs/Architectures/Brickwork/Numeric.lean`, with both hypotheses of the statement discharged:
* `OneSidedSandwich (L^D) q j` by `oneSidedSandwich` (through `Misc/Designs/Architectures/Brickwork/NoOS.lean`);
* `MiddleBrickwork L D q k N η` with the explicit `N = Nmid L D q k Δ` and `η = etaMid L D q k` of
  `Designs/Constants/BasicStatement.lean`, by `middleBrickwork_explicit` (`Designs/KCopies/Pairs/Sectors.lean`), whose
  hypothesis `MixedInputs L D q k Δ (etaMid L D q k)` (the inputs of Eisert §5–6 for the mixed sectors on large
  systems) is discharged by `mixedInputs_of_pathGap`
  (`Designs/Strong/Additive/HigherMoments/Criteria/StartValues.lean`).

The only hypotheses of `brickworkKSweeps_free` / `brickworkKDepth_free` besides arithmetic conditions are `0 < Δ` and
`PathGapGe q k Δ` (the audit-surface definition of `Designs/Model/PathGapStatement.lean`): `Δ` is a lower bound on the
gap of the path Hamiltonian for paths of ALL lengths `b ≥ 2`, short paths included, uniformly in the order
`1 ≤ r ≤ k`, not only for long paths. The conditional versions `brickworkKSweeps_ofMixedInputs` /
`brickworkKDepth_ofMixedInputs` take `MixedInputs` as a hypothesis.

With `Δ = pathGap q k` (the largest admissible `Δ`, `Designs/Model/PathGapStatement.lean`; the supremum is attained,
`pathGapGe_pathGap`), the only non-arithmetic hypothesis is `0 < pathGap q k` (`brickworkKDepth_pathGap`,
`brickworkKSweeps_pathGap`). With `pathGap_pos` they prove the Props `BrickworkKDepthGap` / `BrickworkKSweepsGap`
(`Misc/Designs/Architectures/Brickwork/BrickworkGapStatement.lean`). Any `0 < Δ ≤ pathGap q k` also works
(`brickworkKDepth_of_le_pathGap`, `brickworkKSweeps_of_le_pathGap`), with the larger `Nmid L D q k Δ`.

The depth is explicit: `T ≥ (k − 1)(156 D³ L + 194 D log(L^{2D}/ε_L) + 1024 D) + 2D(k − 2) Nmid(θ)` layers, with
`θ = kTheta κ ε k`, `ε_L = min(ε_2, etaMid(θ))`. The sweep constant `midPsweep` inside `Nmid` is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).

## Main results

* `brickworkKSweeps_ofMixedInputs`, `brickworkKDepth_ofMixedInputs`: conditional on `MixedInputs`;
* **`brickworkKSweeps_free`**, **`brickworkKDepth_free`**: hypotheses `0 < Δ` and `PathGapGe q k Δ` only;
* `brickworkKSweeps_of_le_pathGap`, `brickworkKDepth_of_le_pathGap`: any `0 < Δ ≤ pathGap q k`;
* **`brickworkKSweeps_pathGap`**, **`brickworkKDepth_pathGap`**: `Δ = pathGap q k`, hypothesis `0 < pathGap q k`;
* `brickworkKSweepsGap : BrickworkKSweepsGap`, `brickworkKDepthGap : BrickworkKDepthGap` (the Statement Props, at
  `κ = 136`), with the minimum evaluated by `kEpsL_136` (`Misc/Designs/StrongKDesign/LadderLemmas.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps**, with `OneSidedSandwich` and
`MiddleBrickwork` discharged (`N = Nmid L D q k Δ`, `η = etaMid L D q k`). Hypotheses: `0 < Δ`, `PathGapGe q k Δ`
(`Δ` bounds the gap of paths of ALL lengths) and the §5–6 inputs
`MixedInputs L D q k Δ (etaMid L D q k)` (discharged by `mixedInputs_of_pathGap`; see `brickworkKSweeps_free`).
The sweep constant inside `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem brickworkKSweeps_ofMixedInputs (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε Δ : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hin : MixedInputs L D q k Δ (etaMid L D q k))
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hs : ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L +
        97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 512) +
        ((k : ℝ) - 2) * Nmid L D q k Δ (kTheta κ ε k) ≤ s) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKSweeps_noOS L D q k s M σ S κ ε (Nmid L D q k Δ) (etaMid L D q k) hD hL hq hk hκ hε0 hε1
    (middleBrickwork_explicit hΔ hgap hin)
    (etaMid_pos hq (by omega) hL (kTheta_pos (by linarith) hε0 k)) hσ hS hs

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in layers**, with `OneSidedSandwich` and
`MiddleBrickwork` discharged (`N = Nmid L D q k Δ`, `η = etaMid L D q k`): brickwork of depth
`T ≥ (k − 1)(156 D³ L + 194 D log(L^{2D}/ε_L) + 1024 D) + 2D(k − 2) Nmid(θ)` has strong `k`-error at most `ε`.
Hypotheses: `0 < Δ`, `PathGapGe q k Δ` (`Δ` bounds the gap of paths of ALL lengths) and the §5–6 inputs
`MixedInputs L D q k Δ (etaMid L D q k)` (discharged by `mixedInputs_of_pathGap`; see `brickworkKDepth_free`).
The sweep constant inside `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem brickworkKDepth_ofMixedInputs (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε Δ : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hin : MixedInputs L D q k Δ (etaMid L D q k))
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L +
        194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 1024 * D) +
        2 * D * ((k : ℝ) - 2) * Nmid L D q k Δ (kTheta κ ε k) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKDepth_noOS L D q k T M σ S κ ε (Nmid L D q k Δ) (etaMid L D q k) hD hL hq hk hκ hε0 hε1
    (middleBrickwork_explicit hΔ hgap hin)
    (etaMid_pos hq (by omega) hL (kTheta_pos (by linarith) hε0 k)) hσ hS hT

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps, from the path gap alone.** Brickwork of
`s ≥ (k − 1)(78 D² L + 97 log(L^{2D}/ε_L) + 512) + (k − 2) Nmid(θ)` sweeps (`θ = kTheta κ ε k`,
`ε_L = kEpsL κ ε k (etaMid L D q k)`) in a brick order has strong `k`-error at most `ε`. The only hypotheses besides
the arithmetic conditions on `D, L, q, k, κ, ε` are `0 < Δ` and `PathGapGe q k Δ`: `Δ` is a lower bound on the gap
of the path Hamiltonian for paths of ALL lengths, not just long ones. The sweep constant inside `Nmid` is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem brickworkKSweeps_free (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε Δ : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hs : ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L +
        97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 512) +
        ((k : ℝ) - 2) * Nmid L D q k Δ (kTheta κ ε k) ≤ s) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKSweeps_ofMixedInputs L D q k s M σ S κ ε Δ hD hL hq hk hκ hε0 hε1 hΔ hgap
    (mixedInputs_of_pathGap hΔ hgap) hσ hS hs

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in layers, from the path gap alone.** Brickwork of
depth `T ≥ (k − 1)(156 D³ L + 194 D log(L^{2D}/ε_L) + 1024 D) + 2D(k − 2) Nmid(θ)` (`θ = kTheta κ ε k`,
`ε_L = kEpsL κ ε k (etaMid L D q k)`) in a brick order has strong `k`-error at most `ε`. The only hypotheses besides
the arithmetic conditions on `D, L, q, k, κ, ε` are `0 < Δ` and `PathGapGe q k Δ`: `Δ` is a lower bound on the gap
of the path Hamiltonian for paths of ALL lengths, not just long ones. The sweep constant inside `Nmid` is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem brickworkKDepth_free (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε Δ : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L +
        194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 1024 * D) +
        2 * D * ((k : ℝ) - 2) * Nmid L D q k Δ (kTheta κ ε k) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKDepth_ofMixedInputs L D q k T M σ S κ ε Δ hD hL hq hk hκ hε0 hε1 hΔ hgap
    (mixedInputs_of_pathGap hΔ hgap) hσ hS hT

/-- `brickworkKSweeps_free` for any `0 < Δ ≤ pathGap q k` (`PathGapGe` is monotone in `Δ`). -/
theorem brickworkKSweeps_of_le_pathGap (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D))
    (κ ε Δ : ℝ) (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (hΔg : Δ ≤ pathGap q k)
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hs : ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L +
        97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 512) +
        ((k : ℝ) - 2) * Nmid L D q k Δ (kTheta κ ε k) ≤ s) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKSweeps_free L D q k s M σ S κ ε Δ hD hL hq hk hκ hε0 hε1 hΔ ((pathGapGe_pathGap q k).mono hΔg) hσ hS hs

/-- `brickworkKDepth_free` for any `0 < Δ ≤ pathGap q k` (`PathGapGe` is monotone in `Δ`). -/
theorem brickworkKDepth_of_le_pathGap (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D))
    (κ ε Δ : ℝ) (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (hΔg : Δ ≤ pathGap q k)
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L +
        194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 1024 * D) +
        2 * D * ((k : ℝ) - 2) * Nmid L D q k Δ (kTheta κ ε k) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKDepth_free L D q k T M σ S κ ε Δ hD hL hq hk hκ hε0 hε1 hΔ ((pathGapGe_pathGap q k).mono hΔg) hσ hS hT

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps, in terms of the path gap.** If
`0 < pathGap q k`, brickwork of `s ≥ (k − 1)(78 D² L + 97 log(L^{2D}/ε_L) + 512) + (k − 2) Nmid(pathGap q k, θ)`
sweeps (`θ = kTheta κ ε k`, `ε_L = kEpsL κ ε k (etaMid L D q k)`) in a brick order has strong `k`-error at most `ε`.
`pathGap q k` is the largest `Δ` with `PathGapGe q k Δ` (paths of ALL lengths `b ≥ 2`, all orders `1 ≤ r ≤ k`); its
positivity is a hypothesis here and is proved in `Misc/Designs/StrongKDesign/Middle/PathGapPos.lean` (`pathGap_pos`).
The sweep constant inside `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem brickworkKSweeps_pathGap (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hgap : 0 < pathGap q k)
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hs : ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L +
        97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 512) +
        ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta κ ε k) ≤ s) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKSweeps_free L D q k s M σ S κ ε (pathGap q k) hD hL hq hk hκ hε0 hε1 hgap (pathGapGe_pathGap q k)
    hσ hS hs

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in layers, in terms of the path gap.** If
`0 < pathGap q k`, brickwork of depth `T ≥ (k − 1)(156 D³ L + 194 D log(L^{2D}/ε_L) + 1024 D) + 2D(k − 2)
Nmid(pathGap q k, θ)` (`θ = kTheta κ ε k`, `ε_L = kEpsL κ ε k (etaMid L D q k)`) in a brick order has strong
`k`-error at most `ε`. `pathGap q k` is the largest `Δ` with `PathGapGe q k Δ` (paths of ALL lengths `b ≥ 2`, all
orders `1 ≤ r ≤ k`); its positivity is a hypothesis here and is proved in
`Misc/Designs/StrongKDesign/Middle/PathGapPos.lean` (`pathGap_pos`). The sweep constant inside `Nmid` is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem brickworkKDepth_pathGap (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hgap : 0 < pathGap q k)
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L +
        194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k (etaMid L D q k)) + 1024 * D) +
        2 * D * ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta κ ε k) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKDepth_free L D q k T M σ S κ ε (pathGap q k) hD hL hq hk hκ hε0 hε1 hgap (pathGapGe_pathGap q k)
    hσ hS hT

/-- **`BrickworkKSweepsGap`** (`Misc/Designs/Architectures/Brickwork/BrickworkGapStatement.lean`):
`brickworkKSweeps_pathGap` at `κ = 136`, with the minimum `kEpsL 136 ε k (etaMid L D q k)` evaluated by `kEpsL_136`. -/
theorem brickworkKSweepsGap : BrickworkKSweepsGap := by
  intro L D q k s M σ S ε hD hL hq hk hε0 hε1 hσ hS hs
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine brickworkKSweeps_pathGap L D q k s M σ S 136 ε hD hL hq hk le_rfl hε0 hε1 hgap hσ hS ?_
  rwa [kEpsL_136 hD hL hq hk hε0 hε1]

/-- **`BrickworkKDepthGap`** (`Misc/Designs/Architectures/Brickwork/BrickworkGapStatement.lean`), the headline of
`StrongKDesign`: `brickworkKDepth_pathGap` at `κ = 136`, with the minimum evaluated by `kEpsL_136`. -/
theorem brickworkKDepthGap : BrickworkKDepthGap := by
  intro L D q k T M σ S ε hD hL hq hk hε0 hε1 hσ hS hT
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine brickworkKDepth_pathGap L D q k T M σ S 136 ε hD hL hq hk le_rfl hε0 hε1 hgap hσ hS ?_
  rwa [kEpsL_136 hD hL hq hk hε0 hε1]

end StrongKDesign

end
