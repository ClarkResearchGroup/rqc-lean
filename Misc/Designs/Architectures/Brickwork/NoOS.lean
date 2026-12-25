import Misc.Designs.StrongKDesign.NoOS
import Misc.Designs.Architectures.Brickwork.Numeric
import Misc.Designs.Architectures.Brickwork.BrickworkProof
import Misc.Designs.Architectures.Brickwork.BrickworkStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Sandwich.Assembly3
import Misc.Designs.StrongKDesign.Recursion

/-!
# Strong `k`-designs from `D`-dimensional brickwork without the one-sided sandwich hypothesis

`OneSidedSandwich n q j` holds for all `n, q, j` (`oneSidedSandwich`,
`Misc/Designs/StrongKDesign/Sandwich/Assembly3.lean`). This
file restates the theorems of `Misc/Designs/Architectures/Brickwork/BrickworkProof.lean` and
`Misc/Designs/Architectures/Brickwork/Numeric.lean` that take the hypothesis
`hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich (L^D) q j` with that hypothesis discharged by
`fun j _ _ => oneSidedSandwich (L ^ D) q j`, as `Misc/Designs/StrongKDesign/NoOS.lean` does for the general theorems.
The Statement
Props `BrickworkKSweeps`, `BrickworkKDepth` (`Misc/Designs/Architectures/Brickwork/BrickworkStatement.lean`) are proved
here.

## Main results

* `brickwork_kDesign_blocks_noOS`, `brickwork_kDesign_ceil_noOS`, `brickworkKSweeps_noOS`, `brickworkKDepth_noOS`
  (the remaining hypothesis is `MiddleBrickwork`), and the Statement Props
  `brickworkKSweeps : BrickworkKSweeps`, `brickworkKDepth : BrickworkKDepth`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {q : ℕ}

/-- `brickwork_kDesign_blocks` without `OneSidedSandwich`: the only remaining hypothesis is `MiddleBrickwork`. -/
theorem brickwork_kDesign_blocks_noOS {L D k T M : ℕ} (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k)
    {κ ε : ℝ} (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {N : ℝ → ℕ} {η : ℝ → ℝ}
    (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (ladder κ ε (k - 3) / 2)) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {S : Fin M → Edge (L ^ D)} (hS : List.ofFn S = brickwork L D T σ) {sL sM : ℕ}
    (hsL : 78 * (D : ℝ) ^ 2 * L +
      97 * Real.log ((L : ℝ) ^ (2 * D) / min (ladder κ ε (k - 2)) (η (ladder κ ε (k - 3) / 2))) + 511 ≤ sL)
    (hsM : N (ladder κ ε (k - 3) / 2) ≤ sM) (hT : 2 * D * ((k - 1) * sL + (k - 2) * sM) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickwork_kDesign_blocks hD hL hq hk hκ hε0 hε1 (fun j _ _ => oneSidedSandwich (L ^ D) q j) hMid hη hσ hS hsL
    hsM hT

/-- `brickwork_kDesign_ceil` without `OneSidedSandwich`: the only remaining hypothesis is `MiddleBrickwork`. -/
theorem brickwork_kDesign_ceil_noOS {L D q k T M : ℕ} (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D))
    {κ ε : ℝ} {N : ℝ → ℕ} {η : ℝ → ℝ}
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (kTheta κ ε k)) (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : 2 * D * ((k - 1) * ⌈78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) + 511⌉₊ +
      (k - 2) * N (kTheta κ ε k)) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickwork_kDesign_ceil σ S hD hL hq hk hκ hε0 hε1 (fun j _ _ => oneSidedSandwich (L ^ D) q j) hMid hη hσ hS hT

/-- `BrickworkKSweeps` (`BrickworkStatement.lean`) without `OneSidedSandwich`: strong `k`-designs from
`D`-dimensional brickwork, counted in sweeps, with `MiddleBrickwork` the only remaining hypothesis. -/
theorem brickworkKSweeps_noOS (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ)
    (N : ℝ → ℕ) (η : ℝ → ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (kTheta κ ε k)) (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hs : ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) + 512) +
        ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ s) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKSweeps_ofOS L D q k s M σ S κ ε N η hD hL hq hk hκ hε0 hε1 (fun j _ _ => oneSidedSandwich (L ^ D) q j)
    hMid hη hσ hS hs

/-- `BrickworkKDepth` (`BrickworkStatement.lean`) without `OneSidedSandwich`: strong `k`-designs from
`D`-dimensional brickwork, counted in layers, with `MiddleBrickwork` the only remaining hypothesis. -/
theorem brickworkKDepth_noOS (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ)
    (N : ℝ → ℕ) (η : ℝ → ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (kTheta κ ε k)) (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) +
        1024 * D) + 2 * D * ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε :=
  brickworkKDepth_ofOS L D q k T M σ S κ ε N η hD hL hq hk hκ hε0 hε1 (fun j _ _ => oneSidedSandwich (L ^ D) q j)
    hMid hη hσ hS hT

/-- **`BrickworkKSweeps`** (`BrickworkStatement.lean`). -/
theorem brickworkKSweeps : BrickworkKSweeps := brickworkKSweeps_noOS

/-- **`BrickworkKDepth`** (`BrickworkStatement.lean`). -/
theorem brickworkKDepth : BrickworkKDepth := brickworkKDepth_noOS

end StrongKDesign

end
