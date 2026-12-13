import StrongKDesign.Sandwich.Assembly3
import StrongKDesign.ArbProof
import StrongKDesign.Numeric

/-!
# The strong `k`-design theorems without the one-sided sandwich hypothesis

`OneSidedSandwich n q j` holds for all `n, q, j` (`oneSidedSandwich`, `StrongKDesign/Sandwich/Assembly3.lean`). This
file restates every theorem of `Interval.lean`, `ArbProof.lean`, `BrickworkProof.lean` and `Numeric.lean` that takes
the hypothesis `hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j` with that hypothesis discharged by
`fun j _ _ => oneSidedSandwich n q j`. The statements are otherwise unchanged. The Statement Props `ArbBlocksK`,
`ArbWindowsK`, `BrickworkKSweeps`, `BrickworkKDepth` do not take `OneSidedSandwich` as a hypothesis; they are proved
here (`arbBlocksK`, `arbWindowsK`, `brickworkKSweeps`, `brickworkKDepth`).

## Main results

* `interval_sErrLe_noOS`, `interval_ladder_noOS`, `interval_gSweep_noOS` (`Interval.lean`);
* `arb_blocks_noOS`, `arbBlocksK_noOS`, `arbWindowsK_noOS` (`ArbProof.lean`, TEX Theorem 9; the remaining
  hypothesis is `MiddleGSweep`), and the Statement Props `arbBlocksK : ArbBlocksK`, `arbWindowsK : ArbWindowsK`;
* `brickwork_kDesign_blocks_noOS` (`BrickworkProof.lean`), `brickwork_kDesign_ceil_noOS`, `brickworkKSweeps_noOS`,
  `brickworkKDepth_noOS` (`Numeric.lean`; the remaining hypothesis is `MiddleBrickwork`), and the Statement Props
  `brickworkKSweeps : BrickworkKSweeps`, `brickworkKDepth : BrickworkKDepth`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## `Interval.lean` -/

/-- `interval_sErrLe` without `OneSidedSandwich`. -/
theorem interval_sErrLe_noOS {k N : ℕ} (B : ℕ → Seg n) (e : ℕ → ℝ) (θ : ℝ)
    (hL : ∀ i, 2 * i < N → SErrLe (lawAvg (q := q) (B (2 * i)).2) 2 (e 0))
    (hW : ∀ i, 2 * i + 2 < N → AFwdLe (lawAvg (q := q) ((B (2 * i)).cat (B (2 * i + 1))).2) k θ)
    (hW' : ∀ i, 2 * i + 2 < N → AFwdLe (lawInvAvg (q := q) ((B (2 * i + 1)).cat (B (2 * i + 2))).2) k θ)
    (he : ∀ m, m + 3 ≤ k → θ + 2 * e m + 4 * Real.sqrt (2 * e m) ≤ e (m + 1)) :
    ∀ m, m + 2 ≤ k → ∀ i, 2 * i + 2 * m + 1 ≤ N →
      SErrLe (lawAvg (q := q) (run B (2 * i) (2 * m + 1)).2) (m + 2) (e m) :=
  interval_sErrLe B e θ (fun j _ _ => oneSidedSandwich n q j) hL hW hW' he

/-- `interval_ladder` without `OneSidedSandwich`. -/
theorem interval_ladder_noOS {k : ℕ} (hk : 2 ≤ k) {κ ε : ℝ} (hκ : 136 ≤ κ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (B : ℕ → Seg n)
    (hL : ∀ i, 2 * i < 2 * k - 3 → SErrLe (lawAvg (q := q) (B (2 * i)).2) 2 (ladder κ ε (k - 2)))
    (hW : ∀ i, 2 * i + 2 < 2 * k - 3 →
      AFwdLe (lawAvg (q := q) ((B (2 * i)).cat (B (2 * i + 1))).2) k (ladder κ ε (k - 3) / 2))
    (hW' : ∀ i, 2 * i + 2 < 2 * k - 3 →
      AFwdLe (lawInvAvg (q := q) ((B (2 * i + 1)).cat (B (2 * i + 2))).2) k (ladder κ ε (k - 3) / 2)) :
    SErrLe (lawAvg (q := q) (run B 0 (2 * k - 3)).2) k ε :=
  interval_ladder hk hκ hε0 hε1 B (fun j _ _ => oneSidedSandwich n q j) hL hW hW'

/-- `interval_gSweep` without `OneSidedSandwich`: the only remaining hypothesis is `MiddleGSweep`. -/
theorem interval_gSweep_noOS {k g : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) {κ ε : ℝ}
    (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {Nf : ℝ → ℕ} {η : ℝ → ℝ}
    (hMid : MiddleGSweep n q k g Nf η) (B : ℕ → Seg n)
    (hL : ∀ i, 2 * i < 2 * k - 3 → SErrLe (lawAvg (q := q) (B (2 * i)).2) 2 (ladder κ ε (k - 2)))
    (hLm : ∀ i, 2 * i < 2 * k - 3 → MErrLe (q := q) (B (2 * i)).2 (η (ladder κ ε (k - 3) / 2)))
    (hM : ∀ i, 2 * i + 1 < 2 * k - 3 → HasWindows (B (2 * i + 1)).2 (Nf (ladder κ ε (k - 3) / 2)) (IsGSweep g)) :
    SErrLe (lawAvg (q := q) (run B 0 (2 * k - 3)).2) k ε :=
  interval_gSweep hk hn hq hg hκ hε0 hε1 hMid B (fun j _ _ => oneSidedSandwich n q j) hL hLm hM

/-! ## `ArbProof.lean` (TEX Theorem 9) -/

/-- `arb_blocks` without `OneSidedSandwich`: the only remaining hypothesis is `MiddleGSweep`. -/
theorem arb_blocks_noOS {k g : ℕ} {κ ε : ℝ} {N : ℝ → ℕ} {η : ℝ → ℝ} (B : ℕ → List (Edge n))
    (X Y : List (Edge n)) {M : ℕ} (S : Fin M → Edge n)
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMid : MiddleGSweep n q k g N η)
    (hL : ∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo κ ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (η (kTheta κ ε k)))
    (hM : ∀ i, i < k - 2 → HasWindows (B (2 * i + 1)).get (N (kTheta κ ε k)) (IsGSweep g))
    (hS : List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y) :
    SErrLe (lawAvg (q := q) S) k ε :=
  arb_blocks B X Y S hn hq hg hk hκ hε0 hε1 (fun j _ _ => oneSidedSandwich n q j) hMid hL hM hS

/-- `ArbBlocksK` (`ArbStatement.lean`) without `OneSidedSandwich`. -/
theorem arbBlocksK_noOS (n q k g : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (B : ℕ → List (Edge n))
    (X Y : List (Edge n)) (M : ℕ) (S : Fin M → Edge n)
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMid : MiddleGSweep n q k g N η)
    (hL : ∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo κ ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (η (kTheta κ ε k)))
    (hM : ∀ i, i < k - 2 → HasWindows (B (2 * i + 1)).get (N (kTheta κ ε k)) (IsGSweep g))
    (hS : List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y) :
    SErrLe (lawAvg (q := q) S) k ε :=
  arbBlocksK_ofOS n q k g κ ε N η B X Y M S hn hq hg hk hκ hε0 hε1 (fun j _ _ => oneSidedSandwich n q j) hMid hL hM hS

/-- `ArbWindowsK` (`ArbStatement.lean`) without `OneSidedSandwich`. -/
theorem arbWindowsK_noOS (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (κ ε : ℝ) (N : ℝ → ℕ)
    (η : ℝ → ℝ) (R M : ℕ) (S : Fin M → Edge n)
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMid : MiddleGSweep n q k g N η) (hK2 : K2Windows n q P R₂) (hPg : ∀ B, P B → IsGSweep g B)
    (hη : 0 < η (kTheta κ ε k)) (hR₂ : 0 ≤ R₂ (kEpsL κ ε k η)) (hS : HasWindows S R P)
    (hR : ((k : ℝ) - 1) * (R₂ (kEpsL κ ε k η) + 1) + ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ R) :
    SErrLe (lawAvg (q := q) S) k ε :=
  arbWindowsK_ofOS n q k g P R₂ κ ε N η R M S hn hq hg hk hκ hε0 hε1 (fun j _ _ => oneSidedSandwich n q j) hMid hK2
    hPg hη hR₂ hS hR

/-- **`ArbBlocksK`** (`ArbStatement.lean`, TEX Theorem 9, per-block form). -/
theorem arbBlocksK : ArbBlocksK := arbBlocksK_noOS

/-- **`ArbWindowsK`** (`ArbStatement.lean`, TEX Theorem 9, window form). -/
theorem arbWindowsK : ArbWindowsK := arbWindowsK_noOS

/-! ## `BrickworkProof.lean` and `Numeric.lean` (brickwork on a `D`-dimensional grid) -/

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
