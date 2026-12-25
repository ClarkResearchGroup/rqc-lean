import Misc.Designs.StrongKDesign.Sandwich.Assembly3
import Designs.Model.Windows
import Misc.Designs.StrongKDesign.ArbProof
import Misc.Designs.StrongKDesign.ArbStatement
import Misc.Designs.StrongKDesign.Interval
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Recursion

/-!
# The strong `k`-design theorems without the one-sided sandwich hypothesis

`OneSidedSandwich n q j` holds for all `n, q, j` (`oneSidedSandwich`,
`Misc/Designs/StrongKDesign/Sandwich/Assembly3.lean`). This file restates every theorem of `Interval.lean` and
`ArbProof.lean` that takes the hypothesis `hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j` with that hypothesis
discharged by `fun j _ _ => oneSidedSandwich n q j`. The statements are otherwise unchanged. The Statement Props
`ArbBlocksK`, `ArbWindowsK` do not take `OneSidedSandwich` as a hypothesis; they are proved here (`arbBlocksK`,
`arbWindowsK`). The brickwork theorems are restated in the same way in `Misc/Designs/Architectures/Brickwork/NoOS.lean`.

## Main results

* `interval_sErrLe_noOS`, `interval_ladder_noOS`, `interval_gSweep_noOS` (`Interval.lean`);
* `arb_blocks_noOS`, `arbBlocksK_noOS`, `arbWindowsK_noOS` (`ArbProof.lean`, TEX Theorem 9; the remaining
  hypothesis is `MiddleGSweep`), and the Statement Props `arbBlocksK : ArbBlocksK`, `arbWindowsK : ArbWindowsK`.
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

end StrongKDesign

end
