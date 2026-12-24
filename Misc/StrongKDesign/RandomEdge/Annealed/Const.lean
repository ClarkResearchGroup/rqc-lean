import Misc.StrongKDesign.RandomEdge.AllToAllAnnealedStatement
import StrongKDesign.Middle.MixedDischarge
import StrongKDesign.Middle.PathGapSanity
import StrongKDesign.LadderLemmas
import StrongKDesign.MiddleArbConst
import Misc.StrongKDesign.LadderLemmas
import Misc.StrongKDesign.LadderStatement

/-!
# Constants of the annealed all-to-all theorem

This file holds the part of `StrongKDesign/RandomEdge/Annealed/Const.lean` that only superseded results use.

Arithmetic facts about the constants of `StrongKDesign/AllToAllAnnealedStatement.lean` (`annA`, `annA0`, `annNord`,
`annNq`, `Nann`), proved from `StrongKDesign/MiddleArbConst.lean` and the brickwork constants at `L = n`, `D = 1`.

## Main results

* `annA0_nonneg`, `annA_nonneg`, `two_mul_le_annA`, `kblk_mul_le_annA`: signs and comparisons of the rates;
* `le_annNord`, `le_annNq`, `annNord_le_Nann`: the gate counts;
* `etaArb_le_one`, `kTheta_136_le_half`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ ε : ℝ}

theorem annA0_nonneg (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) :
    0 ≤ annA0 n q k Δ θ := by
  unfold annA0
  have hK := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hl : (1 : ℝ) ≤ (arbEll n q k θ : ℝ) := by exact_mod_cast one_le_arbEll hq hk hn hθ hθ2
  exact mul_nonneg (by linarith) (by linarith)

theorem annA_nonneg (hq : 2 ≤ q) (hn : 1 ≤ n) (hΔ : 0 < Δ) : 0 ≤ annA n q k Δ θ := by
  unfold annA
  have hK := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_nonneg (by linarith) hn1

theorem two_mul_le_annA (hq : 2 ≤ q) (hn : 1 ≤ n) (hΔ : 0 < Δ) :
    2 * arbKblk n q k Δ θ * ((n : ℝ) - 1) ≤ annA n q k Δ θ := by
  unfold annA
  have hK := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 0 ≤ arbKblk n q k Δ θ * ((n : ℝ) - 1) := mul_nonneg (by linarith) hn1
  nlinarith

theorem kblk_mul_le_annA (hq : 2 ≤ q) (hn : 1 ≤ n) (hΔ : 0 < Δ) :
    arbKblk n q k Δ θ * ((n : ℝ) - 1) ≤ annA n q k Δ θ := by
  unfold annA
  have hK := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 0 ≤ arbKblk n q k Δ θ * ((n : ℝ) - 1) := mul_nonneg (by linarith) hn1
  nlinarith

theorem le_annNord : (1 + annA n q k Δ θ) * arbLam n q k θ ≤ annNord n q k Δ θ := Nat.le_ceil _

theorem le_annNq : (1 + annA0 n q k Δ θ) * arbLam n q k θ ≤ annNq n q k Δ θ := Nat.le_ceil _

theorem annNord_le_Nann : annNord n q k Δ θ ≤ Nann n q k Δ θ := Nat.le_add_right _ _

theorem etaArb_le_one (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    etaArb n q k θ ≤ 1 := by
  unfold etaArb
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlq := half_le_log_q hq
  have hden : (1 : ℝ) ≤ 64 * 4 ^ k * (k : ℝ) ^ 3 * (n : ℝ) * Real.log q := by
    calc (1 : ℝ) ≤ 64 * 1 * 1 * 2 * (1 / 2) := by norm_num
      _ ≤ 64 * 4 ^ k * (k : ℝ) ^ 3 * (n : ℝ) * Real.log q := by gcongr
  have hθ4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  rw [div_le_one (by linarith)]
  linarith

/-- `kTheta 136 ε k = 68 (ε/136)^(2^(k−3)) ≤ 1/2`. -/
theorem kTheta_136_le_half (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) : kTheta 136 ε k ≤ 1 / 2 := by
  unfold kTheta
  have hx0 : 0 ≤ ε / 136 := by positivity
  have hx1 : ε / 136 ≤ 1 / 136 := by linarith
  have hp : (ε / 136) ^ 2 ^ (k - 3) ≤ ε / 136 :=
    pow_le_of_le_one hx0 (by linarith) (by have _ := hk; positivity)
  linarith

/-! ## Moved from `Designs/Lift/StrongKDesign/RandomEdge/Annealed/Const.lean` -/

open StrongDesign

variable {n q k : ℕ} {Δ θ ε : ℝ}

/-- At `κ = 136` the accuracy of the strong 2-design blocks is `etaArb θ` (`kEpsL_136` at `L = n`, `D = 1`). -/
theorem kEpsL_136_arb (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    kEpsL 136 ε k (etaArb n q k) = etaArb n q k (kTheta 136 ε k) := by
  have h : etaArb n q k = etaMid n 1 q k := funext fun _ => etaArb_eq
  rw [h]
  exact kEpsL_136 (L := n) (D := 1) le_rfl hn hq hk hε0 hε1

end StrongKDesign
