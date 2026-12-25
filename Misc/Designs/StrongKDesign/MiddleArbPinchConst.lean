import Designs.Strong.Additive.HigherMoments.Criteria.Constants
import Designs.Model.MiddleWinStatement
import Designs.Strong.Additive.HigherMoments.Criteria.RouteConstants
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessLength
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.MiddleArbRouteStatement
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Constants of the middle theorem with pinched levels: comparison with the other counts

The part of `Designs/Strong/Additive/HigherMoments/Criteria/Constants.lean` that the main line does not use.

## Main results

* `lvlM_eq_witM1 : lvlM = witM1` (by `rfl`);
* `lvlN_le_arbNqG`: a pinched level has at most as many windows as a level of the rate-generic count;
* **`NarbP_le_NarbR`**: `NarbP ≤ NarbR` for `q ≥ 2`, `k ≥ 1`, `n ≥ 2`, `0 < θ ≤ 1/2`, `Δ > 0`, and
  `NarbP_pathGap_le_NarbR` at `Δ = pathGap q k`;
* `etaArbP_eq_etaArb`: `etaArbP = etaArb` when `etaArb ≤ etaLvl`;
* `etaArbP_kTheta_pos`, `kEpsL_136_arbP : kEpsL 136 ε k (etaArbP n q k) = etaArbP n q k (kTheta 136 ε k)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ ε : ℝ}

/-! ## The cell size `lvlM` -/

theorem lvlM_eq_witM1 : lvlM q k = witM1 q k := rfl

/-! ## Windows per level -/

theorem le_lvlN {a : ℝ} : (1 + a) * Real.log (2 / midTmin k θ) ≤ lvlN a k θ := Nat.le_ceil _

theorem lvlN_le_arbNqG {a : ℝ} (ha : 0 ≤ a) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) :
    lvlN a k θ ≤ arbNqG a n q k θ := by
  unfold lvlN arbNqG
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (log_two_div_tmin_le_arbLam hq hk hn hθ) (by linarith))

/-! ## The count `NarbP` -/

theorem arbNordR_eq_G : arbNordR n q k g Δ θ = arbNordG (arbA0R n q k g Δ θ) n q k θ := rfl

/-- **The pinched count is smaller**: `NarbP ≤ NarbR`. -/
theorem NarbP_le_NarbR (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) :
    NarbP n q k g Δ θ ≤ NarbR n q k g Δ θ := by
  have h1 : lvlN (lvlA n q k g Δ θ) k θ ≤ lvlN (arbA0R n q k g Δ θ) k θ :=
    lvlN_mono lvlA_le_arbA0R hθ hθ2
  have h2 : lvlN (arbA0R n q k g Δ θ) k θ ≤ arbNqG (arbA0R n q k g Δ θ) n q k θ :=
    lvlN_le_arbNqG (arbA0R_nonneg hq hΔ) hq hk hn hθ
  have h3 : arbNlvlP n q k g Δ θ ≤ arbNqR n q k g Δ θ := h1.trans h2
  unfold NarbP NarbR
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _

theorem NarbP_pathGap_le_NarbR (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (h : 0 < pathGap q k) : NarbP n q k g (pathGap q k) θ ≤ NarbR n q k g (pathGap q k) θ :=
  NarbP_le_NarbR hq hk hn hθ hθ2 h

/-! ## The seed accuracy `etaArbP` -/

theorem etaArbP_eq_etaArb (h : etaArb n q k θ ≤ etaLvl k θ) : etaArbP n q k θ = etaArb n q k θ := min_eq_left h

/-- `0 < etaArbP n q k θ` at the middle target `θ = kTheta 136 ε k`. -/
theorem etaArbP_kTheta_pos (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε) :
    0 < etaArbP n q k (kTheta 136 ε k) :=
  etaArbP_pos hq (by omega) hn (kTheta_pos (by norm_num) hε0 k)

/-- At `κ = 136` the accuracy of the strong 2-design blocks is `etaArbP θ`. -/
theorem kEpsL_136_arbP (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    kEpsL 136 ε k (etaArbP n q k) = etaArbP n q k (kTheta 136 ε k) := by
  have h := kEpsL_136_arb hq hn hk hε0 hε1
  unfold kEpsL at h ⊢
  unfold etaArbP
  rw [← min_assoc, h]

end StrongKDesign

end
