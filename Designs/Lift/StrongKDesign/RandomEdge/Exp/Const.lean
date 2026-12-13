import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.Graph.ExpanderSingleLogConst
import StrongKDesign.MiddleArbPinchConst
import StrongKDesign.RandomEdge.Annealed.Const
import StrongKDesign.RandomEdge.Assembly
import StrongKDesign.Cells.Ladder
import StrongKDesign.NoOS
import StrongKDesign.Middle.MixedDischarge
import StrongKDesign.Middle.PathGapSanity
import StrongKDesign.Middle.PathGap
import StrongKDesign.LadderLemmas

/-!
# Arithmetic for the random-edge constants

Arithmetic facts about the constants of `StrongKDesign/RandomEdgeExpanderStatement.lean` (`reAQ`, `reAord`, `reNQ`,
`reL`, `reAlvl`, `reNstar`, `reChat`, `reT2`, and for every `n` `reAreg`, `reAarb`, `reAlvlArb`, `reNarbQ`, `reNarb`,
`reNmid`, `reEtaMid`). No operators appear in this file.

## Main results

* Theorem RE: `le_reNQ`, `reNQ_le_reNstar`, `reAQ_nonneg`, `randTreeC_pos`, `reAord_nonneg`;
  `one_le_lvlS : 1 ≤ lvlS` (from `tmin ≤ 1/2`), `one_le_reL : 1 ≤ reL` when the cells fit (`lvlS · lvlM ≤ n`),
  `reL_mul_le : reL · lvlS · lvlM ≤ n`, `reAlvl_nonneg`, **`reAlvl_mul_reL : reAlvl · reL = 33 κ_J lvlK E`**;
  `reChat_pos`, `le_of_reT2_le` (a block of `T ≥ reT2` gates meets both 2-design times), **`reSeed_mem`**
  (the seed accuracy `min (kEpsTwo 136 ε k) (sleEta … θ)` lies in `(0, 1]` under `SleLarge`).
* Theorem RE′: `le_reNarbQ`, `reAord_le_reAarb`, `reAarb_nonneg`,
  **`mul_arbKblk_le_reAarb : 66 κ_J arbKblk E ≤ reAarb`**, `reAreg_le_reAarb`, `reAreg_nonneg`,
  `reAlvlArb_of_fit`, `reAlvlArb_of_not_fit`, `reAlvlArb_nonneg`, `reNarbQ_le_reNarb`; the two branches of
  `reNmid` and `reEtaMid`; `reEtaMid_le_etaArbP`, `reEtaMid_le_sleEta`, `reEtaMid_pos`, **`reSeedMid_mem`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d E : ℕ} {h Δ θ ε : ℝ}

/-! ## Theorem RE: rates and counts -/

theorem le_reNQ :
    (1 + max (reAQ q k d E h Δ) (reAord q k E Δ)) * arbLam n q k θ ≤ reNQ n q k d E h Δ θ :=
  Nat.le_ceil _

theorem reNQ_le_reNstar : reNQ n q k d E h Δ θ ≤ reNstar n q k d E h Δ θ := Nat.le_add_right _ _

theorem reAQ_nonneg (hq : 2 ≤ q) (hh : 0 < h) (hΔ : 0 < Δ) : 0 ≤ reAQ q k d E h Δ := by
  have hC := sleCM_pos (k := k) (d := d) hq hh hΔ
  unfold reAQ
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC.le) (by norm_num)

theorem randTreeC_pos (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 < randTreeC q k Δ := by
  have hP : 0 < randEdgeCpath q k Δ := by
    rw [randEdgeCpath_eq]
    exact pfCpath_pos (by omega) hΔ
  unfold randTreeC
  exact mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) hP

theorem reAord_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ reAord q k E Δ := by
  unfold reAord
  exact mul_nonneg (Nat.cast_nonneg _) (randTreeC_pos hq hΔ).le

/-- `lvlS ≥ 1`: `8 / tmin² ≥ 32 > 1 = 16⁰` since `tmin ≤ 1/2`. -/
theorem one_le_lvlS (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : 1 ≤ lvlS k θ := by
  have ht := midTmin_pos (k := k) hθ
  have ht2 := midTmin_le_half (k := k) hθ hθ2
  have h16 := le_sixteen_pow_lvlS (k := k) hθ
  by_contra hc
  have h0 : lvlS k θ = 0 := by omega
  rw [h0, pow_zero] at h16
  have hsq : midTmin k θ ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq0 : 0 < midTmin k θ ^ 2 := by positivity
  have h32 : 32 ≤ 8 / midTmin k θ ^ 2 := by
    rw [le_div_iff₀ hsq0]
    linarith
  linarith

/-- `reL ≥ 1` once the cells fit (`lvlS · lvlM ≤ n`). -/
theorem one_le_reL (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hsm : lvlS k θ * lvlM q k ≤ n) : 1 ≤ reL n q k θ := by
  have hs := one_le_lvlS (k := k) hθ hθ2
  have hm := two_le_lvlM (q := q) (k := k)
  have hpos : 0 < lvlS k θ * lvlM q k := Nat.mul_pos (by omega) (by omega)
  unfold reL
  exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [one_mul]; exact hsm)

theorem reL_mul_le : reL n q k θ * lvlS k θ * lvlM q k ≤ n := by
  unfold reL
  rw [mul_assoc]
  exact Nat.div_mul_le_self _ _

theorem reAlvl_nonneg (hΔ : 0 < Δ) : 0 ≤ reAlvl n q k E Δ θ := by
  have hKJ := ten_le_sleKJ (q := q) (k := k)
  have hK := lvlK_nonneg (q := q) (k := k) hΔ
  unfold reAlvl
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hK) (Nat.cast_nonneg _)

/-- `reAlvl · reL = 33 κ_J lvlK E` once the cells fit. -/
theorem reAlvl_mul_reL (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hsm : lvlS k θ * lvlM q k ≤ n) :
    reAlvl n q k E Δ θ * (reL n q k θ : ℝ) = 33 * sleKJ q k * lvlK q k Δ * (E : ℝ) := by
  have hL := one_le_reL hθ hθ2 hsm
  have hL0 : (reL n q k θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold reAlvl
  exact div_mul_cancel₀ _ hL0

theorem reChat_pos (hh : 0 < h) (hn : 1 ≤ n) (hE : 0 < E) : 0 < reChat n E h := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  unfold reChat
  positivity

/-- A block of `T ≥ reT2` gates meets both strong 2-design times. -/
theorem le_of_reT2_le {η : ℝ} {T : ℕ} (hT : reT2 n q E h η ≤ T) :
    randMixedTime n q (reChat n E h) η ≤ T ∧ randSameTime n q (reChat n E h) η ≤ T := by
  have hT' : (reT2 n q E h η : ℝ) ≤ T := by exact_mod_cast hT
  unfold reT2 at hT'
  have hc : (max (randMixedTime n q (reChat n E h) η) (randSameTime n q (reChat n E h) η)) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans hT'
  exact ⟨(le_max_left _ _).trans hc, (le_max_right _ _).trans hc⟩

/-- The seed accuracy of Theorem RE lies in `(0, 1]`. -/
theorem reSeed_mem (hq : 2 ≤ q) (hk : 3 ≤ k) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : SleLarge n q k d Δ (kTheta 136 ε k)) :
    0 < min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k)) ∧
      min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k)) ≤ 1 := by
  have hK := kEpsTwo_mem (k := k) (κ := 136) le_rfl hε0 hε1
  have hn := (sleLarge_cells hq hL).2
  have hθ := kTheta_pos (κ := 136) (by norm_num) hε0 k
  have hS := sleEta_pos (n := n) (k := k) (d := d) hq (by omega) (by omega) hd hΔ hθ
  exact ⟨lt_min hK.1 hS, (min_le_left _ _).trans hK.2⟩

/-! ## Theorem RE′: rates and counts for every `n` -/

theorem le_reNarbQ : (1 + reAarb n q k E Δ θ) * arbLam n q k θ ≤ reNarbQ n q k E Δ θ := Nat.le_ceil _

theorem reAord_le_reAarb : reAord q k E Δ ≤ reAarb n q k E Δ θ := by
  unfold reAord reAarb
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

theorem reAarb_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ reAarb n q k E Δ θ :=
  (reAord_nonneg hq hΔ).trans reAord_le_reAarb

theorem mul_arbKblk_le_reAarb : 66 * sleKJ q k * arbKblk n q k Δ θ * (E : ℝ) ≤ reAarb n q k E Δ θ := by
  unfold reAarb
  rw [mul_comm _ (E : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)

theorem reAreg_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ reAreg n q k E Δ θ := by
  have hKJ := ten_le_sleKJ (q := q) (k := k)
  have hB := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  unfold reAreg
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Nat.cast_nonneg _)

theorem reAreg_le_reAarb (hq : 2 ≤ q) (hΔ : 0 < Δ) : reAreg n q k E Δ θ ≤ reAarb n q k E Δ θ := by
  have h0 := reAreg_nonneg (n := n) (k := k) (E := E) (θ := θ) hq hΔ
  have h1 := mul_arbKblk_le_reAarb (n := n) (q := q) (k := k) (E := E) (Δ := Δ) (θ := θ)
  have h2 : 66 * sleKJ q k * arbKblk n q k Δ θ * (E : ℝ) = 2 * reAreg n q k E Δ θ := by
    unfold reAreg
    ring
  linarith

theorem reAlvlArb_of_fit (hsm : lvlS k θ * lvlM q k ≤ n) :
    reAlvlArb n q k E Δ θ = min (reAlvl n q k E Δ θ) (reAreg n q k E Δ θ) := by
  unfold reAlvlArb
  exact ite_eq_left_of_eq_true _ _ (eq_true hsm)

theorem reAlvlArb_of_not_fit (hsm : ¬ lvlS k θ * lvlM q k ≤ n) :
    reAlvlArb n q k E Δ θ = reAreg n q k E Δ θ := by
  unfold reAlvlArb
  exact ite_eq_right_of_eq_false _ _ (eq_false hsm)

theorem reAlvlArb_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ reAlvlArb n q k E Δ θ := by
  have hR := reAreg_nonneg (n := n) (k := k) (E := E) (θ := θ) hq hΔ
  by_cases hsm : lvlS k θ * lvlM q k ≤ n
  · rw [reAlvlArb_of_fit hsm]
    exact le_min (reAlvl_nonneg hΔ) hR
  · rw [reAlvlArb_of_not_fit hsm]
    exact hR

theorem reNarbQ_le_reNarb : reNarbQ n q k E Δ θ ≤ reNarb n q k E Δ θ := Nat.le_add_right _ _

theorem reNmid_of_large (hL : SleLarge n q k d Δ θ) :
    reNmid n q k d E h Δ θ = min (reNstar n q k d E h Δ θ) (reNarb n q k E Δ θ) := by
  unfold reNmid
  exact ite_eq_left_of_eq_true _ _ (eq_true hL)

theorem reNmid_of_not_large (hL : ¬ SleLarge n q k d Δ θ) : reNmid n q k d E h Δ θ = reNarb n q k E Δ θ := by
  unfold reNmid
  exact ite_eq_right_of_eq_false _ _ (eq_false hL)

theorem reEtaMid_of_large (hL : SleLarge n q k d Δ θ) :
    reEtaMid n q k d Δ θ = min (sleEta n q k d Δ θ) (etaArbP n q k θ) := by
  unfold reEtaMid
  exact ite_eq_left_of_eq_true _ _ (eq_true hL)

theorem reEtaMid_of_not_large (hL : ¬ SleLarge n q k d Δ θ) : reEtaMid n q k d Δ θ = etaArbP n q k θ := by
  unfold reEtaMid
  exact ite_eq_right_of_eq_false _ _ (eq_false hL)

theorem reEtaMid_le_etaArbP : reEtaMid n q k d Δ θ ≤ etaArbP n q k θ := by
  by_cases hL : SleLarge n q k d Δ θ
  · rw [reEtaMid_of_large hL]
    exact min_le_right _ _
  · rw [reEtaMid_of_not_large hL]

theorem reEtaMid_le_sleEta (hL : SleLarge n q k d Δ θ) : reEtaMid n q k d Δ θ ≤ sleEta n q k d Δ θ := by
  rw [reEtaMid_of_large hL]
  exact min_le_left _ _

theorem reEtaMid_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hθ : 0 < θ) :
    0 < reEtaMid n q k d Δ θ := by
  have hA := etaArbP_pos (n := n) hq hk hn hθ
  by_cases hL : SleLarge n q k d Δ θ
  · rw [reEtaMid_of_large hL]
    exact lt_min (sleEta_pos hq hk (by omega) hd hΔ hθ) hA
  · rw [reEtaMid_of_not_large hL]
    exact hA

/-- The seed accuracy of Theorem RE′ lies in `(0, 1]`. -/
theorem reSeedMid_mem (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    0 < min (kEpsTwo 136 ε k) (reEtaMid n q k d Δ (kTheta 136 ε k)) ∧
      min (kEpsTwo 136 ε k) (reEtaMid n q k d Δ (kTheta 136 ε k)) ≤ 1 := by
  have hK := kEpsTwo_mem (k := k) (κ := 136) le_rfl hε0 hε1
  have hθ := kTheta_pos (κ := 136) (by norm_num) hε0 k
  have hS := reEtaMid_pos (n := n) (k := k) (d := d) (Δ := Δ) hq (by omega) hn hd hΔ hθ
  exact ⟨lt_min hK.1 hS, (min_le_left _ _).trans hK.2⟩

end StrongKDesign

end
