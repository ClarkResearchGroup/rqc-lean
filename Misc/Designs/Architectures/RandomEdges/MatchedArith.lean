import Misc.Designs.Architectures.RandomEdges.MatchedStatement
import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.CutMiddle
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Cells.Ladder
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.Counts
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement

/-!
# Arithmetic of the matched reduction for random edges

This file holds the part of `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountArith.lean` that only superseded
results use.

Real-number inequalities for the statements of `Misc/Designs/Architectures/RandomEdges/MatchedStatement.lean`. No operators appear
in this file, except that `IsMinCut` is a condition on a graph. Throughout, `x = log (1/θ)` and `U = log n + x`.

## Main results

* `rsEtaMid_ge`: `(θ/n)^maCeta ≤ rsEtaMid n q k Δ θ`; `rsSeedEta_ge`: `(θ/n)^((maCeta + 2) maK) ≤ rsSeedEta`.
* `rcNmid_le`: `rcNmid ≤ maB ((E/c) (log n + x) + E x²/n)` for `1 ≤ x ≤ 2 + n/(2 maA)`; `rcNmid_le_range`: at most
  `2 maB (E/c) (log n + x)` if also `c x ≤ n`.
* `maTheta0`: the accuracy of one block of the middle, `exp (−maX)`.
* **`ma_count_le`**: the total number of gates of the assembly is at most
  `maF · maLoss · (1 + log n / log (1/θ)) · T₂`, given the lower bound `(1/24) (E/c) log (1/θ) ≤ T₂`.
* `RandomEdgeStrongMatched.range`, `RandomEdgeStrongMatchedRange.poly`: the two corollaries.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## Logarithms -/

theorem log_two_tmin_le_maCT (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) :
    Real.log (2 / midTmin k θ) ≤ maCT k * Real.log (1 / θ) := by
  have ht := midTmin_pos (k := k) one_pos
  have h := ma_le_abs_mul (a := Real.log (2 / midTmin k 1)) hx
  have e : 2 / midTmin k θ = 2 / midTmin k 1 * 1 / θ ^ 2 := by
    rw [midTmin_scale k θ]
    field_simp
  rw [e, ma_log_scale (by positivity) one_pos hθ, Real.log_one]
  unfold maCT
  linarith

theorem lvlS_le_maCS (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) :
    (lvlS k θ : ℝ) ≤ maCS k * Real.log (1 / θ) := by
  have ht := midTmin_pos (k := k) one_pos
  have h16 : 2 ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  have e : Real.logb 16 (8 / midTmin k θ ^ 2) =
      Real.logb 16 (8 / midTmin k 1 ^ 2) + 4 * Real.log (1 / θ) / Real.log 16 := by
    have e1 : 8 / midTmin k θ ^ 2 = 8 / midTmin k 1 ^ 2 * 1 / (θ ^ 2) ^ 2 := by
      rw [midTmin_scale k θ]
      field_simp
    have e2 : Real.log (1 / θ ^ 2) = 2 * Real.log (1 / θ) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]
      push_cast
      ring
    unfold Real.logb
    rw [e1, ma_log_scale (by positivity) one_pos (by positivity), Real.log_one, e2]
    ring
  have h4 : 4 * Real.log (1 / θ) / Real.log 16 ≤ 2 * Real.log (1 / θ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h := ma_le_abs_mul (a := Real.logb 16 (8 / midTmin k 1 ^ 2)) hx
  have h0 := mul_nonneg (abs_nonneg (Real.logb 16 (8 / midTmin k 1 ^ 2))) (by linarith : 0 ≤ Real.log (1 / θ))
  have hc := ma_ceil_le (a := Real.logb 16 (8 / midTmin k θ ^ 2))
    (b := |Real.logb 16 (8 / midTmin k 1 ^ 2)| * Real.log (1 / θ) + 2 * Real.log (1 / θ))
    (by rw [e]; linarith) (by linarith)
  unfold lvlS maCS
  linarith

theorem arbEll_le_maCE (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) :
    (arbEll n q k θ : ℝ) ≤ maCE q k * (Real.log n + Real.log (1 / θ)) := by
  have ht := midTmin_pos (k := k) one_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΛ := ma_log_n_nonneg n
  have e : Real.logb q (64 * (k : ℝ) ^ 2 * (n : ℝ) / midTmin k θ) =
      Real.logb q (64 * (k : ℝ) ^ 2 / midTmin k 1) + (Real.log n + 2 * Real.log (1 / θ)) / Real.log q := by
    have e1 : 64 * (k : ℝ) ^ 2 * (n : ℝ) / midTmin k θ = 64 * (k : ℝ) ^ 2 / midTmin k 1 * n / θ ^ 2 := by
      rw [midTmin_scale k θ]
      field_simp
    unfold Real.logb
    rw [e1, ma_log_scale (by positivity) hn0 hθ]
    ring
  have h2 := ma_div_log_q hq (y := Real.log n + 2 * Real.log (1 / θ)) (by linarith)
  have hU : 1 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have h := ma_le_abs_mul (a := Real.logb q (64 * (k : ℝ) ^ 2 / midTmin k 1)) hU
  have h0 := mul_nonneg (abs_nonneg (Real.logb q (64 * (k : ℝ) ^ 2 / midTmin k 1)))
    (by linarith : 0 ≤ Real.log n + Real.log (1 / θ))
  have hc := ma_ceil_le (a := Real.logb q (64 * (k : ℝ) ^ 2 * (n : ℝ) / midTmin k θ))
    (b := |Real.logb q (64 * (k : ℝ) ^ 2 / midTmin k 1)| * (Real.log n + Real.log (1 / θ)) +
      4 * (Real.log n + Real.log (1 / θ))) (by rw [e]; linarith) (by linarith)
  unfold arbEll maCE
  linarith

/-! ## Signs of the constants -/

theorem maCT_nonneg : 0 ≤ maCT k := by unfold maCT; positivity
theorem maCS_nonneg : 0 ≤ maCS k := by unfold maCS; positivity
theorem maCE_nonneg : 0 ≤ maCE q k := by unfold maCE; positivity
theorem maA_ge : 20 ≤ maA q k Δ := by
  unfold maA
  have h1 := maCY_ge (q := q) (k := k) (Δ := Δ)
  have h2 := maCE_nonneg (q := q) (k := k)
  have h3 := mul_nonneg (maCS_nonneg (k := k)) (Nat.cast_nonneg (α := ℝ) (lvlM q k))
  linarith

theorem maKB_nonneg (hΔ : 0 < Δ) : 0 ≤ maKB q k Δ := by
  have h1 := maA_ge (q := q) (k := k) (Δ := Δ)
  have h2 := maCE_nonneg (q := q) (k := k)
  have h3 := Real.log_natCast_nonneg q
  unfold maKB
  positivity

theorem maB1_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ maB1 q k Δ := by
  have h1 := rsMuInv_pos hq k hΔ
  have h2 := maCQ_nonneg (q := q) (k := k) (Δ := Δ)
  have h3 := randTreeC_pos (k := k) hq hΔ
  have h4 := maCL_nonneg (q := q) (k := k)
  have h5 := maCT_nonneg (k := k)
  unfold maB1
  positivity

theorem maB2_nonneg (hΔ : 0 < Δ) : 0 ≤ maB2 q k Δ := by
  have h1 : 0 ≤ sleKJ q k := by linarith [ten_le_sleKJ (q := q) (k := k)]
  have h2 := lvlK_nonneg (q := q) (k := k) hΔ
  have h4 := maCS_nonneg (k := k)
  have h5 := maCT_nonneg (k := k)
  unfold maB2
  positivity

theorem maB3_ge_one (hq : 2 ≤ q) (hΔ : 0 < Δ) : 1 ≤ maB3 q k Δ := by
  have h1 : 0 ≤ sleKJ q k := by linarith [ten_le_sleKJ (q := q) (k := k)]
  have h2 := maKB_nonneg (q := q) (k := k) hΔ
  have h3 := randTreeC_pos (k := k) hq hΔ
  have h4 := maCL_nonneg (q := q) (k := k)
  have h5 := maCT_nonneg (k := k)
  have ha : 0 ≤ (1 + 16 * maA q k Δ ^ 2 * (66 * sleKJ q k * maKB q k Δ + randTreeC q k Δ)) * maCL q k := by
    positivity
  have hb : 0 ≤ midJ k * ((1 + 16 * maA q k Δ ^ 2 * (33 * sleKJ q k * maKB q k Δ)) * maCT k + 1) := by positivity
  unfold maB3
  linarith

theorem maB_ge_one (hq : 2 ≤ q) (hΔ : 0 < Δ) : 1 ≤ maB q k Δ := by
  unfold maB
  linarith [maB1_nonneg (k := k) hq hΔ, maB2_nonneg (q := q) (k := k) hΔ, maB3_ge_one (k := k) hq hΔ]

theorem maLogP_nonneg (k : ℕ) : 0 ≤ Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) := by
  have := Real.log_natCast_nonneg (2 * (k ^ 2 / 4))
  push_cast at this ⊢
  exact this

theorem maCeta_ge (hq : 2 ≤ q) : 11 ≤ maCeta q k Δ := by
  have h1 := half_le_log_q hq
  have h2 := maCY_ge (q := q) (k := k) (Δ := Δ)
  have h3 := mul_nonneg (maCS_nonneg (k := k)) (maLogP_nonneg k)
  have h4 := abs_nonneg (Real.log (etaArb 1 q k 1))
  have h5 := abs_nonneg (Real.log (midTmin k 1))
  have h6 : 0 ≤ 2 * Real.log q * maCY q k Δ := by positivity
  unfold maCeta
  linarith

/-! ## Seed accuracy -/

theorem rsEtaMid_ge_exp (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hθ : 0 < θ)
    (hx : 1 ≤ Real.log (1 / θ)) :
    Real.exp (-(maCeta q k Δ * (Real.log n + Real.log (1 / θ)))) ≤ rsEtaMid n q k Δ θ := by
  have hΛ := ma_log_n_nonneg n
  have hlq := half_le_log_q hq
  have hU : 1 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have hU0 : 0 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have t1 : 0 ≤ 2 * Real.log q * maCY q k Δ := by
    have := maCY_ge (q := q) (k := k) (Δ := Δ)
    positivity
  have t2 : 0 ≤ |Real.log (etaArb 1 q k 1)| + 4 := by positivity
  have t3 : 0 ≤ 7 + maCS k * Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) + 2 * |Real.log (midTmin k 1)| := by
    have := mul_nonneg (maCS_nonneg (k := k)) (maLogP_nonneg k)
    positivity
  -- the three accuracies
  have h1 : Real.exp (-(maCeta q k Δ * (Real.log n + Real.log (1 / θ)))) ≤ rsEta n q k Δ θ := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hL := rsL_le_maCY hq hk hn hΔ hθ hx
    have hp : 0 < rsEta n q k Δ θ := by
      unfold rsEta
      positivity
    have el : Real.log (rsEta n q k Δ θ) = -(2 * (rsL n q k Δ θ : ℝ) * Real.log q) := by
      unfold rsEta
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    refine (Real.le_log_iff_exp_le hp).mp ?_
    rw [el, neg_le_neg_iff]
    have e1 : 2 * (rsL n q k Δ θ : ℝ) * Real.log q ≤
        2 * Real.log q * maCY q k Δ * (Real.log n + Real.log (1 / θ)) := by
      have := mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ 2 * Real.log q)
      linarith
    refine e1.trans (mul_le_mul_of_nonneg_right ?_ hU0)
    unfold maCeta
    linarith
  have h2 : Real.exp (-(maCeta q k Δ * (Real.log n + Real.log (1 / θ)))) ≤ etaArb n q k θ := by
    have hp := etaArb_pos (n := n) (k := k) hq (by omega) hn hθ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlq0 : 0 < Real.log q := by linarith
    have hp1 : 0 < etaArb 1 q k 1 := by
      unfold etaArb
      positivity
    have e : etaArb n q k θ = etaArb 1 q k 1 * θ ^ 4 / n := by
      unfold etaArb
      push_cast
      field_simp
    rw [← Real.log_le_log_iff (Real.exp_pos _) hp, Real.log_exp, e, Real.log_div (by positivity) hn0.ne',
      Real.log_mul hp1.ne' (by positivity), Real.log_pow]
    have hinv : Real.log θ = -Real.log (1 / θ) := by rw [one_div, Real.log_inv, neg_neg]
    have h := ma_le_abs_mul (a := -Real.log (etaArb 1 q k 1)) hU
    rw [abs_neg] at h
    have hc : (|Real.log (etaArb 1 q k 1)| + 4) * (Real.log n + Real.log (1 / θ)) ≤
        maCeta q k Δ * (Real.log n + Real.log (1 / θ)) := by
      refine mul_le_mul_of_nonneg_right ?_ hU0
      unfold maCeta
      linarith
    rw [hinv]
    push_cast
    linarith
  have h3 : Real.exp (-(maCeta q k Δ * (Real.log n + Real.log (1 / θ)))) ≤ etaLvl k θ := by
    have hp := etaLvl_pos (k := k) hk hθ
    have ht := midTmin_pos (k := k) one_pos
    have hP : (1 : ℝ) ≤ ((k ^ 2 / 4 : ℕ) : ℝ) := Nat.one_le_cast.mpr (one_le_pairsMax hk)
    have hS := mul_le_mul_of_nonneg_right (lvlS_le_maCS (k := k) hθ hx) (maLogP_nonneg k)
    have h8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have hinv : Real.log θ = -Real.log (1 / θ) := by rw [one_div, Real.log_inv, neg_neg]
    have el : Real.log (etaLvl k θ) = 2 * (2 * -Real.log (1 / θ) + Real.log (midTmin k 1)) -
        (Real.log 8 + lvlS k θ * Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ))) := by
      have hP2 : (0 : ℝ) < 2 * ((k ^ 2 / 4 : ℕ) : ℝ) := by linarith
      unfold etaLvl
      rw [midTmin_scale k θ, Real.log_div (by positivity) (by positivity),
        Real.log_mul (x := 8) (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) ht.ne', Real.log_pow, hinv]
      push_cast
      ring
    refine (Real.le_log_iff_exp_le hp).mp ?_
    rw [el]
    have h := ma_le_abs_mul (a := -Real.log (midTmin k 1)) hU
    rw [abs_neg] at h
    have hx' : maCS k * Real.log (1 / θ) * Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ≤
        maCS k * Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) * (Real.log n + Real.log (1 / θ)) := by
      have := mul_nonneg (mul_nonneg (maCS_nonneg (k := k)) (maLogP_nonneg k)) hΛ
      linarith
    have hc : (7 + maCS k * Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) + 2 * |Real.log (midTmin k 1)|) *
        (Real.log n + Real.log (1 / θ)) ≤ maCeta q k Δ * (Real.log n + Real.log (1 / θ)) := by
      refine mul_le_mul_of_nonneg_right ?_ hU0
      unfold maCeta
      linarith
    linarith
  have h4 := le_min h2 h3
  by_cases hL : RsLarge n q k Δ θ
  · rw [rsEtaMid_of_large hL]
    exact le_min (le_min h1 h4) h4
  · rw [rsEtaMid_of_not_large hL]
    exact h4

/-- **The seed accuracy of the middle is polynomial in `θ/n`.** -/
theorem rsEtaMid_ge (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) :
    (θ / n) ^ maCeta q k Δ ≤ rsEtaMid n q k Δ θ := by
  rw [ma_rpow_eq_exp hn hθ]
  exact rsEtaMid_ge_exp hq hk hn hΔ hθ hx

theorem rsEtaMid_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hθ : 0 < θ)
    (hx : 1 ≤ Real.log (1 / θ)) : 0 < rsEtaMid n q k Δ θ :=
  (Real.exp_pos _).trans_le (rsEtaMid_ge_exp hq hk hn hΔ hθ hx)

theorem rsEtaMid_lt_one (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    rsEtaMid n q k Δ θ < 1 := by
  have h1 := etaArb_le_one (n := n) (q := q) (k := k) (θ := 2 * θ) hq (by omega) hn (by linarith) (by linarith)
  have e : etaArb n q k (2 * θ) = 16 * etaArb n q k θ := by
    unfold etaArb
    ring
  have h2 : rsEtaMid n q k Δ θ ≤ etaArb n q k θ := by
    refine le_trans ?_ etaArbLvl_le_etaArb
    by_cases hL : RsLarge n q k Δ θ
    · rw [rsEtaMid_of_large hL]
      exact min_le_right _ _
    · rw [rsEtaMid_of_not_large hL]
  linarith

/-! ## The accuracies of the ladder -/

/-- **The seed accuracy of the lift is polynomial in `θ/n`.** -/
theorem rsSeedEta_ge (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    (θ / n) ^ ((maCeta q k Δ + 2) * maK k) ≤ rsSeedEta n q k Δ θ := by
  have hΛ := ma_log_n_nonneg n
  have h4 := ma_log_four_le hθ hθ4
  have hl4 := ma_log_four.1
  have hK := maK_ge_one k
  have hC := maCeta_ge (k := k) (Δ := Δ) hq
  have hle := log_kTheta_le hθ hθ4 k
  have hge := le_log_kTheta hθ hθ4 k
  have hKΛ : Real.log n ≤ maK k * Real.log n := le_mul_of_one_le_left hΛ hK
  have hKU : 0 ≤ maK k * (Real.log n + Real.log (1 / θ)) := by
    have : 0 ≤ Real.log (1 / θ) := by linarith
    positivity
  rw [ma_rpow_eq_exp hn hθ]
  unfold rsSeedEta
  refine le_min ?_ ?_
  · obtain ⟨h0, -⟩ := kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)
    have h := ma_log_ladder hθ hθ4 (2 ^ (k - 2)) (b := 1) (by norm_num) (by norm_num)
    have e : kEpsTwo 136 θ k = 136 * (θ / 136) ^ 2 ^ (k - 2) / 1 := by
      unfold kEpsTwo
      ring
    have e2 : (5 : ℝ) * ((2 ^ (k - 2) : ℕ) : ℝ) = 2 * maK k := by
      unfold maK
      rw [show k - 2 = k - 3 + 1 by omega, pow_succ]
      push_cast
      ring
    rw [← e, e2, one_div, Real.log_inv] at h
    refine (Real.le_log_iff_exp_le h0).mp ?_
    have h5 : 0 ≤ maCeta q k Δ * (maK k * (Real.log n + Real.log (1 / θ))) := mul_nonneg (by linarith) hKU
    have h6 : 0 ≤ maK k * Real.log n := by linarith
    linarith
  · refine le_trans (Real.exp_le_exp.mpr ?_)
      (rsEtaMid_ge_exp hq (by omega) hn hΔ (kTheta_pos (by norm_num) hθ k) (by linarith))
    have h7 : maCeta q k Δ * (Real.log n + Real.log (1 / kTheta 136 θ k)) ≤
        maCeta q k Δ * (maK k * (Real.log n + Real.log (1 / θ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-! ## The middle count -/

theorem ma_le_half (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) : θ ≤ 1 / 2 := by
  have h1 := (Real.le_log_iff_exp_le (by positivity)).mp hx
  have h2 := Real.exp_one_gt_d9
  have h3 : 2 ≤ 1 / θ := by linarith
  rw [le_div_iff₀ hθ] at h3
  linarith

theorem lvlN_le_ma {a : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) :
    (lvlN a k θ : ℝ) ≤ (1 + a) * (maCT k * Real.log (1 / θ)) + 1 := by
  have hT := maCT_nonneg (k := k)
  have hx0 : 0 ≤ Real.log (1 / θ) := by linarith
  unfold lvlN
  exact ma_ceil_le (mul_le_mul_of_nonneg_left (log_two_tmin_le_maCT hθ hx) (by linarith)) (by positivity)

theorem reAlvlArb_le_of_fit (hn : 2 ≤ n) (hΔ : 0 < Δ) {E : ℕ} (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ))
    (hsm : lvlS k θ * lvlM q k ≤ n) :
    reAlvlArb n q k E Δ θ ≤
      66 * sleKJ q k * lvlK q k Δ * lvlM q k * maCS k * ((E : ℝ) * Real.log (1 / θ) / n) := by
  have hθ2 := ma_le_half hθ hx
  have hL := one_le_reL hθ hθ2 hsm
  have hs := one_le_lvlS (k := k) hθ hθ2
  have hm := two_le_lvlM (q := q) (k := k)
  have hKJ : 0 ≤ sleKJ q k := by linarith [ten_le_sleKJ (q := q) (k := k)]
  have hK := lvlK_nonneg (q := q) (k := k) hΔ
  have hS := lvlS_le_maCS (k := k) hθ hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL0 : (0 : ℝ) < reL n q k θ := by exact_mod_cast hL
  have hpos : 0 < lvlS k θ * lvlM q k := Nat.mul_pos (by omega) (by omega)
  have hlt : n < (reL n q k θ + 1) * (lvlS k θ * lvlM q k) := by
    have := Nat.lt_div_mul_add (a := n) hpos
    unfold reL
    linarith
  have hn2 : n ≤ 2 * reL n q k θ * (lvlS k θ * lvlM q k) := by nlinarith
  have hn2' : (n : ℝ) ≤ 2 * reL n q k θ * (lvlS k θ * lvlM q k) := by exact_mod_cast hn2
  rw [reAlvlArb_of_fit hsm]
  refine (min_le_left _ _).trans ?_
  have h1 : 1 / (reL n q k θ : ℝ) ≤ 2 * (lvlS k θ * lvlM q k) / n := by
    rw [div_le_div_iff₀ hL0 hn0]
    linarith
  unfold reAlvl
  calc 33 * sleKJ q k * lvlK q k Δ * (E : ℝ) / reL n q k θ
      = 33 * sleKJ q k * lvlK q k Δ * (E : ℝ) * (1 / reL n q k θ) := by ring
    _ ≤ 33 * sleKJ q k * lvlK q k Δ * (E : ℝ) * (2 * (lvlS k θ * lvlM q k) / n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 33 * sleKJ q k * lvlK q k Δ * (E : ℝ) * (2 * (maCS k * Real.log (1 / θ) * lvlM q k) / n) := by gcongr
    _ = _ := by ring

/-- The middle count above the size threshold. -/
theorem rcNstar_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E)
    (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) (hsm : lvlS k θ * lvlM q k ≤ n) :
    (rcNstar n q k E c Δ θ : ℝ) ≤ maB1 q k Δ * ((E : ℝ) / c * (Real.log n + Real.log (1 / θ))) +
      maB2 q k Δ * ((E : ℝ) * Real.log (1 / θ) ^ 2 / n) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (E : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hU : 1 ≤ Real.log n + Real.log (1 / θ) := by linarith [ma_log_n_nonneg n]
  have hxU : Real.log (1 / θ) ≤ (E : ℝ) / c * (Real.log n + Real.log (1 / θ)) :=
    (by linarith [ma_log_n_nonneg n] : Real.log (1 / θ) ≤ Real.log n + Real.log (1 / θ)).trans
      (le_mul_of_one_le_left (by linarith) hW)
  have h0 := rcN0_le hq hk hn hΔ hc1 hcE hθ hx
  have ha := reAlvlArb_le_of_fit (E := E) hn hΔ hθ hx hsm
  have hl := lvlN_le_ma (k := k) (reAlvlArb_nonneg (n := n) (k := k) (E := E) (θ := θ) hq hΔ) hθ hx
  have hT := maCT_nonneg (k := k)
  have hx0 : 0 ≤ Real.log (1 / θ) := by linarith
  have hl2 : (lvlN (reAlvlArb n q k E Δ θ) k θ : ℝ) ≤
      (maCT k + 1) * ((E : ℝ) / c * (Real.log n + Real.log (1 / θ))) +
        66 * sleKJ q k * lvlK q k Δ * lvlM q k * maCS k * maCT k * ((E : ℝ) * Real.log (1 / θ) ^ 2 / n) := by
    have h1 := mul_le_mul_of_nonneg_right ha (mul_nonneg hT hx0)
    have h2 := mul_le_mul_of_nonneg_left hxU hT
    have h3 : (1 : ℝ) ≤ (E : ℝ) / c * (Real.log n + Real.log (1 / θ)) := by linarith
    have e : 66 * sleKJ q k * lvlK q k Δ * lvlM q k * maCS k * ((E : ℝ) * Real.log (1 / θ) / n) *
        (maCT k * Real.log (1 / θ)) = 66 * sleKJ q k * lvlK q k Δ * lvlM q k * maCS k * maCT k *
          ((E : ℝ) * Real.log (1 / θ) ^ 2 / n) := by ring
    rw [e] at h1
    linarith
  have hJ := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) (midJ k))
  unfold rcNstar maB1 maB2
  push_cast
  linarith

theorem ma_log_n_le_sqrt (hn : 2 ≤ n) : Real.log n ≤ 2 * √(n : ℝ) - 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn0)
  rw [Real.log_sqrt hn0.le] at h
  linarith

/-- Below the size threshold the system has at most `16 maA²` sites and `log n + log (1/θ) ≤ 16 maA`. -/
theorem ma_small (hn : 2 ≤ n) (hcap : Real.log (1 / θ) ≤ 2 + n / (2 * maA q k Δ))
    (hsmall : (n : ℝ) ≤ maA q k Δ * (Real.log n + Real.log (1 / θ))) :
    (n : ℝ) ≤ 16 * maA q k Δ ^ 2 ∧ Real.log n + Real.log (1 / θ) ≤ 16 * maA q k Δ := by
  have hA := maA_ge (q := q) (k := k) (Δ := Δ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := ma_log_n_le_sqrt hn
  set A := maA q k Δ
  set r := √(n : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hn0
  have hrn : r * r = n := Real.mul_self_sqrt hn0.le
  have hA0 : 0 < A := by linarith
  have e : A * (n / (2 * A)) = n / 2 := by field_simp
  have h1 : A * (Real.log n + Real.log (1 / θ)) ≤ A * (2 * r + n / (2 * A)) :=
    mul_le_mul_of_nonneg_left (by linarith) hA0.le
  have h2 : r * r ≤ 4 * A * r := by
    rw [hrn]
    linarith
  have h3 : r ≤ 4 * A := le_of_mul_le_mul_right h2 hr0
  have h4 : (n : ℝ) / (2 * A) ≤ 2 * r := by
    rw [div_le_iff₀ (by linarith), ← hrn]
    linarith
  refine ⟨?_, by linarith⟩
  rw [← hrn]
  nlinarith

/-- The middle count below the size threshold. -/
theorem reNarb_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E)
    (hcn : c ≤ n) (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ))
    (hcap : Real.log (1 / θ) ≤ 2 + n / (2 * maA q k Δ))
    (hsmall : (n : ℝ) ≤ maA q k Δ * (Real.log n + Real.log (1 / θ))) :
    (reNarb n q k E Δ θ : ℝ) ≤ maB3 q k Δ * ((E : ℝ) / c * (Real.log n + Real.log (1 / θ))) := by
  obtain ⟨hn0, hU16⟩ := ma_small hn hcap hsmall
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (E : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hΛ := ma_log_n_nonneg n
  have hU : 1 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have hEW : (E : ℝ) ≤ 16 * maA q k Δ ^ 2 * ((E : ℝ) / c) := by
    have hcn' : (c : ℝ) ≤ n := by exact_mod_cast hcn
    have e : (E : ℝ) = c * ((E : ℝ) / c) := by field_simp
    calc (E : ℝ) = c * ((E : ℝ) / c) := e
      _ ≤ 16 * maA q k Δ ^ 2 * ((E : ℝ) / c) := mul_le_mul_of_nonneg_right (hcn'.trans hn0) (by linarith)
  have hKJ : 0 ≤ sleKJ q k := by linarith [ten_le_sleKJ (q := q) (k := k)]
  have hrT := (randTreeC_pos (k := k) hq hΔ).le
  have hKB0 := maKB_nonneg (q := q) (k := k) hΔ
  have hCL := maCL_nonneg (q := q) (k := k)
  have hCT := maCT_nonneg (k := k)
  have hE0 := Nat.cast_nonneg (α := ℝ) E
  have hKb : arbKblk n q k Δ θ ≤ maKB q k Δ := by
    have h1 := (arbEll_le_maCE hq (by omega : 1 ≤ k) hn hθ hx).trans
      (mul_le_mul_of_nonneg_left hU16 (maCE_nonneg (q := q) (k := k)))
    have hlq := Real.log_natCast_nonneg q
    unfold arbKblk maKB
    gcongr
  have hKb0 : 0 ≤ arbKblk n q k Δ θ := by linarith [arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ]
  have hlL := arbLam_le_maCL hq (by omega : 1 ≤ k) hn hθ hx
  have hrA : reAarb n q k E Δ θ ≤ 16 * maA q k Δ ^ 2 * (66 * sleKJ q k * maKB q k Δ + randTreeC q k Δ) *
      ((E : ℝ) / c) := by
    have hm : max (66 * sleKJ q k * arbKblk n q k Δ θ) (randTreeC q k Δ) ≤
        66 * sleKJ q k * maKB q k Δ + randTreeC q k Δ := by
      have h1 : 66 * sleKJ q k * arbKblk n q k Δ θ ≤ 66 * sleKJ q k * maKB q k Δ :=
        mul_le_mul_of_nonneg_left hKb (by positivity)
      have h2 : 0 ≤ 66 * sleKJ q k * maKB q k Δ := by positivity
      exact max_le (by linarith) (by linarith)
    unfold reAarb
    calc (E : ℝ) * max (66 * sleKJ q k * arbKblk n q k Δ θ) (randTreeC q k Δ)
        ≤ (E : ℝ) * (66 * sleKJ q k * maKB q k Δ + randTreeC q k Δ) := mul_le_mul_of_nonneg_left hm hE0
      _ ≤ 16 * maA q k Δ ^ 2 * ((E : ℝ) / c) * (66 * sleKJ q k * maKB q k Δ + randTreeC q k Δ) :=
          mul_le_mul_of_nonneg_right hEW (by positivity)
      _ = _ := by ring
  have hrL : reAlvlArb n q k E Δ θ ≤ 16 * maA q k Δ ^ 2 * (33 * sleKJ q k * maKB q k Δ) * ((E : ℝ) / c) := by
    have h1 : reAlvlArb n q k E Δ θ ≤ reAreg n q k E Δ θ := by
      by_cases hsm : lvlS k θ * lvlM q k ≤ n
      · rw [reAlvlArb_of_fit hsm]
        exact min_le_right _ _
      · rw [reAlvlArb_of_not_fit hsm]
    refine h1.trans ?_
    unfold reAreg
    calc 33 * sleKJ q k * arbKblk n q k Δ θ * (E : ℝ) ≤ 33 * sleKJ q k * maKB q k Δ * (E : ℝ) := by gcongr
      _ ≤ 33 * sleKJ q k * maKB q k Δ * (16 * maA q k Δ ^ 2 * ((E : ℝ) / c)) :=
          mul_le_mul_of_nonneg_left hEW (by positivity)
      _ = _ := by ring
  have hl := lvlN_le_ma (k := k) (reAlvlArb_nonneg (n := n) (k := k) (E := E) (θ := θ) hq hΔ) hθ hx
  have hA0 := reAarb_nonneg (n := n) (k := k) (E := E) (θ := θ) hq hΔ
  have hx0 : 0 ≤ Real.log (1 / θ) := by linarith
  have hxU : Real.log (1 / θ) ≤ Real.log n + Real.log (1 / θ) := by linarith
  unfold reNarb reNarbQ maB3
  set W : ℝ := (E : ℝ) / c
  set U : ℝ := Real.log n + Real.log (1 / θ)
  set R1 : ℝ := 16 * maA q k Δ ^ 2 * (66 * sleKJ q k * maKB q k Δ + randTreeC q k Δ) with hR1
  set R2 : ℝ := 16 * maA q k Δ ^ 2 * (33 * sleKJ q k * maKB q k Δ) with hR2
  have hR10 : 0 ≤ R1 := by positivity
  have hR20 : 0 ≤ R2 := by positivity
  have hWU : 1 ≤ W * U := one_le_mul_of_one_le_of_one_le hW hU
  have g1 : (⌈(1 + reAarb n q k E Δ θ) * arbLam n q k θ⌉₊ : ℝ) ≤ (1 + R1) * maCL q k * (W * U) + 1 := by
    refine ma_ceil_le ?_ (by positivity)
    calc (1 + reAarb n q k E Δ θ) * arbLam n q k θ
        ≤ (1 + reAarb n q k E Δ θ) * (maCL q k * U) := mul_le_mul_of_nonneg_left hlL (by linarith)
      _ ≤ (W + R1 * W) * (maCL q k * U) := by gcongr
      _ = _ := by ring
  have g2 : (lvlN (reAlvlArb n q k E Δ θ) k θ : ℝ) ≤ (1 + R2) * maCT k * (W * U) + 1 := by
    refine hl.trans ?_
    have : (1 + reAlvlArb n q k E Δ θ) * (maCT k * Real.log (1 / θ)) ≤ (W + R2 * W) * (maCT k * U) := by gcongr
    linarith
  have g3 := mul_le_mul_of_nonneg_left (g2.trans (by linarith :
    (1 + R2) * maCT k * (W * U) + 1 ≤ ((1 + R2) * maCT k + 1) * (W * U))) (Nat.cast_nonneg (α := ℝ) (midJ k))
  push_cast
  linarith

/-- **The middle count.** For `1 ≤ log (1/θ) ≤ 2 + n/(2 maA)`,
`rcNmid ≤ maB ((E/c) (log n + log (1/θ)) + E log² (1/θ) / n)`. -/
theorem rcNmid_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E)
    (hcn : c ≤ n) (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ))
    (hcap : Real.log (1 / θ) ≤ 2 + n / (2 * maA q k Δ)) :
    (rcNmid n q k E c Δ θ : ℝ) ≤ maB q k Δ * ((E : ℝ) / c * (Real.log n + Real.log (1 / θ)) +
      (E : ℝ) * Real.log (1 / θ) ^ 2 / n) := by
  have hΛ := ma_log_n_nonneg n
  have hU : 1 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have hP : 0 ≤ (E : ℝ) / c * (Real.log n + Real.log (1 / θ)) := by positivity
  have hQ : 0 ≤ (E : ℝ) * Real.log (1 / θ) ^ 2 / n := by positivity
  have b1 := maB1_nonneg (k := k) hq hΔ
  have b2 := maB2_nonneg (q := q) (k := k) hΔ
  have b3 := maB3_ge_one (k := k) hq hΔ
  have p1 := mul_nonneg b1 hP
  have p2 := mul_nonneg b1 hQ
  have p3 := mul_nonneg b2 hP
  have p4 := mul_nonneg b2 hQ
  have p5 := mul_nonneg (by linarith : 0 ≤ maB3 q k Δ) hP
  have p6 := mul_nonneg (by linarith : 0 ≤ maB3 q k Δ) hQ
  by_cases hbig : maA q k Δ * (Real.log n + Real.log (1 / θ)) ≤ n
  · have hCY := maCY_ge (q := q) (k := k) (Δ := Δ)
    have hCE := maCE_nonneg (q := q) (k := k)
    have hCS := mul_nonneg (maCS_nonneg (k := k)) (Nat.cast_nonneg (α := ℝ) (lvlM q k))
    have q1 := mul_nonneg (by linarith : 0 ≤ maCY q k Δ) (by linarith : 0 ≤ Real.log n + Real.log (1 / θ))
    have q2 := mul_nonneg hCE (by linarith : 0 ≤ Real.log n + Real.log (1 / θ))
    have q3 := mul_nonneg hCS (by linarith : 0 ≤ Real.log n + Real.log (1 / θ))
    have q4 := mul_nonneg hCS hΛ
    have hs := mul_le_mul_of_nonneg_right (lvlS_le_maCS (k := k) hθ hx) (Nat.cast_nonneg (α := ℝ) (lvlM q k))
    unfold maA at hbig
    have hL : RsLarge n q k Δ θ := by
      constructor
      · have h := rsL_le_maCY hq hk hn hΔ hθ hx
        exact_mod_cast (by linarith : (rsL n q k Δ θ : ℝ) ≤ n)
      · have h := arbEll_le_maCE hq (by omega : 1 ≤ k) hn hθ hx
        exact_mod_cast (by linarith : 2 * (arbEll n q k θ : ℝ) ≤ n)
    have hsm : lvlS k θ * lvlM q k ≤ n := by
      exact_mod_cast (by linarith : (lvlS k θ : ℝ) * (lvlM q k : ℝ) ≤ n)
    have h := rcNstar_le hq hk hn hΔ hc1 hcE hθ hx hsm
    have hle : (rcNmid n q k E c Δ θ : ℝ) ≤ rcNstar n q k E c Δ θ := by
      rw [rcNmid_of_large hL]
      exact_mod_cast min_le_left _ _
    unfold maB
    linarith
  · have h := reNarb_le hq hk hn hΔ hc1 hcE hcn hθ hx hcap (not_le.mp hbig).le
    have hle : (rcNmid n q k E c Δ θ : ℝ) ≤ reNarb n q k E Δ θ := by
      by_cases hL : RsLarge n q k Δ θ
      · rw [rcNmid_of_large hL]
        exact_mod_cast min_le_right _ _
      · rw [rcNmid_of_not_large hL]
    unfold maB
    linarith

/-- **The middle count in the range `c log (1/θ) ≤ n`**: at most `2 maB (E/c) log (n/θ)`. -/
theorem rcNmid_le_range (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E)
    (hcn : c ≤ n) (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ))
    (hcap : Real.log (1 / θ) ≤ 2 + n / (2 * maA q k Δ)) (hr : (c : ℝ) * Real.log (1 / θ) ≤ n) :
    (rcNmid n q k E c Δ θ : ℝ) ≤ 2 * maB q k Δ * ((E : ℝ) / c * (Real.log n + Real.log (1 / θ))) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hB := maB_ge_one (k := k) hq hΔ
  have hE0 := Nat.cast_nonneg (α := ℝ) E
  have h1 : (E : ℝ) * Real.log (1 / θ) ^ 2 / n ≤ (E : ℝ) / c * Real.log (1 / θ) := by
    have h2 : Real.log (1 / θ) / n ≤ 1 / c := by
      rw [div_le_div_iff₀ hn0 hc0]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (E : ℝ) * Real.log (1 / θ))
    calc (E : ℝ) * Real.log (1 / θ) ^ 2 / n = (E : ℝ) * Real.log (1 / θ) * (Real.log (1 / θ) / n) := by ring
      _ ≤ (E : ℝ) * Real.log (1 / θ) * (1 / c) := h3
      _ = _ := by ring
  have h4 : 0 ≤ (E : ℝ) / c * Real.log n := mul_nonneg (by positivity) (ma_log_n_nonneg n)
  refine (rcNmid_le hq hk hn hΔ hc1 hcE hcn hθ hx hcap).trans ?_
  have h5 := mul_le_mul_of_nonneg_left (by linarith : (E : ℝ) / c * (Real.log n + Real.log (1 / θ)) +
    (E : ℝ) * Real.log (1 / θ) ^ 2 / n ≤ 2 * ((E : ℝ) / c * (Real.log n + Real.log (1 / θ))))
    (by linarith : 0 ≤ maB q k Δ)
  linarith

/-! ## The accuracy of one block of the middle -/

/-- `log (1/θ₀)` for the accuracy `θ₀` of one block of the middle: the smallest of `log (1/kTheta)`,
`2 √(n log (1/θ) / c)` and `2 + n/(2 maA)`. -/
def maX (n q k c : ℕ) (Δ θ : ℝ) : ℝ :=
  min (Real.log (1 / kTheta 136 θ k)) (min (2 * √((n : ℝ) * Real.log (1 / θ) / c)) (2 + n / (2 * maA q k Δ)))

/-- The accuracy of one block of the middle. -/
def maTheta0 (n q k c : ℕ) (Δ θ : ℝ) : ℝ := Real.exp (-maX n q k c Δ θ)

theorem maTheta0_pos (n q k c : ℕ) (Δ θ : ℝ) : 0 < maTheta0 n q k c Δ θ := Real.exp_pos _

theorem log_maTheta0 (n q k c : ℕ) (Δ θ : ℝ) : Real.log (1 / maTheta0 n q k c Δ θ) = maX n q k c Δ θ := by
  unfold maTheta0
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

theorem log_four_le_maX {c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    Real.log 4 ≤ maX n q k c Δ θ := by
  obtain ⟨h1, h2⟩ := ma_log_four
  have h3 := ma_log_four_le hθ hθ4
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hcn' : (c : ℝ) ≤ n := by exact_mod_cast hcn
  have hA := maA_ge (q := q) (k := k) (Δ := Δ)
  unfold maX
  refine le_min (h3.trans (le_log_kTheta hθ hθ4 k)) (le_min ?_ ?_)
  · have h4 : (1 : ℝ) ≤ √((n : ℝ) * Real.log (1 / θ) / c) := by
      rw [Real.one_le_sqrt, le_div_iff₀ hc0]
      nlinarith
    linarith
  · have : 0 ≤ (n : ℝ) / (2 * maA q k Δ) := by positivity
    linarith

theorem maTheta0_le {c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    maTheta0 n q k c Δ θ ≤ 1 / 4 := by
  have h := log_four_le_maX (q := q) (k := k) (Δ := Δ) hn hc1 hcn hθ hθ4
  unfold maTheta0
  calc Real.exp (-maX n q k c Δ θ) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-! ## The total count -/

/-- Repetitions of the `k = 2` seed for one seed of the middle. -/
def maSeedReps (n q k c : ℕ) (Δ θ : ℝ) : ℕ := maReps θ (rsEtaMid n q k Δ (maTheta0 n q k c Δ θ))

/-- Gates of one block of the middle, seed included: accuracy `maTheta0`. -/
def maBlock (n q k E c T₂ : ℕ) (Δ θ : ℝ) : ℕ :=
  maSeedReps n q k c Δ θ * T₂ + rcNmid n q k E c Δ (maTheta0 n q k c Δ θ)

/-- Gates of an `M` block of the ladder: enough blocks of accuracy `maTheta0` for `kTheta 136 θ k`. -/
def maTM (n q k E c T₂ : ℕ) (Δ θ : ℝ) : ℕ :=
  maReps (maTheta0 n q k c Δ θ) (kTheta 136 θ k) * maBlock n q k E c T₂ Δ θ

/-- The real-number core of `maTM_le`. Here `l = log (1/θ)`, `l' = log (1/kTheta)`, `s = √(c l / n)`. -/
theorem ma_core {l l' x Λ A K Cη B t W cn s g J I b : ℝ} (hl : 0 < l) (hx : 0 < x) (hxl : x ≤ l') (hK : 1 ≤ K)
    (hl' : l' ≤ K * l) (hΛ : 0 ≤ Λ) (hC : 1 ≤ Cη) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hW : W * l ≤ 24 * t) (hs : 0 ≤ s) (hg : 0 ≤ g) (hcx : cn * x ≤ 2 * s) (hcn : 0 ≤ cn)
    (hρ : l' / x ≤ 2 * A * K * (1 + s + g)) (hJ : J ≤ 2 * l' / x + 1)
    (hI : I ≤ 2 * (Cη * (Λ + x)) / l + 1) (hI0 : 0 ≤ I) (hb0 : 0 ≤ b)
    (hb : b ≤ B * (W * (Λ + x) + W * cn * x ^ 2)) :
    J * (I * t + b) ≤ (6 * A * K * (K + 1) * (2 * Cη + 24 * B) + 144 * B * K) * (1 + s + g) * (1 + Λ / l) * t := by
  have hl'0 : 0 < l' := hx.trans_le hxl
  have hρ1 : 1 ≤ l' / x := by rwa [one_le_div hx]
  have hJ' : J ≤ 3 * (l' / x) := by
    have e : 2 * l' / x = 2 * (l' / x) := by ring
    linarith
  have hP : 1 ≤ 1 + Λ / l := by linarith [div_nonneg hΛ hl.le]
  have hL : 1 ≤ 1 + s + g := by linarith
  have hWl : W ≤ 24 * t / l := by rwa [le_div_iff₀ hl]
  have hU : (Λ + x) / l ≤ K * (1 + Λ / l) := by
    have h1 : x / l ≤ K := by
      rw [div_le_iff₀ hl]
      linarith
    have h2 : Λ / l ≤ K * (Λ / l) := le_mul_of_one_le_left (div_nonneg hΛ hl.le) hK
    rw [add_div]
    linarith
  have hU0 : 0 ≤ (Λ + x) / l := by positivity
  -- one block
  have h1 : I * t + b ≤ t * ((2 * Cη + 24 * B) * ((K + 1) * (1 + Λ / l)) + 24 * B * (cn * x ^ 2 / l)) := by
    have a1 : I * t ≤ (2 * Cη * ((Λ + x) / l) + 1) * t := by
      refine mul_le_mul_of_nonneg_right (hI.trans (le_of_eq ?_)) ht
      ring
    have a2 : b ≤ B * (24 * t / l * (Λ + x) + 24 * t / l * cn * x ^ 2) := by
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ hB)
      gcongr
    have a3 : (2 * Cη + 24 * B) * ((Λ + x) / l) + 1 ≤ (2 * Cη + 24 * B) * ((K + 1) * (1 + Λ / l)) := by
      have b1 := mul_le_mul_of_nonneg_left hU (by linarith : 0 ≤ 2 * Cη + 24 * B)
      have b2 : 1 ≤ (2 * Cη + 24 * B) * (1 + Λ / l) :=
        one_le_mul_of_one_le_of_one_le (by linarith) hP
      linarith
    have a4 := mul_le_mul_of_nonneg_left a3 ht
    have e2 : B * (24 * t / l * (Λ + x) + 24 * t / l * cn * x ^ 2) =
        t * (24 * B * ((Λ + x) / l)) + t * (24 * B * (cn * x ^ 2 / l)) := by ring
    rw [e2] at a2
    linarith
  have h0 : 0 ≤ I * t + b := by positivity
  -- the part with `x²`
  have h2 : l' / x * (cn * x ^ 2 / l) ≤ 2 * K * (1 + s + g) := by
    have e : l' / x * (cn * x ^ 2 / l) = l' / l * (cn * x) := by
      field_simp
    have c1 : l' / l ≤ K := by rwa [div_le_iff₀ hl]
    rw [e]
    calc l' / l * (cn * x) ≤ K * (2 * s) := mul_le_mul c1 hcx (by positivity) (by linarith)
      _ ≤ 2 * K * (1 + s + g) := by nlinarith
  have h3 : l' / x * ((2 * Cη + 24 * B) * ((K + 1) * (1 + Λ / l))) ≤
      2 * A * K * (1 + s + g) * ((2 * Cη + 24 * B) * ((K + 1) * (1 + Λ / l))) :=
    mul_le_mul_of_nonneg_right hρ (by positivity)
  have h4 : 2 * K * (1 + s + g) ≤ 2 * K * (1 + s + g) * (1 + Λ / l) :=
    le_mul_of_one_le_right (by positivity) hP
  have h5 : l' / x * ((2 * Cη + 24 * B) * ((K + 1) * (1 + Λ / l)) + 24 * B * (cn * x ^ 2 / l)) ≤
      (2 * A * K * (K + 1) * (2 * Cη + 24 * B) + 48 * B * K) * (1 + s + g) * (1 + Λ / l) := by
    have h6 := mul_le_mul_of_nonneg_left (h2.trans h4) (by linarith : 0 ≤ 24 * B)
    linarith
  calc J * (I * t + b) ≤ 3 * (l' / x) * (I * t + b) := mul_le_mul_of_nonneg_right hJ' h0
    _ ≤ 3 * (l' / x) * (t * ((2 * Cη + 24 * B) * ((K + 1) * (1 + Λ / l)) + 24 * B * (cn * x ^ 2 / l))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 * t * (l' / x * ((2 * Cη + 24 * B) * ((K + 1) * (1 + Λ / l)) + 24 * B * (cn * x ^ 2 / l))) := by ring
    _ ≤ 3 * t * ((2 * A * K * (K + 1) * (2 * Cη + 24 * B) + 48 * B * K) * (1 + s + g) * (1 + Λ / l)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- **The gates of an `M` block.** -/
theorem maTM_le (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) {E c T₂ : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E)
    (hcn : c ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hlow : 1 / 24 * ((E : ℝ) / c) * Real.log (1 / θ) ≤ T₂) :
    (maTM n q k E c T₂ Δ θ : ℝ) ≤
      (6 * maA q k Δ * maK k * (maK k + 1) * (2 * maCeta q k Δ + 24 * maB q k Δ) + 144 * maB q k Δ * maK k) *
        maLoss n c θ * (1 + Real.log n / Real.log (1 / θ)) * T₂ := by
  have h4 := ma_log_four.1
  have hl4 := ma_log_four_le hθ hθ4
  have hl : 0 < Real.log (1 / θ) := by linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA := maA_ge (q := q) (k := k) (Δ := Δ)
  have hK := maK_ge_one k
  have hx4 := log_four_le_maX (q := q) (k := k) (Δ := Δ) hn hc1 hcn hθ hθ4
  have hθ0 := maTheta0_pos n q k c Δ θ
  have hθ04 := maTheta0_le (q := q) (k := k) (Δ := Δ) hn hc1 hcn hθ hθ4
  have hlogx := log_maTheta0 n q k c Δ θ
  have hl' := log_kTheta_le hθ hθ4 k
  have hge := le_log_kTheta hθ hθ4 k
  have hx1 : maX n q k c Δ θ ≤ Real.log (1 / kTheta 136 θ k) := min_le_left _ _
  have hx2 : maX n q k c Δ θ ≤ 2 * √((n : ℝ) * Real.log (1 / θ) / c) := (min_le_right _ _).trans (min_le_left _ _)
  have hx3 : maX n q k c Δ θ ≤ 2 + n / (2 * maA q k Δ) := (min_le_right _ _).trans (min_le_right _ _)
  -- `s = (c/n) y`, `s y = l` for `y = √(n l / c)`
  have hy0 : 0 < √((n : ℝ) * Real.log (1 / θ) / c) := Real.sqrt_pos.mpr (by positivity)
  have hyy := Real.mul_self_sqrt (by positivity : 0 ≤ (n : ℝ) * Real.log (1 / θ) / c)
  have hsy : √((c : ℝ) * Real.log (1 / θ) / n) = c / n * √((n : ℝ) * Real.log (1 / θ) / c) := by
    rw [show (c : ℝ) * Real.log (1 / θ) / n = (c / n) ^ 2 * (n * Real.log (1 / θ) / c) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hs0 : 0 ≤ √((c : ℝ) * Real.log (1 / θ) / n) := Real.sqrt_nonneg _
  have hg0 : 0 ≤ Real.log (1 / θ) / n := by positivity
  have hx0 : 0 < maX n q k c Δ θ := by linarith
  have hρ : Real.log (1 / kTheta 136 θ k) / maX n q k c Δ θ ≤
      2 * maA q k Δ * maK k * (1 + √((c : ℝ) * Real.log (1 / θ) / n) + Real.log (1 / θ) / n) := by
    have hAK : 1 ≤ maA q k Δ * maK k := one_le_mul_of_one_le_of_one_le (by linarith) hK
    have m1 := mul_nonneg (by linarith : 0 ≤ maA q k Δ * maK k) hs0
    have m2 := mul_nonneg (by linarith : 0 ≤ maA q k Δ * maK k) hg0
    rw [div_le_iff₀ hx0]
    have hcases : maX n q k c Δ θ = Real.log (1 / kTheta 136 θ k) ∨
        maX n q k c Δ θ = 2 * √((n : ℝ) * Real.log (1 / θ) / c) ∨
        maX n q k c Δ θ = 2 + n / (2 * maA q k Δ) := by
      unfold maX
      rcases min_choice (Real.log (1 / kTheta 136 θ k))
        (min (2 * √((n : ℝ) * Real.log (1 / θ) / c)) (2 + n / (2 * maA q k Δ))) with h | h
      · exact Or.inl h
      · rcases min_choice (2 * √((n : ℝ) * Real.log (1 / θ) / c)) (2 + n / (2 * maA q k Δ)) with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hcases with h | h | h
    · rw [h]
      exact le_mul_of_one_le_left (by linarith) (by linarith)
    · have m3 : maK k * √((c : ℝ) * Real.log (1 / θ) / n) ≤
          maA q k Δ * maK k * √((c : ℝ) * Real.log (1 / θ) / n) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) (by linarith)) hs0
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith : maK k * √((c : ℝ) * Real.log (1 / θ) / n) ≤
        2 * maA q k Δ * maK k * (1 + √((c : ℝ) * Real.log (1 / θ) / n) + Real.log (1 / θ) / n)) hx0.le)
      have e : √((c : ℝ) * Real.log (1 / θ) / n) * √((n : ℝ) * Real.log (1 / θ) / c) = Real.log (1 / θ) := by
        rw [hsy, mul_assoc, hyy]
        field_simp
      rw [h, show maK k * √((c : ℝ) * Real.log (1 / θ) / n) * (2 * √((n : ℝ) * Real.log (1 / θ) / c)) =
        2 * (maK k * (√((c : ℝ) * Real.log (1 / θ) / n) * √((n : ℝ) * Real.log (1 / θ) / c))) by ring, e]
      have := mul_nonneg (by linarith : 0 ≤ maK k) hl.le
      linarith
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith :
        2 * (maA q k Δ * maK k * (Real.log (1 / θ) / n)) ≤
        2 * maA q k Δ * maK k * (1 + √((c : ℝ) * Real.log (1 / θ) / n) + Real.log (1 / θ) / n)) hx0.le)
      rw [h]
      have e : 2 * (maA q k Δ * maK k * (Real.log (1 / θ) / n)) * (2 + n / (2 * maA q k Δ)) =
          4 * (maA q k Δ * maK k * (Real.log (1 / θ) / n)) + maK k * Real.log (1 / θ) := by
        have : maA q k Δ ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      linarith
  have hseed := rsEtaMid_ge_exp (n := n) (k := k) hq (by omega) hn hΔ hθ0 (by rw [hlogx]; linarith)
  have hC := maCeta_ge (k := k) (Δ := Δ) hq
  have hΛ := ma_log_n_nonneg n
  have hI : (maSeedReps n q k c Δ θ : ℝ) ≤
      2 * (maCeta q k Δ * (Real.log n + maX n q k c Δ θ)) / Real.log (1 / θ) + 1 := by
    refine maReps_le hθ hθ4 (by positivity) ?_
    rw [hlogx] at hseed
    have h := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hseed)).mpr hseed
    rw [one_div, Real.log_inv]
    linarith
  have hJ : (maReps (maTheta0 n q k c Δ θ) (kTheta 136 θ k) : ℝ) ≤
      2 * Real.log (1 / kTheta 136 θ k) / maX n q k c Δ θ + 1 := by
    have h := maReps_le hθ0 hθ04 (by linarith) (le_refl (Real.log (1 / kTheta 136 θ k)))
    rwa [hlogx] at h
  have hb := rcNmid_le (k := k) hq (by omega) hn hΔ hc1 hcE hcn hθ0 (by rw [hlogx]; linarith)
    (by rw [hlogx]; exact hx3)
  rw [hlogx] at hb
  have hW : (E : ℝ) / c * Real.log (1 / θ) ≤ 24 * T₂ := by
    linarith
  have hcx : (c : ℝ) / n * maX n q k c Δ θ ≤ 2 * √((c : ℝ) * Real.log (1 / θ) / n) := by
    rw [hsy]
    have := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ (c : ℝ) / n)
    linarith
  have hb' : (rcNmid n q k E c Δ (maTheta0 n q k c Δ θ) : ℝ) ≤ maB q k Δ *
      ((E : ℝ) / c * (Real.log n + maX n q k c Δ θ) + (E : ℝ) / c * (c / n) * maX n q k c Δ θ ^ 2) := by
    refine hb.trans (le_of_eq ?_)
    congr 2
    field_simp
  have hcore := ma_core (Λ := Real.log n) (A := maA q k Δ) hl hx0 hx1 hK hl' hΛ (by linarith)
    (by linarith [maB_ge_one (k := k) hq hΔ]) (Nat.cast_nonneg T₂) hW hs0 hg0 hcx (by positivity)
    hρ hJ hI (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb'
  unfold maTM maBlock maLoss
  push_cast
  exact hcore

/-- **The total count**: the assembly with `L` blocks of `maTL` gates and `M` blocks of `maTM` gates takes at most
`maF · maLoss · (1 + log n / log (1/θ)) · T₂` gates. -/
theorem ma_count_le (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) {E c T₂ T : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E)
    (hcn : c ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hlow : 1 / 24 * ((E : ℝ) / c) * Real.log (1 / θ) ≤ T₂)
    (hT : maF q k Δ * maLoss n c θ * (1 + Real.log n / Real.log (1 / θ)) * T₂ ≤ T) :
    (k - 1) * maTL k T₂ θ + (k - 2) * maTM n q k E c T₂ Δ θ ≤ T := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hP : 1 ≤ 1 + Real.log n / Real.log (1 / θ) := by linarith [div_nonneg (ma_log_n_nonneg n) hl.le]
  have hLo : 1 ≤ maLoss n c θ := by
    have h1 := Real.sqrt_nonneg ((c : ℝ) * Real.log (1 / θ) / n)
    have h2 : 0 ≤ Real.log (1 / θ) / n := by positivity
    unfold maLoss
    linarith
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := maTL_le hk hθ hθ4 T₂
  have h2 := maTM_le hq hk hn hΔ hc1 hcE hcn hθ hθ4 hlow
  have h3 : 11 * 2 ^ k * (T₂ : ℝ) ≤
      11 * 2 ^ k * (maLoss n c θ * (1 + Real.log n / Real.log (1 / θ)) * T₂) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le hLo hP)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith : 0 ≤ (k : ℝ) - 1)
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (k : ℝ) - 2)
  have h6 : (((k - 1) * maTL k T₂ θ + (k - 2) * maTM n q k E c T₂ Δ θ : ℕ) : ℝ) ≤ T := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    refine le_trans ?_ hT
    unfold maF
    push_cast
    linarith
  exact_mod_cast h6

/-! ## Corollaries of the main statement -/

theorem maF_nonneg (hq : 2 ≤ q) (hk : 3 ≤ k) (hΔ : 0 < Δ) : 0 ≤ maF q k Δ := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := maA_ge (q := q) (k := k) (Δ := Δ)
  have h2 := maK_ge_one k
  have h3 := maCeta_ge (k := k) (Δ := Δ) hq
  have h4 := maB_ge_one (k := k) hq hΔ
  have h5 : 0 ≤ (k : ℝ) - 1 := by linarith
  have h6 : 0 ≤ (k : ℝ) - 2 := by linarith
  unfold maF
  positivity

/-- `maLoss ≤ 3` when `c log (1/θ) ≤ n`. -/
theorem maLoss_le_three {c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hl : 0 ≤ Real.log (1 / θ))
    (hr : (c : ℝ) * Real.log (1 / θ) ≤ n) : maLoss n c θ ≤ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have h1 : √((c : ℝ) * Real.log (1 / θ) / n) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    rwa [one_pow, div_le_one hn0]
  have h2 : Real.log (1 / θ) / n ≤ 1 := by
    rw [div_le_one hn0]
    exact (le_mul_of_one_le_left hl hc).trans hr
  unfold maLoss
  linarith

/-- The statement in the range `c log (1/θ) ≤ n` follows from the main statement. -/
theorem RandomEdgeStrongMatched.range (h : RandomEdgeStrongMatched) : RandomEdgeStrongMatchedRange := by
  intro n q k c θ G _ T₂ T hn hq hk hθ hθ4 hconn hc hr hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  refine h n q k c θ G T₂ T hn hq hk hθ hθ4 hconn hc hS (le_trans ?_ hT)
  have h1 := mul_le_mul_of_nonneg_left (maLoss_le_three hn (hc.bounds hconn).1 hl.le hr) (maF_nonneg hq hk hΔ)
  have h2 : 0 ≤ Real.log n / Real.log (1 / θ) := div_nonneg (ma_log_n_nonneg n) hl.le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (Nat.cast_nonneg _)
  linarith

/-- The statement at accuracy `θ ≤ 1/n` follows from the one in the range `c log (1/θ) ≤ n`. -/
theorem RandomEdgeStrongMatchedRange.poly (h : RandomEdgeStrongMatchedRange) : RandomEdgeStrongMatchedPoly := by
  intro n q k c θ G _ T₂ T hn hq hk hθ hθ4 hθn hconn hc hr hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine h n q k c θ G T₂ T hn hq hk hθ hθ4 hconn hc hr hS (le_trans ?_ hT)
  have h1 : Real.log n ≤ Real.log (1 / θ) := by
    refine Real.log_le_log hn0 ?_
    rw [le_div_iff₀ hθ, mul_comm]
    rwa [le_div_iff₀ hn0] at hθn
  have h2 : Real.log n / Real.log (1 / θ) ≤ 1 := by rwa [div_le_one hl]
  have h3 := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log n / Real.log (1 / θ) ≤ 2)
    (by linarith [maF_nonneg (k := k) hq hk hΔ] : 0 ≤ 3 * maF q k (pathGap q k))
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith

end StrongKDesign

end
