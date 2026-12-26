import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Designs.Strong.Additive.HigherMoments.RandomEdges.NoGlobalPair
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Misc.Designs.Architectures.RandomEdges.DepthStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.Counts
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.Main

/-!
# Strong `k`-designs from random edges of a graph: gate counts, proofs: superseded part

The part of `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountTools.lean` that the main line does not use.

## Main declarations

* `forward_quarter`: `forwardQuarterC q k · (E/h) (log n + 1)` random edges have forward `k`-error at most `1/4`.
* **`randomEdgeExpansion : RandomEdgeExpansion`**: `T ≥ C (E/h) log (n/ε)` gates give strong `k`-error at most `ε`.
* `randomEdgeExpansionDeg`, `randomEdgeAllToAll`, `randomEdgeStar`: the corollaries for bounded degree, all-to-all
  circuits and the star.
* `randomEdgeDiam : RandomEdgeDiam`: `T ≥ C E (diam G + log (1/ε))` on connected graphs of maximum degree at most `q²`.
* `exists_forward_quarter`
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d : ℕ} {h : ℝ}

/-! ## The logarithm at accuracy `min ε (1/4)` -/

/-- `log n + 1 + log (1/θ) ≤ 5 log (n/ε)` for `θ = min ε (1/4)`. -/
theorem ex_log_le (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log n + 1 + Real.log (1 / min ε (1 / 4)) ≤ 5 * Real.log (n / ε) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hl := Real.log_two_gt_d9
  norm_num at hl
  have hε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have e1 : Real.log (n / ε) = Real.log n + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul hn0.ne' (by positivity)]
  have h4 := ex_log_min_le hε hε1
  rw [e1]
  linarith [ma_log_four.2]

/-! ## The forward error at accuracy `1/4` -/

/-- **Forward error `1/4` on a graph with edge expansion at least `h`**: `forwardQuarterC q k · (E/h) (log n + 1)`
gates. -/
theorem forward_quarter (hq : 2 ≤ q) (hk : 2 ≤ k) : 1 ≤ forwardQuarterC q k ∧
    ∀ (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → 0 < h → EdgeExpansionGe G h →
      ∃ T₁ : ℕ, (T₁ : ℝ) ≤ forwardQuarterC q k * ((reE G : ℝ) / h * (Real.log n + 1)) ∧
        AFwdLe (iidLawW n q (reW G) T₁) k (1 / 4) := by
  obtain ⟨hC, hmid⟩ := matchedLog_middle hq hk (pathGap_pos hq (by omega)) (pathGapGe_pathGap q k)
  unfold forwardQuarterC
  set C := mlMidC q k (pathGap q k)
  have hs := one_le_exSeedC q
  refine ⟨by nlinarith, ?_⟩
  intro n h G _ hn hh hexp
  have hconn := me_connected hn hh hexp
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  obtain ⟨-, hhE, hW⟩ := ex_cut_bounds hn hh hexp hc
  have hE := reE_pos hn hconn
  have hΛ := ma_log_n_nonneg n
  obtain ⟨l1, l2⟩ := ma_log_four
  have hseed := (k2_iidLawW_reW hq hn hh hconn hexp (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    (le_refl (reT2 n q (reE G) h (1 / 4)))).2
  have b1 := ex_reT2_le (q := q) hn hE hh hhE (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  rw [me_log_quarter] at b1
  have hW1 : 1 ≤ (reE G : ℝ) / h := by rwa [one_le_div hh]
  set W : ℝ := (reE G : ℝ) / h
  set S : ℝ := W * (Real.log n + 1) with hS
  have hS1 : 1 ≤ S := one_le_mul_of_one_le_of_one_le hW1 (by linarith)
  have hWl : 0 ≤ W * Real.log n := mul_nonneg (by linarith) hΛ
  have b2 : W * (Real.log n + 1 + Real.log 4) ≤ 3 * S := by
    have := mul_le_mul_of_nonneg_left (by linarith : Real.log n + 1 + Real.log 4 ≤ 3 * (Real.log n + 1))
      (by linarith : 0 ≤ W)
    linarith
  have b3 : (reE G : ℝ) / c * (Real.log n + Real.log 4) ≤ 2 * S := by
    have := mul_le_mul hW (by linarith : Real.log n + Real.log 4 ≤ 2 * (Real.log n + 1)) (by linarith) (by linarith)
    linarith
  have b4 := b1.trans (mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ exSeedC q))
  have hT : C * ((reT2 n q (reE G) h (1 / 4) : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / (1 / 4 : ℝ)))) ≤
      C * (3 * exSeedC q + 2) * S := by
    rw [me_log_quarter, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  refine ⟨⌈C * (3 * exSeedC q + 2) * S⌉₊, ?_, ?_⟩
  · refine (ma_ceil_le le_rfl (by positivity)).trans ?_
    linarith
  · have h4 := hmid n c (1 / 4) G _ ⌈C * (3 * exSeedC q + 2) * S⌉₊ hn (by norm_num) le_rfl hconn hc.1 hc1 hcE hseed
      (hT.trans (Nat.le_ceil _))
    exact fun p p' hp => parErrLe_mono (h4 p p' hp) (kTheta_le_self (by norm_num) le_rfl k)

/-- `forward_quarter` with an unspecified constant. -/
theorem exists_forward_quarter (hq : 2 ≤ q) (hk : 2 ≤ k) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → 0 < h → EdgeExpansionGe G h →
      ∃ T₁ : ℕ, (T₁ : ℝ) ≤ K * ((reE G : ℝ) / h * (Real.log n + 1)) ∧ AFwdLe (iidLawW n q (reW G) T₁) k (1 / 4) :=
  ⟨forwardQuarterC q k, forward_quarter hq hk⟩

/-! ## The headline -/

theorem randomEdgeC_pos (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < randomEdgeC q k := by
  have hC := matchedLogC_pos hq hk (pathGap_pos hq (by omega))
  have hs := one_le_exSeedC q
  unfold randomEdgeC
  positivity

/-- **Strong `k`-designs from random edges of a graph with edge expansion at least `h`.** Explicit constant. -/
theorem randomEdgeExpansionConst : RandomEdgeExpansionConst := by
  intro q k hq hk n h ε G _ T hn hh hexp hε hε1 hT
  have hC := matchedLogC_pos hq (by omega : 2 ≤ k) (pathGap_pos hq (by omega))
  have hred := randomEdgeMatchedLogConst q k hq hk
  have hs := one_le_exSeedC q
  unfold randomEdgeC at hT
  set C := matchedLogC q k
  have hconn := me_connected hn hh hexp
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨-, hhE, hW⟩ := ex_cut_bounds hn hh hexp hc
  have hE := reE_pos hn hconn
  have hΛ := ma_log_n_nonneg n
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθ1 : min ε (1 / 4) ≤ 1 := (min_le_left _ _).trans hε1
  have hS := (k2_iidLawW_reW hq hn hh hconn hexp hθ0 hθ1 (le_refl (reT2 n q (reE G) h (min ε (1 / 4))))).1
  refine sErrLe_mono (hred n c _ G _ T hn hθ0 (min_le_right _ _) hconn hc hS (le_trans ?_ hT)) (min_le_left _ _)
  have b1 := ex_reT2_le (q := q) hn hE hh hhE hθ0 hθ1
  have b2 := ex_log_le hn hε hε1
  have hW0 : 0 ≤ (reE G : ℝ) / h := by positivity
  have b3 := b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hW0) (by linarith : 0 ≤ exSeedC q))
  have hln : Real.log n ≤ Real.log (n / ε) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact Real.log_le_log hn0 (by rw [le_div_iff₀ hε]; exact mul_le_of_le_one_right hn0.le hε1)
  have b4 : (reE G : ℝ) / c * Real.log n ≤ reE G / h * Real.log (n / ε) := mul_le_mul hW hln hΛ hW0
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linarith

/-- **Strong `k`-designs from random edges of a graph with edge expansion at least `h`.** -/
theorem randomEdgeExpansion : RandomEdgeExpansion := fun q k hq hk =>
  ⟨randomEdgeC q k, randomEdgeC_pos hq (by omega), randomEdgeExpansionConst q k hq hk⟩

/-! ## Corollaries -/

/-- **Random edges of a graph of maximum degree at most `d` and edge expansion at least `h`.** Explicit constant. -/
theorem randomEdgeExpansionDegConst : RandomEdgeExpansionDegConst := by
  intro q k hq hk n d h ε G _ T hn hh hdeg hexp hε hε1 hT
  have hC := randomEdgeC_pos hq (by omega : 2 ≤ k)
  have H := randomEdgeExpansionConst q k hq hk
  refine H n h ε G T hn hh hexp hε hε1 (le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hT)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h1 : (reE G : ℝ) ≤ d * n := by
    have h2 : reE G ≤ d * n := by
      have := two_mul_reE_le hdeg
      rw [mul_comm d n]
      omega
    exact_mod_cast h2
  calc (reE G : ℝ) / h * Real.log (n / ε) ≤ d * n / h * Real.log (n / ε) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hh.le) hL
    _ = d / h * (n * Real.log (n / ε)) := by ring

/-- **Random edges of a graph of maximum degree at most `d` and edge expansion at least `h`.** -/
theorem randomEdgeExpansionDeg : RandomEdgeExpansionDeg := fun q k hq hk =>
  ⟨randomEdgeC q k, randomEdgeC_pos hq (by omega), randomEdgeExpansionDegConst q k hq hk⟩

/-- **All-to-all random circuits.** Explicit constant. -/
theorem randomEdgeAllToAllConst : RandomEdgeAllToAllConst := by
  intro q k hq hk n ε T hn hε hε1 hT
  have hC := randomEdgeC_pos hq (by omega : 2 ≤ k)
  have H := randomEdgeExpansionDegConst q k hq hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  rw [← iidLawW_reW_top hn]
  refine H n (n - 1) (n / 2) ε ⊤ T hn (by positivity) (me_maxDeg_top n) (me_expansion_top n) hε hε1 (le_trans ?_ hT)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hC.le
  rw [div_le_iff₀ (by positivity)]
  exact me_top_ratio hn

/-- **All-to-all random circuits.** -/
theorem randomEdgeAllToAll : RandomEdgeAllToAll := fun q k hq hk =>
  ⟨randomEdgeC q k * 2, mul_pos (randomEdgeC_pos hq (by omega)) two_pos, randomEdgeAllToAllConst q k hq hk⟩

/-! ## The star -/

/-- **Random edges of a star.** Explicit constant. -/
theorem randomEdgeStarConst : RandomEdgeStarConst := by
  intro q k hq hk n c ε T hn hε hε1 hT
  have hC := randomEdgeC_pos hq (by omega : 2 ≤ k)
  have H := randomEdgeExpansionConst q k hq hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  refine H n 1 ε (starGraph c) T hn one_pos (starGraph_expansion c) hε hε1 (le_trans ?_ hT)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL) hC.le
  rw [div_one, reE_starGraph]
  exact_mod_cast Nat.sub_le n 1

/-- **Random edges of a star.** -/
theorem randomEdgeStar : RandomEdgeStar := fun q k hq hk =>
  ⟨randomEdgeC q k, randomEdgeC_pos hq (by omega), randomEdgeStarConst q k hq hk⟩

/-! ## Bounded degree and diameter -/

theorem randomEdgeDiamC_pos (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < randomEdgeDiamC q k := by
  have hC := matchedLogC_pos hq hk (pathGap_pos hq (by omega))
  have hs := (mcS_facts hq).2
  have hs0 : 0 ≤ mcS q := by linarith
  unfold randomEdgeDiamC
  positivity

/-- **Random edges of a connected graph of maximum degree at most `q²`.** Explicit constant. -/
theorem randomEdgeDiamConst : RandomEdgeDiamConst := by
  intro q k hq hk n ε G _ T hn hconn hdeg hε hε1 hT
  have hC := matchedLogC_pos hq (by omega : 2 ≤ k) (pathGap_pos hq (by omega))
  have hred := randomEdgeMatchedLogConst q k hq hk
  have hs := (mcS_facts hq).2
  have hs0 : 0 ≤ mcS q := by linarith
  unfold randomEdgeDiamC at hT
  set C := matchedLogC q k
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨hc1, -, -⟩ := hc.bounds hconn
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have hΛ := ma_log_n_nonneg n
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθ1 : min ε (1 / 4) ≤ 1 := (min_le_left _ _).trans hε1
  have hD1 := mc_one_le_diam hn hconn
  have hD : (1 : ℝ) ≤ G.diam := by exact_mod_cast hD1
  have hS := (mc_seed hq hn hconn hdeg hθ0 hθ1 le_rfl).1
  refine sErrLe_mono (hred n c _ G _ T hn hθ0 (min_le_right _ _) hconn hc hS (le_trans ?_ hT)) (min_le_left _ _)
  have b1 := mc_rgT2Deg hq hn hE hD1 hθ0 hθ1
  have b2 := mc_log_le_diam hn hconn hdeg
  have b3 := ex_log_min_le hε hε1
  have hX : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  set X := Real.log (1 / ε)
  set D : ℝ := (G.diam : ℝ)
  have hq0 : 0 ≤ (q : ℝ) ^ 2 := by positivity
  have hqX : 0 ≤ (q : ℝ) ^ 2 * X := mul_nonneg hq0 hX
  have hqD : 0 ≤ (q : ℝ) ^ 2 * D := mul_nonneg hq0 (by linarith)
  have b4 : D + (Real.log n + Real.log (1 / min ε (1 / 4))) ≤ 3 * (1 + (q : ℝ) ^ 2) * (D + X) := by
    linarith [ma_log_four.2]
  have b5 : mcS q * ((reE G : ℝ) * (D + (Real.log n + Real.log (1 / min ε (1 / 4))))) ≤
      mcS q * ((reE G : ℝ) * (3 * (1 + (q : ℝ) ^ 2) * (D + X))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b4 hE0) hs0
  have b6 : (reE G : ℝ) / c * Real.log n ≤ reE G * ((q : ℝ) ^ 2 * (D + X)) :=
    mul_le_mul (div_le_self hE0 (by exact_mod_cast hc1)) (by linarith) hΛ hE0
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linarith

/-- **Random edges of a connected graph of maximum degree at most `q²`.** -/
theorem randomEdgeDiam : RandomEdgeDiam := fun q k hq hk =>
  ⟨randomEdgeDiamC q k, randomEdgeDiamC_pos hq (by omega), randomEdgeDiamConst q k hq hk⟩

end StrongKDesign

end
