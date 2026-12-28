import Misc.Designs.Architectures.RandomEdges.MatchedExpanderCascStatement
import Misc.Designs.Architectures.RandomEdges.MatchedExpanderLower
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.MiddleAt

/-!
# Matched reduction on expanders through the cascade lift: proofs

Proofs of the two propositions of `MatchedExpanderCascStatement.lean`.

## Main results

* `forward_quarter_casc`: `forwardQuarterCascC q k · (E/h) (log n + 1)` random edges have forward `k`-error at most
  `1/4`.
* `strongRepCascC_bound`: `2 max(1, ⌈2 log₂((4k + 2)/θ)⌉) ≤ strongRepCascC k · log (1/θ)` for `θ ≤ 1/4`.
* `matchedExpander_of_aFwdLe`, `matchedAllToAll_of_aFwdLe`: the matched reductions from parallel 2-error `1/4` in every
  sector.
* **`randomEdgeMatchedExpanderExConstCasc : RandomEdgeMatchedExpanderExConstCasc`** and
  **`randomEdgeMatchedAllToAllExConstCasc`**.

## Proof

The middle (`matchedLog_middleK`) at accuracy `1/4` gives forward `k`-error `1/4` after `O((E/h) (log n + 1))` gates.
For `d ≤ A h` the lower bound `me_lower` makes this count `O(A T₂)`, and `randomEdgeStrongTime` reaches the accuracy
`θ` after `O(log (1/θ))` times as many gates.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {θ : ℝ}

/-- **Forward error `1/4` on a graph with edge expansion at least `h`**: `forwardQuarterCascC q k · (E/h) (log n + 1)`
gates. -/
theorem forward_quarter_casc (hq : 2 ≤ q) (hk : 2 ≤ k) : 1 ≤ forwardQuarterCascC q k ∧
    ∀ (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → 0 < h → EdgeExpansionGe G h →
      ∃ T₁ : ℕ, (T₁ : ℝ) ≤ forwardQuarterCascC q k * ((reE G : ℝ) / h * (Real.log n + 1)) ∧
        AFwdLe (iidLawW n q (reW G) T₁) k (1 / 4) := by
  obtain ⟨hC, hmid⟩ := matchedLog_middleK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)
    (zero_le_one' ℝ)
  unfold forwardQuarterCascC
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) 1
  have hs := one_le_exSeedC q
  refine ⟨le_add_of_nonneg_left (mul_nonneg hC.le (by linarith)), ?_⟩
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
    have := mul_le_mul_of_nonneg_left (by linarith only [l2, hΛ] : Real.log n + 1 + Real.log 4 ≤ 3 * (Real.log n + 1))
      (by linarith only [hW1] : 0 ≤ W)
    linarith only [this, hS]
  have b3 : (reE G : ℝ) / c * (Real.log n + Real.log 4) ≤ 2 * S := by
    have := mul_le_mul hW (by linarith only [l2, hΛ] : Real.log n + Real.log 4 ≤ 2 * (Real.log n + 1))
      (by linarith only [l1, hΛ]) (by linarith only [hW1])
    linarith only [this, hS]
  have b4 := b1.trans (mul_le_mul_of_nonneg_left b2 (by linarith only [hs] : 0 ≤ exSeedC q))
  have hT : C * ((reT2 n q (reE G) h (1 / 4) : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / (1 / 4 : ℝ)))) ≤
      C * (3 * exSeedC q + 2) * S := by
    rw [me_log_quarter, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [b3, b4]) hC.le
  refine ⟨⌈C * (3 * exSeedC q + 2) * S⌉₊, ?_, ?_⟩
  · refine (ma_ceil_le le_rfl (by positivity)).trans ?_
    linarith only [hS1]
  · exact hmid n c (1 / 4) (1 / 4) G _ ⌈C * (3 * exSeedC q + 2) * S⌉₊ hn (by norm_num) le_rfl (by norm_num) le_rfl
      (by rw [one_mul]) hconn hc.1 hc1 hcE hseed (hT.trans (Nat.le_ceil _))

/-- The repetition factor of `RandomEdgeStrongTime`, per unit of `log (1/θ)`. -/
theorem strongRepCascC_bound (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    2 * (max 1 ⌈2 * Real.logb 2 ((4 * k + 2) / θ)⌉₊ : ℝ) ≤ strongRepCascC k * Real.log (1 / θ) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hC : (1 : ℝ) ≤ 4 * k + 2 := by linarith only [hk0]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL : Real.log 4 ≤ Real.log (1 / θ) := ma_log_four_le hθ hθ4
  have hlC : 0 ≤ Real.log (4 * (k : ℝ) + 2) := Real.log_nonneg hC
  have e : Real.logb 2 ((4 * k + 2) / θ) = (Real.log (4 * (k : ℝ) + 2) + Real.log (1 / θ)) / Real.log 2 := by
    rw [Real.logb, div_eq_mul_one_div (4 * (k : ℝ) + 2), Real.log_mul (by positivity) (by positivity)]
  set x : ℝ := 2 * Real.logb 2 ((4 * k + 2) / θ) with hx
  have hx0 : 0 ≤ x := by
    rw [hx, e]
    exact mul_nonneg zero_le_two (div_nonneg (by linarith only [hlC, hL, hl4]) hl2.le)
  have h1 : ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hx0]) (Nat.ceil_lt_add_one hx0).le
  rw [Nat.cast_max, Nat.cast_one] at h1
  have h2 : 1 ≤ Real.log (1 / θ) / Real.log 4 := by rwa [one_le_div hl4]
  have h3 := le_mul_of_one_le_right
    (show 0 ≤ 4 * Real.log (4 * (k : ℝ) + 2) / Real.log 2 + 2 by positivity) h2
  have e2 : strongRepCascC k * Real.log (1 / θ) = 4 / Real.log 2 * Real.log (1 / θ) +
      (4 * Real.log (4 * (k : ℝ) + 2) / Real.log 2 + 2) * (Real.log (1 / θ) / Real.log 4) := by
    unfold strongRepCascC
    ring
  have e3 : 2 * (x + 1) = 4 / Real.log 2 * Real.log (1 / θ) +
      (4 * Real.log (4 * (k : ℝ) + 2) / Real.log 2 + 2) := by
    rw [hx, e]
    ring
  rw [e2]
  linarith only [h1, h3, e3]

theorem strongRepCascC_pos (k : ℕ) : 0 < strongRepCascC k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlC : 0 ≤ Real.log (4 * (k : ℝ) + 2) := Real.log_nonneg (by linarith only [hk0])
  unfold strongRepCascC
  positivity

/-- **Matched reduction on expanders from parallel 2-error `1/4`.** If `T₂` gates have parallel error at most `1/4` in
every sector `p + p' ≤ 2`, then `T ≥ matchedExpanderCascC q k A · log (1/θ) · T₂` gates have strong `k`-error at most
`θ`. -/
theorem matchedExpander_of_aFwdLe (q k : ℕ) (A : ℝ) (hq : 2 ≤ q) (hk : 2 ≤ k) (hA0 : 0 < A) (n d : ℕ) (h θ : ℝ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ) (hn : 2 ≤ n) (hh : 0 < h) (hdeg : MaxDegLe G d)
    (hexp : EdgeExpansionGe G h) (hdA : (d : ℝ) ≤ A * h) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 (1 / 4))
    (hT : matchedExpanderCascC q k A * Real.log (1 / θ) * T₂ ≤ T) : SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨hK1, hmid⟩ := forward_quarter_casc hq hk
  unfold matchedExpanderCascC at hT
  set K := forwardQuarterCascC q k
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hconn := me_connected hn hh hexp
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hR := strongRepCascC_pos k
  have hL : 0 < Real.log (1 / θ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 4)).trans_le (ma_log_four_le hθ hθ4)
  rcases hn.eq_or_lt with rfl | hn3
  · have h1 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by norm_num) (hA2 2 0 (by omega))
    have hT20 : (0 : ℝ) < T₂ := one_pos.trans_le h1
    have h5 : (0 : ℝ) < T := lt_of_lt_of_le
      (mul_pos (mul_pos (mul_pos hR (mul_pos (mul_pos (by norm_num) hA0) hK0)) hL) hT20) hT
    have h6 : 0 < T := by exact_mod_cast h5
    exact ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0 (mc_two_sites hw0 hw1 hθ.le (by omega)).isStrongDesign
  · have hd : 0 < d := by
      have hx : ({⟨0, by omega⟩} : Finset (Fin n)).card = 1 := Finset.card_singleton _
      have h1 := hexp {⟨0, by omega⟩} (by omega) (by omega)
      rw [hx, Nat.cast_one, mul_one] at h1
      have h2 : 0 < (SetChain.bd G {⟨0, by omega⟩}).card := by exact_mod_cast hh.trans_le h1
      obtain ⟨p, hp⟩ := Finset.card_pos.1 h2
      refine lt_of_lt_of_le (Finset.card_pos.2 ⟨p.2, ?_⟩) (hdeg p.1)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (SetChain.mem_bd.1 hp).2.2⟩
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    obtain ⟨T₁, hT1, hF⟩ := hmid n h G hn hh hexp
    have hlow := me_lower hq hn3 hconn hd hdeg hA2
    have hΛ := ma_log_n_nonneg n
    have h1 : (reE G : ℝ) / h ≤ A * (reE G / d) := by
      rw [mul_div_assoc', div_le_div_iff₀ hh hd0]
      have := mul_le_mul_of_nonneg_left hdA hE0.le
      linarith only [this]
    have h2 : (reE G : ℝ) / h * (Real.log n + 1) ≤ A * (202 * T₂) := by
      refine (mul_le_mul_of_nonneg_right h1 (by linarith only [hΛ])).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlow hA0.le
    have hM : (T₁ : ℝ) ≤ 202 * A * K * T₂ :=
      calc (T₁ : ℝ) ≤ K * (A * (202 * T₂)) := hT1.trans (mul_le_mul_of_nonneg_left h2 hK0.le)
        _ = _ := by ring
    have c1 := mul_le_mul (strongRepCascC_bound hθ hθ4 k) hM (Nat.cast_nonneg _) (mul_pos hR hL).le
    have c2 : 2 * (max 1 ⌈2 * Real.logb 2 ((4 * k + 2) / θ)⌉₊ : ℝ) * T₁ ≤ T := by
      refine c1.trans (le_trans (le_of_eq ?_) hT)
      ring
    rw [mul_assoc] at c2
    have c3 : 2 * (max 1 ⌈2 * Real.logb 2 ((4 * k + 2) / θ)⌉₊ * T₁) ≤ T := by exact_mod_cast c2
    have h1T₁ : 1 ≤ T₁ := one_le_of_parErrLe hq hn hw0 hw1 (by norm_num) (hF 2 0 (by omega))
    have c4 : 1 ≤ max 1 ⌈2 * Real.logb 2 ((4 * k + 2) / θ)⌉₊ * T₁ := Nat.mul_pos (lt_max_of_lt_left one_pos) h1T₁
    exact ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0
      (randomEdgeStrongTime n q k (reW G) hw0 hw1 T₁ T θ hθ (by omega) hF c3).isStrongDesign

/-- **Matched reduction for all-to-all random circuits from parallel 2-error `1/4`.** -/
theorem matchedAllToAll_of_aFwdLe (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (n : ℕ) (θ : ℝ) (T₂ T : ℕ) (hn : 2 ≤ n)
    (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hS : AFwdLe (iidLaw n q T₂) 2 (1 / 4))
    (hT : matchedExpanderCascC q k 2 * Real.log (1 / θ) * T₂ ≤ T) : SErrLe (iidLaw n q T) k θ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← iidLawW_reW_top hn] at hS ⊢
  exact matchedExpander_of_aFwdLe q k 2 hq hk two_pos n (n - 1) (n / 2) θ ⊤ T₂ T hn (by positivity)
    (me_maxDeg_top n) (me_expansion_top n) (me_top_ratio hn) hθ hθ4 hS hT

/-- **Matched reduction from accuracy `1/4` on expanders, through the cascade.** -/
theorem randomEdgeMatchedExpanderExConstCasc : RandomEdgeMatchedExpanderExConstCasc := by
  intro q k A hq hk hA0 n d h θ G _ T₂ T hn hh hdeg hexp hdA hθ hθ4 hS hT
  exact (ApproxDesign.isStrongDesign_reW_iff hn (me_connected hn hh hexp) T k θ).2
    (matchedExpander_of_aFwdLe q k A hq hk hA0 n d h θ G T₂ T hn hh hdeg hexp hdA hθ hθ4
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT)

/-- **Matched reduction from accuracy `1/4` for all-to-all random circuits, through the cascade.** -/
theorem randomEdgeMatchedAllToAllExConstCasc : RandomEdgeMatchedAllToAllExConstCasc := by
  intro q k hq hk n θ T₂ T hn hθ hθ4 hS hT
  exact (ApproxDesign.isStrongDesign_unifW_iff hn T k θ).2
    (matchedAllToAll_of_aFwdLe q k hq hk n θ T₂ T hn hθ hθ4
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (ApproxDesign.unifW_nonneg hn) hS) hT)

end StrongKDesign

end
