import Architectures.RandomEdges.MatchedExpanderStatement
import Architectures.RandomEdges.Depth
import StrongKDesign.RandomEdge.Matched.CouponLower

/-!
# Matched strong additive reduction on expanders: proofs

Proofs of the two propositions of `Architectures/RandomEdges/MatchedExpanderStatement.lean`.

## Main results

* `me_lower`: a strong 2-error at most `1/4` needs `(E/d) (log n + 1) ≤ 202 T₂` at maximum degree at most `d`.
* `me_assemble`: a forward `k`-error `1/4` after `M T₂` gates gives strong `k`-error `θ` after `O(M log (1/θ)) T₂` gates.
* **`randomEdgeMatchedExpanderEx : RandomEdgeMatchedExpanderEx`** and `randomEdgeMatchedAllToAllEx`.

## Proof

`exists_forward_quarter` gives forward `k`-error `1/4` after `O((E/h) (log n + 1))` gates. For `d ≤ A h` the lower bound
`me_lower` makes this count `O(A T₂)`, and repetition reaches the accuracy `θ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d : ℕ} {Δ θ h A : ℝ}

/-! ## The lower bound -/

/-- **Lower bound at `k = 2`, accuracy `1/4`**, on at least three sites: `(E/d) (log n + 1) ≤ 202 T₂`. -/
theorem me_lower {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected)
    (hd : 0 < d) (hdeg : MaxDegLe G d) {T₂ : ℕ} (h2 : AFwdLe (iidLawW n q (reW G) T₂) 2 (1 / 4)) :
    (reE G : ℝ) / d * (Real.log n + 1) ≤ 202 * T₂ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdeg' : ∀ v, G.degree v ≤ d := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := Coupon.couponLower_maxDeg hq le_rfl (h2 1 0 (by norm_num)) hdeg
  have h3 := mc_lower hq hn hconn hdeg' le_rfl h2
  rw [me_log_quarter] at h3
  have hE : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ G.diam := Nat.cast_nonneg _
  have h4 : (reE G : ℝ) / d * (13 / 10) ≤ 36 * T₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd0]
    have : (reE G : ℝ) * (13 / 10) ≤ reE G * (G.diam + Real.log 4) :=
      mul_le_mul_of_nonneg_left (by linarith [ma_log_four.1]) hE
    linarith
  have e : (reE G : ℝ) / (8 * d) = (reE G : ℝ) / d / 8 := by
    field_simp
  rw [e] at h1
  linarith

/-! ## Assembly -/

theorem me_maEps1_reps (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hk : 3 ≤ k) :
    (maReps (1 / 4) (maEps1 θ k) : ℝ) ≤ 15 * 2 ^ (k - 1) * Real.log (1 / θ) := by
  obtain ⟨l1, -⟩ := ma_log_four
  have hL := ma_log_four_le hθ hθ4
  have hb := log_maEps1_le hθ hθ4 hk
  have h2 : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  have h3 : 1 ≤ 2 ^ (k - 1) * Real.log (1 / θ) := one_le_mul_of_one_le_of_one_le h2 (by linarith)
  have h := maReps_le (θ := 1 / 4) (by norm_num) le_rfl (by linarith) hb
  rw [me_log_quarter] at h
  have h4 : 2 * (5 * 2 ^ (k - 1) * Real.log (1 / θ)) / Real.log 4 ≤ 2 * (5 * 2 ^ (k - 1) * Real.log (1 / θ)) :=
    div_le_self (by linarith) (by linarith)
  linarith

/-- The assembly from a forward `k`-error `1/4` after `T₁ ≤ M T₂` gates and a strong 2-error `1/4` after `T₂`. -/
theorem me_assemble {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hk : 3 ≤ k) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) {T₁ T₂ T : ℕ} {M : ℝ} (hA : AFwdLe (iidLawW n q w T₁) k (1 / 4))
    (hA2 : AFwdLe (iidLawW n q w T₂) 2 (1 / 4)) (hM : (T₁ : ℝ) ≤ M * T₂)
    (hT : (((k : ℝ) - 1) * (15 * 2 ^ k) + ((k : ℝ) - 2) * (3 * maK k * M)) * Real.log (1 / θ) * T₂ ≤ T) :
    SErrLe (iidLawW n q w T) k θ := by
  have hk0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have hk1 : kTheta 136 θ k ≤ 1 / 4 := (kTheta_le_self hθ hθ4 k).trans hθ4
  obtain ⟨TM, hTM, hAM⟩ := mc_amplify hw0 hw1 (by norm_num) le_rfl hk0 hk1 hA
  have he0 := maEps1_pos hθ hθ4 k
  have he1 : maEps1 θ k < 1 := maEps1_lt_one hθ hθ4 k
  have h2 : AFwdLe (iidLawW n q w (maReps (1 / 4) (maEps1 θ k) * T₂)) 2 (maEps1 θ k) := fun p p' hp =>
    parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA2 p p' hp)
      (one_le_maReps (by norm_num) le_rfl he0 he1) le_rfl) (maReps_spec (by norm_num) le_rfl he0 le_rfl)
  obtain ⟨l1, -⟩ := ma_log_four
  have hL := ma_log_four_le hθ hθ4
  have hL0 : 0 < Real.log (1 / θ) := by linarith
  have hT0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith)
    (TL := 2 * (maReps (1 / 4) (maEps1 θ k) * T₂)) (TM := TM) (fun m hm => ?_) (fun m hm => ?_) ?_
  · exact sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_mono_k h2 (by omega)) h2 (by omega))
      (maEps1_level hθ hθ4 k)
  · exact aFwdLe_iidLawW_of_le hw0 hw1 hAM (by omega)
  · have c1 : ((2 * (maReps (1 / 4) (maEps1 θ k) * T₂) : ℕ) : ℝ) ≤ 15 * 2 ^ k * (Real.log (1 / θ) * T₂) := by
      have e2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have := mul_le_mul_of_nonneg_right (me_maEps1_reps hθ hθ4 hk) hT0
      rw [e2]
      push_cast
      linarith
    have c2 : (TM : ℝ) ≤ 3 * maK k * M * (Real.log (1 / θ) * T₂) := by
      have hK := maK_ge_one k
      have a1 : Real.log (1 / kTheta 136 θ k) / Real.log (1 / (1 / 4 : ℝ)) ≤ maK k * Real.log (1 / θ) := by
        rw [me_log_quarter]
        refine (div_le_self ?_ (by linarith)).trans (log_kTheta_le hθ hθ4 k)
        linarith [le_log_kTheta hθ hθ4 k]
      calc (TM : ℝ) ≤ _ := hTM
        _ ≤ 3 * (maK k * Real.log (1 / θ)) * T₁ :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ ≤ 3 * (maK k * Real.log (1 / θ)) * (M * T₂) := mul_le_mul_of_nonneg_left hM (by positivity)
        _ = _ := by ring
    have c3 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ (k : ℝ) - 1)
    have c4 := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ (k : ℝ) - 2)
    have c5 : (((k - 1) * (2 * (maReps (1 / 4) (maEps1 θ k) * T₂)) + (k - 2) * TM : ℕ) : ℝ) ≤ T := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul (k - 2), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      refine le_trans ?_ hT
      push_cast at c3 ⊢
      linarith
    exact_mod_cast c5

/-! ## The reduction -/

theorem one_le_matchedExpanderC (hq : 2 ≤ q) (hk : 3 ≤ k) {A : ℝ} (hA0 : 0 < A) : 1 ≤ matchedExpanderC q k A := by
  have hK1 := (forward_quarter hq (by omega : 2 ≤ k)).1
  unfold matchedExpanderC
  set K := forwardQuarterC q k
  have hK := maK_ge_one k
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hF1 : 1 ≤ ((k : ℝ) - 1) * (15 * 2 ^ k) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hF2 : 0 ≤ ((k : ℝ) - 2) * (3 * maK k * (202 * A * K)) := by
    have : 0 ≤ (k : ℝ) - 2 := by linarith
    positivity
  linarith

/-- **Matched reduction from accuracy `1/4` on expanders, explicit constant.** -/
theorem randomEdgeMatchedExpanderExConst : RandomEdgeMatchedExpanderExConst := by
  intro q k A hq hk hA0 n d h θ G _ T₂ T hn hh hdeg hexp hdA hθ hθ4 hS hT
  have hC1 := one_le_matchedExpanderC hq hk hA0
  obtain ⟨hK1, hmid⟩ := forward_quarter hq (by omega : 2 ≤ k)
  unfold matchedExpanderC at hC1 hT
  set K := forwardQuarterC q k
  have hconn := me_connected hn hh hexp
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 (1 / 4) := aFwdLe_iidLawW_of_sErrLe (by omega) hS
  have hd : 0 < d := by
    have hx : ({⟨0, by omega⟩} : Finset (Fin n)).card = 1 := Finset.card_singleton _
    have h1 := hexp {⟨0, by omega⟩} (by omega) (by omega)
    rw [hx, Nat.cast_one, mul_one] at h1
    have h2 : 0 < (SetChain.bd G {⟨0, by omega⟩}).card := by exact_mod_cast hh.trans_le h1
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h2
    refine lt_of_lt_of_le (Finset.card_pos.2 ⟨p.2, ?_⟩) (hdeg p.1)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (SetChain.mem_bd.1 hp).2.2⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  rcases hn.eq_or_lt with rfl | hn3
  · have h1 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by norm_num) (hA2 2 0 (by omega))
    have h5 := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hL) h1).trans hT
    exact mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h5)
  · obtain ⟨T₁, hT1, hF⟩ := hmid n h G hn hh hexp
    refine me_assemble hw0 hw1 hk hθ hθ4 hF hA2 (hT1.trans ?_) hT
    have hlow := me_lower hq hn3 hconn hd hdeg hA2
    have hΛ := ma_log_n_nonneg n
    have h1 : (reE G : ℝ) / h ≤ A * (reE G / d) := by
      rw [mul_div_assoc', div_le_div_iff₀ hh hd0]
      have := mul_le_mul_of_nonneg_left hdA hE0.le
      linarith
    have h2 : (reE G : ℝ) / h * (Real.log n + 1) ≤ A * (202 * T₂) := by
      refine (mul_le_mul_of_nonneg_right h1 (by linarith)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlow hA0.le
    calc _ ≤ K * (A * (202 * T₂)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring

/-- **Matched reduction from accuracy `1/4` on expanders.** -/
theorem randomEdgeMatchedExpanderEx : RandomEdgeMatchedExpanderEx := fun q k A hq hk hA0 =>
  ⟨matchedExpanderC q k A, one_pos.trans_le (one_le_matchedExpanderC hq hk hA0),
    randomEdgeMatchedExpanderExConst q k A hq hk hA0⟩

/-- **Matched reduction from accuracy `1/4` for all-to-all random circuits, explicit constant.** -/
theorem randomEdgeMatchedAllToAllExConst : RandomEdgeMatchedAllToAllExConst := by
  intro q k hq hk n θ T₂ T hn hθ hθ4 hS hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← iidLawW_reW_top hn] at hS ⊢
  exact randomEdgeMatchedExpanderExConst q k 2 hq hk two_pos n (n - 1) (n / 2) θ ⊤ T₂ T hn (by positivity)
    (me_maxDeg_top n) (me_expansion_top n) (me_top_ratio hn) hθ hθ4 hS hT

/-- **Matched reduction from accuracy `1/4` for all-to-all random circuits.** -/
theorem randomEdgeMatchedAllToAllEx : RandomEdgeMatchedAllToAllEx := fun q k hq hk =>
  ⟨matchedExpanderC q k 2, one_pos.trans_le (one_le_matchedExpanderC hq hk two_pos),
    randomEdgeMatchedAllToAllExConst q k hq hk⟩

end StrongKDesign

end
