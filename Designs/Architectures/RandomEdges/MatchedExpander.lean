import Architectures.RandomEdges.DepthStatement
import Architectures.RandomEdges.Depth
import StrongKDesign.RandomEdge.Matched.CouponLower

/-!
# Matched strong additive reduction on expanders: the lower bound and the assembly

`G` has `E` edges and maximum degree at most `d`. The lower bound turns a gate count `O((E/d) (log n + 1))` into a
multiple of the strong 2-design time `T₂` at accuracy `1/4`.

## Main results

* `me_lower`: a parallel error at most `1/4` in every sector `p + p' ≤ 2` after `T₂` gates needs
  `(E/d) (log n + 1) ≤ 202 T₂` on at least three sites. It is the lower bound used in
  `Architectures/RandomEdges/MatchedExpanderCascProof.lean`.
* `me_assemble`: a forward `k`-error `1/4` after `M T₂` gates gives strong `k`-error `θ` after `O(M log (1/θ)) T₂`
  gates, by repetition and the accuracy ladder from `2` to `k`.

`RandomEdgeMatchedExpanderEx` and `RandomEdgeMatchedAllToAllEx`, the versions with existential constants, are stated in
`Misc/Architectures/RandomEdges/MatchedExpanderStatement.lean` and proved in
`Misc/Architectures/RandomEdges/MatchedExpander.lean`.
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

end StrongKDesign

end
