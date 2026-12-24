import StrongKDesign.RandomEdge.MatchedLog.Main
import StrongKDesign.RandomEdge.MatchedLog.CascStatement

/-!
# The matched middle for random edges at a general target accuracy

`matchedLog_middle` (`StrongKDesign/RandomEdge/MatchedLog/Main.lean`) runs the middle blocks at the accuracy
`kTheta 136 θ k` of the ladder. Here the target accuracy is any `τ ≤ θ` with `log (1/τ) ≤ K log (1/θ)`; the constant
is `mlMidCK q k Δ K` (`StrongKDesign/RandomEdge/MatchedLog/CascStatement.lean`), which is `mlMidC q k Δ` at
`K = maK k`. The proof is that of `matchedLog_middle` with the block accuracy `mlDelAt τ k` in place of `mlDel θ k`.

## Main results

* `mlM_eq_mlMK`, `mlAM_eq_mlAMK`, `mlMidC_eq_mlMidCK`: the old constants are the new ones at `K = maK k` (`rfl`).
* `mlDelAt`, `mlDelAt_spec`, `log_mlDelAt_le`: the block accuracy `δ` with `36 (3 δ)^(1/2^(k/2)) = τ`, and
  `log (1/δ) ≤ mlMK k K · log (1/θ)`.
* **`matchedLog_middleK`**: `T ≥ mlMidCK q k Δ K · (T₂ + (E/c) (log n + log (1/θ)))` gates have parallel error at most
  `τ` in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`-error at most `θ ≤ 1/4`, for every `0 < τ ≤ θ` with
  `log (1/τ) ≤ K log (1/θ)` and `K ≥ 0`. The constant is positive.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ τ K : ℝ}

/-! ## The old constants -/

theorem mlM_eq_mlMK (k : ℕ) : mlM k = mlMK k (maK k) := rfl

theorem mlAM_eq_mlAMK (q k : ℕ) (Δ : ℝ) : mlAM q k Δ = mlAMK q k Δ (maK k) := rfl

theorem mlMidC_eq_mlMidCK (q k : ℕ) (Δ : ℝ) : mlMidC q k Δ = mlMidCK q k Δ (maK k) := rfl

/-! ## The accuracy of the blocks -/

/-- The accuracy of the blocks for the target `τ`: `36 (3 δ)^(1/2^(k/2)) = τ`. -/
def mlDelAt (τ : ℝ) (k : ℕ) : ℝ := (τ / 36) ^ 2 ^ midJ k / 3

theorem mlMK_ge_one (k : ℕ) (hK : 0 ≤ K) : 1 ≤ mlMK k K := by
  have h : 0 ≤ (2 : ℝ) ^ midJ k * (4 + K) := by positivity
  unfold mlMK
  linarith

theorem mlDelAt_pos (hτ : 0 < τ) (k : ℕ) : 0 < mlDelAt τ k := by
  unfold mlDelAt
  positivity

theorem three_mlDelAt (τ : ℝ) (k : ℕ) : 3 * mlDelAt τ k = (τ / 36) ^ 2 ^ midJ k := by
  unfold mlDelAt
  ring

theorem mlDelAt_le (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (k : ℕ) : mlDelAt τ k ≤ 1 / 12 := by
  have h2 : (τ / 36) ^ 2 ^ midJ k ≤ τ / 36 :=
    pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  unfold mlDelAt
  linarith

theorem mlDelAt_spec (hτ : 0 < τ) (k : ℕ) :
    36 * (3 * mlDelAt τ k) ^ ((1 / 2 : ℝ) ^ midJ k) = τ := by
  have h1 : 0 ≤ τ / 36 := by positivity
  have e : ((2 ^ midJ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ midJ k = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [three_mlDelAt, ← Real.rpow_natCast, ← Real.rpow_mul h1, e, Real.rpow_one]
  ring

theorem one_le_log_mlDelAt (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (k : ℕ) : 1 ≤ Real.log (1 / mlDelAt τ k) := by
  have h := ma_log_four_le (mlDelAt_pos hτ k) ((mlDelAt_le hτ hτ4 k).trans (by norm_num))
  linarith [ma_log_four.1]

theorem log_mlDelAt_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hτ : 0 < τ) (hτK : Real.log (1 / τ) ≤ K * Real.log (1 / θ))
    (k : ℕ) : Real.log (1 / mlDelAt τ k) ≤ mlMK k K * Real.log (1 / θ) := by
  have h2 := ma_log_136_le hθ hθ4
  have h3 := ma_log_four_le hθ hθ4
  have h4 : Real.log 36 ≤ Real.log 136 := Real.log_le_log (by norm_num) (by norm_num)
  have h5 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have e : Real.log (1 / mlDelAt τ k) = 2 ^ midJ k * (Real.log 36 + Real.log (1 / τ)) + Real.log 3 := by
    unfold mlDelAt
    rw [one_div, Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_div hτ.ne' (by norm_num), one_div, Real.log_inv]
    push_cast
    ring
  have h6 : Real.log 36 + Real.log (1 / τ) ≤ (4 + K) * Real.log (1 / θ) := by
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 ^ midJ k)
  rw [e]
  unfold mlMK
  linarith

/-! ## The middle -/

/-- **The middle at a general target accuracy.** `T ≥ mlMidCK q k Δ K · (T₂ + (E/c) (log n + log (1/θ)))` gates have
parallel error at most `τ` in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`-error at most `θ ≤ 1/4`, for every
`0 < τ ≤ θ` with `log (1/τ) ≤ K log (1/θ)`. The constant is positive. -/
theorem matchedLog_middleK (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {K : ℝ} (hK : 0 ≤ K) :
    0 < mlMidCK q k Δ K ∧ ∀ (n c : ℕ) (θ τ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → 0 < τ → τ ≤ θ → Real.log (1 / τ) ≤ K * Real.log (1 / θ) →
      G.Connected → G.IsEdgeConnected c → 1 ≤ c → c ≤ reE G →
      ParErrLe (iidLawW n q (reW G) T₂) 1 1 θ →
      mlMidCK q k Δ K * ((T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ))) ≤ T →
      AFwdLe (iidLawW n q (reW G) T) k τ := by
  obtain ⟨hκ0, hκ1, hflat⟩ := flat_state q k hq hk
  have hC₀ : (1 : ℝ) ≤ 9 := by norm_num
  obtain ⟨hA, hcount⟩ := ml_count hq hk hΔ hκ0 hκ1 hC₀
  set κ := mlKap q k with hκ
  set A := mlA q k Δ κ 9 with hAdef
  set m := mlExp k with hm
  have hm0 : m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hM1 := mlMK_ge_one k hK
  -- the seed accuracy `c₁ δ^m`
  set c₁ : ℝ := (1 / 64) ^ m with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ ≤ 1 / 2 := (pow_le_of_le_one (by norm_num) (by norm_num) hm0).trans (by norm_num)
  have hc₁l : Real.log (1 / c₁) = m * Real.log 64 := by
    rw [hc₁, _root_.one_div_pow, one_div_one_div, Real.log_pow]
  clear_value c₁
  have hlc : 0 ≤ Real.log (1 / c₁) := Real.log_nonneg (by rw [le_div_iff₀ hc₁0]; linarith)
  set M := mlMK k K
  set M₂ : ℝ := Real.log (1 / c₁) + m * M with hM₂
  have hM₂0 : 0 ≤ M₂ := by positivity
  have hAM : 1 ≤ A * M := one_le_mul_of_one_le_of_one_le hA hM1
  set B : ℝ := 2 * (A * M) * (2 + Real.log (2 * (A * M))) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (2 * (A * M)) := Real.log_nonneg (by linarith)
    positivity
  have hsm := mlSmallC_pos q k hΔ
  set C1 : ℝ := 2 * M₂ + 1 with hC1
  set C2 : ℝ := A * M with hC2
  set C3 : ℝ := midJ k * (4 / Δ ^ 2 * M + 1) with hC3
  set C4 : ℝ := mlSmallC q k Δ * (B + 1) * K with hC4
  have hC10 : 0 < C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  have hC : mlMidCK q k Δ K = C1 + C2 + C3 + C4 := by
    have e : M₂ = m * (Real.log 64 + M) := by rw [hM₂, hc₁l]; ring
    rw [hC1, e]
    rfl
  rw [hC]
  refine ⟨by positivity, ?_⟩
  intro n c θ τ G _ T₂ T hn hθ hθ4 hτ0 hτθ hτK hconn hc hc1 hcE hS hT
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (reE G : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hX : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hΛ := ma_log_n_nonneg n
  have hT₂0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hτ4 : τ ≤ 1 / 4 := hτθ.trans hθ4
  have hδ0 := mlDelAt_pos hτ0 k
  have hδ12 := mlDelAt_le hτ0 hτ4 k
  have hδ1 := one_le_log_mlDelAt hτ0 hτ4 k
  have hδM := log_mlDelAt_le hθ hθ4 hτ0 hτK k
  have hδs := mlDelAt_spec hτ0 k
  set δ := mlDelAt τ k
  set X := Real.log (1 / θ) with hXdef
  set W : ℝ := (reE G : ℝ) / c with hWdef
  have hW0 : 0 ≤ W := by linarith
  have hWX : 1 ≤ W * X := one_le_mul_of_one_le_of_one_le hW hX
  have hWΛ : 0 ≤ W * Real.log n := mul_nonneg hW0 hΛ
  set S : ℝ := W * (Real.log n + X) with hSdef
  have hS1 : 1 ≤ S := by rw [hSdef, mul_add]; linarith
  have hWXS : W * X ≤ S := by rw [hSdef, mul_add]; linarith
  have hUM : Real.log n + Real.log (1 / δ) ≤ M * (Real.log n + X) := by
    have := mul_le_mul_of_nonneg_right hM1 hΛ
    linarith
  obtain ⟨hcL, hcK, hcT⟩ := hcount n (reE G) c δ hn hc1 hcE hδ0 hδ1
  have hT' : (C1 + C2 + C3) * (T₂ + S) + C4 * (T₂ + S) ≤ T := by linarith
  have hTS : 0 ≤ (T₂ : ℝ) + S := by linarith
  by_cases hbig : rsL n q k Δ δ ≤ n ∧ mlK q κ 9 (rsL n q k Δ δ) ≤ n
  · obtain ⟨hL, hK⟩ := hbig
    -- the seed
    have hδp : 0 < δ ^ m := pow_pos hδ0 m
    have hη0 : 0 < c₁ * δ ^ m := mul_pos hc₁0 hδp
    have hη1 : c₁ * δ ^ m < 1 := by
      have h := mul_le_mul hc₁1 (pow_le_one₀ hδ0.le (by linarith) : δ ^ m ≤ 1) hδp.le (by norm_num)
      linarith
    have hηl : Real.log (1 / (c₁ * δ ^ m)) ≤ M₂ * X := by
      have e : Real.log (1 / (c₁ * δ ^ m)) = Real.log (1 / c₁) + m * Real.log (1 / δ) := by
        rw [one_div, Real.log_inv, Real.log_mul hc₁0.ne' hδp.ne', Real.log_pow, one_div, Real.log_inv, one_div,
          Real.log_inv]
        ring
      have h1 := mul_le_mul_of_nonneg_left hδM (Nat.cast_nonneg (α := ℝ) m)
      have h2 : Real.log (1 / c₁) ≤ Real.log (1 / c₁) * X := le_mul_of_one_le_right hlc hX
      rw [e, hM₂]
      linarith
    set R := maReps θ (c₁ * δ ^ m)
    have hR : (R : ℝ) ≤ C1 := by
      have h := maReps_le hθ hθ4 (by positivity) hηl
      have e : 2 * (M₂ * X) / X = 2 * M₂ := by field_simp
      rw [← hXdef, e] at h
      exact h
    have hseed : ParErrLe (iidLawW n q (reW G) (R * T₂)) 1 1 (c₁ * δ ^ m) :=
      parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 hS (one_le_maReps hθ hθ4 hη0 hη1) le_rfl)
        (maReps_spec hθ hθ4 hη0 le_rfl)
    set T₀ := mlT0 q (reE G) c (mlK q κ 9 (rsL n q k Δ δ)) (rsL n q k Δ δ)
    set N₀ := rcN0 n q k (reE G) c Δ δ
    set s := mlS Δ (reE G) c δ
    have hs : (s : ℝ) ≤ 4 / Δ ^ 2 * (W * (M * X)) + 1 := ml_gap_steps_le hΔ hc1 hcE (by positivity) hδM
    have hg0 := mlGap_pos hΔ (reE_pos hn hconn) c
    have hg1 := mlGap_le_one hq (by omega : 1 ≤ k) hΔ hgap hn hconn hc
    have hcnt : R * T₂ + (T₀ + N₀) + midJ k * s ≤ T := by
      have e1 : (R : ℝ) * T₂ ≤ C1 * T₂ := mul_le_mul_of_nonneg_right hR hT₂0
      have e2 : (T₀ : ℝ) + N₀ ≤ C2 * S := by
        refine hcT.trans ?_
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUM hW0) (by linarith : 0 ≤ A)
        calc A * (W * (Real.log n + Real.log (1 / δ))) ≤ A * (W * (M * (Real.log n + X))) := h
          _ = C2 * S := by rw [hC2, hSdef]; ring
      have e3 : (midJ k : ℝ) * s ≤ C3 * S := by
        have h1 : 4 / Δ ^ 2 * (W * (M * X)) + 1 ≤ (4 / Δ ^ 2 * M + 1) * S := by
          have h := mul_le_mul_of_nonneg_left hWXS (by positivity : 0 ≤ 4 / Δ ^ 2 * M)
          linarith
        have h := mul_le_mul_of_nonneg_left (hs.trans h1) (Nat.cast_nonneg (α := ℝ) (midJ k))
        rw [hC3]
        linarith
      have p1 : 0 ≤ C1 * S := by positivity
      have p2 : 0 ≤ C2 * T₂ := by positivity
      have p3 : 0 ≤ C3 * T₂ := by positivity
      have p4 : 0 ≤ C4 * (T₂ + S) := by positivity
      have h : ((R * T₂ + (T₀ + N₀) + midJ k * s : ℕ) : ℝ) ≤ T := by
        push_cast
        linarith
      exact_mod_cast h
    rw [← hδs]
    refine aFwdLe_of_blocks hq hΔ hgap hn hconn hc (by linarith) (by linarith) ?_ ?_
      ((ml_gap_steps hg0 hg1 hδ0).trans (by linarith)) hcnt
    · intro p p' h0 hpk α _ _
      have hsec : SecLeW n q (reW G) p p' (R * T₂ + T₀ + N₀) (midTmin k δ) :=
        secLeW_ordinary_cut hq (by omega) hn hδ0 (by linarith) hΔ hgap hconn hc h0 hpk le_rfl (R * T₂ + T₀)
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
      rw [← add_assoc]
      exact (mapErr_of_secLeW (isProbW_reW hn hconn) hsec α).mono
        ((ml_sqrt_midTmin_le (k := k) hδ0).trans (by linarith))
    · intro r r' hrk α _ _ ρ hρ hQ M' hM' hM1'
      refine ml_qblk hq hk hΔ hgap hn hconn hc hδ0 hκ0 hκ1 hC₀ (by omega) (fun σ hσ hp => ?_) hseed hL hK
        (mlK_spec hq hκ0 hκ1 hC₀ _) (Nat.le_ceil _) (le_max_left _ _) hρ hQ hM' hM1'
      exact hflat (by omega) hδ0 (by linarith) hσ hp
  · -- few sites
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsmall : (n : ℝ) ≤ A * (Real.log n + Real.log (1 / δ)) := by
      by_contra hcon
      push Not at hcon
      exact hbig ⟨by exact_mod_cast (hcL.trans hcon.le), by exact_mod_cast (hcK.trans hcon.le)⟩
    have hnB : (n : ℝ) ≤ B * X := by
      refine ml_le_log_of_le hn0 hAM hX (hsmall.trans ?_)
      calc A * (Real.log n + Real.log (1 / δ)) ≤ A * (M * (Real.log n + X)) :=
            mul_le_mul_of_nonneg_left hUM (by linarith)
        _ = A * M * (Real.log n + X) := by ring
        _ ≤ A * M * (1 + Real.log n + X) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hXτ : X ≤ Real.log (1 / τ) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hτ0 hτθ)
    refine aFwdLe_smallN_of_le hq (by omega) hΔ hgap hn hconn hc hc1 hτ0 (by linarith)
      (hnB.trans (mul_le_mul_of_nonneg_left hXτ hB0)) (le_trans ?_ hT')
    have h1 : W * Real.log (1 / τ) ≤ K * (T₂ + S) := by
      have h2 := mul_le_mul_of_nonneg_left hτK hW0
      have h3 := mul_le_mul_of_nonneg_left (by linarith : W * X ≤ T₂ + S) hK
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ mlSmallC q k Δ * (B + 1))
    have h3 : 0 ≤ (C1 + C2 + C3) * (T₂ + S) := by positivity
    rw [hC4]
    linarith

end StrongKDesign

end
