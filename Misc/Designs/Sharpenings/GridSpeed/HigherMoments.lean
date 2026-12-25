import Designs.Strong.Additive.HigherMoments.Sweeps.Architectures
import Misc.Designs.Sharpenings.GridSpeed.Grid

/-!
# Strong `k`-designs from brickwork on the grid, leading term `2 D L / v`

Proof of `GridSpeedKDesign`: the 2-design depth of `gridSpeedTwoDesign` is the input of `sweepSharpDesignPoly`, which
uses it twice, at an error that is a power of `ε / (2nk)`. This error enters only through its logarithm.

## Main results

* `gridSpeedKDesign`.
-/

open Real

noncomputable section

namespace StrongDesign

open GridSpeed GridDBrick StrongKDesign

/-- **Brickwork on the `D`-dimensional grid, every `k ≥ 2`**: depth `2 D L / v` plus lower-order terms in `L`. -/
theorem gridSpeedKDesign : GridSpeedKDesign := by
  intro q D hq hD
  obtain ⟨C, A, hC, hA, H⟩ := sweepSharpDesignPoly q (4 * D - 2) hq (by omega)
  have : NeZero q := ⟨by omega⟩
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set E : ℝ := 3 * (24 * (1 + A)) ^ (D + 1) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨2 * D * (5 * (1 + A) + (E + 3) + C), by positivity, fun k L T M ε σ S hk hL hε hε1 hσ hS hT => ?_⟩
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  have hn' : (2 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hB := period_isGSweep hL hσ 0
  obtain ⟨-, hl1, -⟩ := log_le_rowA hk hn hε hε1
  rw [Nat.cast_pow] at hl1
  set N : ℝ := (L : ℝ) ^ D with hN
  set l := log (2 * N * k / ε) with hl
  set v := wallSpeed q with hv
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) (three_fifths_le_wallSpeed hq)
  -- the 2-design depth in periods, at error `ε'`
  set F : ℝ → ℝ := fun ε' => 1 / 2 * (L / v + 5 * √(L * log (2 * N / ε')) + 3 * (24 * log (2 * N / ε')) ^ (D + 1))
    with hF
  set ε' := (ε / (2 * N * k)) ^ A with hε'
  have hbase : 0 < ε / (2 * N * k) := by positivity
  have hlog' : log (2 * N / ε') ≤ (1 + A) * l := by
    have h1 : log ε' = -(A * l) := by
      rw [hε', log_rpow hbase, hl, ← inv_div, log_inv]
      ring
    have h2 : log (2 * N) ≤ l := by
      refine log_le_log (by positivity) ?_
      rw [le_div_iff₀ hε]
      have h3 : 2 * N * ε ≤ 2 * N * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
      have h4 : 2 * N * 1 ≤ 2 * N * k := mul_le_mul_of_nonneg_left (by linarith only [hk']) (by positivity)
      exact h3.trans h4
    rw [log_div (by positivity) (rpow_pos_of_pos hbase A).ne', h1]
    linarith only [h2]
  have hlog0 : 0 ≤ log (2 * N / ε') := by
    refine log_nonneg ?_
    have h1 : ε' ≤ 1 := by
      refine rpow_le_one hbase.le ?_ hA.le
      rw [div_le_one (by positivity)]
      nlinarith only [hn', hk', hε1, mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hk')]
    rw [le_div_iff₀ (rpow_pos_of_pos hbase A)]
    linarith only [h1, hn']
  have hF0 : 0 ≤ F ε' := by
    have : 0 ≤ (24 * log (2 * N / ε')) ^ (D + 1) := by positivity
    have : 0 ≤ L / v := by positivity
    simp only [hF]
    positivity
  have hFle : 2 * F ε' ≤ L / v + 5 * (1 + A) * √(L * l) + E * l ^ (D + 1) := by
    have h1 : √(L * log (2 * N / ε')) ≤ (1 + A) * √(L * l) := by
      have h2 : (1 + A) * √(L * l) = √((1 + A) ^ 2 * (L * l)) := by
        rw [sqrt_mul (sq_nonneg (1 + A)), sqrt_sq (by positivity)]
      rw [h2]
      refine sqrt_le_sqrt ?_
      have h3 := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) L)
      have h4 : 0 ≤ A * (1 + A) * (L * l) := by positivity
      linarith only [h3, h4]
    have h5 : (24 * log (2 * N / ε')) ^ (D + 1) ≤ (24 * (1 + A)) ^ (D + 1) * l ^ (D + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hlog']) _
    simp only [hF, hE]
    linarith only [h1, h5]
  set s := T / (2 * D) with hs
  have hTs : (T : ℝ) ≤ 2 * D * (s + 1) := by
    have h1 : T < 2 * D * (s + 1) := Nat.lt_mul_div_succ T (by omega)
    have h2 : (T : ℝ) < ((2 * D * (s + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.le
  refine H k (L ^ D) ε (gateGraph (period L D σ 0)) (fun B => B = period L D σ 0) F s M S hk hn hε hε1 hB.1
    (fun B h => by rw [h]; exact graphSweep_gateGraph hB) ?_ ?_ ?_
  · intro ε'' h0' h1' R M' S' hS' hR
    refine gridSpeedTwoDesign L D q (2 * D * R) M' σ S' ε'' hD hL hq h0' h1' hσ
      ((tiled_const_iff.1 hS').trans (brickwork_eq_replicate hσ R).symm) ?_
    have h2 := mul_le_mul_of_nonneg_left hR (by linarith only [hD'] : (0 : ℝ) ≤ 2 * D)
    push_cast
    simp only [hF] at h2
    linarith only [h2]
  · refine (hasWindows_iff S 1 _).2 (hasWindowsL_one_tiled.2 ⟨[], _,
      (List.range' (2 * D * s) (T - 2 * D * s)).flatMap fun t => brickLayer L D (σ t).1 (σ t).2,
      tiled_const_iff.2 (brickwork_eq_replicate hσ s), ?_⟩)
    have h1 : 2 * D * s ≤ T := Nat.mul_div_le T (2 * D)
    rw [hS, List.nil_append, brickwork, brickwork, ← List.flatMap_append, List.range_eq_range',
      List.range_eq_range']
    conv_lhs => rw [show T = 2 * D * s + (T - 2 * D * s) by omega, ← List.range'_append]
    simp
  · rw [Nat.cast_pow, ← hN, ← hl, ← hε']
    have hceil := (Nat.ceil_lt_add_one hF0).le
    have hl' : 1 ≤ l ^ (D + 1) := one_le_pow₀ hl1
    have h1 : 0 ≤ √(L * l) := sqrt_nonneg _
    have h2 : 0 ≤ k * log (2 * k) * l := by
      have : 0 ≤ log (2 * k) := log_nonneg (by linarith only [hk'])
      positivity
    have h3 : 2 * (D : ℝ) * (L / v + (5 * (1 + A) * √(L * l) + (E + 3) * l ^ (D + 1) + C * (k * log (2 * k) * l))) ≤
        2 * D * (s + 1) := by
      refine le_trans ?_ (hT.trans hTs)
      have h4 : 5 * (1 + A) * √(L * l) + (E + 3) * l ^ (D + 1) + C * (k * log (2 * k) * l) ≤
          (5 * (1 + A) + (E + 3) + C) * (√(L * l) + l ^ (D + 1) + k * log (2 * k) * l) := by
        have a1 : 0 ≤ 5 * (1 + A) * (l ^ (D + 1) + k * log (2 * k) * l) := by positivity
        have a2 : 0 ≤ (E + 3) * (√(L * l) + k * log (2 * k) * l) := by positivity
        have a3 : 0 ≤ C * (√(L * l) + l ^ (D + 1)) := by positivity
        linarith only [a1, a2, a3]
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (D : ℝ) by positivity)
      rw [show 2 * (D : ℝ) * L / v = 2 * D * (L / v) by ring]
      linarith only [h5]
    have h6 := le_of_mul_le_mul_left h3 (by positivity)
    linarith only [h6, hceil, hFle, hl']

end StrongDesign

end
