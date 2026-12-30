import Misc.Designs.Sharpenings.GridStrongBounds.Statement

/-!
# Strong relative error on the grid: qubits and large local dimension

The statements for large grids follow from the bounds for all sizes by elementary estimates of logarithms.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign (IsBrickOrder)

/-! ## Elementary estimates -/

/-- A large grid has many sites. -/
theorem gridBounds_exists_size {D : ℕ} (hD : 1 ≤ D) (M : ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 2 ≤ L ∧ 3 * D ≤ L + 1 ∧ 1 ≤ (L : ℝ) ^ D ∧ M ≤ (L : ℝ) ^ D := by
  obtain ⟨m, hm⟩ := exists_nat_ge M
  refine ⟨m + 3 * D + 2, fun L hL => ?_⟩
  have h1 : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have h2 : (L : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast h1
  have h3 : (m : ℝ) ≤ L := by exact_mod_cast (show m ≤ L by omega)
  have h4 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  exact ⟨by omega, by omega, h4.trans h2, (hm.trans h3).trans h2⟩

/-- The sufficient depth: `x / c ≤ κ`, and the terms that do not grow are at most `η N`. -/
theorem gridBounds_upper_le {N x c A B κ η : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (h1 : x ≤ κ * c)
    (h2 : A / c + B ≤ η * N) : (N * x + A) / c + B ≤ (κ + η) * N := by
  have h3 : N * x / c ≤ N * κ := by
    rw [div_le_iff₀ hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hN
  have h4 : (κ + η) * N = N * κ + η * N := by ring
  rw [add_div, h4]
  linarith only [h2, h3]

/-- The necessary depth: `x / c ≥ κ`. -/
theorem gridBounds_le_lower {N x c A B κ : ℝ} (hc : 0 < c) (hN : 1 ≤ N) (h1 : κ * c ≤ x) :
    2 * ((N - 1) * κ - A / c) - B ≤ 2 * (((N - 1) * x - A) / c) - B := by
  have h3 : (N - 1) * κ ≤ (N - 1) * x / c := by
    rw [le_div_iff₀ hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by linarith only [hN])
  rw [sub_div]
  linarith only [h3]

theorem gridBounds_mixedGateBound (L D q : ℕ) (C : ℝ) :
    mixedGateBound (L ^ D) q C =
      (((L : ℝ) ^ D - 1) * Real.log ((q : ℝ) ^ 2) - Real.log C) / Real.log ((q : ℝ) ^ 2 + 1) := by
  unfold mixedGateBound
  rw [Nat.cast_pow]

/-- `2 log 2 / log (5/4) ≤ 398/64`. -/
theorem gridBounds_log_two_le : 2 * Real.log 2 ≤ 398 / 64 * Real.log (5 / 4) := by
  have h1 : (2 : ℝ) ^ 64 ≤ (5 / 4) ^ 199 := by norm_num
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h2
  linarith only [h2]

/-- `log 4 / log 5 ≥ 93/108`. -/
theorem gridBounds_log_five_le : 93 / 108 * Real.log 5 ≤ Real.log 4 := by
  have h1 : (5 : ℝ) ^ 93 ≤ 4 ^ 108 := by norm_num
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h2
  linarith only [h2]

/-! ## Qubits -/

theorem gridStrongRelQubits_of_bounds (h : GridStrongRelBounds) : GridStrongRelQubits := by
  intro D σ ε hD hσ hε hε1
  have hc : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hm : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hE : 0 ≤ Real.log (1 + ε) / Real.log 5 := div_nonneg (Real.log_nonneg (by linarith only [hε])) hm.le
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  obtain ⟨L₁, hL₁⟩ := gridBounds_exists_size hD (800 * (Real.log (2 / ε) / Real.log (5 / 4) + 3 * (D : ℝ)))
  obtain ⟨L₂, hL₂⟩ := gridBounds_exists_size hD (1000 * (2 * (Real.log (1 + ε) / Real.log 5) + 2 * (D : ℝ) + 2))
  refine ⟨max L₁ L₂, fun L T hL => ?_⟩
  obtain ⟨hL2, hL3, hN1, hM1⟩ := hL₁ L ((le_max_left _ _).trans hL)
  obtain ⟨-, -, -, hM2⟩ := hL₂ L ((le_max_right _ _).trans hL)
  have hb := h 2 D L σ le_rfl hD hL2 hσ
  have e2 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
  constructor
  · intro hT
    refine hb.2 hL3 T ε hε hε1 ?_
    have h1 := gridBounds_upper_le (N := (L : ℝ) ^ D) (A := Real.log (2 / ε)) (B := 3 * (D : ℝ)) (η := 1 / 800) hc
      (by linarith only [hN1]) gridBounds_log_two_le (by linarith only [hM1])
    rw [e2, show ((2 : ℝ) ^ 2 + 1) / (2 * 2) = 5 / 4 by norm_num,
      show 2 * (L : ℝ) ^ D * Real.log 2 = (L : ℝ) ^ D * (2 * Real.log 2) by ring]
    linarith only [h1, hT, hN1]
  · intro hT k hk hdes
    have h1 := hb.1 T k ε hk hε hdes
    rw [gridBounds_mixedGateBound, e2, show (2 : ℝ) ^ 2 = 4 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num] at h1
    have h2 := gridBounds_le_lower (A := Real.log (1 + ε)) (B := 2 * (D : ℝ)) hm hN1 gridBounds_log_five_le
    linarith only [h1, h2, hT, hM2, hN1, hE, hD0]

/-! ## Large local dimension -/

/-- The four estimates of logarithms, for `log q ≥ r + 2` with `r = 4 / δ`. -/
theorem gridBounds_large_q {q : ℕ} (hq : 2 ≤ q) {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hrδ : r * δ = 4)
    (hℓ : r + 2 ≤ Real.log q) :
    1 ≤ Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ∧
      2 * Real.log q ≤ (2 + δ / 2) * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ∧
      1 ≤ Real.log ((q : ℝ) ^ 2 + 1) ∧
      (1 - δ / 4) * Real.log ((q : ℝ) ^ 2 + 1) ≤ Real.log ((q : ℝ) ^ 2) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hqq : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hq0 2
  have hqq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hq2])
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hsq : Real.log ((q : ℝ) ^ 2) = 2 * Real.log q := by rw [Real.log_pow, Nat.cast_ofNat]
  have hδℓ : 4 + 2 * δ ≤ δ * Real.log q := by
    have h1 := mul_le_mul_of_nonneg_left hℓ hδ.le
    have h2 : δ * (r + 2) = r * δ + 2 * δ := by ring
    rw [h2, hrδ] at h1
    exact h1
  have hc : Real.log q - 1 ≤ Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
    have h1 : (q : ℝ) / 2 ≤ ((q : ℝ) ^ 2 + 1) / (2 * q) := by
      rw [le_div_iff₀ (by linarith only [hq0])]
      have h2 : (q : ℝ) / 2 * (2 * q) = (q : ℝ) ^ 2 := by ring
      rw [h2]
      linarith only [hqq]
    have h2 := Real.log_le_log (by linarith only [hq0]) h1
    rw [Real.log_div hq0.ne' two_ne_zero] at h2
    linarith only [h2, hlog2]
  have hc1 : Real.log ((q : ℝ) ^ 2) ≤ Real.log ((q : ℝ) ^ 2 + 1) := Real.log_le_log hqq (by linarith only [hqq])
  have hc2 : Real.log ((q : ℝ) ^ 2 + 1) ≤ 1 + 2 * Real.log q := by
    have h1 : (q : ℝ) ^ 2 + 1 ≤ 2 * (q : ℝ) ^ 2 := by linarith only [hqq1]
    have h2 := Real.log_le_log (by linarith only [hqq]) h1
    rw [Real.log_mul two_ne_zero hqq.ne', hsq] at h2
    linarith only [h2, hlog2]
  refine ⟨by linarith only [hc, hℓ, hr], ?_, by linarith only [hc1, hsq, hℓ, hr], ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 + δ / 2 by linarith only [hδ])
    have h2 : (2 + δ / 2) * (Real.log q - 1) = 2 * Real.log q + δ * Real.log q / 2 - 2 - δ / 2 := by ring
    rw [h2] at h1
    linarith only [h1, hδℓ, hδ]
  · have h1 := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ 1 - δ / 4 by linarith only [hδ1])
    have h2 : (1 - δ / 4) * (1 + 2 * Real.log q) = 1 + 2 * Real.log q - δ / 4 - δ * Real.log q / 2 := by ring
    rw [h2] at h1
    rw [hsq]
    linarith only [h1, hδℓ, hδ]

/-- The statement for `δ ≤ 1`. -/
theorem gridBounds_largeQ_of_le_one (h : GridStrongRelBounds) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q₀ : ℕ, ∀ (D : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 1 ≤ D → IsBrickOrder D σ → 0 < ε → ε ≤ 1 →
      ∃ L₀ : ℕ, ∀ q L T : ℕ, q₀ ≤ q → L₀ ≤ L →
        ((2 + δ) * (L : ℝ) ^ D ≤ T → ApproxDesign.IsStrongRelativeDesign
          (ApproxDesign.circuitLaw q (StrongDesign.brickwork L D T σ).get) 2 ε) ∧
        ((T : ℝ) ≤ (2 - δ) * (L : ℝ) ^ D → ∀ k : ℕ, 2 ≤ k → ¬ ApproxDesign.IsStrongRelativeDesign
          (ApproxDesign.circuitLaw q (StrongDesign.brickwork L D T σ).get) k ε) := by
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r * δ = 4 :=
    ⟨4 / δ, div_pos (by norm_num) hδ, div_mul_cancel₀ _ hδ.ne'⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.exp (r + 2))
  refine ⟨m + 2, fun D σ ε hD hσ hε hε1 => ?_⟩
  have hA : 0 ≤ Real.log (2 / ε) := Real.log_nonneg ((one_le_div hε).2 (by linarith only [hε1]))
  have hE : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith only [hε])
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  obtain ⟨L₀, hL₀⟩ := gridBounds_exists_size hD
    (r * (Real.log (2 / ε) + 3 * (D : ℝ) + 3 + 2 * Real.log (1 + ε)))
  refine ⟨L₀, fun q L T hq hL => ?_⟩
  obtain ⟨hL2, hL3, hN1, hM⟩ := hL₀ L hL
  have hq2 : 2 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmq : (m : ℝ) ≤ q := by exact_mod_cast (show m ≤ q by omega)
  have hℓ : r + 2 ≤ Real.log q := (Real.le_log_iff_exp_le hq0).2 (hm.trans hmq)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := gridBounds_large_q hq2 hδ hδ1 hr hrδ hℓ
  have hb := h q D L σ hq2 hD hL2 hσ
  have hc0 : 0 < Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by linarith only [hc1]
  have hc0' : 0 < Real.log ((q : ℝ) ^ 2 + 1) := by linarith only [hc3]
  have hAc : Real.log (2 / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ Real.log (2 / ε) := div_le_self hA hc1
  have hEc : Real.log (1 + ε) / Real.log ((q : ℝ) ^ 2 + 1) ≤ Real.log (1 + ε) := div_le_self hE hc3
  -- the terms that do not grow are at most `δ N / 4`
  have hS : Real.log (2 / ε) + 3 * (D : ℝ) + 3 + 2 * Real.log (1 + ε) ≤ δ / 4 * (L : ℝ) ^ D := by
    have h1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ δ / 4 by linarith only [hδ])
    have h2 : ∀ S : ℝ, δ / 4 * (r * S) = S := fun S => by
      have h3 : δ / 4 * (r * S) = r * δ / 4 * S := by ring
      rw [h3, hrδ]
      ring
    rwa [h2] at h1
  have hδN : 0 ≤ δ * (L : ℝ) ^ D := mul_nonneg hδ.le (by linarith only [hN1])
  constructor
  · intro hT
    refine hb.2 hL3 T ε hε hε1 ?_
    have h1 := gridBounds_upper_le (N := (L : ℝ) ^ D) (A := Real.log (2 / ε)) (B := 3 * (D : ℝ)) (η := δ / 2) hc0
      (by linarith only [hN1]) hc2 (by linarith only [hAc, hS, hδN, hE])
    have h2 : (2 + δ / 2 + δ / 2) * (L : ℝ) ^ D = (2 + δ) * (L : ℝ) ^ D := by ring
    rw [show 2 * (L : ℝ) ^ D * Real.log q = (L : ℝ) ^ D * (2 * Real.log q) by ring]
    exact (h1.trans_eq h2).trans hT
  · intro hT k hk hdes
    have h1 := hb.1 T k ε hk hε hdes
    rw [gridBounds_mixedGateBound] at h1
    have h2 := gridBounds_le_lower (A := Real.log (1 + ε)) (B := 2 * (D : ℝ)) hc0' hN1 hc4
    have h3 : ((L : ℝ) ^ D - 1) * (1 - δ / 4) = (L : ℝ) ^ D - δ * (L : ℝ) ^ D / 4 - 1 + δ / 4 := by ring
    have h4 : (2 - δ) * (L : ℝ) ^ D = 2 * (L : ℝ) ^ D - δ * (L : ℝ) ^ D := by ring
    have h5 : δ / 4 * (L : ℝ) ^ D = δ * (L : ℝ) ^ D / 4 := by ring
    rw [h3] at h2
    rw [h4] at hT
    rw [h5] at hS
    linarith only [h1, h2, hT, hS, hEc, hA, hE, hD0, hδ, hδN]

theorem gridStrongRelLargeQ_of_bounds (h : GridStrongRelBounds) : GridStrongRelLargeQ := by
  intro δ hδ
  have h1 : min δ 1 ≤ δ := min_le_left δ 1
  obtain ⟨q₀, hq₀⟩ := gridBounds_largeQ_of_le_one h (lt_min hδ one_pos) (min_le_right δ 1)
  refine ⟨q₀, fun D σ ε hD hσ hε hε1 => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hq₀ D σ ε hD hσ hε hε1
  refine ⟨L₀, fun q L T hq hL => ?_⟩
  obtain ⟨h2, h3⟩ := hL₀ q L T hq hL
  have hN : (0 : ℝ) ≤ (L : ℝ) ^ D := pow_nonneg (Nat.cast_nonneg L) D
  have h4 : min δ 1 * (L : ℝ) ^ D ≤ δ * (L : ℝ) ^ D := mul_le_mul_of_nonneg_right h1 hN
  constructor
  · intro hT
    refine h2 ?_
    rw [add_mul] at hT ⊢
    linarith only [hT, h4]
  · intro hT
    refine h3 ?_
    rw [sub_mul] at hT ⊢
    linarith only [hT, h4]

end StrongKDesign

end
