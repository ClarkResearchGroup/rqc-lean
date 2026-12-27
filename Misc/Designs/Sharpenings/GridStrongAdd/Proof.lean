import Misc.Designs.Sharpenings.GridStrongAdd.Lower
import Misc.Designs.Sharpenings.GridStrongAdd.Upper

/-!
# The sharp depth of strong 2-designs from grid brickwork

* `wallSpeed_div_le`: both speeds are at least `(q² - 1)/(q² + 1) / D`. No new estimate is needed: the depth of
  `gridSpeedTwoDesign` gives a design, and by the lower bound no depth below `L / speed` does.
* `gridStrongAddSharp`: the theorem `GridStrongAddSharp`, from `isStrongDesign_of_depth` and `not_isStrongDesign_of_lt`.
-/

open Real

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (three_fifths_le_wallSpeed)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- The lower-order terms of `gridSpeedTwoDesign` for the side `m^(2(D+1))` and the error `1/2`. -/
private theorem lower_order_le (D : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m →
    5 * √(((m : ℝ) ^ (2 * (D + 1))) * log (2 * ((m : ℝ) ^ (2 * (D + 1))) ^ D / (1 / 2))) +
      3 * (24 * log (2 * ((m : ℝ) ^ (2 * (D + 1))) ^ D / (1 / 2))) ^ (D + 1) ≤ K * (m : ℝ) ^ (D + 2) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 3 + 2 * (D + 1) * D := ⟨_, rfl⟩
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hC1 : 1 ≤ C := by
    rw [hC]
    nlinarith only [hD]
  refine ⟨5 * C + 3 * (24 * C) ^ (D + 1), by positivity, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hm1]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = log (2 * ((m : ℝ) ^ (2 * (D + 1))) ^ D / (1 / 2)) := ⟨_, rfl⟩
  have h1 : Λ = log 4 + (2 * (D + 1) * D : ℕ) * log m := by
    rw [hΛ, show 2 * ((m : ℝ) ^ (2 * (D + 1))) ^ D / (1 / 2) = 4 * (m : ℝ) ^ (2 * (D + 1) * D) by
      rw [← pow_mul]; ring, log_mul (by norm_num) (pow_pos hm0 _).ne', log_pow]
  have h4 : log 4 ≤ 3 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h4' : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h5 : log m ≤ m := (log_le_sub_one_of_pos hm0).trans (by linarith only)
  have h5' : 0 ≤ log (m : ℝ) := log_nonneg hm1
  have hΛ0 : 0 ≤ Λ := by
    rw [h1]
    positivity
  have hΛ1 : Λ ≤ C * m := by
    have h6 : ((2 * (D + 1) * D : ℕ) : ℝ) * log m ≤ ((2 * (D + 1) * D : ℕ) : ℝ) * m :=
      mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    have h7 : C * m = 3 * m + ((2 * (D + 1) * D : ℕ) : ℝ) * m := by
      rw [hC]
      push_cast
      ring
    rw [h1, h7]
    linarith only [h4, h6, hm1]
  rw [← hΛ]
  have h8 : √((m : ℝ) ^ (2 * (D + 1)) * Λ) ≤ C * (m : ℝ) ^ (D + 2) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h9 : (m : ℝ) ^ (2 * (D + 1)) * Λ ≤ (m : ℝ) ^ (2 * (D + 1)) * (C * m) :=
      mul_le_mul_of_nonneg_left hΛ1 (by positivity)
    have h10 : (C * (m : ℝ) ^ (D + 2)) ^ 2 = (m : ℝ) ^ (2 * (D + 1)) * (C * m) * (C * m) := by ring
    rw [h10]
    refine h9.trans (le_mul_of_one_le_right (by positivity) ?_)
    nlinarith only [hC1, hm1]
  have h11 : (24 * Λ) ^ (D + 1) ≤ (24 * C) ^ (D + 1) * (m : ℝ) ^ (D + 2) := by
    calc (24 * Λ) ^ (D + 1) ≤ (24 * C * m) ^ (D + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hΛ1]) _
      _ = (24 * C) ^ (D + 1) * (m : ℝ) ^ (D + 1) := mul_pow _ _ _
      _ ≤ (24 * C) ^ (D + 1) * (m : ℝ) ^ (D + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega)) (by positivity)
  linarith only [h8, h11]

/-- The speed is at least the one of a single particle. -/
theorem wallSpeed_div_le (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) :
    wallSpeed q / D ≤ min (speed q D σ) (speed q D (backOrder D σ)) := by
  by_contra hcon
  have hr := not_le.1 hcon
  obtain ⟨r, hrdef⟩ : ∃ r, r = min (speed q D σ) (speed q D (backOrder D σ)) := ⟨_, rfl⟩
  rw [← hrdef] at hr
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hv : 0 < wallSpeed q := lt_of_lt_of_le (by norm_num) (three_fifths_le_wallSpeed hq)
  obtain ⟨w, hw⟩ : ∃ w, w = wallSpeed q / D := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact div_pos hv hD0
  rw [← hw] at hr
  -- a depth factor `τ` between `1 / w` and `1 / r`
  obtain ⟨r', hr'⟩ : ∃ r', r' = max r (w / 2) := ⟨_, rfl⟩
  have h1 : r ≤ r' := hr' ▸ le_max_left _ _
  have h2 : w / 2 ≤ r' := hr' ▸ le_max_right _ _
  have h3 : r' < w := by
    rw [hr']
    exact max_lt hr (by linarith only [hw0])
  have h4 : 0 < r' + w := by linarith only [h2, hw0]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 / (r' + w) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτ]
    positivity
  have hτw : 1 < w * τ := by
    rw [hτ, mul_div_assoc', lt_div_iff₀ h4]
    linarith only [h3]
  have hτr : r * τ < 1 := by
    refine (mul_le_mul_of_nonneg_right h1 hτ0.le).trans_lt ?_
    rw [hτ, mul_div_assoc', div_lt_iff₀ h4]
    linarith only [h3]
  obtain ⟨c, hc⟩ : ∃ c, c = τ - D / wallSpeed q := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have h5 : D / wallSpeed q = 1 / w := by rw [hw, one_div_div]
    rw [hc, h5, sub_pos, div_lt_iff₀ hw0, mul_comm]
    exact hτw
  obtain ⟨L₀, hL₀⟩ := not_isStrongDesign_of_lt hq hD hσ hτ0.le (hrdef ▸ hτr) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨K, hK0, hK⟩ := lower_order_le D
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge ((D * K + 1) / c)
  obtain ⟨m, hm⟩ : ∃ m, m = max (max L₀ m₁) 2 := ⟨_, rfl⟩
  have hmL : L₀ ≤ m := hm ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hmm : m₁ ≤ m := hm ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hm2 : 2 ≤ m := hm ▸ le_max_right _ _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨L, hL⟩ : ∃ L, L = m ^ (2 * (D + 1)) := ⟨_, rfl⟩
  have hmle : m ≤ L := hL ▸ Nat.le_self_pow (by omega) m
  have hLr : (L : ℝ) = (m : ℝ) ^ (2 * (D + 1)) := by rw [hL, Nat.cast_pow]
  have hNZ : NeZero q := ⟨by omega⟩
  have hlow := hK m (by omega)
  -- the lower-order terms are below `c L - 1`
  have h6 : D * K + 1 ≤ c * m := by
    have h7 : (D * K + 1) / c ≤ m := hm₁.trans (by exact_mod_cast hmm)
    rw [div_le_iff₀ hc0] at h7
    linarith only [h7]
  have h8 : (D * K + 1) * (m : ℝ) ^ (D + 2) ≤ c * L := by
    have h9 : (m : ℝ) ^ (D + 2) * m ≤ L := by
      rw [hLr, ← pow_succ]
      exact pow_le_pow_right₀ hm1 (by omega)
    calc (D * K + 1) * (m : ℝ) ^ (D + 2) ≤ c * m * (m : ℝ) ^ (D + 2) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = c * ((m : ℝ) ^ (D + 2) * m) := by ring
      _ ≤ c * L := mul_le_mul_of_nonneg_left h9 hc0.le
  have h10 : (1 : ℝ) ≤ (m : ℝ) ^ (D + 2) := one_le_pow₀ hm1
  have hT : D * (L / wallSpeed q + 5 * √(L * log (2 * (L : ℝ) ^ D / (1 / 2))) +
      3 * (24 * log (2 * (L : ℝ) ^ D / (1 / 2))) ^ (D + 1)) ≤ (⌊τ * L⌋₊ : ℝ) := by
    have h11 : τ * L - 1 < (⌊τ * L⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have h12 := mul_le_mul_of_nonneg_left hlow hD0.le
    rw [← hLr] at h12
    have h13 : D * (L / wallSpeed q) + c * L = τ * L := by
      rw [hc]
      ring
    linarith only [h8, h10, h11, h12, h13]
  have hdes := gridSpeedTwoDesign L D q ⌊τ * L⌋₊ _ σ (brickwork L D ⌊τ * L⌋₊ σ).get (1 / 2) hD (by omega) hq
    (by norm_num) (by norm_num) hσ (List.ofFn_get _) hT
  refine hL₀ L ⌊τ * L⌋₊ 2 (hmL.trans hmle) le_rfl (Nat.floor_le (by positivity)) ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact hdes

/-- **The sharp depth of strong 2-designs from grid brickwork.** -/
theorem gridStrongAddSharp : GridStrongAddSharp := by
  intro q D σ hq hD hσ
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hw := wallSpeed_div_le hq hD hσ
  have hr : 0 < min (speed q D σ) (speed q D (backOrder D σ)) := lt_of_lt_of_le
    (div_pos (lt_of_lt_of_le (by norm_num) (three_fifths_le_wallSpeed hq)) hD0) hw
  refine ⟨speed q D σ, speed q D (backOrder D σ), isFrontSpeed_fwd hq hD hσ, isFrontSpeed_back hq hD hσ, hw,
    max_le (speed_le (by omega) hD σ) (speed_le (by omega) hD (backOrder D σ)), fun η δ hη hδ => ?_⟩
  obtain ⟨L₁, h1⟩ := isStrongDesign_of_depth hq hD hσ hr hη
  by_cases hτ : 0 ≤ 1 / min (speed q D σ) (speed q D (backOrder D σ)) - η
  · have hτ1 : min (speed q D σ) (speed q D (backOrder D σ)) *
        (1 / min (speed q D σ) (speed q D (backOrder D σ)) - η) < 1 := by
      rw [mul_sub, mul_one_div_cancel hr.ne']
      linarith only [mul_pos hr hη]
    obtain ⟨L₂, h2⟩ := not_isStrongDesign_of_lt hq hD hσ hτ hτ1 hδ
    exact ⟨max L₁ L₂, fun L T hL => ⟨h1 L T ((le_max_left _ _).trans hL),
      fun hT k hk => h2 L T k ((le_max_right _ _).trans hL) hk hT⟩⟩
  · refine ⟨max L₁ 1, fun L T hL => ⟨h1 L T ((le_max_left _ _).trans hL), fun hT _ _ => ?_⟩⟩
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
    have h3 := mul_neg_of_neg_of_pos (not_le.1 hτ) (show (0 : ℝ) < L by linarith only [hL1])
    exact absurd (Nat.cast_nonneg T) (not_le.2 (hT.trans_lt h3))

end StrongDesign.GridFront

end
