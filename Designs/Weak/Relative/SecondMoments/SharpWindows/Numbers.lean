import Designs.Weak.Relative.SecondMoments.SharpWindows.Supermartingale

/-!
# The number of windows: arithmetic

## Main results

* `exists_smallWeight`: a weight `θ ≤ η/1000` that satisfies `SmallWeight` and `31 (1 - γ)^90 ≤ θ`.
* `start_exponent_le`: the exponent at the start is at most 1 if `n (T+1) η^(T+1) ≤ 10`.
* `exists_counts`: `R ≥ (log (n/ε) + log (1 + log n)) / log (1/η) + 110` windows split into `T + 1`, `90` and `t + 1` with
  `n (T+1) η^(T+1) ≤ 10` and `16 e η^(t+1) ≤ ε`.
-/

open private pPrime_nonneg from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

/-! ## The weight -/

private theorem small_of_bound {q b M : ℝ} (hq : 1 < q) (hb : 0 ≤ b) (hM : 0 < M) (hη : eta q ≤ 9 / 10 * b)
    (h : ∀ j : ℕ, b ^ j * (8 + 9 * pPrime q * j) ^ 2 ≤ M) : SmallWeight q (eta q / (10 * M)) := by
  have h0 := zero_lt_eta hq
  refine ⟨by positivity, fun j => ?_⟩
  have h1 : eta q ^ j ≤ (9 / 10) ^ j * b ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0.le hη j
  calc eta q / (10 * M) * eta q ^ j * (8 + 9 * pPrime q * j) ^ 2
      ≤ eta q / (10 * M) * ((9 / 10) ^ j * b ^ j) * (8 + 9 * pPrime q * j) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (sq_nonneg _)
    _ = eta q / (10 * M) * (9 / 10) ^ j * (b ^ j * (8 + 9 * pPrime q * j) ^ 2) := by ring
    _ ≤ eta q / (10 * M) * (9 / 10) ^ j * M := mul_le_mul_of_nonneg_left (h j) (by positivity)
    _ = eta q * (9 / 10) ^ j / 10 := by field_simp

private theorem nat_bound_two (j : ℕ) : (8 + j) ^ 2 * 8 ^ j ≤ 101 * 9 ^ j := by
  rcases Nat.lt_or_ge j 9 with h | h
  · interval_cases j <;> norm_num
  · induction j, h using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h1 : 8 * (8 + (j + 1)) ^ 2 ≤ 9 * (8 + j) ^ 2 := by nlinarith
      calc (8 + (j + 1)) ^ 2 * 8 ^ (j + 1) = 8 * (8 + (j + 1)) ^ 2 * 8 ^ j := by ring
        _ ≤ 9 * (8 + j) ^ 2 * 8 ^ j := Nat.mul_le_mul_right _ h1
        _ = 9 * ((8 + j) ^ 2 * 8 ^ j) := by ring
        _ ≤ 9 * (101 * 9 ^ j) := Nat.mul_le_mul_left _ ih
        _ = 101 * 9 ^ (j + 1) := by ring

private theorem nat_bound_three (j : ℕ) : (8 + 9 * j) ^ 2 * 2 ^ j ≤ 383 * 3 ^ j := by
  rcases Nat.lt_or_ge j 4 with h | h
  · interval_cases j <;> norm_num
  · induction j, h using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h1 : 2 * (8 + 9 * (j + 1)) ^ 2 ≤ 3 * (8 + 9 * j) ^ 2 := by nlinarith
      calc (8 + 9 * (j + 1)) ^ 2 * 2 ^ (j + 1) = 2 * (8 + 9 * (j + 1)) ^ 2 * 2 ^ j := by ring
        _ ≤ 3 * (8 + 9 * j) ^ 2 * 2 ^ j := Nat.mul_le_mul_right _ h1
        _ = 3 * ((8 + 9 * j) ^ 2 * 2 ^ j) := by ring
        _ ≤ 3 * (383 * 3 ^ j) := Nat.mul_le_mul_left _ ih
        _ = 383 * 3 ^ (j + 1) := by ring

/-- **The weight `θ`**: `η/1010` for qubits and `η/3830` for larger `q`. -/
theorem exists_smallWeight {q : ℕ} (hq : 2 ≤ q) :
    ∃ θ : ℝ, SmallWeight q θ ∧ θ ≤ eta q / 1000 ∧ (1 - pPrime q) ^ 90 * 31 ≤ θ := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq3
  · have e1 : eta ((2 : ℕ) : ℝ) = 4 / 5 := by norm_num [eta]
    have e2 : pPrime ((2 : ℕ) : ℝ) = 1 / 9 := by norm_num [pPrime]
    refine ⟨eta ((2 : ℕ) : ℝ) / (10 * 101), small_of_bound (b := 8 / 9) (by norm_num) (by norm_num) (by norm_num) ?_
      fun j => ?_, ?_, ?_⟩
    · rw [e1]
      norm_num
    · rw [e2]
      have h : ((8 : ℝ) + j) ^ 2 * 8 ^ j ≤ 101 * 9 ^ j := by exact_mod_cast nat_bound_two j
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have e : (8 : ℝ) + 9 * (1 / 9) * j = 8 + j := by ring
      rw [e]
      linarith
    · rw [e1]
      norm_num
    · rw [e1, e2]
      norm_num
  · have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have hq1 : (1 : ℝ) < q := by linarith
    have hq0 : (0 : ℝ) < q := by linarith
    have h0 := zero_lt_eta hq1
    have hγ0 := pPrime_nonneg (q : ℝ)
    have hγ1 := pPrime_le_one hq1
    have e1 : 1 - pPrime (q : ℝ) = 4 * q / (q + 1) ^ 2 := by
      unfold pPrime
      field_simp
      ring
    refine ⟨eta (q : ℝ) / (10 * 383), small_of_bound (b := 2 / 3) hq1 (by norm_num) (by norm_num) ?_ fun j => ?_, ?_, ?_⟩
    · unfold eta
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have h : ((8 : ℝ) + 9 * j) ^ 2 * 2 ^ j ≤ 383 * 3 ^ j := by exact_mod_cast nat_bound_three j
      have h1 : 9 * pPrime (q : ℝ) * j ≤ 9 * j :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg j)
      have h2 : 0 ≤ 9 * pPrime (q : ℝ) * j := by positivity
      have h3 : (8 + 9 * pPrime (q : ℝ) * j) ^ 2 ≤ (8 + 9 * j) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ j by positivity)
      linarith
    · exact div_le_div_of_nonneg_left h0.le (by norm_num) (by norm_num)
    · have h1 : 1 - pPrime (q : ℝ) ≤ 3 / 4 := by
        rw [e1, div_le_iff₀ (by positivity)]
        nlinarith
      have h2 : 1 - pPrime (q : ℝ) ≤ 2 * eta q := by
        rw [e1]
        unfold eta
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hq0 hq0]
      have h3 : (1 - pPrime (q : ℝ)) ^ 89 ≤ (3 / 4) ^ 89 := pow_le_pow_left₀ (by linarith) h1 89
      have h4 : (1 - pPrime (q : ℝ)) ^ 90 ≤ (3 / 4) ^ 89 * (2 * eta q) := by
        rw [show (90 : ℕ) = 89 + 1 from rfl, pow_succ]
        exact mul_le_mul h3 h2 (by linarith) (by positivity)
      have h5 : (3 / 4 : ℝ) ^ 89 * 2 * 31 ≤ 1 / (10 * 383) := by norm_num
      have h6 := mul_le_mul_of_nonneg_right h5 h0.le
      calc (1 - pPrime (q : ℝ)) ^ 90 * 31 ≤ (3 / 4) ^ 89 * (2 * eta q) * 31 :=
            mul_le_mul_of_nonneg_right h4 (by norm_num)
        _ = (3 / 4) ^ 89 * 2 * 31 * eta q := by ring
        _ ≤ 1 / (10 * 383) * eta q := h6
        _ = _ := by ring

/-! ## The start -/

/-- **The exponent at the start.** -/
theorem start_exponent_le {q θ : ℝ} (hq : 2 ≤ q) (hθ0 : 0 ≤ θ) (hθ : θ ≤ eta q / 1000) {n m T : ℕ} (hm : m ≤ n)
    (hT : (n : ℝ) * ((T + 1) * eta q ^ (T + 1)) ≤ 10) : (m : ℝ) * (wgt q θ (T + 1) + corrLip q θ T) ≤ 1 := by
  have hq1 : 1 < q := by linarith
  have h0 := zero_lt_eta hq1
  have h1 := (eta_lt_one' hq1).le
  have hγ0 := pPrime_nonneg q
  have hγ1 := pPrime_le_one hq1
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hp : 0 ≤ eta q ^ (T + 1) := pow_nonneg h0.le _
  have a1 : θ * eta q ^ T ≤ eta q ^ (T + 1) / 1000 := by
    have := mul_le_mul_of_nonneg_right hθ (pow_nonneg h0.le T)
    rw [pow_succ]
    linarith
  have a2 : θ * eta q ^ (T + 1) ≤ eta q ^ (T + 1) / 1000 := by
    have := mul_le_mul_of_nonneg_right (show θ ≤ 1 / 1000 by linarith) hp
    linarith
  have a3 : wgt q θ (T + 1) ≤ 2 * (eta q ^ (T + 1) / 1000) := (wgt_le hq1 hθ0 _).trans (by linarith)
  have a4 : corrLip q θ T ≤ eta q ^ (T + 1) / 1000 * (3 + 9 / 2 * T) := by
    unfold corrLip
    refine mul_le_mul a1 ?_ (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right hγ1 hT0
    linarith
  have a5 : wgt q θ (T + 1) + corrLip q θ T ≤ 5 / 1000 * ((T + 1) * eta q ^ (T + 1)) := by
    have := mul_nonneg hT0 hp
    linarith
  have a6 : 0 ≤ 5 / 1000 * ((T + 1) * eta q ^ (T + 1)) := by positivity
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  calc (m : ℝ) * (wgt q θ (T + 1) + corrLip q θ T) ≤ m * (5 / 1000 * ((T + 1) * eta q ^ (T + 1))) :=
        mul_le_mul_of_nonneg_left a5 (Nat.cast_nonneg m)
    _ ≤ n * (5 / 1000 * ((T + 1) * eta q ^ (T + 1))) := mul_le_mul_of_nonneg_right hm' a6
    _ ≤ 1 := by linarith

/-! ## Splitting the windows -/

/-- `η^k ≤ exp (-y)` if `y ≤ k log (1/η)`. -/
private theorem pow_eta_le {q y : ℝ} (hq : 1 < q) {k : ℕ} (h : y ≤ k * Real.log ((q ^ 2 + 1) / (2 * q))) :
    eta q ^ k ≤ Real.exp (-y) := by
  have h0 := zero_lt_eta hq
  have e : Real.log ((q ^ 2 + 1) / (2 * q)) = -Real.log (eta q) := by
    rw [eta, ← Real.log_inv, inv_div]
  rw [e] at h
  rw [← Real.exp_log (pow_pos h0 k), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The split of the windows.** -/
theorem exists_counts {n R : ℕ} {q ε : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hR : (Real.log (n / ε) + Real.log (1 + Real.log n)) / Real.log ((q ^ 2 + 1) / (2 * q)) + 110 ≤ R) :
    ∃ T t : ℕ, R = (T + 1) + (90 + (t + 1)) ∧ (n : ℝ) * ((T + 1) * eta q ^ (T + 1)) ≤ 10 ∧
      16 * Real.exp 1 * eta q ^ (t + 1) ≤ ε := by
  have hq1 : 1 < q := by linarith
  have h0 := zero_lt_eta hq1
  have hη := eta_le hq
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  have hlln : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith)
  have hlln2 : Real.log (1 + Real.log n) ≤ Real.log n := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log n by linarith)
    linarith
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log ((q ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  have hℓ5 : 1 / 5 ≤ ℓ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (q ^ 2 + 1) / (2 * q) by positivity)
    have h2 : ((q ^ 2 + 1) / (2 * q))⁻¹ = eta q := by rw [eta, inv_div]
    rw [h2, ← hℓ] at h1
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlog : Real.log (n / ε) = Real.log n + Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, Real.log_div hn0.ne' hε.ne']
    ring
  rw [hlog, ← hℓ] at hR
  -- the first windows
  obtain ⟨x, hx⟩ : ∃ x, x = (Real.log n + Real.log (1 + Real.log n)) / ℓ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log (1 / ε) / ℓ := ⟨_, rfl⟩
  have hxℓ : x * ℓ = Real.log n + Real.log (1 + Real.log n) := by rw [hx]; field_simp
  have hyℓ : y * ℓ = Real.log (1 / ε) := by rw [hy]; field_simp
  have hR' : x + y + 110 ≤ R := by
    have e : (Real.log n + Real.log (1 / ε) + Real.log (1 + Real.log n)) / ℓ = x + y := by
      rw [hx, hy]
      ring
    rwa [e] at hR
  have hx0 : 0 < x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hx10 : x ≤ 10 * Real.log n := by
    rw [hx, div_le_iff₀ hℓ0]
    have := mul_le_mul_of_nonneg_left hℓ5 (show 0 ≤ 10 * Real.log n by linarith)
    linarith
  have hT1 : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
  obtain ⟨T, hT⟩ : ∃ T, ⌈x⌉₊ = T + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
  have hTlo : x ≤ (T : ℝ) + 1 := by
    have := Nat.le_ceil x
    rw [hT] at this
    exact_mod_cast this
  have hThi : (T : ℝ) + 1 < x + 1 := by
    have := Nat.ceil_lt_add_one hx0.le
    rw [hT] at this
    exact_mod_cast this
  have hTR : T + 1 + 90 + 18 ≤ R := by
    have : ((T + 1 + 90 + 18 : ℕ) : ℝ) ≤ R := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, R = T + 1 + 90 + 17 + (s + 1) := ⟨R - (T + 1 + 90 + 18), by omega⟩
  have hsR : (R : ℝ) = T + 1 + 90 + 17 + (s + 1) := by
    rw [hs]
    push_cast
    ring
  refine ⟨T, s + 17, by omega, ?_, ?_⟩
  · have h1 : eta q ^ (T + 1) ≤ Real.exp (-(Real.log n + Real.log (1 + Real.log n))) := by
      refine pow_eta_le hq1 ?_
      rw [← hℓ, ← hxℓ]
      push_cast
      exact mul_le_mul_of_nonneg_right hTlo hℓ0.le
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hn0, Real.exp_log (by linarith)] at h1
    have h2 : (T : ℝ) + 1 ≤ 10 * (1 + Real.log n) := by linarith
    have hl1 : 0 < 1 + Real.log n := by linarith
    calc (n : ℝ) * ((T + 1) * eta q ^ (T + 1)) ≤ n * (10 * (1 + Real.log n) * (n * (1 + Real.log n))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) (by positivity)) hn0.le
      _ = 10 := by field_simp
  · have h1 : eta q ^ (s + 1) ≤ Real.exp (-Real.log (1 / ε)) := by
      refine pow_eta_le hq1 ?_
      rw [← hℓ, ← hyℓ]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
    have e1 : Real.exp (-Real.log (1 / ε)) = ε := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
    rw [e1] at h1
    have h2 : eta q ^ 17 ≤ (4 / 5) ^ 17 := pow_le_pow_left₀ h0.le hη 17
    have h3 : 16 * Real.exp 1 * eta q ^ 17 ≤ 1 := by
      have h4 := Real.exp_one_lt_d9
      calc 16 * Real.exp 1 * eta q ^ 17 ≤ 16 * 2.7182818286 * (4 / 5) ^ 17 :=
            mul_le_mul (by linarith) h2 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    calc 16 * Real.exp 1 * eta q ^ (s + 17 + 1) = 16 * Real.exp 1 * eta q ^ 17 * eta q ^ (s + 1) := by ring
      _ ≤ 1 * ε := mul_le_mul h3 h1 (by positivity) (by norm_num)
      _ = ε := one_mul ε

end StrongDesign.SharpWindows
