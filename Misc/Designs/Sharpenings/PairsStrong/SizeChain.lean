import Mathlib

/-!
# The size of the support under gates on random pairs: smoothing and contraction

One gate on a uniformly random pair of `n` sites changes the size `w` of the support to `w + 1` with probability
`upProb`, to `w - 1` with probability `downProb`. `sizeOp` is the mean after one gate, as an operator on functions of
the size. The increments `h (w + 1) - h w` evolve by a kernel with nonnegative coefficients (`inc_sizeOp`).

## Main results

* `bernstein`: for `h` with values in `[-1, 1]`, `h_j(w)² + h_j(w+1)² + u j/(8 n) · w (h_j(w+1) - h_j(w))²` is at most
  `2 (1 + 8/n)^j` after `j` gates. This is Bernstein's method: one gate lowers the mean of `h²` by its variance, and
  this pays for the growth of the last term.
* `abs_inc_sizeOp_le`: one gate lowers a bound `A * pot κ w` for the increments by the factor `sizeRate u n κ`, which
  is `1 - 2 (1 - u)/n` up to the terms in `κ`.
* `abs_iterate_sub_le_size`: after `t + s` gates, `s ≈ n/8`, the mean of `h` varies by at most
  `8 √(6/u) · n √n · (κ + 1) · sizeRate ^ t` over the sizes `1, …, n`.
-/

noncomputable section

namespace StrongDesign.PairSize

variable {u : ℝ} {n : ℕ}

/-- The probability that a gate raises the size of the support from `w` to `w + 1`. -/
def upProb (u : ℝ) (n w : ℕ) : ℝ := 2 * (1 - u) * w * (n - w) / (n * (n - 1))

/-- The probability that a gate lowers the size of the support from `w` to `w - 1`. -/
def downProb (u : ℝ) (n w : ℕ) : ℝ := u * w * (w - 1) / (n * (n - 1))

/-- The mean of `h` after one gate. -/
def sizeOp (u : ℝ) (n : ℕ) (h : ℕ → ℝ) (w : ℕ) : ℝ :=
  h w + upProb u n w * (h (w + 1) - h w) + downProb u n w * (h (w - 1) - h w)

/-- The increment of `h` at `w`. -/
def inc (h : ℕ → ℝ) (w : ℕ) : ℝ := h (w + 1) - h w

/-- The increments after one gate. -/
theorem inc_sizeOp (h : ℕ → ℝ) (w : ℕ) (hw : 1 ≤ w) : inc (sizeOp u n h) w =
    upProb u n (w + 1) * inc h (w + 1) + (1 - upProb u n w - downProb u n (w + 1)) * inc h w +
      downProb u n w * inc h (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [inc, sizeOp, Nat.add_sub_cancel]
  ring

/-! ## The probabilities -/

theorem denom_pos (hn : 2 ≤ n) : (0 : ℝ) < n * (n - 1) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith only [this]) (by linarith only [this])

theorem upProb_nonneg (hu : u ≤ 2 / 5) (hn : 2 ≤ n) {w : ℕ} (hw : w ≤ n) : 0 ≤ upProb u n w := by
  have h1 : (w : ℝ) ≤ n := by exact_mod_cast hw
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hu]) (Nat.cast_nonneg _)) (sub_nonneg.2 h1))
    (denom_pos hn).le

theorem downProb_nonneg (hu0 : 0 < u) (hn : 2 ≤ n) (w : ℕ) : 0 ≤ downProb u n w := by
  refine div_nonneg ?_ (denom_pos hn).le
  rcases Nat.eq_zero_or_pos w with rfl | h
  · simp
  · have h1 : (1 : ℝ) ≤ w := by exact_mod_cast h
    exact mul_nonneg (mul_nonneg hu0.le (Nat.cast_nonneg _)) (sub_nonneg.2 h1)

theorem upProb_self : upProb u n n = 0 := by simp [upProb]

theorem downProb_one : downProb u n 1 = 0 := by simp [downProb]

/-- The size stays the same with probability at least `1/4`. -/
theorem up_add_down_le (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) {w : ℕ} (hw : w ≤ n) :
    upProb u n w + downProb u n w ≤ 3 / 4 := by
  have hD := denom_pos (n := n) (by omega)
  have h1 : (w : ℝ) ≤ n := by exact_mod_cast hw
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  unfold upProb downProb
  rw [← add_div, div_le_iff₀ hD]
  have h2 : 0 ≤ (w : ℝ) * (n - w) := mul_nonneg hw0 (sub_nonneg.2 h1)
  have h3 : u * (w * w) ≤ 2 / 5 * (w * w) := mul_le_mul_of_nonneg_right hu (mul_self_nonneg _)
  have h4 : 0 ≤ u * (w * (n - w)) := mul_nonneg hu0.le h2
  have h5 : 0 ≤ u * w := mul_nonneg hu0.le hw0
  nlinarith only [h2, h3, h4, h5, hn', sq_nonneg ((n : ℝ) - 2 * w), h1, hw0, sq_nonneg ((n : ℝ) - 5 / 4 * w)]

/-- The coefficient of the increment itself is nonnegative. -/
theorem up_add_down_succ_le (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) {w : ℕ} (hw : w < n) :
    upProb u n w + downProb u n (w + 1) ≤ 1 := by
  have hD := denom_pos (n := n) (by omega)
  have h1 : (w : ℝ) + 1 ≤ n := by exact_mod_cast hw
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have e : downProb u n (w + 1) = downProb u n w + 2 * u * w / (n * (n - 1)) := by
    unfold downProb
    push_cast
    ring
  have h2 := up_add_down_le hu0 hu hn hw.le
  have h3 : 2 * u * w / (n * (n - 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hD]
    have h4 := mul_le_mul_of_nonneg_right hu hw0
    nlinarith only [h4, h1, hn']
  linarith only [e, h2, h3]

/-! ## Smoothing -/

/-- One step of Bernstein's method, for the values `u₀, …, u₃` of `h` at `w - 1, …, w + 2`. -/
theorem bernstein_step {b B E d u₀ u₁ u₂ u₃ C p w M x v : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E) (hd : 0 ≤ d)
    (h1 : b + E ≤ 3 / 4) (h2 : B + d ≤ 3 / 4) (hH : b + d ≤ 1) (hσ : B - b + (E - d) ≤ 2 * x) (hx0 : 0 ≤ x)
    (hx : 6 * x ≤ 1) (hdE : d - E ≤ 2 * v * x) (hbB : b - B ≤ 2 * (1 - v) * x) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hu1 : u₁ ^ 2 ≤ 1) (hu2 : u₂ ^ 2 ≤ 1) (hC : 0 ≤ C) (hw : 0 ≤ w) (hp0 : 0 ≤ p) (hp1 : 8 * p ≤ 1)
    (hp2 : 8 * p ≤ b + d) (hM : 2 ≤ M)
    (hP0 : E * (u₀ ^ 2 + u₁ ^ 2 + C * (w - 1) * (u₁ - u₀) ^ 2) ≤ E * M)
    (hP1 : u₁ ^ 2 + u₂ ^ 2 + C * w * (u₂ - u₁) ^ 2 ≤ M)
    (hP2 : B * (u₂ ^ 2 + u₃ ^ 2 + C * (w + 1) * (u₃ - u₂) ^ 2) ≤ B * M)
    (hP3 : E * (C * (u₁ - u₀) ^ 2) ≤ x * M) :
    (u₁ + b * (u₂ - u₁) + E * (u₀ - u₁)) ^ 2 + (u₂ + B * (u₃ - u₂) + d * (u₁ - u₂)) ^ 2 +
      (C * w + p) * ((u₂ + B * (u₃ - u₂) + d * (u₁ - u₂)) - (u₁ + b * (u₂ - u₁) + E * (u₀ - u₁))) ^ 2 ≤
        (1 + 8 * x) * M := by
  obtain ⟨g₀, hg0⟩ : ∃ g, g = u₁ - u₀ := ⟨_, rfl⟩
  obtain ⟨g₁, hg1⟩ : ∃ g, g = u₂ - u₁ := ⟨_, rfl⟩
  obtain ⟨g₂, hg2⟩ : ∃ g, g = u₃ - u₂ := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = 1 - b - d := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by linarith only [hH, hHd]
  have hσ1 : B + H + E ≤ 1 + 2 * x := by linarith only [hσ, hHd]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B * g₂ ^ 2 + H * g₁ ^ 2 + E * g₀ ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  -- the variance of one gate
  have a1 : (u₁ + b * (u₂ - u₁) + E * (u₀ - u₁)) ^ 2 ≤
      (1 - b - E) * u₁ ^ 2 + b * u₂ ^ 2 + E * u₀ ^ 2 - 1 / 4 * (b * g₁ ^ 2 + E * g₀ ^ 2) := by
    have k1 : 0 ≤ (3 / 4 - b - E) * (b * g₁ ^ 2 + E * g₀ ^ 2) := mul_nonneg (by linarith only [h1]) (by positivity)
    have k2 : 0 ≤ b * E * (g₁ + g₀) ^ 2 := by positivity
    rw [hg0, hg1] at *
    linarith only [k1, k2]
  have a2 : (u₂ + B * (u₃ - u₂) + d * (u₁ - u₂)) ^ 2 ≤
      (1 - B - d) * u₂ ^ 2 + B * u₃ ^ 2 + d * u₁ ^ 2 - 1 / 4 * (B * g₂ ^ 2 + d * g₁ ^ 2) := by
    have k1 : 0 ≤ (3 / 4 - B - d) * (B * g₂ ^ 2 + d * g₁ ^ 2) := mul_nonneg (by linarith only [h2]) (by positivity)
    have k2 : 0 ≤ B * d * (g₂ + g₁) ^ 2 := by positivity
    rw [hg1, hg2] at *
    linarith only [k1, k2]
  -- the increment
  have a3 : ((u₂ + B * (u₃ - u₂) + d * (u₁ - u₂)) - (u₁ + b * (u₂ - u₁) + E * (u₀ - u₁))) ^ 2 ≤ (1 + 2 * x) * Y := by
    have e : (u₂ + B * (u₃ - u₂) + d * (u₁ - u₂)) - (u₁ + b * (u₂ - u₁) + E * (u₀ - u₁)) =
        B * g₂ + H * g₁ + E * g₀ := by rw [hg0, hg1, hg2, hHd]; ring
    have k1 : 0 ≤ B * H * (g₂ - g₁) ^ 2 + B * E * (g₂ - g₀) ^ 2 + H * E * (g₁ - g₀) ^ 2 := by positivity
    have k2 := mul_le_mul_of_nonneg_right hσ1 hY0
    rw [e]
    refine le_trans ?_ k2
    rw [hY]
    linarith only [k1]
  have a4 := mul_le_mul_of_nonneg_left a3 (add_nonneg (mul_nonneg hC hw) hp0)
  -- the two parts of the weight
  have a5 : C * w * Y ≤ B * (C * (w + 1) * g₂ ^ 2) + H * (C * w * g₁ ^ 2) + E * (C * (w - 1) * g₀ ^ 2) + x * M := by
    have k1 : 0 ≤ B * (C * g₂ ^ 2) := by positivity
    rw [← hg0] at hP3
    rw [hY]
    linarith only [k1, hP3]
  have a6 : (1 + 2 * x) * (p * Y) ≤ 1 / 4 * (b * g₁ ^ 2 + E * g₀ ^ 2) + 1 / 4 * (B * g₂ ^ 2 + d * g₁ ^ 2) := by
    have k0 : (1 + 2 * x) * (p * Y) ≤ 2 * (p * Y) :=
      mul_le_mul_of_nonneg_right (by linarith only [hx]) (mul_nonneg hp0 hY0)
    have k1 := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ B * g₂ ^ 2 by positivity)
    have k2 := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ E * g₀ ^ 2 by positivity)
    have k3 : p * (H * g₁ ^ 2) ≤ p * g₁ ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hHd, hb, hd])) hp0
    have k4 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg g₁)
    refine k0.trans ?_
    rw [hY]
    linarith only [k1, k2, k3, k4]
  -- the values
  have a7 : (d - E) * u₁ ^ 2 ≤ 2 * v * x := (mul_le_mul_of_nonneg_right hdE (sq_nonneg _)).trans
    (mul_le_of_le_one_right (by positivity) hu1)
  have a8 : (b - B) * u₂ ^ 2 ≤ 2 * (1 - v) * x := (mul_le_mul_of_nonneg_right hbB (sq_nonneg _)).trans
    (mul_le_of_le_one_right (mul_nonneg (by linarith only [hv1]) hx0) hu2)
  have b1 := mul_le_mul_of_nonneg_left hP1 hH0
  rw [← hg0] at hP0
  rw [← hg1] at b1
  rw [← hg2] at hP2
  have b2 : B * (u₂ ^ 2 + u₃ ^ 2) + H * (u₁ ^ 2 + u₂ ^ 2) + E * (u₀ ^ 2 + u₁ ^ 2) +
      (1 + 2 * x) * (C * w * Y) ≤ (1 + 2 * x) * ((B + H + E) * M + x * M) := by
    have k1 : 0 ≤ 2 * x * (B * (u₂ ^ 2 + u₃ ^ 2) + H * (u₁ ^ 2 + u₂ ^ 2) + E * (u₀ ^ 2 + u₁ ^ 2)) := by positivity
    have k2 : B * (u₂ ^ 2 + u₃ ^ 2) + H * (u₁ ^ 2 + u₂ ^ 2) + E * (u₀ ^ 2 + u₁ ^ 2) + C * w * Y ≤
        (B + H + E) * M + x * M := by linarith only [hP0, b1, hP2, a5]
    have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 1 + 2 * x by linarith only [hx0])
    linarith only [k1, k3]
  have hM0 : 0 ≤ M := by linarith only [hM]
  have b3 : (1 + 2 * x) * ((B + H + E) * M + x * M) ≤ (1 + 6 * x) * M := by
    have k1 : (1 + 2 * x) * (B + H + E + x) ≤ 1 + 6 * x := by
      have k2 := mul_le_mul_of_nonneg_left hσ1 (show 0 ≤ 1 + 2 * x by linarith only [hx0])
      have k3 := mul_le_mul_of_nonneg_left hx hx0
      linarith only [k2, k3]
    have := mul_le_mul_of_nonneg_right k1 hM0
    linarith only [this]
  have b4 := mul_le_mul_of_nonneg_left hM hx0
  have e1 : (1 - b - E) * u₁ ^ 2 + b * u₂ ^ 2 + E * u₀ ^ 2 + ((1 - B - d) * u₂ ^ 2 + B * u₃ ^ 2 + d * u₁ ^ 2) =
      B * (u₂ ^ 2 + u₃ ^ 2) + H * (u₁ ^ 2 + u₂ ^ 2) + E * (u₀ ^ 2 + u₁ ^ 2) + 2 * ((d - E) * u₁ ^ 2) +
        2 * ((b - B) * u₂ ^ 2) := by
    rw [hHd]
    ring
  linarith only [a1, a2, a4, a6, a7, a8, b2, b3, b4, e1]

/-- Values in `[-1, 1]` stay there. -/
theorem abs_sizeOp_le (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) {h : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w ≤ n → |h w| ≤ 1) {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n) : |sizeOp u n h w| ≤ 1 := by
  have h1 := upProb_nonneg hu (by omega) hw
  have h2 := downProb_nonneg hu0 (n := n) (by omega) w
  have h3 := up_add_down_le hu0 hu hn hw
  have h4 : |upProb u n w * h (w + 1)| ≤ upProb u n w := by
    rcases hw.eq_or_lt with rfl | hlt
    · simp [upProb_self]
    · rw [abs_mul, abs_of_nonneg h1]
      exact mul_le_of_le_one_right h1 (hh _ (by omega) hlt)
  have h5 : |downProb u n w * h (w - 1)| ≤ downProb u n w := by
    rcases hw1.eq_or_lt with rfl | hlt
    · simp [downProb_one]
    · rw [abs_mul, abs_of_nonneg h2]
      exact mul_le_of_le_one_right h2 (hh _ (by omega) (by omega))
  have h6 : |(1 - upProb u n w - downProb u n w) * h w| ≤ 1 - upProb u n w - downProb u n w := by
    have h7 : 0 ≤ 1 - upProb u n w - downProb u n w := by linarith only [h3]
    rw [abs_mul, abs_of_nonneg h7]
    exact mul_le_of_le_one_right h7 (hh w hw1 hw)
  have e : sizeOp u n h w = (1 - upProb u n w - downProb u n w) * h w + upProb u n w * h (w + 1) +
      downProb u n w * h (w - 1) := by
    unfold sizeOp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h6 h4)) h5).trans_eq ?_)
  ring

/-- **Bernstein's method.** -/
theorem bernstein (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) {h : ℕ → ℝ} (hh : ∀ w, 1 ≤ w → w ≤ n → |h w| ≤ 1)
    (j : ℕ) : (∀ w, 1 ≤ w → w ≤ n → |(sizeOp u n)^[j] h w| ≤ 1) ∧ ∀ w, 1 ≤ w → w < n →
      (sizeOp u n)^[j] h w ^ 2 + (sizeOp u n)^[j] h (w + 1) ^ 2 +
        u * j / (8 * n) * w * ((sizeOp u n)^[j] h (w + 1) - (sizeOp u n)^[j] h w) ^ 2 ≤ 2 * (1 + 8 / n) ^ j := by
  have hsq : ∀ {t : ℝ}, |t| ≤ 1 → t ^ 2 ≤ 1 := fun {t} ht => (sq_le_one_iff_abs_le_one t).2 ht
  induction j with
  | zero =>
    refine ⟨hh, fun w hw1 hw => ?_⟩
    have h1 := hsq (hh w hw1 hw.le)
    have h2 := hsq (hh (w + 1) (by omega) hw)
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero, pow_zero, mul_one]
    linarith only [h1, h2]
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [Function.iterate_succ_apply']
    generalize (sizeOp u n)^[j] h = f at ih1 ih2
    refine ⟨fun w hw1 hw => abs_sizeOp_le hu0 hu hn ih1 hw1 hw, fun w hw1 hw => ?_⟩
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith only [hn']
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
    have hD := denom_pos (n := n) (by omega)
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    have hwn : (w : ℝ) + 1 ≤ n := by exact_mod_cast hw
    have hM : (2 : ℝ) ≤ 2 * (1 + 8 / n) ^ j := by
      have : (1 : ℝ) ≤ (1 + 8 / n) ^ j := one_le_pow₀ (by linarith only [show (0 : ℝ) ≤ 8 / n by positivity])
      linarith only [this]
    have hE := downProb_nonneg hu0 (n := n) (by omega) w
    have hB := upProb_nonneg hu (by omega) (Nat.succ_le_of_lt hw)
    have hC : 0 ≤ u * j / (8 * n) := by positivity
    have hprev : 2 ≤ w → f (w - 1) ^ 2 + f w ^ 2 + u * j / (8 * n) * ((w : ℝ) - 1) * (f w - f (w - 1)) ^ 2 ≤
        2 * (1 + 8 / n) ^ j := fun h2 => by
      have := ih2 (w - 1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel hw1, Nat.cast_sub hw1, Nat.cast_one] at this
    have key := bernstein_step (b := upProb u n w) (B := upProb u n (w + 1)) (E := downProb u n w)
      (d := downProb u n (w + 1)) (u₀ := f (w - 1)) (u₁ := f w) (u₂ := f (w + 1)) (u₃ := f (w + 1 + 1))
      (C := u * j / (8 * n)) (p := u * w / (8 * n)) (w := w) (M := 2 * (1 + 8 / n) ^ j) (x := 1 / n) (v := u)
      (upProb_nonneg hu (by omega) hw.le) hB hE (downProb_nonneg hu0 (by omega) _) (up_add_down_le hu0 hu hn hw.le)
      (up_add_down_le hu0 hu hn hw) (up_add_down_succ_le hu0 hu hn hw) ?_ (by positivity) ?_ ?_ ?_ hu0.le
      (by linarith only [hu]) (hsq (ih1 w hw1 hw.le)) (hsq (ih1 (w + 1) (by omega) hw)) hC (by positivity)
      (by positivity) ?_ ?_ hM ?_ (ih2 w hw1 hw) ?_ ?_
    · refine (le_of_eq ?_).trans (key.trans_eq ?_)
      · unfold sizeOp
        rw [Nat.add_sub_cancel]
        push_cast
        ring
      · rw [pow_succ]
        ring
    · -- the row sum
      have e : upProb u n (w + 1) - upProb u n w + (downProb u n w - downProb u n (w + 1)) =
          (2 * (1 - u) * (n - 2 * w - 1) - 2 * u * w) / (n * (n - 1)) := by
        unfold upProb downProb
        push_cast
        ring
      rw [e, div_le_iff₀ hD, show 2 * (1 / (n : ℝ)) * (n * (n - 1)) = 2 * (n - 1) by field_simp]
      nlinarith only [mul_nonneg hu0.le (sub_nonneg.2 hwn), hw', hu, hu0, hn']
    · rw [mul_one_div, div_le_one hn0]
      exact hn'
    · have e : downProb u n (w + 1) - downProb u n w = 2 * u * w / (n * (n - 1)) := by
        unfold downProb
        push_cast
        ring
      rw [e, div_le_iff₀ hD, show 2 * u * (1 / (n : ℝ)) * (n * (n - 1)) = 2 * u * (n - 1) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith only [hwn]) (by linarith only [hu0])
    · have e : upProb u n w - upProb u n (w + 1) = 2 * (1 - u) * (2 * w + 1 - n) / (n * (n - 1)) := by
        unfold upProb
        push_cast
        ring
      rw [e, div_le_iff₀ hD, show 2 * (1 - u) * (1 / (n : ℝ)) * (n * (n - 1)) = 2 * (1 - u) * (n - 1) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith only [hwn]) (by linarith only [hu])
    · rw [show 8 * (u * w / (8 * (n : ℝ))) = u * w / n by field_simp, div_le_one hn0]
      nlinarith only [hu0, hu, hw', hwn]
    · rw [show 8 * (u * w / (8 * (n : ℝ))) = u * w / n by field_simp]
      have e : upProb u n w + downProb u n (w + 1) = w * (2 * (1 - u) * (n - w) + u * (w + 1)) / (n * (n - 1)) := by
        unfold upProb downProb
        push_cast
        ring
      rw [e, div_le_div_iff₀ hn0 hD]
      have k1 : u * (n - 1) ≤ 2 * (1 - u) * (n - w) + u * (w + 1) := by
        nlinarith only [mul_nonneg (show 0 ≤ 2 - 3 * u by linarith only [hu]) (sub_nonneg.2 hwn), hu0, hu]
      have k2 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ w * n by positivity)
      linarith only [k2]
    · rcases hw1.eq_or_lt with h1 | h1
      · rw [← h1, downProb_one, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hprev h1) hE
    · rcases (Nat.succ_le_of_lt hw).eq_or_lt with h1 | h1
      · rw [Nat.succ_eq_add_one] at h1
        rw [h1, upProb_self, zero_mul, zero_mul]
      · have := ih2 (w + 1) (by omega) h1
        push_cast at this
        exact mul_le_mul_of_nonneg_left this hB
    · rcases hw1.eq_or_lt with h1 | h1
      · rw [← h1, downProb_one, zero_mul]
        positivity
      · have k1 : u * j / (8 * n) * ((w : ℝ) - 1) * (f w - f (w - 1)) ^ 2 ≤ 2 * (1 + 8 / n) ^ j :=
          le_trans (by linarith only [sq_nonneg (f (w - 1)), sq_nonneg (f w)]) (hprev h1)
        have k2 : u * w / (n * (n - 1)) ≤ 1 / n := by
          rw [div_le_div_iff₀ hD hn0]
          have : u * w ≤ n - 1 := by nlinarith only [hu0, hu, hw', hwn]
          have := mul_le_mul_of_nonneg_right this hn0.le
          linarith only [this]
        have k3 := mul_le_mul k2 k1 (by have := sub_nonneg.2 hw'; positivity) (by positivity)
        refine (le_of_eq ?_).trans k3
        unfold downProb
        ring

/-- After `s ≈ n/8` gates the increment at `w` is at most of order `1/√w`. -/
theorem abs_inc_iterate_le (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 100 ≤ n) {h : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w ≤ n → |h w| ≤ 1) {s : ℕ} (hs : n ≤ 8 * s) (hs' : 8 * s ≤ n + 8) {w : ℕ} (hw1 : 1 ≤ w)
    (hw : w < n) : |inc ((sizeOp u n)^[s] h) w| ≤ 8 * √(6 / (u * w)) := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hs1 : (n : ℝ) ≤ 8 * s := by exact_mod_cast hs
  have hs2 : (8 : ℝ) * s ≤ n + 8 := by exact_mod_cast hs'
  have huw : 0 < u * w := mul_pos hu0 (by linarith only [hw'])
  have h1 : (1 + 8 / (n : ℝ)) ^ s ≤ 3 := by
    have k0 : (0 : ℝ) ≤ 8 / n := div_nonneg (by norm_num) hn0.le
    have k1 : (1 + 8 / (n : ℝ)) ^ s ≤ Real.exp (8 / n) ^ s :=
      pow_le_pow_left₀ (by linarith only [k0]) (by linarith only [Real.add_one_le_exp (8 / (n : ℝ))]) s
    have k2 : (s : ℝ) * (8 / n) ≤ 27 / 25 := by
      rw [← mul_div_assoc, div_le_iff₀ hn0]
      linarith only [hs2, hn']
    have k3 : Real.exp (27 / 25) * Real.exp (-(2 / 25)) = Real.exp 1 := by
      rw [← Real.exp_add, show (27 / 25 + -(2 / 25) : ℝ) = 1 by norm_num]
    have k4 : (23 / 25 : ℝ) ≤ Real.exp (-(2 / 25)) := by linarith only [Real.add_one_le_exp (-(2 / 25) : ℝ)]
    have k5 := mul_le_mul_of_nonneg_left k4 (Real.exp_pos (27 / 25)).le
    have k6 : Real.exp (27 / 25) ≤ 3 := by linarith only [k3, k5, Real.exp_one_lt_d9]
    calc (1 + 8 / (n : ℝ)) ^ s ≤ Real.exp (8 / n) ^ s := k1
      _ = Real.exp (s * (8 / n)) := (Real.exp_nat_mul _ s).symm
      _ ≤ Real.exp (27 / 25) := Real.exp_le_exp.2 k2
      _ ≤ 3 := k6
  have h2 := (bernstein hu0 hu (by omega) hh s).2 w hw1 hw
  obtain ⟨f, hf⟩ : ∃ f, f = (sizeOp u n)^[s] h := ⟨_, rfl⟩
  rw [← hf] at h2 ⊢
  have h3 : (1 : ℝ) / 64 ≤ s / (8 * n) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hn0])]
    linarith only [hs1]
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg huw.le (sq_nonneg (f (w + 1) - f w)))
  have h5 : u * s / (8 * n) * w * (f (w + 1) - f w) ^ 2 = s / (8 * n) * (u * w * (f (w + 1) - f w) ^ 2) := by ring
  have h6 : (f (w + 1) - f w) ^ 2 * (u * w) ≤ 384 := by
    linarith only [h1, h2, h4, h5, sq_nonneg (f w), sq_nonneg (f (w + 1))]
  unfold inc
  refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) huw.le),
    show (8 : ℝ) ^ 2 * (6 / (u * w)) = 384 / (u * w) by ring, le_div_iff₀ huw]
  exact h6

/-! ## Contraction -/

/-- The profile of the increments: `1/(w (w - 1))`, and `κ` at `w = 1`. -/
def pot (κ : ℝ) (w : ℕ) : ℝ := if w = 1 then κ else 1 / (w * (w - 1))

/-- The factor by which one gate lowers increments with the profile `pot κ`. -/
def sizeRate (u : ℝ) (n : ℕ) (κ : ℝ) : ℝ :=
  1 - 2 * (1 - u) / n + 2 * (1 - u) / (n * κ) + 4 * u * κ / (n * (n - 1))

theorem pot_one (κ : ℝ) : pot κ 1 = κ := by rw [pot, ite_eq_left rfl]

theorem pot_of_ne {w : ℕ} (hw : w ≠ 1) (κ : ℝ) : pot κ w = 1 / (w * (w - 1)) := by rw [pot, ite_eq_right hw]

theorem pot_succ {w : ℕ} (hw : 1 ≤ w) (κ : ℝ) : pot κ (w + 1) = 1 / ((w + 1) * w) := by
  rw [pot_of_ne (show w + 1 ≠ 1 by omega), Nat.cast_add, Nat.cast_one, show (w : ℝ) + 1 - 1 = w by ring]

theorem sizeRate_nonneg (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) : 0 ≤ sizeRate u n κ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have k1 : 2 * (1 - u) / n ≤ 1 := by
    rw [div_le_one hn0]
    linarith only [hu0, hn']
  have k2 : 0 ≤ 2 * (1 - u) / (n * κ) := div_nonneg (by linarith only [hu]) (mul_pos hn0 hκ).le
  have k3 : 0 ≤ 4 * u * κ / (n * (n - 1)) :=
    div_nonneg (mul_nonneg (by linarith only [hu0]) hκ.le) (denom_pos hn).le
  unfold sizeRate
  linarith only [k1, k2, k3]

/-- `pot κ` is a supersolution for the kernel of the increments. -/
theorem pot_step (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 2 ≤ n) {κ : ℝ} (hκ : 2 ≤ κ) {w : ℕ} (hw1 : 1 ≤ w) :
    upProb u n (w + 1) * pot κ (w + 1) + (1 - upProb u n w - downProb u n (w + 1)) * pot κ w +
      downProb u n w * pot κ (w - 1) ≤ sizeRate u n κ * pot κ w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := denom_pos hn
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hnκ : 0 < (n : ℝ) * κ := mul_pos (by linarith only [hn']) hκ0
  have hG : 0 ≤ 1 - u := by linarith only [hu]
  have a1 : (n : ℝ) ≠ 0 := (by linarith only [hn'] : (0 : ℝ) < n).ne'
  have a2 : (n : ℝ) - 1 ≠ 0 := (by linarith only [hn'] : (0 : ℝ) < n - 1).ne'
  have a3 : κ ≠ 0 := hκ0.ne'
  have e1 : upProb u n (w + 1) = 2 * (1 - u) * (w + 1) * (n - (w + 1)) / (n * (n - 1)) := by
    rw [upProb, Nat.cast_add, Nat.cast_one]
  have e2 : downProb u n (w + 1) = u * (w + 1) * w / (n * (n - 1)) := by
    rw [downProb, Nat.cast_add, Nat.cast_one, show (w : ℝ) + 1 - 1 = w by ring]
  rw [e1, e2, pot_succ hw1]
  refine sub_nonneg.1 ?_
  obtain h1 | h1 | h1 : w = 1 ∨ w = 2 ∨ 3 ≤ w := by omega
  · have hx : (w : ℝ) = 1 := by exact_mod_cast h1
    have d0 : downProb u n w = 0 := by rw [h1, downProb_one]
    have p0 : pot κ w = κ := by rw [h1, pot_one]
    have k1 : 0 ≤ u * κ ^ 2 := mul_nonneg hu0.le (sq_nonneg κ)
    have k2 : 0 ≤ u * κ := mul_nonneg hu0.le hκ0.le
    have key : 0 ≤ (2 * (1 - u) + 4 * u * κ ^ 2 + 2 * u * κ) / (n * (n - 1)) :=
      div_nonneg (by linarith only [hG, k1, k2]) hD.le
    rw [d0, p0, zero_mul, add_zero, upProb, sizeRate, hx]
    refine key.trans_eq ?_
    field_simp
    ring
  · have hx : (w : ℝ) = 2 := by exact_mod_cast h1
    have p0 : pot κ w = 1 / 2 := by
      rw [pot_of_ne (show w ≠ 1 by omega), hx]
      norm_num
    have p1 : pot κ (w - 1) = κ := by rw [show w - 1 = 1 by omega, pot_one]
    have d0 : downProb u n w = 2 * u / (n * (n - 1)) := by
      rw [downProb, hx]
      ring
    have key : 0 ≤ (1 - u) / (n * κ) + 3 * u / (n * (n - 1)) :=
      add_nonneg (div_nonneg hG hnκ.le) (div_nonneg (by linarith only [hu0]) hD.le)
    rw [d0, p0, p1, upProb, sizeRate, hx]
    refine key.trans_eq ?_
    field_simp
    ring
  · have hx : (3 : ℝ) ≤ w := by exact_mod_cast h1
    have b0 : (w : ℝ) ≠ 0 := (by linarith only [hx] : (0 : ℝ) < w).ne'
    have b1 : (w : ℝ) - 1 ≠ 0 := (by linarith only [hx] : (0 : ℝ) < w - 1).ne'
    have b2 : (w : ℝ) - 2 ≠ 0 := (by linarith only [hx] : (0 : ℝ) < w - 2).ne'
    have b3 : (w : ℝ) + 1 ≠ 0 := (by linarith only [hx] : (0 : ℝ) < w + 1).ne'
    have p0 : pot κ w = 1 / (w * (w - 1)) := pot_of_ne (show w ≠ 1 by omega) κ
    have p1 : pot κ (w - 1) = 1 / ((w - 1) * (w - 2)) := by
      rw [pot_of_ne (show w - 1 ≠ 1 by omega), Nat.cast_sub hw1, Nat.cast_one, show (w : ℝ) - 1 - 1 = w - 2 by ring]
    have k1 : 2 * (w : ℝ) / (w - 2) ≤ 6 := by
      rw [div_le_iff₀ (by linarith only [hx])]
      linarith only [hx]
    have k2 : 0 ≤ u * (4 * κ - 2 * w / (w - 2)) := mul_nonneg hu0.le (by linarith only [k1, hκ])
    have key : 0 ≤ (2 * (1 - u) / (n * κ) + u * (4 * κ - 2 * w / (w - 2)) / (n * (n - 1))) / (w * (w - 1)) :=
      div_nonneg (add_nonneg (div_nonneg (by linarith only [hG]) hnκ.le) (div_nonneg k2 hD.le))
        (mul_nonneg (by linarith only [hx]) (by linarith only [hx]))
    rw [p0, p1, upProb, downProb, sizeRate]
    refine key.trans_eq ?_
    field_simp
    ring

/-- One gate lowers increments with the profile `pot κ` by the factor `sizeRate`. -/
theorem abs_inc_sizeOp_le (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) {κ A : ℝ} (hκ : 2 ≤ κ) (hA : 0 ≤ A) {h : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w < n → |inc h w| ≤ A * pot κ w) {w : ℕ} (hw1 : 1 ≤ w) (hw : w < n) :
    |inc (sizeOp u n h) w| ≤ A * sizeRate u n κ * pot κ w := by
  have c1 : 0 ≤ upProb u n (w + 1) := upProb_nonneg hu (by omega) hw
  have c2 : 0 ≤ 1 - upProb u n w - downProb u n (w + 1) := by
    linarith only [up_add_down_succ_le hu0 hu hn hw]
  have c3 : 0 ≤ downProb u n w := downProb_nonneg hu0 (by omega) w
  have t1 : |upProb u n (w + 1) * inc h (w + 1)| ≤ upProb u n (w + 1) * (A * pot κ (w + 1)) := by
    rcases Nat.lt_or_ge (w + 1) n with h1 | h1
    · rw [abs_mul, abs_of_nonneg c1]
      exact mul_le_mul_of_nonneg_left (hh _ (by omega) h1) c1
    · have e : upProb u n (w + 1) = 0 := by rw [show w + 1 = n by omega, upProb_self]
      rw [e, zero_mul, zero_mul, abs_zero]
  have t2 : |(1 - upProb u n w - downProb u n (w + 1)) * inc h w| ≤
      (1 - upProb u n w - downProb u n (w + 1)) * (A * pot κ w) := by
    rw [abs_mul, abs_of_nonneg c2]
    exact mul_le_mul_of_nonneg_left (hh w hw1 hw) c2
  have t3 : |downProb u n w * inc h (w - 1)| ≤ downProb u n w * (A * pot κ (w - 1)) := by
    obtain h1 | h1 : w = 1 ∨ 2 ≤ w := by omega
    · have e : downProb u n w = 0 := by rw [h1, downProb_one]
      rw [e, zero_mul, zero_mul, abs_zero]
    · rw [abs_mul, abs_of_nonneg c3]
      exact mul_le_mul_of_nonneg_left (hh _ (by omega) (by omega)) c3
  have k := mul_le_mul_of_nonneg_left (pot_step hu0 hu (by omega : 2 ≤ n) hκ hw1) hA
  rw [inc_sizeOp h w hw1]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  linarith only [k]

/-- The sum of `pot κ` over `1, …, w - 1`. -/
def potSum (κ : ℝ) (w : ℕ) : ℝ := if w = 1 then 0 else κ + 1 - 1 / (w - 1)

theorem potSum_succ (κ : ℝ) {w : ℕ} (hw : 1 ≤ w) : potSum κ (w + 1) = potSum κ w + pot κ w := by
  have e : potSum κ (w + 1) = κ + 1 - 1 / w := by
    rw [potSum, ite_eq_right (show ¬ w + 1 = 1 by omega), Nat.cast_add, Nat.cast_one, show (w : ℝ) + 1 - 1 = w by ring]
  obtain h1 | h1 : w = 1 ∨ 2 ≤ w := by omega
  · have hx : (w : ℝ) = 1 := by exact_mod_cast h1
    have p0 : pot κ w = κ := by rw [h1, pot_one]
    rw [e, p0, potSum, ite_eq_left h1, hx]
    ring
  · have hx : (2 : ℝ) ≤ w := by exact_mod_cast h1
    have b0 : (w : ℝ) ≠ 0 := (by linarith only [hx] : (0 : ℝ) < w).ne'
    have b1 : (w : ℝ) - 1 ≠ 0 := (by linarith only [hx] : (0 : ℝ) < w - 1).ne'
    have a : 1 / ((w : ℝ) - 1) * (w - 1) = 1 := one_div_mul_cancel b1
    have b : 1 / (w : ℝ) * w = 1 := one_div_mul_cancel b0
    have c : 1 / ((w : ℝ) - 1) - 1 / w = 1 / (w * (w - 1)) := by
      rw [eq_div_iff (mul_ne_zero b0 b1)]
      linear_combination (w : ℝ) * a - ((w : ℝ) - 1) * b
    rw [e, potSum, ite_eq_right (show ¬ w = 1 by omega), pot_of_ne (show w ≠ 1 by omega), ← c]
    ring

theorem potSum_mem {κ : ℝ} (hκ : 0 ≤ κ) {w : ℕ} (hw : 1 ≤ w) : 0 ≤ potSum κ w ∧ potSum κ w ≤ κ + 1 := by
  obtain h1 | h1 : w = 1 ∨ 2 ≤ w := by omega
  · rw [potSum, ite_eq_left h1]
    exact ⟨le_rfl, by linarith only [hκ]⟩
  · have hx : (2 : ℝ) ≤ w := by exact_mod_cast h1
    have k1 : 0 ≤ 1 / ((w : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [hx])
    have k2 : 1 / ((w : ℝ) - 1) ≤ 1 := (div_le_one (by linarith only [hx])).2 (by linarith only [hx])
    rw [potSum, ite_eq_right (show ¬ w = 1 by omega)]
    exact ⟨by linarith only [k2, hκ], by linarith only [k1]⟩

/-- Increments with the profile `pot κ`, summed. -/
theorem abs_sub_le_potSum {κ A : ℝ} {h : ℕ → ℝ} (hh : ∀ w, 1 ≤ w → w < n → |inc h w| ≤ A * pot κ w) {v : ℕ}
    (hv1 : 1 ≤ v) (w : ℕ) (hvw : v ≤ w) : w ≤ n → |h v - h w| ≤ A * (potSum κ w - potSum κ v) := by
  induction w, hvw using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self, sub_self, mul_zero, abs_zero]
  | succ w hvw ih =>
    intro hw
    have i1 := ih (by omega)
    have i2 := hh w (by omega) (by omega)
    have i3 : |h v - h (w + 1)| ≤ |h v - h w| + |h w - h (w + 1)| := abs_sub_le _ _ _
    rw [abs_sub_comm (h w)] at i3
    rw [potSum_succ κ (show 1 ≤ w by omega)]
    unfold inc at i2
    linarith only [i1, i2, i3]

theorem abs_sub_le_of_inc {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) {h : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w < n → |inc h w| ≤ A * pot κ w) {v w : ℕ} (hv1 : 1 ≤ v) (hv : v ≤ n) (hw1 : 1 ≤ w)
    (hw : w ≤ n) : |h v - h w| ≤ A * (κ + 1) := by
  have hv2 := potSum_mem hκ hv1
  have hw2 := potSum_mem hκ hw1
  rcases le_total v w with hvw | hvw
  · exact (abs_sub_le_potSum hh hv1 w hvw hw).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hv2.1, hw2.2]) hA)
  · rw [abs_sub_comm]
    exact (abs_sub_le_potSum hh hw1 v hvw hv).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hw2.1, hv2.2]) hA)

/-- `1/√w` is below the profile, up to the factor `n √n`. -/
theorem one_div_sqrt_le {κ : ℝ} (hκ : 1 ≤ κ) {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n) :
    1 / √(w : ℝ) ≤ n * √n * pot κ w := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hwn : (w : ℝ) ≤ n := by exact_mod_cast hw
  have hr : √(w : ℝ) * √w = w := Real.mul_self_sqrt (by linarith only [hw'])
  have hr0 : 0 < √(w : ℝ) := Real.sqrt_pos.2 (by linarith only [hw'])
  have hrn : √(w : ℝ) ≤ √n := Real.sqrt_le_sqrt hwn
  have k1 : (w : ℝ) * √w ≤ n * √n := mul_le_mul hwn hrn hr0.le (by linarith only [hw', hwn])
  obtain h1 | h1 : w = 1 ∨ 2 ≤ w := by omega
  · have hx : (w : ℝ) = 1 := by exact_mod_cast h1
    have p0 : pot κ w = κ := by rw [h1, pot_one]
    rw [hx, Real.sqrt_one, one_mul] at k1
    rw [p0, hx, Real.sqrt_one, div_one]
    exact one_le_mul_of_one_le_of_one_le k1 hκ
  · have hx : (2 : ℝ) ≤ w := by exact_mod_cast h1
    have hD : 0 < (w : ℝ) * (w - 1) := mul_pos (by linarith only [hx]) (by linarith only [hx])
    rw [pot_of_ne (show w ≠ 1 by omega), mul_one_div, div_le_div_iff₀ hr0 hD, one_mul]
    have k2 := mul_le_mul_of_nonneg_right k1 hr0.le
    have k3 : (w : ℝ) * √w * √w = w * w := by rw [mul_assoc, hr]
    linarith only [k2, k3, hw']

/-- **The size chain forgets the start**: smoothing for `s ≈ n/8` gates, then contraction. -/
theorem abs_iterate_sub_le_size (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 100 ≤ n) {κ : ℝ} (hκ : 2 ≤ κ) {h : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w ≤ n → |h w| ≤ 1) {s t : ℕ} (hs : n ≤ 8 * s) (hs' : 8 * s ≤ n + 8) {v w : ℕ} (hv1 : 1 ≤ v)
    (hv : v ≤ n) (hw1 : 1 ≤ w) (hw : w ≤ n) :
    |(sizeOp u n)^[t + s] h v - (sizeOp u n)^[t + s] h w| ≤
      8 * √(6 / u) * (n * √n) * (κ + 1) * sizeRate u n κ ^ t := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hR : 0 ≤ sizeRate u n κ := sizeRate_nonneg hu0 hu (by omega) hκ0
  have h6 : 0 ≤ 6 / u := div_nonneg (by norm_num) hu0.le
  have hB : 0 ≤ 8 * √(6 / u) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨A, hAe⟩ : ∃ A, A = 8 * √(6 / u) * (n * √(n : ℝ)) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    rw [hAe]
    exact mul_nonneg hB (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have h0 : ∀ x, 1 ≤ x → x < n → |inc ((sizeOp u n)^[s] h) x| ≤ A * pot κ x := fun x hx1 hx => by
    have k1 := abs_inc_iterate_le hu0 hu hn hh hs hs' hx1 hx
    have k2 : √(6 / (u * x)) = √(6 / u) * (1 / √(x : ℝ)) := by
      rw [← div_div, Real.sqrt_div h6, mul_one_div]
    have k3 := mul_le_mul_of_nonneg_left (one_div_sqrt_le (n := n) (by linarith only [hκ] : 1 ≤ κ) hx1 hx.le) hB
    rw [k2] at k1
    rw [hAe]
    linarith only [k1, k3]
  rw [Function.iterate_add_apply]
  obtain ⟨f, hf⟩ : ∃ f, f = (sizeOp u n)^[s] h := ⟨_, rfl⟩
  rw [← hf] at h0 ⊢
  have ht : ∀ j x, 1 ≤ x → x < n → |inc ((sizeOp u n)^[j] f) x| ≤ A * sizeRate u n κ ^ j * pot κ x := by
    intro j
    induction j with
    | zero =>
      intro x hx1 hx
      rw [Function.iterate_zero, id_eq, pow_zero, mul_one]
      exact h0 x hx1 hx
    | succ j ih =>
      intro x hx1 hx
      rw [Function.iterate_succ_apply']
      exact (abs_inc_sizeOp_le hu0 hu (by omega) hκ (mul_nonneg hA (pow_nonneg hR j)) ih hx1 hx).trans_eq (by ring)
  refine (abs_sub_le_of_inc hκ0.le (mul_nonneg hA (pow_nonneg hR t)) (ht t) hv1 hv hw1 hw).trans_eq ?_
  rw [hAe]
  ring

end StrongDesign.PairSize

end
