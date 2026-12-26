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

end StrongDesign.PairSize

end
