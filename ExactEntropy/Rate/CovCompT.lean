import ExactEntropy.MeanChannel
import ExactEntropy.EulerMaclaurin
import RqcLean.Analysis.ExpLog
import RqcLean.Analysis.EulerMaclaurin

/-!
# Rate note §6: scalar lemmas for `Rate/CovComp.lean` (harmonic numbers, exponential bounds)

Helpers for `Rate/CovComp.lean` (the `Δ_I`, `Δ_II` bounds), kept separate for size:
* harmonic numbers: `H (n+1) = H n + 1/(n+1)`, `3.3807 ≤ H_d ≤ 3.3808 + (d − 16)/17` for `d ≥ 16`;
* exponential bounds: `|e^δ − 1| ≤ |δ|e^{|δ|}`, `(1 ± y)^t` against `e^{±ty}`;
* the two parts of `Δ_II` in abstract form (`cc_DII1`, `cc_DII2`), used by the `Δ_II` bound's
  analogue in `Rate3.Boundary`.
-/

open Real Finset

noncomputable section

namespace Rate

/-! ## Harmonic numbers -/

theorem cc_H_succ (n : ℕ) :
    Rqc.EulerMaclaurin.H (n + 1) = Rqc.EulerMaclaurin.H n + 1 / ((n : ℝ) + 1) := by
  unfold Rqc.EulerMaclaurin.H
  rw [sum_Icc_succ_top (by omega)]
  push_cast; ring

theorem cc_H16 : Rqc.EulerMaclaurin.H 16 = 2436559 / 720720 := by
  norm_num [Rqc.EulerMaclaurin.H, Finset.sum_Icc_succ_top]

theorem cc_H_le (j : ℕ) : Rqc.EulerMaclaurin.H (16 + j) ≤ Rqc.EulerMaclaurin.H 16 + (j : ℝ) / 17 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [show 16 + (n + 1) = (16 + n) + 1 by omega, cc_H_succ (16 + n)]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : 1 / (((16 + n : ℕ) : ℝ) + 1) ≤ 1 / 17 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
    push_cast at h1 ⊢
    linarith

theorem cc_H_ge (j : ℕ) : Rqc.EulerMaclaurin.H 16 ≤ Rqc.EulerMaclaurin.H (16 + j) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [show 16 + (n + 1) = (16 + n) + 1 by omega, cc_H_succ (16 + n)]
    have : 0 ≤ 1 / (((16 + n : ℕ) : ℝ) + 1) := by positivity
    linarith

/-- `3.3807 ≤ H_{k+2} ≤ 3.3808 + (k − 14)/17` for `k ≥ 14` -/
theorem cc_H_bounds (k : ℕ) (hk : 14 ≤ k) :
    3.3807 ≤ Rqc.EulerMaclaurin.H (k + 2) ∧
      Rqc.EulerMaclaurin.H (k + 2) ≤ 3.3808 + ((k : ℝ) - 14) / 17 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 14 + j := ⟨k - 14, by omega⟩
  rw [show 14 + j + 2 = 16 + j by omega]
  have h1 := cc_H_le j
  have h2 := cc_H_ge j
  rw [cc_H16] at h1 h2
  push_cast
  constructor
  · linarith
  · have : ((14 : ℝ) + j - 14) / 17 = (j : ℝ) / 17 := by ring
    rw [this]; linarith

/-! ## Exponential bounds -/

/-- `|e^δ − 1| ≤ |δ| e^{|δ|}` -/
theorem cc_exp_sub_one (δ : ℝ) : |exp δ - 1| ≤ |δ| * exp |δ| := by
  have h := Rqc.abs_exp_neg_sub_one_le (-δ)
  simpa only [neg_neg, abs_neg] using h

/-- `e^{ty}(1 − ty²/2) ≤ (1+y)^t ≤ e^{ty}` for `0 ≤ y ≤ 1` -/
theorem cc_pow_plus {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℕ) :
    exp (t * y) * (1 - t * (y ^ 2 / 2)) ≤ (1 + y) ^ t ∧ (1 + y) ^ t ≤ exp (t * y) := by
  have hup : 1 + y ≤ exp y := by linarith [add_one_le_exp y]
  have hlow : 1 - y ^ 2 / 2 ≤ (1 + y) * exp (-y) := by
    have hb := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
      (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hy0] at hb
    have := (abs_le.1 hb).1
    have hy3 : 0 ≤ y ^ 3 := by positivity
    nlinarith [mul_nonneg hy0 hy3, mul_nonneg hy3 (by linarith : (0 : ℝ) ≤ 1 - y)]
  constructor
  · have e : (1 + y) ^ t = exp (t * y) * ((1 + y) * exp (-y)) ^ t := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← exp_add]
      rw [show (t : ℝ) * y + t * -y = 0 by ring, exp_zero, mul_one]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hB := one_add_mul_le_pow (a := -(y ^ 2 / 2)) (by nlinarith) t
    have hP : (1 + -(y ^ 2 / 2)) ^ t ≤ ((1 + y) * exp (-y)) ^ t :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) t
    have : (1 : ℝ) - t * (y ^ 2 / 2) = 1 + t * -(y ^ 2 / 2) := by ring
    rw [this]; exact hB.trans hP
  · calc (1 + y) ^ t ≤ exp y ^ t := pow_le_pow_left₀ (by linarith) hup t
      _ = exp (t * y) := (Real.exp_nat_mul y t).symm

/-- `e^{−ty}(1 − t y²(1+y)/2) ≤ (1−y)^t ≤ e^{−ty}` for `0 ≤ y ≤ 1/2` -/
theorem cc_pow_minus {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (t : ℕ) :
    exp (-(t * y)) * (1 - t * (y ^ 2 * (1 + y) / 2)) ≤ (1 - y) ^ t ∧
      (1 - y) ^ t ≤ exp (-(t * y)) := by
  have hup : 1 - y ≤ exp (-y) := by linarith [add_one_le_exp (-y)]
  have hlow : 1 - y ^ 2 * (1 + y) / 2 ≤ (1 - y) * exp y := by
    have h := Real.quadratic_le_exp_of_nonneg hy0
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - y)
    nlinarith
  constructor
  · have e : (1 - y) ^ t = exp (-(t * y)) * ((1 - y) * exp y) ^ t := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← exp_add]
      rw [show -((t : ℝ) * y) + t * y = 0 by ring, exp_zero, mul_one]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hy2 : y ^ 2 * (1 + y) / 2 ≤ 1 := by nlinarith
    have hB := one_add_mul_le_pow (a := -(y ^ 2 * (1 + y) / 2)) (by nlinarith [sq_nonneg y]) t
    have hP : (1 + -(y ^ 2 * (1 + y) / 2)) ^ t ≤ ((1 - y) * exp y) ^ t :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) t
    have : (1 : ℝ) - t * (y ^ 2 * (1 + y) / 2) = 1 + t * -(y ^ 2 * (1 + y) / 2) := by ring
    rw [this]; exact hB.trans hP
  · calc (1 - y) ^ t ≤ exp (-y) ^ t := pow_le_pow_left₀ (by linarith) hup t
      _ = exp (-(t * y)) := by rw [← Real.exp_nat_mul]; ring_nf

/-! ## The two parts of `Δ_II` in abstract form -/

/-- first part of `Δ_II`: with `B = (1+y)^{t−1}`, `|B − e^{ty}| ≤ e^{ty} y(1 + ty/2)` and
`|P − 3y/2| ≤ y r` (Lemma P1),
`|N(t(1+y)^{t−1}P − (3/2)(ty)e^{ty})| ≤ N t y e^{ty}[(1 + ty/2) y (3/2 + r) + r]` -/
theorem cc_DII1 {N y P r : ℝ} {t : ℕ} (ht : 1 ≤ t) (hN : 0 ≤ N) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hP : |P - 3 / 2 * y| ≤ y * r) :
    |N * (t * (1 + y) ^ (t - 1) * P - 3 / 2 * (t * y) * exp (t * y))|
      ≤ N * t * y * exp (t * y) * ((1 + t * y / 2) * y * (3 / 2 + r) + r) := by
  obtain ⟨hlo, hhi⟩ := cc_pow_plus hy0 hy1 t
  set E := exp ((t : ℝ) * y) with hE
  set Bp := (1 + y) ^ (t - 1) with hBp
  have hBt : (1 + y) ^ t = Bp * (1 + y) := by
    rw [hBp, ← pow_succ]; congr 1; omega
  rw [hBt] at hlo hhi
  have hB0 : 0 ≤ Bp := by positivity
  have hE0 : 0 < E := exp_pos _
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hBE : Bp ≤ E := by nlinarith
  have hEB : E - Bp ≤ E * (y * (1 + t * y / 2)) := by
    have h1 : E - Bp ≤ (E - Bp) * (1 + y) := by nlinarith
    nlinarith
  have hBabs : |Bp - E| ≤ E * (y * (1 + t * y / 2)) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hEB
  have hPabs : |P| ≤ y * (3 / 2 + r) := by
    have := abs_sub_abs_le_abs_sub P (3 / 2 * y)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2 * y)] at this
    linarith
  have e : N * (t * Bp * P - 3 / 2 * (t * y) * E)
      = N * t * ((Bp - E) * P + E * (P - 3 / 2 * y)) := by ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg hN, abs_of_nonneg ht0]
  have h1 : |(Bp - E) * P + E * (P - 3 / 2 * y)|
      ≤ E * (y * (1 + t * y / 2)) * (y * (3 / 2 + r)) + E * (y * r) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hBabs hPabs (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_pos hE0]; exact mul_le_mul_of_nonneg_left hP hE0.le
  calc N * t * |(Bp - E) * P + E * (P - 3 / 2 * y)|
      ≤ N * t * (E * (y * (1 + t * y / 2)) * (y * (3 / 2 + r)) + E * (y * r)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hN ht0)
    _ = N * t * y * E * ((1 + t * y / 2) * y * (3 / 2 + r) + r) := by ring

/-- second part of `Δ_II`: `|N(t(1−y)^{t−1}P + tK e^{−ty})| ≤ N t (y/(1−y) M + R)` when
`|P + K| ≤ R`, `|P| ≤ M`, `0 ≤ y ≤ 1/2`, `ty ≤ 1` -/
theorem cc_DII2 {N y P K R M : ℝ} {t : ℕ} (ht : 1 ≤ t) (hN : 0 ≤ N) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1 / 2) (hty : t * y ≤ 1) (hPK : |P + K| ≤ R) (hPM : |P| ≤ M) :
    |N * (t * (1 - y) ^ (t - 1) * P + t * K * exp (-(t * y)))|
      ≤ N * t * (y / (1 - y) * M + R) := by
  obtain ⟨hlo, hhi⟩ := cc_pow_minus hy0 hy1 t
  set E := exp (-((t : ℝ) * y)) with hE
  set Bp := (1 - y) ^ (t - 1) with hBp
  have hBt : (1 - y) ^ t = Bp * (1 - y) := by
    rw [hBp, ← pow_succ]; congr 1; omega
  rw [hBt] at hlo hhi
  have hB0 : 0 ≤ Bp := pow_nonneg (by linarith) _
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := by rw [hE, exp_le_one_iff]; have := t.cast_nonneg (α := ℝ); nlinarith
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have h1y : 0 < 1 - y := by linarith
  -- `Bp − E ≤ y/(1−y)`
  have hup : Bp - E ≤ y / (1 - y) := by
    rw [le_div_iff₀ h1y]
    nlinarith
  -- `E − Bp ≤ y/(1−y)`
  have hdown : E - Bp ≤ y / (1 - y) := by
    have hBB : Bp * (1 - y) ≤ Bp := by nlinarith
    have hq : t * (y ^ 2 * (1 + y) / 2) ≤ y := by
      have : (t : ℝ) * (y ^ 2 * (1 + y) / 2) = (t * y) * (y * (1 + y) / 2) := by ring
      rw [this]
      have h2 : y * (1 + y) / 2 ≤ 1 := by nlinarith
      calc (t * y) * (y * (1 + y) / 2) ≤ 1 * (y * (1 + y) / 2) :=
            mul_le_mul_of_nonneg_right hty (by positivity)
        _ ≤ y := by nlinarith
    have : E - Bp ≤ y := by nlinarith
    have : y ≤ y / (1 - y) := by rw [le_div_iff₀ h1y]; nlinarith
    linarith
  have hBabs : |Bp - E| ≤ y / (1 - y) := abs_sub_le_iff.2 ⟨hup, hdown⟩
  have e : N * (t * Bp * P + t * K * E) = N * t * ((Bp - E) * P + E * (P + K)) := by ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg hN, abs_of_nonneg ht0]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hN ht0)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul hBabs hPM (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_pos hE0]
    calc E * |P + K| ≤ 1 * |P + K| := mul_le_mul_of_nonneg_right hE1 (abs_nonneg _)
      _ ≤ R := by rw [one_mul]; exact hPK

end Rate
