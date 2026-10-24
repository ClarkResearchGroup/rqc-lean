import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import RqcLean.Analysis.ExpLog

/-!
# Scalar cores of the second and third moment bounds

Pure real-number statements; the process formulas (`Em2_exact`, `Em3_exact`) are plugged in later.

* `Variance.Em2_scalar_le` : `(d+1)/2 ζ₍₂₎^t - (d-1)/2 ζ₍₁,₁₎^t ≤ (1+τ) e^{τ/d}`,
  `ζ₍₂₎ = 1 + p₂/(d(d+1))`, `ζ₍₁,₁₎ = 1 - p₂/(d(d-1))`, `τ = d p₂ t/(d²-1)`.
* `Variance.m3_newton_scalar` / `Em3_scalar_le` : `(1/d)[n₃ ζ₃^t - n₂₁ ζ₂₁^t + n₁₁₁ ζ₁₁₁^t]
  ≤ [1 + (3+ε)τ + 1.83 τ²] e^{3τ/d}`, and `Em3_scalar_le_simple` (`≤ 1.83 (1+τ)² e^{3τ/d}`).
-/

open Finset Real

namespace Variance

/-! ## Geometric sums `Σ_{i<n} a^i b^{n-1-i}` (divided differences of `y ↦ y^n`) -/

/-- `geo n a b = Σ_{i<n} a^i b^{n-1-i}`, so that `geo n a b * (a - b) = a^n - b^n`. -/
def geo (n : ℕ) (a b : ℝ) : ℝ := ∑ i ∈ range n, a ^ i * b ^ (n - 1 - i)

lemma geo_mul (n : ℕ) (a b : ℝ) : geo n a b * (a - b) = a ^ n - b ^ n :=
  geom_sum₂_mul a b n

lemma geo_comm (n : ℕ) (a b : ℝ) : geo n a b = geo n b a := by
  unfold geo
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < n := mem_range.mp hi
  have h1 : n - 1 - (n - 1 - i) = i := by omega
  simp only [h1]
  rw [mul_comm]

lemma geo_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : 0 ≤ geo n a b :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)

lemma geo_le {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ham : a ≤ m) (hbm : b ≤ m) (n : ℕ) :
    geo n a b ≤ n * m ^ (n - 1) := by
  have key : ∀ i ∈ range n, a ^ i * b ^ (n - 1 - i) ≤ m ^ (n - 1) := by
    intro i hi
    have hi' : i < n := mem_range.mp hi
    calc a ^ i * b ^ (n - 1 - i) ≤ m ^ i * m ^ (n - 1 - i) :=
          mul_le_mul (pow_le_pow_left₀ ha ham _) (pow_le_pow_left₀ hb hbm _)
            (pow_nonneg hb _) (pow_nonneg (ha.trans ham) _)
      _ = m ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  calc geo n a b ≤ ∑ _i ∈ range n, m ^ (n - 1) := sum_le_sum key
    _ = n * m ^ (n - 1) := by simp

lemma sum_range_real (n : ℕ) : (∑ i ∈ range n, (i : ℝ)) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

/-- Second divided difference of `y ↦ y^t` as an explicit nonnegative sum. -/
lemma second_diff (t : ℕ) (y0 y1 y2 : ℝ) :
    (y2 - y0) * (∑ i ∈ range t, y1 ^ (t - 1 - i) * geo i y2 y0)
      = geo t y2 y1 - geo t y0 y1 := by
  rw [mul_sum]
  have key : ∀ i ∈ range t, (y2 - y0) * (y1 ^ (t - 1 - i) * geo i y2 y0)
      = y2 ^ i * y1 ^ (t - 1 - i) - y0 ^ i * y1 ^ (t - 1 - i) := by
    intro i _
    linear_combination y1 ^ (t - 1 - i) * geo_mul i y2 y0
  rw [sum_congr rfl key, sum_sub_distrib]
  rfl

lemma second_diff_bounds (t : ℕ) {y0 y1 y2 : ℝ} (h0 : 0 ≤ y0) (h01 : y0 ≤ y1) (h1 : y1 ≤ 1)
    (h2 : 1 ≤ y2) :
    0 ≤ (∑ i ∈ range t, y1 ^ (t - 1 - i) * geo i y2 y0) ∧
    (∑ i ∈ range t, y1 ^ (t - 1 - i) * geo i y2 y0) ≤ (t * (t - 1) / 2) * y2 ^ t := by
  have hy1 : 0 ≤ y1 := h0.trans h01
  have hy2 : 0 ≤ y2 := le_trans zero_le_one h2
  refine ⟨sum_nonneg fun i _ => mul_nonneg (pow_nonneg hy1 _) (geo_nonneg hy2 h0 _), ?_⟩
  have key : ∀ i ∈ range t, y1 ^ (t - 1 - i) * geo i y2 y0 ≤ (i : ℝ) * y2 ^ t := by
    intro i hi
    have hi' : i < t := mem_range.mp hi
    have g1 : geo i y2 y0 ≤ i * y2 ^ (i - 1) :=
      geo_le hy2 h0 (le_refl _) (h01.trans (h1.trans h2)) i
    have g2 : y2 ^ (i - 1) ≤ y2 ^ t := pow_le_pow_right₀ h2 (by omega)
    have g3 : y1 ^ (t - 1 - i) ≤ 1 := pow_le_one₀ hy1 h1
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    calc y1 ^ (t - 1 - i) * geo i y2 y0 ≤ 1 * geo i y2 y0 :=
          mul_le_mul_of_nonneg_right g3 (geo_nonneg hy2 h0 _)
      _ ≤ i * y2 ^ (i - 1) := by rw [one_mul]; exact g1
      _ ≤ i * y2 ^ t := mul_le_mul_of_nonneg_left g2 hi0
  calc _ ≤ ∑ i ∈ range t, (i : ℝ) * y2 ^ t := sum_le_sum key
    _ = (∑ i ∈ range t, (i : ℝ)) * y2 ^ t := by rw [sum_mul]
    _ = (t * (t - 1) / 2) * y2 ^ t := by
      congr 1; have := sum_range_real t; linarith

/-- Newton form for three nodes `y0 ≤ y1 ≤ 1 ≤ y2` and weights of total mass one. -/
lemma newton3 (t : ℕ) {y0 y1 y2 w0 w1 w2 : ℝ} (h0 : 0 ≤ y0) (h01 : y0 ≤ y1) (h1 : y1 ≤ 1)
    (h2 : 1 ≤ y2) (hw : w0 + w1 + w2 = 1)
    (hc1 : 0 ≤ w1 * (y1 - y0) + w2 * (y2 - y0)) (hc2 : 0 ≤ w2 * (y2 - y0) * (y2 - y1)) :
    w0 * y0 ^ t + w1 * y1 ^ t + w2 * y2 ^ t
      ≤ y0 ^ t + (w1 * (y1 - y0) + w2 * (y2 - y0)) * t
        + (w2 * (y2 - y0) * (y2 - y1)) * ((t * (t - 1) / 2) * y2 ^ t) := by
  have hy1 : 0 ≤ y1 := h0.trans h01
  have hy2 : 0 ≤ y2 := le_trans zero_le_one h2
  set P := geo t y1 y0 with hP
  set G := geo t y2 y1 with hG
  set M := ∑ i ∈ range t, y1 ^ (t - 1 - i) * geo i y2 y0 with hM
  have e1 : P * (y1 - y0) = y1 ^ t - y0 ^ t := geo_mul t y1 y0
  have e2 : G * (y2 - y1) = y2 ^ t - y1 ^ t := geo_mul t y2 y1
  have e3 : (y2 - y0) * M = G - P := by
    rw [hM, second_diff, geo_comm t y0 y1]
  have hY1 : y1 ^ t = y0 ^ t + P * (y1 - y0) := by linarith
  have hG' : G = P + (y2 - y0) * M := by linarith
  have hY2 : y2 ^ t = y1 ^ t + G * (y2 - y1) := by linarith
  have key : w0 * y0 ^ t + w1 * y1 ^ t + w2 * y2 ^ t
      = y0 ^ t + (w1 * (y1 - y0) + w2 * (y2 - y0)) * P + (w2 * (y2 - y0) * (y2 - y1)) * M := by
    have hw' : w0 = 1 - w1 - w2 := by linarith
    rw [hY2, hG', hY1, hw']; ring
  have hPle : P ≤ t := by
    have := geo_le hy1 h0 h1 (h01.trans h1) t
    simpa [hP] using this
  obtain ⟨hM0, hM1⟩ := second_diff_bounds t h0 h01 h1 h2
  rw [key]
  have := mul_le_mul_of_nonneg_left hPle hc1
  have := mul_le_mul_of_nonneg_left hM1 hc2
  linarith

/-! ## The second moment -/

lemma m2_final {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    1 + s * (d + 1) * exp (s - s / d) ≤ (1 + d * s) * exp s := by
  set E1 := exp (s - s / d) with hE1
  have hE1pos : 0 < E1 := exp_pos _
  have hF : exp s = E1 * exp (s / d) := by
    rw [hE1, ← exp_add]; congr 1; ring
  have hw : 1 + s / d ≤ exp (s / d) := by linarith [add_one_le_exp (s / d)]
  have hF1 : 1 + s ≤ exp s := by linarith [add_one_le_exp s]
  have hF2 : E1 * (1 + s / d) ≤ exp s := by
    rw [hF]; exact mul_le_mul_of_nonneg_left hw hE1pos.le
  have hbr : 0 ≤ 1 - E1 * (1 - s) := by
    by_cases hs1 : 1 ≤ s
    · nlinarith
    · replace hs1 := not_le.mp hs1
      have h1 : E1 ≤ exp s := exp_le_exp.mpr (by have : 0 ≤ s / d := by positivity
                                                 linarith)
      have h2 : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
      have h3 : 1 - s ≤ exp (-s) := by linarith [add_one_le_exp (-s)]
      have h4 : 0 ≤ 1 - s := by linarith
      have h5 : E1 * (1 - s) ≤ 1 :=
        calc E1 * (1 - s) ≤ exp s * (1 - s) := mul_le_mul_of_nonneg_right h1 h4
          _ ≤ exp s * exp (-s) := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
          _ = 1 := h2
      linarith
  have hds : d * (E1 * (1 + s / d)) = E1 * (d + s) := by field_simp
  have h5 : d * (E1 * (1 + s / d)) ≤ d * exp s := mul_le_mul_of_nonneg_left hF2 hd.le
  have h6 : s * (d * exp s - (d + 1) * E1) ≥ s * (E1 * (s - 1)) := by
    apply mul_le_mul_of_nonneg_left _ hs
    nlinarith
  nlinarith [mul_nonneg hs hbr]

/-- Exact `E m̂₂` (scalar form) is at most `(1+τ) e^{τ/d}`, `τ = d p₂ t/(d²-1)`. -/
theorem Em2_scalar_le (d p2 : ℝ) (t : ℕ) (hd : 1 < d) (hp0 : 0 ≤ p2) (hp1 : p2 < d * (d - 1)) :
    (d + 1) / 2 * (1 + p2 / (d * (d + 1))) ^ t - (d - 1) / 2 * (1 - p2 / (d * (d - 1))) ^ t
      ≤ (1 + d * p2 / (d ^ 2 - 1) * t) * exp (d * p2 / (d ^ 2 - 1) * t / d) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d + 1 := by linarith
  set y1 := 1 - p2 / (d * (d - 1)) with hy1
  set y2 := 1 + p2 / (d * (d + 1)) with hy2
  have hx1 : p2 / (d * (d - 1)) < 1 := (div_lt_one (by positivity)).mpr hp1
  have hx1' : 0 ≤ p2 / (d * (d - 1)) := by positivity
  have hx2 : 0 ≤ p2 / (d * (d + 1)) := by positivity
  have hy1pos : 0 < y1 := by rw [hy1]; linarith
  have hy1le : y1 ≤ 1 := by rw [hy1]; linarith
  have hy2ge : 1 ≤ y2 := by rw [hy2]; linarith
  have hdiff : (d + 1) / 2 * (y2 - y1) = p2 / (d - 1) := by
    rw [hy1, hy2]; field_simp; ring
  have hgeo : y2 ^ t - y1 ^ t ≤ t * y2 ^ (t - 1) * (y2 - y1) := by
    rw [← geo_mul]
    exact mul_le_mul_of_nonneg_right
      (geo_le (by linarith) hy1pos.le le_rfl (hy1le.trans hy2ge) t) (by linarith)
  have hy1t : y1 ^ t ≤ 1 := pow_le_one₀ hy1pos.le hy1le
  have hexp : y2 ^ (t - 1) ≤ exp (t * (p2 / (d * (d + 1)))) := by
    calc y2 ^ (t - 1) ≤ y2 ^ t := pow_le_pow_right₀ hy2ge (by omega)
      _ ≤ exp (p2 / (d * (d + 1))) ^ t := by
          apply pow_le_pow_left₀ (by linarith)
          rw [hy2]; linarith [add_one_le_exp (p2 / (d * (d + 1)))]
      _ = _ := by rw [← exp_nat_mul]
  have hE : (d + 1) / 2 * y2 ^ t - (d - 1) / 2 * y1 ^ t
      = y1 ^ t + (d + 1) / 2 * (y2 ^ t - y1 ^ t) := by ring
  have hstep : (d + 1) / 2 * (y2 ^ t - y1 ^ t) ≤ t * (p2 / (d - 1)) * exp (t * (p2 / (d * (d + 1)))) := by
    calc (d + 1) / 2 * (y2 ^ t - y1 ^ t) ≤ (d + 1) / 2 * (t * y2 ^ (t - 1) * (y2 - y1)) :=
          mul_le_mul_of_nonneg_left hgeo (by linarith)
      _ = t * y2 ^ (t - 1) * ((d + 1) / 2 * (y2 - y1)) := by ring
      _ = t * (p2 / (d - 1)) * y2 ^ (t - 1) := by rw [hdiff]; ring
      _ ≤ t * (p2 / (d - 1)) * exp (t * (p2 / (d * (d + 1)))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hs : 0 ≤ p2 * t / (d ^ 2 - 1) := by
    have : 0 < d ^ 2 - 1 := by nlinarith
    positivity
  have hfin := m2_final hd0 hs
  have hτ : d * p2 / (d ^ 2 - 1) * t = d * (p2 * t / (d ^ 2 - 1)) := by ring
  have hτ2 : d * p2 / (d ^ 2 - 1) * t / d = p2 * t / (d ^ 2 - 1) := by
    field_simp
  have hα : p2 * t / (d ^ 2 - 1) - p2 * t / (d ^ 2 - 1) / d = t * (p2 / (d * (d + 1))) := by
    have : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
    rw [this]; field_simp
  have hcoef : p2 * t / (d ^ 2 - 1) * (d + 1) = t * (p2 / (d - 1)) := by
    have : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
    rw [this]; field_simp
  rw [hτ2, hτ]
  rw [hα, hcoef] at hfin
  rw [hE]
  linarith

/-! ## The third moment -/

/-- `τ = d p₂ t/(d²-1)` (with `κ = d p₂/(d²-1)`). -/
noncomputable def tau (d p2 : ℝ) (t : ℕ) : ℝ := d * p2 / (d ^ 2 - 1) * t

/-- Exact per-step eigenvalue shifts `ζ_μ = 1 + a_μ` for `μ = (3), (2,1), (1,1,1)`. -/
noncomputable def a3 (d p2 p3 : ℝ) : ℝ :=
  3 * p2 / (d * (d + 1)) + 2 * p3 / (d * (d + 1) * (d + 2))
noncomputable def a21 (d p2 p3 : ℝ) : ℝ := -(3 * p2 + p3) / (d * (d ^ 2 - 1))
noncomputable def a111 (d p2 p3 : ℝ) : ℝ :=
  -3 * p2 / (d * (d - 1)) + 2 * p3 / (d * (d - 1) * (d - 2))
/-- Weyl dimensions. -/
noncomputable def n3 (d : ℝ) : ℝ := d * (d + 1) * (d + 2) / 6
noncomputable def n21 (d : ℝ) : ℝ := d * (d ^ 2 - 1) / 3
noncomputable def n111 (d : ℝ) : ℝ := d * (d - 1) * (d - 2) / 6

/-- Scalar form of the exact `E m̂₃`. -/
noncomputable def Em3scalar (d p2 p3 : ℝ) (t : ℕ) : ℝ :=
  (1 / d) * (n3 d * (1 + a3 d p2 p3) ^ t - n21 d * (1 + a21 d p2 p3) ^ t
    + n111 d * (1 + a111 d p2 p3) ^ t)

lemma bracket_u {d : ℝ} (hd : 16 ≤ d) :
    0 ≤ 21 * d ^ 2 * (d - 2) - 100 * (d + 1) * (3 * (d - 2) + 2 / 33) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd)) (sub_nonneg.2 hd)]

section nodes
variable {d p2 p3 x0 x1 x2 : ℝ}

lemma m3_signs (hd : 16 ≤ d) (hq : 0 < p2) (hr1 : p3 ≤ p2 / 33) (hr2 : -p3 ≤ p2 / 33)
    (hq_small : p2 ≤ d / 1089)
    (hx0 : x0 = (-3 * p2 * (d - 2) + 2 * p3) / (d * (d - 1) * (d - 2)))
    (hx1 : x1 = -(3 * p2 + p3) / (d * (d ^ 2 - 1)))
    (hx2 : x2 = (3 * p2 * (d + 2) + 2 * p3) / (d * (d + 1) * (d + 2))) :
    x1 < 0 ∧ 0 < x2 ∧ x0 < x1 ∧ -1 < x0 := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d + 1 := by linarith
  have hd3 : 0 < d - 2 := by linarith
  have hd4 : 0 < d + 2 := by linarith
  have hDm : 0 < d ^ 2 - 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx1]; apply div_neg_of_neg_of_pos _ (by positivity)
    linarith
  · rw [hx2]; apply div_pos _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show (18:ℝ) ≤ d + 2 by linarith) hq.le]
  · have h : x1 - x0 = 3 * (p2 * (d - 2) - p3) / ((d ^ 2 - 1) * (d - 2)) := by
      rw [hx0, hx1]; field_simp; ring
    have : 0 < 3 * (p2 * (d - 2) - p3) / ((d ^ 2 - 1) * (d - 2)) := by
      apply div_pos _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (show (14:ℝ) ≤ d - 2 by linarith) hq.le]
    linarith
  · rw [hx0, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hd0 hd1, mul_le_mul_of_nonneg_left hq_small (show (0:ℝ) ≤ 3 * d by linarith),
      mul_pos (mul_pos hd0 hd1) hd3, mul_pos hd0 hd3]

lemma m3_u (hd : 16 ≤ d) (hq : 0 < p2) (hr2 : -p3 ≤ p2 / 33)
    (hx0 : x0 = (-3 * p2 * (d - 2) + 2 * p3) / (d * (d - 1) * (d - 2))) :
    -x0 ≤ 21 / 100 * (d * p2 / (d ^ 2 - 1)) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d + 1 := by linarith
  have hd3 : 0 < d - 2 := by linarith
  have hDm : 0 < d ^ 2 - 1 := by nlinarith
  have hDmf : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
  have h1 : -x0 = (3 * p2 * (d - 2) - 2 * p3) / (d * (d - 1) * (d - 2)) := by
    rw [hx0]; field_simp; ring
  have h2 : 21 / 100 * (d * p2 / (d ^ 2 - 1)) = 21 * d * p2 / (100 * (d ^ 2 - 1)) := by
    field_simp
  rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : (3 * p2 * (d - 2) - 2 * p3) * (100 * (d + 1)) ≤ 21 * d ^ 2 * (d - 2) * p2 := by
    nlinarith [mul_nonneg hq.le (bracket_u hd), mul_le_mul_of_nonneg_right hr2
      (show (0:ℝ) ≤ 100 * (d + 1) by linarith)]
  rw [hDmf]
  nlinarith [mul_le_mul_of_nonneg_left hpoly hd1.le]

lemma m3_c2 (hd : 16 ≤ d) (hq : 0 < p2) (hr1 : p3 ≤ p2 / 33) (hr2 : -p3 ≤ p2 / 33)
    (hx0 : x0 = (-3 * p2 * (d - 2) + 2 * p3) / (d * (d - 1) * (d - 2)))
    (hx1 : x1 = -(3 * p2 + p3) / (d * (d ^ 2 - 1)))
    (hx2 : x2 = (3 * p2 * (d + 2) + 2 * p3) / (d * (d + 1) * (d + 2)))
    (h20 : x0 < x2) (h21 : x1 < x2) :
    (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) ≤ 36 / 10 * (d * p2 / (d ^ 2 - 1)) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d + 1 := by linarith
  have hd4 : 0 < d + 2 := by linarith
  have hDm : 0 < d ^ 2 - 1 := by nlinarith
  have h252 : 252 ≤ d ^ 2 - 4 := by nlinarith
  have hDm4 : 0 < d ^ 2 - 4 := by linarith
  have hDmf : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
  have hDm4f : d ^ 2 - 4 = (d - 2) * (d + 2) := by ring
  have hd3 : d - 2 ≠ 0 := by intro h; linarith
  have hd1' : d - 1 ≠ 0 := by intro h; linarith
  have hd2' : d + 1 ≠ 0 := by intro h; linarith
  have hd4' : d + 2 ≠ 0 := by intro h; linarith
  have hd0' : d ≠ 0 := by intro h; linarith
  have hA : x2 - x0 ≤ 6002 * p2 / (1000 * (d ^ 2 - 1)) := by
    have h1 : x2 - x0 = (6 * p2 * (d ^ 2 - 4) - 12 * p3) / ((d ^ 2 - 1) * (d ^ 2 - 4)) := by
      rw [hx0, hx2, hDmf, hDm4f]; field_simp; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hlin : 1000 * (6 * p2 * (d ^ 2 - 4) - 12 * p3) ≤ 6002 * p2 * (d ^ 2 - 4) := by
      nlinarith [mul_le_mul_of_nonneg_left h252 hq.le]
    nlinarith [mul_le_mul_of_nonneg_left hlin hDm.le]
  have hB : x2 - x1 ≤ 3006 * p2 / (1000 * (d ^ 2 - 1)) := by
    have h1 : x2 - x1 = (3 * p2 * (d + 2) + 3 * p3) / ((d ^ 2 - 1) * (d + 2)) := by
      rw [hx1, hx2]; field_simp; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hlin : 1000 * (3 * p2 * (d + 2) + 3 * p3) ≤ 3006 * p2 * (d + 2) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (18:ℝ) ≤ d + 2 by linarith) hq.le]
    nlinarith [mul_le_mul_of_nonneg_left hlin hDm.le]
  have hA0 : 0 ≤ x2 - x0 := by linarith
  have hB0 : 0 ≤ x2 - x1 := by linarith
  have hw2 : 0 ≤ (d + 1) * (d + 2) / 6 := by positivity
  have hcoef : (d + 1) * (d + 2) / 6 * 6002 * 3006 / 10 ^ 6 ≤ 36 / 10 * d ^ 2 := by
    nlinarith
  calc (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1)
      ≤ (d + 1) * (d + 2) / 6 * (6002 * p2 / (1000 * (d ^ 2 - 1)))
          * (3006 * p2 / (1000 * (d ^ 2 - 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA hw2) hB hB0 (by positivity)
    _ = ((d + 1) * (d + 2) / 6 * 6002 * 3006 / 10 ^ 6) * (p2 ^ 2 / (d ^ 2 - 1) ^ 2) := by
        field_simp; norm_num
    _ ≤ (36 / 10 * d ^ 2) * (p2 ^ 2 / (d ^ 2 - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 36 / 10 * (d * p2 / (d ^ 2 - 1)) ^ 2 := by field_simp

lemma m3_x2le (hd : 16 ≤ d) (hq : 0 < p2) (hr1 : p3 ≤ p2 / 33)
    (hx2 : x2 = (3 * p2 * (d + 2) + 2 * p3) / (d * (d + 1) * (d + 2))) :
    x2 ≤ 3 * p2 / (d ^ 2 - 1) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d + 1 := by linarith
  have hd4 : 0 < d + 2 := by linarith
  have hDm : 0 < d ^ 2 - 1 := by nlinarith
  have hDmf : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
  rw [hx2, div_le_div_iff₀ (by positivity) hDm]
  have hpoly : (3 * p2 * (d + 2) + 2 * p3) * (d - 1) ≤ 3 * p2 * (d * (d + 2)) := by
    nlinarith [mul_le_mul_of_nonneg_right hr1 hd1.le]
  rw [hDmf]
  nlinarith [mul_le_mul_of_nonneg_left hpoly hd2.le]

lemma m3_c1 (hd : 16 ≤ d)
    (hx0 : x0 = (-3 * p2 * (d - 2) + 2 * p3) / (d * (d - 1) * (d - 2)))
    (hx1 : x1 = -(3 * p2 + p3) / (d * (d ^ 2 - 1)))
    (hx2 : x2 = (3 * p2 * (d + 2) + 2 * p3) / (d * (d + 1) * (d + 2))) :
    -((d ^ 2 - 1) / 3) * ((1 + x1) - (1 + x0)) + (d + 1) * (d + 2) / 6 * ((1 + x2) - (1 + x0))
      = (3 * p2 + p3) / d - x0 := by
  have hd0 : d ≠ 0 := by intro h; linarith
  have hd1 : d - 1 ≠ 0 := by intro h; linarith
  have hd2 : d + 1 ≠ 0 := by intro h; linarith
  have hd3 : d - 2 ≠ 0 := by intro h; linarith
  have hd4 : d + 2 ≠ 0 := by intro h; linarith
  rw [hx0, hx1, hx2, show d ^ 2 - 1 = (d - 1) * (d + 1) by ring]
  field_simp
  ring

end nodes

/-- Tail of `m3_core`: after Newton's form, the three terms are bounded by exponentials. With
`τ = κ t`, `κ = d p₂/(d²−1)`, `E3 = e^{3τ/d}`. -/
lemma m3_tail (d p2 p3 ε x0 x1 x2 τ E3 : ℝ) (t : ℕ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε) (hq : 0 < p2)
    (hp3 : p3 ≤ ε * p2) (hx1neg : x1 < 0) (hx2pos : 0 < x2) (hx01 : x0 < x1) (hx0gt : -1 < x0)
    (hu' : -x0 ≤ 21 / 100 * (d * p2 / (d ^ 2 - 1)))
    (hc2' : (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) ≤ 36 / 10 * (d * p2 / (d ^ 2 - 1)) ^ 2)
    (hx2le : x2 ≤ 3 * p2 / (d ^ 2 - 1)) (hτκ : τ = d * p2 / (d ^ 2 - 1) * t)
    (hE3 : exp (3 * τ / d) = E3) :
    (1 + x0) ^ t + ((3 * p2 + p3) / d - x0) * t
        + (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) * (t * (t - 1) / 2 * (1 + x2) ^ t)
      ≤ (1 + (3 + ε) * τ + 183 / 100 * τ ^ 2) * E3 := by
  have hd0 : 0 < d := by linarith
  have hDm : 0 < d ^ 2 - 1 := by nlinarith only [hd]
  have hκ : 0 < d * p2 / (d ^ 2 - 1) := by positivity
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hτ0 : 0 ≤ τ := by rw [hτκ]; positivity
  have hE31 : 1 ≤ E3 := hE3 ▸ one_le_exp (by positivity)
  have hx0neg : x0 < 0 := by linarith
  have hu0 : 0 ≤ -(t * x0) := by
    have := mul_nonneg ht0 (neg_nonneg.2 hx0neg.le); linarith
  have hy0t : (1 + x0) ^ t ≤ 1 - (-(t * x0)) + (-(t * x0)) ^ 2 / 2 := by
    calc (1 + x0) ^ t ≤ exp x0 ^ t :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x0]) t
      _ = exp (-(-(t * x0))) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := Rqc.exp_neg_le_one_sub_add_sq_half hu0
  have huτ : -(t * x0) ≤ 21 / 100 * τ := by
    rw [hτκ]; linarith only [mul_le_mul_of_nonneg_left hu' ht0]
  have htx2 : t * x2 ≤ 3 * τ / d := by
    have : 3 * τ / d = t * (3 * p2 / (d ^ 2 - 1)) := by rw [hτκ]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hx2le ht0
  have hy2t : (1 + x2) ^ t ≤ E3 := by
    calc (1 + x2) ^ t ≤ exp x2 ^ t :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x2]) t
      _ = exp (t * x2) := by rw [← exp_nat_mul]
      _ ≤ exp (3 * τ / d) := exp_le_exp.mpr htx2
      _ = E3 := hE3
  have hlin : t * ((3 * p2 + p3) / d) ≤ (3 + ε) * τ := by
    have hκd : p2 ≤ d * p2 / (d ^ 2 - 1) * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hDm]; nlinarith only [hq, hd]
    have h1 : (3 * p2 + p3) / d ≤ (3 + ε) * (d * p2 / (d ^ 2 - 1)) := by
      rw [div_le_iff₀ hd0]
      nlinarith only [mul_le_mul_of_nonneg_left hκd (show (0:ℝ) ≤ 3 + ε by linarith), hp3]
    rw [hτκ]
    calc t * ((3 * p2 + p3) / d) ≤ t * ((3 + ε) * (d * p2 / (d ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left h1 ht0
      _ = _ := by ring
  have hC2t : (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1)
      * (t * (t - 1) / 2 * (1 + x2) ^ t) ≤ 18 / 10 * τ ^ 2 * E3 := by
    have h1 : t * (t - 1) / 2 * (1 + x2) ^ t ≤ t ^ 2 / 2 * E3 :=
      mul_le_mul (by linarith only [ht0, sq_nonneg (t : ℝ)]) hy2t (by positivity) (by positivity)
    have h3 : (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) * t ^ 2 ≤ 36 / 10 * τ ^ 2 := by
      rw [hτκ]
      linarith only [mul_le_mul_of_nonneg_right hc2' (sq_nonneg (t:ℝ))]
    have h4 : 0 ≤ (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) := by
      have : 0 ≤ x2 - x0 := by linarith
      have : 0 ≤ x2 - x1 := by linarith
      positivity
    calc _ ≤ (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) * (t ^ 2 / 2 * E3) :=
          mul_le_mul_of_nonneg_left h1 h4
      _ = ((d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) * t ^ 2) * (E3 / 2) := by ring
      _ ≤ (36 / 10 * τ ^ 2) * (E3 / 2) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 18 / 10 * τ ^ 2 * E3 := by ring
  have hu2 : (-(t * x0)) ^ 2 / 2 ≤ 2205 / 100000 * τ ^ 2 * E3 := by
    have h1 : (-(t * x0)) ^ 2 ≤ (21 / 100 * τ) ^ 2 := pow_le_pow_left₀ hu0 huτ 2
    have h2 : 2205 / 100000 * τ ^ 2 ≤ 2205 / 100000 * τ ^ 2 * E3 :=
      le_mul_of_one_le_right (by positivity) hE31
    linarith only [h1, h2]
  have hE3' : 1 + (3 + ε) * τ ≤ (1 + (3 + ε) * τ) * E3 :=
    le_mul_of_one_le_right (by positivity) hE31
  have hfin : 0 ≤ 8 / 1000 * τ ^ 2 * E3 := by positivity
  have hC1 : ((3 * p2 + p3) / d - x0) * t = t * ((3 * p2 + p3) / d) + -(t * x0) := by ring
  linarith only [hy0t, hC1, hC2t, hu2, hE3', hfin, hlin]

/-- Core of the third-moment bound with the nodes named. -/
lemma m3_core (d p2 p3 ε x0 x1 x2 : ℝ) (t : ℕ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hp3 : |p3| ≤ ε * p2) (hq : 0 < p2) (hp2' : p2 ≤ d * ε ^ 2)
    (hx0 : x0 = (-3 * p2 * (d - 2) + 2 * p3) / (d * (d - 1) * (d - 2)))
    (hx1 : x1 = -(3 * p2 + p3) / (d * (d ^ 2 - 1)))
    (hx2 : x2 = (3 * p2 * (d + 2) + 2 * p3) / (d * (d + 1) * (d + 2))) :
    (d + 1) * (d + 2) / 6 * (1 + x2) ^ t - (d ^ 2 - 1) / 3 * (1 + x1) ^ t
        + (d - 1) * (d - 2) / 6 * (1 + x0) ^ t
      ≤ (1 + (3 + ε) * tau d p2 t + 183 / 100 * tau d p2 t ^ 2) * exp (3 * tau d p2 t / d) := by
  have hd0 : 0 < d := by linarith
  have hDm : 0 < d ^ 2 - 1 := by nlinarith only [hd]
  obtain ⟨hr2, hr1'⟩ := abs_le.mp hp3
  have hεq : ε * p2 ≤ p2 / 33 := by
    linarith only [mul_le_mul_of_nonneg_right hε hq.le]
  have hr1 : p3 ≤ p2 / 33 := by linarith only [hr1', hεq]
  have hr2' : -p3 ≤ p2 / 33 := by linarith only [hr2, hεq]
  have hq_small : p2 ≤ d / 1089 := by
    have h1 : ε ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    linarith only [hp2', mul_le_mul_of_nonneg_left h1 hd0.le]
  obtain ⟨hx1neg, hx2pos, hx01, hx0gt⟩ := m3_signs hd hq hr1 hr2' hq_small hx0 hx1 hx2
  have hu' := m3_u hd hq hr2' hx0
  have hc2' := m3_c2 hd hq hr1 hr2' hx0 hx1 hx2 (by linarith) (by linarith)
  have hx2le := m3_x2le hd hq hr1 hx2
  have hc1eq := m3_c1 (p2 := p2) (p3 := p3) hd hx0 hx1 hx2
  -- weights and the Newton form
  have hw2pos : 0 < (d + 1) * (d + 2) / 6 := by positivity
  have hw : (d - 1) * (d - 2) / 6 + -((d ^ 2 - 1) / 3) + (d + 1) * (d + 2) / 6 = 1 := by ring
  have hc1 : 0 ≤ -((d ^ 2 - 1) / 3) * ((1 + x1) - (1 + x0))
      + (d + 1) * (d + 2) / 6 * ((1 + x2) - (1 + x0)) := by
    rw [hc1eq]
    have : 0 < (3 * p2 + p3) / d := by apply div_pos _ hd0; linarith
    linarith
  have hc2 : 0 ≤ (d + 1) * (d + 2) / 6 * ((1 + x2) - (1 + x0)) * ((1 + x2) - (1 + x1)) := by
    apply mul_nonneg (mul_nonneg hw2pos.le _) <;> linarith
  have hnew := newton3 t (y0 := 1 + x0) (y1 := 1 + x1) (y2 := 1 + x2)
    (w0 := (d - 1) * (d - 2) / 6) (w1 := -((d ^ 2 - 1) / 3)) (w2 := (d + 1) * (d + 2) / 6)
    (by linarith) (by linarith) (by linarith) (by linarith) hw hc1 hc2
  have hE : (d + 1) * (d + 2) / 6 * (1 + x2) ^ t - (d ^ 2 - 1) / 3 * (1 + x1) ^ t
        + (d - 1) * (d - 2) / 6 * (1 + x0) ^ t
      = (d - 1) * (d - 2) / 6 * (1 + x0) ^ t + -((d ^ 2 - 1) / 3) * (1 + x1) ^ t
        + (d + 1) * (d + 2) / 6 * (1 + x2) ^ t := by ring
  rw [hE]
  refine hnew.trans ?_
  have hc2eq : (d + 1) * (d + 2) / 6 * ((1 + x2) - (1 + x0)) * ((1 + x2) - (1 + x1))
      = (d + 1) * (d + 2) / 6 * (x2 - x0) * (x2 - x1) := by ring
  rw [hc2eq, hc1eq]
  exact m3_tail d p2 p3 ε x0 x1 x2 (tau d p2 t) (exp (3 * tau d p2 t / d)) t hd hε0 hq hr1'
    hx1neg hx2pos hx01 hx0gt hu' hc2' hx2le rfl rfl

/-- Third moment, scalar core: the Newton-form bound for the exact three-term formula. -/
theorem m3_newton_scalar (d p2 p3 ε : ℝ) (t : ℕ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hp3 : |p3| ≤ ε * p2) (hp2 : 0 ≤ p2) (hp2' : p2 ≤ d * ε ^ 2) :
    Em3scalar d p2 p3 t
      ≤ (1 + (3 + ε) * tau d p2 t + 183 / 100 * tau d p2 t ^ 2) * exp (3 * tau d p2 t / d) := by
  have hd0 : d ≠ 0 := by intro h; linarith
  have hd1 : d - 1 ≠ 0 := by intro h; linarith
  have hd2 : d + 1 ≠ 0 := by intro h; linarith
  have hd3 : d - 2 ≠ 0 := by intro h; linarith
  have hd4 : d + 2 ≠ 0 := by intro h; linarith
  rcases hp2.eq_or_lt with h0 | hq
  · have hp3' : p3 = 0 := by
      rw [← h0, mul_zero] at hp3; exact abs_nonpos_iff.mp hp3
    subst hp3'; rw [← h0]
    have : Em3scalar d 0 0 t = 1 := by
      simp only [Em3scalar, a3, a21, a111, n3, n21, n111]
      simp only [mul_zero, zero_div, add_zero, neg_zero, one_pow, mul_one]
      field_simp; ring
    rw [this]; simp [tau]
  · have key := m3_core d p2 p3 ε (a111 d p2 p3) (a21 d p2 p3) (a3 d p2 p3) t hd hε0 hε hp3 hq hp2'
      (by unfold a111; field_simp) (by unfold a21; rfl) (by unfold a3; field_simp)
    have hE : Em3scalar d p2 p3 t = (d + 1) * (d + 2) / 6 * (1 + a3 d p2 p3) ^ t
        - (d ^ 2 - 1) / 3 * (1 + a21 d p2 p3) ^ t + (d - 1) * (d - 2) / 6 * (1 + a111 d p2 p3) ^ t := by
      simp only [Em3scalar, n3, n21, n111]; field_simp
    rw [hE]; exact key

/-- Statement with the process-independent hypotheses only (`p₂ ≥ 0` etc.), as used downstream. -/
theorem Em3_scalar_le (d p2 p3 ε : ℝ) (t : ℕ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hp3 : |p3| ≤ ε * p2) (hp2 : 0 ≤ p2) (hp2' : p2 ≤ d * ε ^ 2) :
    Em3scalar d p2 p3 t ≤ (1 + (3 + ε) * tau d p2 t + 183 / 100 * tau d p2 t ^ 2)
      * exp (3 * tau d p2 t / d) :=
  m3_newton_scalar d p2 p3 ε t hd hε0 hε hp3 hp2 hp2'

/-- Simplified corollary `≤ 1.83 (1+τ)² e^{3τ/d}`. -/
theorem Em3_scalar_le_simple (d p2 p3 ε : ℝ) (t : ℕ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) (hp3 : |p3| ≤ ε * p2) (hp2 : 0 ≤ p2) (hp2' : p2 ≤ d * ε ^ 2) :
    Em3scalar d p2 p3 t ≤ 183 / 100 * (1 + tau d p2 t) ^ 2 * exp (3 * tau d p2 t / d) := by
  refine (Em3_scalar_le d p2 p3 ε t hd hε0 hε hp3 hp2 hp2').trans ?_
  have hd0 : 0 < d := by linarith
  have hτ : 0 ≤ tau d p2 t := by
    unfold tau
    have : 0 < d ^ 2 - 1 := by nlinarith
    positivity
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith

end Variance
