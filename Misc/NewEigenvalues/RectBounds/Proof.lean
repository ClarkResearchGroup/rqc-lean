import Misc.NewEigenvalues.RectBounds.Statement
import Mathlib

/-!
# Elementary bounds for the `[k⁴, k⁴]` eigenvalue: proofs

Proves the statements of `Misc/NewEigenvalues/RectBounds/Statement.lean`:

* `lkClosedForm : LkClosedForm`, `lkGt : LkGt`, `lkValues : LkValues` (Theorem L (5.7)),
* `upperTrivialIntegral : UpperTrivialIntegral`, `upperTrivial : UpperTrivial` (Theorem U (5.8)(a)).
-/

open MeasureTheory Real

noncomputable section

namespace NewEigenvalues

private lemma int_lin_pow (l a b : ℝ) (n : ℕ) :
    ∫ y in a..b, (l - y / 2) ^ n =
      2 / ((n : ℝ) + 1) * ((l - a / 2) ^ (n + 1) - (l - b / 2) ^ (n + 1)) := by
  have hd : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => -(2 / ((n : ℝ) + 1)) * (l - y / 2) ^ (n + 1)) ((l - y / 2) ^ n) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => l - y / 2) (-(1 / 2)) y := by
      simpa using ((hasDerivAt_id y).div_const 2).const_sub l
    have h2 := (h1.pow (n + 1)).const_mul (-(2 / ((n : ℝ) + 1)))
    convert h2 using 1
    push_cast
    try simp only [Nat.add_sub_cancel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private lemma inner_int (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (hl0 : 0 ≤ l) (_ : l ≤ 1) :
    ∫ y in (0 : ℝ)..1, (max (l - y / 2) 0) ^ n =
      2 / ((n : ℝ) + 1) * (l ^ (n + 1) - (max (l - 1 / 2) 0) ^ (n + 1)) := by
  have hn0 : n ≠ 0 := by omega
  rcases le_or_gt (1 / 2) l with h | h
  · have : ∫ y in (0 : ℝ)..1, (max (l - y / 2) 0) ^ n = ∫ y in (0 : ℝ)..1, (l - y / 2) ^ n := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le zero_le_one] at hy
      simp only
      rw [max_eq_left (by linarith [hy.2])]
    rw [this, int_lin_pow, max_eq_left (by linarith)]
    norm_num
  · have h2l : 2 * l ≤ 1 := by linarith
    have hc : Continuous fun y : ℝ => (max (l - y / 2) 0) ^ n := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (2 * l)) (hc.intervalIntegrable (2 * l) 1)]
    have e1 : ∫ y in (0 : ℝ)..(2 * l), (max (l - y / 2) 0) ^ n =
        ∫ y in (0 : ℝ)..(2 * l), (l - y / 2) ^ n := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      simp only
      rw [max_eq_left (by linarith [hy.2])]
    have e2 : ∫ y in (2 * l)..(1 : ℝ), (max (l - y / 2) 0) ^ n = 0 := by
      have : ∫ y in (2 * l)..(1 : ℝ), (max (l - y / 2) 0) ^ n =
          ∫ y in (2 * l)..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le h2l] at hy
        simp only
        rw [max_eq_right (by linarith [hy.1]), zero_pow hn0]
      rw [this]; simp
    rw [e1, e2, int_lin_pow, max_eq_right (by linarith)]
    have : (2 * l / 2 : ℝ) = l := by ring
    rw [this]
    simp [zero_pow (Nat.succ_ne_zero n)]

private lemma shift_deriv (m : ℕ) (l : ℝ) :
    HasDerivAt (fun l : ℝ => (l - 1 / 2) ^ (m + 1) / ((m : ℝ) + 1)) ((l - 1 / 2) ^ m) l := by
  have h1 : HasDerivAt (fun l : ℝ => l - 1 / 2) 1 l := by
    simpa using (hasDerivAt_id l).sub_const (1 / 2)
  have h2 := (h1.pow (m + 1)).div_const ((m : ℝ) + 1)
  convert h2 using 1
  push_cast
  try simp only [Nat.add_sub_cancel]
  field_simp

private lemma tail_int (n : ℕ) :
    ∫ l in (1 / 2 : ℝ)..1, l ^ 2 * (l - 1 / 2) ^ (n + 1) =
      (1 / 2) ^ (n + 4) * (1 / ((n : ℝ) + 4) + 2 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 2)) := by
  set G : ℝ → ℝ := fun l => (l - 1 / 2) ^ (n + 4) / (((n + 3 : ℕ) : ℝ) + 1)
    + (l - 1 / 2) ^ (n + 3) / (((n + 2 : ℕ) : ℝ) + 1)
    + 1 / 4 * ((l - 1 / 2) ^ (n + 2) / (((n + 1 : ℕ) : ℝ) + 1)) with hG
  have hd : ∀ l ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt G (l ^ 2 * (l - 1 / 2) ^ (n + 1)) l := by
    intro l _
    have := ((shift_deriv (n + 3) l).add (shift_deriv (n + 2) l)).add
      ((shift_deriv (n + 1) l).const_mul (1 / 4))
    convert this using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [hG]
  push_cast
  field_simp
  ring

/-- Theorem L (5.7), closed form of `L_k`. -/
theorem lkClosedForm : LkClosedForm := by
  intro k hk
  have hn : 1 ≤ 2 * k := by omega
  have hn1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  unfold Lk
  have step1 : ∀ l ∈ Set.uIcc (0 : ℝ) 1,
      ∫ y in (0 : ℝ)..1, 3 * l ^ 2 * (max (l - y / 2) 0) ^ (2 * k) =
        6 / ((2 * k : ℕ) + 1 : ℝ) * (l ^ (2 * k + 3) - l ^ 2 * (max (l - 1 / 2) 0) ^ (2 * k + 1)) := by
    intro l hl
    rw [Set.uIcc_of_le zero_le_one] at hl
    rw [intervalIntegral.integral_const_mul, inner_int _ hn l hl.1 hl.2]
    push_cast
    have hn1' : (2 * (k : ℝ) + 1) ≠ 0 := hn1
    field_simp
    ring
  rw [intervalIntegral.integral_congr step1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hp : ∫ l in (0 : ℝ)..1, l ^ (2 * k + 3) = 1 / ((2 * (k : ℝ) + 3) + 1) := by
    rw [integral_pow]; push_cast; simp
  have hm : ∫ l in (0 : ℝ)..1, l ^ 2 * (max (l - 1 / 2) 0) ^ (2 * k + 1) =
      ∫ l in (1 / 2 : ℝ)..1, l ^ 2 * (l - 1 / 2) ^ (2 * k + 1) := by
    have hc : Continuous fun l : ℝ => l ^ 2 * (max (l - 1 / 2) 0) ^ (2 * k + 1) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
    have e1 : ∫ l in (0 : ℝ)..(1 / 2), l ^ 2 * (max (l - 1 / 2) 0) ^ (2 * k + 1) = 0 := by
      have : ∫ l in (0 : ℝ)..(1 / 2), l ^ 2 * (max (l - 1 / 2) 0) ^ (2 * k + 1) =
          ∫ l in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro l hl
        rw [Set.uIcc_of_le (by norm_num)] at hl
        simp only
        rw [max_eq_right (by linarith [hl.2]), zero_pow (Nat.succ_ne_zero _), mul_zero]
      rw [this]; simp
    have e2 : ∫ l in (1 / 2 : ℝ)..1, l ^ 2 * (max (l - 1 / 2) 0) ^ (2 * k + 1) =
        ∫ l in (1 / 2 : ℝ)..1, l ^ 2 * (l - 1 / 2) ^ (2 * k + 1) := by
      apply intervalIntegral.integral_congr
      intro l hl
      rw [Set.uIcc_of_le (by norm_num)] at hl
      simp only
      rw [max_eq_left (by linarith [hl.1])]
    rw [e1, e2, zero_add]
  rw [hp, hm, tail_int]
  push_cast
  have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have h4 : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
  have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have h5 : ((2 * (k : ℝ) + 3) + 1) = 2 * (k : ℝ) + 4 := by ring
  rw [h5]

private lemma sixty4 (k : ℕ) (hk : 1 ≤ k) : ((1 : ℝ) / 2) ^ (2 * k + 4) ≤ 1 / 64 := by
  have : ((1 : ℝ) / 2) ^ (2 * k + 4) ≤ (1 / 2) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [show ((1 : ℝ) / 2) ^ 6 = 1 / 64 by norm_num]

private lemma poly_le (k : ℕ) (hk : 1 ≤ k) : (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤ 4 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    push_cast
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc ((m : ℝ) + 1 + 2) * ((m : ℝ) + 1 + 3) ≤ 4 * (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
          nlinarith [hm']
      _ ≤ 4 * 4 ^ (m + 1) := by linarith
      _ = 4 ^ (m + 1 + 1) := by ring

/-- Theorem L (5.7): `(k+2)(k+3) L_k > 3/2`. -/
theorem lkGt : LkGt := by
  intro k hk
  rw [lkClosedForm k hk]
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := (k : ℝ) with hxdef
  set ε : ℝ := (1 / 2) ^ (2 * k + 4) with hε
  have hε4 : ε * 4 ^ (k + 2) = 1 := by
    rw [hε]
    have : ((1 : ℝ) / 2) ^ (2 * k + 4) * 4 ^ (k + 2) = ((1 / 2) ^ 2 * 4) ^ (k + 2) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    rw [this]; norm_num
  have hP := poly_le k hk
  have hεpos : 0 < ε := by positivity
  have hεP : ε * ((x + 2) * (x + 3)) ≤ 1 / 4 := by
    have h1 : ε * ((x + 2) * (x + 3)) ≤ ε * 4 ^ (k + 1) := by
      apply mul_le_mul_of_nonneg_left hP hεpos.le
    have h2 : ε * 4 ^ (k + 1) = 1 / 4 := by
      have : (4 : ℝ) ^ (k + 2) = 4 ^ (k + 1) * 4 := by ring
      rw [this] at hε4
      linarith
    linarith
  set B : ℝ := 1 / (2 * x + 4) + 2 / (2 * x + 3) + 1 / (2 * x + 2) with hB
  have hB1 : B ≤ 1 := by
    have a : 1 / (2 * x + 4) ≤ 1 / 6 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    have b : 2 / (2 * x + 3) ≤ 2 / 5 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have c : 1 / (2 * x + 2) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hT : (x + 2) * (x + 3) * (ε * B) ≤ 1 / 4 := by
    have : (x + 2) * (x + 3) * (ε * B) = (ε * ((x + 2) * (x + 3))) * B := by ring
    rw [this]
    calc _ ≤ (ε * ((x + 2) * (x + 3))) * 1 :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ ≤ 1 / 4 := by linarith
  have key : (x + 2) * (x + 3) * (6 / (2 * x + 1) * (1 / (2 * x + 4) - ε * B)) =
      6 / (2 * x + 1) * ((x + 3) / 2 - (x + 2) * (x + 3) * (ε * B)) := by
    field_simp
    ring
  rw [key]
  have hx1 : 0 < 2 * x + 1 := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hx1]
  nlinarith [hT]

/-- Theorem L (5.7): `L₁, L₂, L₃ = 0.308, 0.147, 0.085` to three digits. -/
theorem lkValues : LkValues := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · first
      | rw [lkClosedForm 1 (by norm_num)]
      | rw [lkClosedForm 2 (by norm_num)]
      | rw [lkClosedForm 3 (by norm_num)]
    rw [abs_lt]
    constructor <;> norm_num

private lemma upper_int (k : ℕ) :
    ∫ l in (0 : ℝ)..1, 3 * ((1 + l) / 2) ^ (2 * k) =
      6 * (1 - (1 / 2) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) := by
  have hd : ∀ l ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun l : ℝ => 6 / (2 * (k : ℝ) + 1) * ((1 + l) / 2) ^ (2 * k + 1))
        (3 * ((1 + l) / 2) ^ (2 * k)) l := by
    intro l _
    have h1 : HasDerivAt (fun l : ℝ => (1 + l) / 2) (1 / 2) l := by
      simpa using ((hasDerivAt_id l).const_add 1).div_const 2
    have h2 := (h1.pow (2 * k + 1)).const_mul (6 / (2 * (k : ℝ) + 1))
    convert h2 using 1
    push_cast
    try simp only [Nat.add_sub_cancel]
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  norm_num

/-- Theorem U (5.8)(a): the integral. -/
theorem upperTrivialIntegral : UpperTrivialIntegral := fun k => upper_int k

/-- Theorem U (5.8)(a): the bound. -/
theorem upperTrivial : UpperTrivial := by
  intro k
  have h1 : ∫ l in (0 : ℝ)..1, 3 * l ^ 2 * ((1 + l) / 2) ^ (2 * k) ≤
      ∫ l in (0 : ℝ)..1, 3 * ((1 + l) / 2) ^ (2 * k) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro l hl
    have h0 : 0 ≤ ((1 + l) / 2) ^ (2 * k) := by
      apply pow_nonneg; linarith [hl.1]
    have : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 this)]
  rw [upper_int] at h1
  refine h1.trans ?_
  have hp : 0 < 2 * (k : ℝ) + 1 := by positivity
  apply div_le_div_of_nonneg_right _ hp.le
  have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k + 1) := by positivity
  linarith

end NewEigenvalues
