import RqcLean.Entropy.WeightedKlein
import RqcLean.Entropy.Transport
import RqcLean.Entropy.Frenkel

/-!
# A skew Jensen–Shannon bound along a segment

For positive definite `X, Z`, `0 < t₀` and `m : ℕ` with `2^m t₀ ≤ 1/2`, put `ω = (1 − t₀) X + t₀ Z`. Then
`m · JS(X, ω) ≤ t₀ · D̃(Z‖ω)` (`qjs_skew_le`), where `D̃(A‖B) = D(A‖B) − tr A + tr B` is `drelU` and `JS` is `qjs`.

The proof uses only subadditivity and homogeneity of `D̃` and trace algebra (no derivatives). Along the segment
`Y(s) = X + s (Z − X)` (`skewSeg`) put `B(a, b) = D̃(Y(a)‖Y(b))` (`skewB`). Then:

* `skewB_eq`: `B(a, b) = G(a) − G(b) − (a − b) ℓ(b)` with `G(a) = re tr(Y(a) log Y(a))` and
  `ℓ(b) = re tr((Z − X) log Y(b)) + re tr(Z − X)`; hence the identities
  `skewB_add_swap` (sym) `B(a, b) + B(b, a) = (a − b)(ℓ(a) − ℓ(b))` and
  `skewB_three_point` (TP) `(b − a) B(c, a) = (b − a)(B(c, b) + B(b, a)) + (c − b)(B(a, b) + B(b, a))`;
* `skewB_regular` (R): `κ B(b + e, b) ≤ B(b' + κ e, b')` when `κ Y(b) − Y(b')` is positive definite, from
  `drelU_add_same_le` (`D̃(A + P‖B + P) ≤ D̃(A‖B)`) and homogeneity; `skewB_regular_scaled` is the case
  `b' = κ b`, where `κ Y(b) − Y(κ b) = (κ − 1) X`.

Step 1 telescopes (TP) over the dyadic points `2^i t₀`, step 2 applies (TP) and (R) once at `t₀/2` and `t₀/4`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Subadditivity of `D̃` -/

/-- Subadditivity of `D̃`: `D̃(A₁ + A₂‖B₁ + B₂) ≤ D̃(A₁‖B₁) + D̃(A₂‖B₂)` for positive definite matrices. -/
theorem drelU_add_le_add {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef)
    (hB₂ : B₂.PosDef) : drelU (A₁ + A₂) (B₁ + B₂) ≤ drelU A₁ B₁ + drelU A₂ B₂ := by
  have h := Drel_add_le_add hA₁ hA₂ hB₁ hB₂
  unfold drelU
  rw [trace_add, trace_add, Complex.add_re, Complex.add_re]
  linarith

theorem drelU_self_eq_zero (P : Matrix ι ι ℂ) : drelU P P = 0 := by
  simp [drelU, Drel]

/-- (sub) `D̃(A + P‖B + P) ≤ D̃(A‖B)` for positive definite `A, B, P`. -/
theorem drelU_add_same_le {A B P : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hP : P.PosDef) :
    drelU (A + P) (B + P) ≤ drelU A B := by
  have h := drelU_add_le_add hA hP hB hP
  rwa [drelU_self_eq_zero, add_zero] at h

/-! ## The segment and the two-point function -/

/-- The segment `Y(s) = X + s (Z − X)`. -/
def skewSeg (X Z : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ := X + s • (Z - X)

/-- `B(a, b) = D̃(Y(a)‖Y(b))`. -/
def skewB (X Z : Matrix ι ι ℂ) (a b : ℝ) : ℝ := drelU (skewSeg X Z a) (skewSeg X Z b)

/-- `G(a) = re tr(Y(a) log Y(a))`. -/
def skewG (X Z : Matrix ι ι ℂ) (a : ℝ) : ℝ := (skewSeg X Z a * mlog (skewSeg X Z a)).trace.re

/-- `ℓ(b) = re tr((Z − X) log Y(b)) + re tr(Z − X)`. -/
def skewL (X Z : Matrix ι ι ℂ) (b : ℝ) : ℝ :=
  ((Z - X) * mlog (skewSeg X Z b)).trace.re + (Z - X).trace.re

variable {X Z : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem skewSeg_eq (X Z : Matrix ι ι ℂ) (s : ℝ) : skewSeg X Z s = (1 - s) • X + s • Z := by
  unfold skewSeg
  rw [smul_sub, sub_smul, one_smul]
  abel

omit [Fintype ι] [DecidableEq ι] in
theorem skewSeg_zero (X Z : Matrix ι ι ℂ) : skewSeg X Z 0 = X := by simp [skewSeg]

omit [Fintype ι] [DecidableEq ι] in
theorem skewSeg_one (X Z : Matrix ι ι ℂ) : skewSeg X Z 1 = Z := by simp [skewSeg]

omit [Fintype ι] [DecidableEq ι] in
theorem skewSeg_add (X Z : Matrix ι ι ℂ) (a b : ℝ) :
    skewSeg X Z b + (a - b) • (Z - X) = skewSeg X Z a := by
  unfold skewSeg
  rw [sub_smul]
  abel

omit [Fintype ι] [DecidableEq ι] in
theorem posDef_skewSeg (hX : X.PosDef) (hZ : Z.PosDef) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (skewSeg X Z s).PosDef := by
  rw [skewSeg_eq]
  exact posDef_convex_comb hX hZ (by linarith) h0 (by ring)

theorem skewB_nonneg (hX : X.PosDef) (hZ : Z.PosDef) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : 0 ≤ skewB X Z a b :=
  drelU_nonneg (posDef_skewSeg hX hZ ha0 ha1) (posDef_skewSeg hX hZ hb0 hb1)

/-- `B(a, b) = G(a) − G(b) − (a − b) ℓ(b)` (no positivity needed). -/
theorem skewB_eq (X Z : Matrix ι ι ℂ) (a b : ℝ) :
    skewB X Z a b = skewG X Z a - skewG X Z b - (a - b) * skewL X Z b := by
  have h1 : (skewSeg X Z a * mlog (skewSeg X Z b)).trace.re =
      (skewSeg X Z b * mlog (skewSeg X Z b)).trace.re + (a - b) * ((Z - X) * mlog (skewSeg X Z b)).trace.re := by
    rw [← skewSeg_add X Z a b, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul]
  have h2 : (skewSeg X Z a).trace.re = (skewSeg X Z b).trace.re + (a - b) * (Z - X).trace.re := by
    rw [← skewSeg_add X Z a b, trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  unfold skewB drelU Drel
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, h1, h2]
  simp only [skewG, skewL]
  ring

/-- (sym) `B(a, b) + B(b, a) = (a − b)(ℓ(a) − ℓ(b))`. -/
theorem skewB_add_swap (X Z : Matrix ι ι ℂ) (a b : ℝ) :
    skewB X Z a b + skewB X Z b a = (a - b) * (skewL X Z a - skewL X Z b) := by
  rw [skewB_eq, skewB_eq]
  ring

/-- (TP) The three-point identity, multiplied out:
`(b − a) B(c, a) = (b − a)(B(c, b) + B(b, a)) + (c − b)(B(a, b) + B(b, a))`. -/
theorem skewB_three_point (X Z : Matrix ι ι ℂ) (a b c : ℝ) :
    (b - a) * skewB X Z c a =
      (b - a) * (skewB X Z c b + skewB X Z b a) + (c - b) * (skewB X Z a b + skewB X Z b a) := by
  simp only [skewB_eq]
  ring

/-- (R) **Regularity**: if `P = κ Y(b) − Y(b')` is positive definite, then `κ B(b + e, b) ≤ B(b' + κ e, b')`. -/
theorem skewB_regular {b b' κ e : ℝ} (hκ : 0 < κ) (hP : (κ • skewSeg X Z b - skewSeg X Z b').PosDef)
    (h1 : (skewSeg X Z (b' + κ * e)).PosDef) (h2 : (skewSeg X Z b').PosDef)
    (h3 : (skewSeg X Z (b + e)).PosDef) (h4 : (skewSeg X Z b).PosDef) :
    κ * skewB X Z (b + e) b ≤ skewB X Z (b' + κ * e) b' := by
  have hsub := drelU_add_same_le h1 h2 hP
  have eA : skewSeg X Z (b' + κ * e) + (κ • skewSeg X Z b - skewSeg X Z b') = κ • skewSeg X Z (b + e) := by
    simp only [skewSeg]
    module
  have eB : skewSeg X Z b' + (κ • skewSeg X Z b - skewSeg X Z b') = κ • skewSeg X Z b := by abel
  rw [eA, eB, drelU_smul_smul h3 h4 hκ] at hsub
  exact hsub

/-- (R) in the case `b' = κ b`, where `κ Y(b) − Y(κ b) = (κ − 1) X`: for `κ > 1`, `b, r ≥ 0`, `p = κ b ≤ 1`,
`q = κ r ≤ 1`: `κ B(r, b) ≤ B(q, p)`. -/
theorem skewB_regular_scaled (hX : X.PosDef) (hZ : Z.PosDef) {b r κ p q : ℝ} (hκ : 1 < κ) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hp : p = κ * b) (hq : q = κ * r) (hp1 : p ≤ 1) (hq1 : q ≤ 1) :
    κ * skewB X Z r b ≤ skewB X Z q p := by
  subst hp hq
  have hb1 : b ≤ 1 := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hκb : 0 ≤ κ * b := by positivity
  have hκr : 0 ≤ κ * r := by positivity
  have eP : κ • skewSeg X Z b - skewSeg X Z (κ * b) = (κ - 1) • X := by
    simp only [skewSeg]
    module
  have hP : (κ • skewSeg X Z b - skewSeg X Z (κ * b)).PosDef := by
    rw [eP]; exact hX.smul (by linarith)
  have h := skewB_regular (e := r - b) (by linarith) hP
    (by rw [show κ * b + κ * (r - b) = κ * r by ring]; exact posDef_skewSeg hX hZ hκr hq1)
    (posDef_skewSeg hX hZ hκb hp1) (by rw [show b + (r - b) = r by ring]; exact posDef_skewSeg hX hZ hr hr1)
    (posDef_skewSeg hX hZ hb hb1)
  rwa [show b + (r - b) = r by ring, show κ * b + κ * (r - b) = κ * r by ring] at h

/-! ## Two pieces of real arithmetic -/

theorem skew_step1_arith {p c B1s B1s' Bs's Bss' ψ φ : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hs' : 4 * p * c ≤ 1 / 2)
    (hTP : 2 * p * c * B1s = 2 * p * c * (B1s' + Bs's) + (1 - 4 * p * c) * (Bss' + Bs's))
    (h1 : 2 * p * ψ ≤ Bs's) (h2 : 4 * p * φ ≤ Bss') (h3 : 0 ≤ Bs's) (h4 : 0 ≤ Bss') :
    ψ + 2 * φ + 2 * c * B1s' ≤ 2 * c * B1s := by
  have k : p * (ψ + 2 * φ + 2 * c * B1s') ≤ p * (2 * c * B1s) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ p) hc.le) h3,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - 4 * p * c) (add_nonneg h4 h3)]
  exact le_of_mul_le_mul_left k (by linarith)

theorem skew_step2_arith {c B0c B0h Bhc Bch Btc : ℝ} (hc : 0 < c)
    (hTP : (c / 2 - c) * B0c = (c / 2 - c) * (B0h + Bhc) + (0 - c / 2) * (Bch + Bhc))
    (h3 : 2 * B0h ≤ B0c) (h4 : 2 * Bch ≤ Btc) : (B0c + Btc) / 2 ≤ Btc + 2 * Bhc := by
  have e : B0c = B0h + 2 * Bhc + Bch := by
    have hne : c / 2 - c ≠ 0 := by linarith
    exact mul_left_cancel₀ hne (by linear_combination hTP)
  linarith

/-! ## The main bound -/

/-- **Skew Jensen–Shannon bound.** For positive definite `X, Z`, `t₀ > 0` and `m` with `2^m t₀ ≤ 1/2`:
`m · JS(X, ω) ≤ t₀ · D̃(Z‖ω)`, `ω = (1 − t₀) X + t₀ Z`. -/
theorem qjs_skew_le {X Z : Matrix ι ι ℂ} (hX : X.PosDef) (hZ : Z.PosDef) {t0 : ℝ} (ht0 : 0 < t0) {m : ℕ}
    (hm : (2 : ℝ) ^ m * t0 ≤ 1 / 2) :
    (m : ℝ) * qjs X ((1 - t0) • X + t0 • Z) ≤ t0 * drelU Z ((1 - t0) • X + t0 • Z) := by
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, t0 = 2 * c := ⟨t0 / 2, by ring⟩
  have hc0 : 0 < c := by linarith
  have hpow1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hc1 : c ≤ 1 / 4 := by nlinarith
  rw [← skewSeg_eq]
  have hM : (1 / 2 : ℂ) • (X + skewSeg X Z (2 * c)) = skewSeg X Z c := by
    ext i j
    simp only [skewSeg, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have hJ : qjs X (skewSeg X Z (2 * c)) = (skewB X Z 0 c + skewB X Z (2 * c) c) / 2 := by
    rw [qjs_eq_half_drelU, hM]
    simp only [skewB, skewSeg_zero]
  have hF : drelU Z (skewSeg X Z (2 * c)) = skewB X Z 1 (2 * c) := by
    simp only [skewB, skewSeg_one]
  rw [hJ, hF]
  -- Step 1: dyadic telescoping
  have step1 : ∀ n : ℕ, (2 : ℝ) ^ n * (2 * c) ≤ 1 / 2 →
      (n : ℝ) * (skewB X Z (2 * c) c + 2 * skewB X Z (c / 2) c) + 2 * c * skewB X Z 1 (2 ^ n * (2 * c)) ≤
        2 * c * skewB X Z 1 (2 * c) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hp1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hn2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      rw [hn2] at hn ⊢
      have hs0 : 0 ≤ 2 ^ n * (2 * c) := by positivity
      have IH := ih (by linarith)
      have hs'0 : 0 ≤ 2 * 2 ^ n * (2 * c) := by positivity
      have hs1 : 2 ^ n * (2 * c) ≤ 1 := by nlinarith
      have hTP := skewB_three_point X Z (2 ^ n * (2 * c)) (2 * 2 ^ n * (2 * c)) 1
      have R1 := skewB_regular_scaled (b := c) (r := 2 * c) (κ := 2 * 2 ^ n) (p := 2 ^ n * (2 * c))
        (q := 2 * 2 ^ n * (2 * c)) hX hZ (by linarith) hc0.le (by linarith) (by ring) (by ring) hs1
        (by linarith)
      have R2 := skewB_regular_scaled (b := c) (r := c / 2) (κ := 4 * 2 ^ n) (p := 2 * 2 ^ n * (2 * c))
        (q := 2 ^ n * (2 * c)) hX hZ (by linarith) hc0.le (by linarith) (by ring) (by ring) (by linarith) hs1
      have h3 := skewB_nonneg hX hZ hs'0 (by linarith) hs0 hs1
      have h4 := skewB_nonneg hX hZ hs0 hs1 hs'0 (by linarith)
      have key := skew_step1_arith (p := 2 ^ n) (c := c) (B1s := skewB X Z 1 (2 ^ n * (2 * c)))
        (B1s' := skewB X Z 1 (2 * 2 ^ n * (2 * c))) (ψ := skewB X Z (2 * c) c) (φ := skewB X Z (c / 2) c)
        hp1 hc0 (by linarith) (by linear_combination hTP) (by linarith) (by linarith) h3 h4
      push_cast
      linarith
  have hB1 : 0 ≤ skewB X Z 1 (2 ^ m * (2 * c)) :=
    skewB_nonneg hX hZ zero_le_one le_rfl (by positivity) (by linarith)
  have hQ := step1 m hm
  -- Step 2
  have hTP2 := skewB_three_point X Z c (c / 2) 0
  have R3 := skewB_regular_scaled (b := c / 2) (r := 0) (κ := 2) (p := c) (q := 0) hX hZ (by norm_num)
    (by linarith) le_rfl (by ring) (by ring) (by linarith) (by norm_num)
  have R4 := skewB_regular_scaled (b := c / 2) (r := c) (κ := 2) (p := c) (q := 2 * c) hX hZ (by norm_num)
    (by linarith) hc0.le (by ring) (by ring) (by linarith) (by linarith)
  have hJQ := skew_step2_arith hc0 hTP2 R3 R4
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (m : ℝ) * ((skewB X Z 0 c + skewB X Z (2 * c) c) / 2)
      ≤ (m : ℝ) * (skewB X Z (2 * c) c + 2 * skewB X Z (c / 2) c) := mul_le_mul_of_nonneg_left hJQ hm0
    _ ≤ 2 * c * skewB X Z 1 (2 * c) := by nlinarith [mul_nonneg hc0.le hB1]

end Rqc
