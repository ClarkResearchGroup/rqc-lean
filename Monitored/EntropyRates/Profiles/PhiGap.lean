import EntropyRates.Profiles.PhiG

/-!
# Finite-`d` versus limiting first-order profile

`φ_d(τ) = −FirstOrderTerm.Phi τ d = τ(d−1)/(3d²(d+2)) + (τ/d²) Σ_{j=1}^{d−1} (d−j)(dj−2)/(d²−4) e^{−τj/d}`.
Main result, `abs_Phi_add_phiC_le`: `|φ_d(τ) − φ(τ)| ≤ τ(2.6 + τ/4)/d²` for `d ≥ 16`, `τ > 0`.

## Proof outline
Write `D = d`, `w_j = e^{−τ j/D}`, `f(x) = x(1−x)e^{−τx}`, `S = (1/D) Σ_{j=1}^{d−1} f(j/D)`, and
`F(x) = −e^{−τx}((x−x²)/τ + (1−2x)/τ² − 2/τ³)` (an antiderivative of `f`, `F 1 − F 0 = φ/τ`).
1. (algebra, `phi_identity`) `−Phi = τ S + τ/(D²−4) · Q`, `Q = (2/D³) Σ_j (D−j)(D−2j)(1−w_j)`, using
   `Σ_{j=1}^{d−1} (D−j)(D−2j) = D(D−1)(D−2)/6`.
2. (`abs_Q_le`) every term of the sum is at most `D²` in absolute value, so `|Q| ≤ 2`.
3. (trapezoid rule, per cell `[a,b]`, `cell_identity`) with `ℓ(t) = (t−a)(b−t)`, the function `ℓ f' − ℓ' f − 2F` has
   derivative `ℓ f''`, so `(b−a)/2 (f a + f b) − (F b − F a) = ½ ∫_a^b ℓ f''`. As `0 ≤ ℓ ≤ (b−a)²/4` and
   `|f''| ≤ 4 + 2τ` on `[0,1]` (`abs_f2_le`), a cell contributes at most `(4+2τ)(b−a)³/8`; the sum of the cells is
   `|S − φ/τ| ≤ (1/2 + τ/4)/D²` (`trap_bounds`).
4. Combine, with `2/(D²−4) ≤ 2.1/D²`.
-/

open Real Finset

namespace Profiles

namespace PhiGap

/-- `f(x) = x(1−x)e^{−τx}` -/
noncomputable def f (τ x : ℝ) : ℝ := (x - x ^ 2) * exp (-τ * x)
/-- `f'` -/
noncomputable def f1 (τ x : ℝ) : ℝ := (1 - (2 + τ) * x + τ * x ^ 2) * exp (-τ * x)
/-- `f''` -/
noncomputable def f2 (τ x : ℝ) : ℝ :=
  (-τ ^ 2 * x ^ 2 + (τ ^ 2 + 4 * τ) * x - 2 * (1 + τ)) * exp (-τ * x)
/-- antiderivative of `f` -/
noncomputable def F (τ x : ℝ) : ℝ :=
  ((x ^ 2 - x) / τ + (2 * x - 1) / τ ^ 2 + 2 / τ ^ 3) * exp (-τ * x)

lemma hasDerivAt_polyExp (τ x : ℝ) {p : ℝ → ℝ} {p' : ℝ} (hp : HasDerivAt p p' x) :
    HasDerivAt (fun y => p y * exp (-τ * y)) ((p' - τ * p x) * exp (-τ * x)) x := by
  have he : HasDerivAt (fun y => exp (-τ * y)) (exp (-τ * x) * (-τ * 1)) x :=
    ((hasDerivAt_id' x).const_mul (-τ)).exp
  exact (hp.mul he).congr_deriv (by ring)

lemma hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
  (hasDerivAt_pow 2 x).congr_deriv (by norm_num)

lemma hasDerivAt_p0 (x : ℝ) : HasDerivAt (fun y : ℝ => y - y ^ 2) (1 - 2 * x) x :=
  (hasDerivAt_id' x).sub (hasDerivAt_sq' x)

lemma hasDerivAt_f (τ x : ℝ) : HasDerivAt (f τ) (f1 τ x) x :=
  (hasDerivAt_polyExp τ x (hasDerivAt_p0 x)).congr_deriv (by unfold f1; ring)

lemma hasDerivAt_f1 (τ x : ℝ) : HasDerivAt (f1 τ) (f2 τ x) x := by
  have hp : HasDerivAt (fun y : ℝ => 1 - (2 + τ) * y + τ * y ^ 2) (0 - (2 + τ) * 1 + τ * (2 * x)) x :=
    ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul (2 + τ))).add
      ((hasDerivAt_sq' x).const_mul τ)
  exact (hasDerivAt_polyExp τ x hp).congr_deriv (by unfold f2; ring)

lemma hasDerivAt_F {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) : HasDerivAt (F τ) (f τ x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - y) (2 * x - 1) x :=
    (hasDerivAt_sq' x).sub (hasDerivAt_id' x)
  have h2 : HasDerivAt (fun y : ℝ => 2 * y - 1) (2 * 1) x :=
    ((hasDerivAt_id' x).const_mul 2).sub_const 1
  have hp : HasDerivAt (fun y : ℝ => (y ^ 2 - y) / τ + (2 * y - 1) / τ ^ 2 + 2 / τ ^ 3)
      ((2 * x - 1) / τ + 2 * 1 / τ ^ 2) x :=
    ((h1.div_const τ).add (h2.div_const (τ ^ 2))).add_const (2 / τ ^ 3)
  exact (hasDerivAt_polyExp τ x hp).congr_deriv (by unfold f; field_simp; ring)

lemma continuous_f2 (τ : ℝ) : Continuous (f2 τ) := by unfold f2; fun_prop

lemma F_one_sub_F_zero {τ : ℝ} (hτ : τ ≠ 0) : F τ 1 - F τ 0 = phiC τ / τ := by
  unfold F phiC; simp only [mul_one, mul_zero, exp_zero]; field_simp; ring

/-- per-cell Peano identity -/
lemma cell_identity {τ : ℝ} (hτ : τ ≠ 0) (a b : ℝ) :
    (b - a) / 2 * (f τ a + f τ b) - (F τ b - F τ a) =
      (1 / 2) * ∫ t in a..b, (t - a) * (b - t) * f2 τ t := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt
      (fun t => (t - a) * (b - t) * f1 τ t - (a + b - 2 * t) * f τ t - 2 * F τ t)
      ((t - a) * (b - t) * f2 τ t) t := by
    intro t _
    have hl : HasDerivAt (fun t : ℝ => (t - a) * (b - t)) (1 * (b - t) + (t - a) * (0 - 1)) t :=
      ((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_const t b).sub (hasDerivAt_id' t))
    have hl' : HasDerivAt (fun t : ℝ => a + b - 2 * t) (0 - 2 * 1) t :=
      (hasDerivAt_const t (a + b)).sub ((hasDerivAt_id' t).const_mul 2)
    exact (((hl.mul (hasDerivAt_f1 τ t)).sub (hl'.mul (hasDerivAt_f τ t))).sub
      ((hasDerivAt_F hτ t).const_mul 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; have := continuous_f2 τ; fun_prop)]
  ring

/-- `|f''| ≤ 4 + 2τ` on `[0,1]` -/
lemma abs_f2_le {τ x : ℝ} (hτ : 0 ≤ τ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |f2 τ x| ≤ 4 + 2 * τ := by
  have hy : 0 ≤ τ * x := mul_nonneg hτ hx0
  have he := Real.add_one_le_exp (τ * x)
  have hpos := exp_pos (-τ * x)
  have hprod : exp (-τ * x) * exp (τ * x) = 1 := by rw [← exp_add]; simp
  have hle : exp (-τ * x) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hy])
  have hye : τ * x * exp (-τ * x) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left he hpos.le, hprod, hpos]
  have hp1 : -(2 * (1 + τ)) ≤ -τ ^ 2 * x ^ 2 + (τ ^ 2 + 4 * τ) * x - 2 * (1 + τ) := by
    nlinarith only [mul_nonneg (mul_nonneg hy hτ) (sub_nonneg.2 hx1), hy]
  have hp2 : -τ ^ 2 * x ^ 2 + (τ ^ 2 + 4 * τ) * x - 2 * (1 + τ) ≤ (4 + τ) * (τ * x) := by
    nlinarith only [sq_nonneg (τ * x), hτ]
  unfold f2
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hp1 hpos.le,
      mul_le_mul_of_nonneg_left hle (by linarith only [hτ] : 0 ≤ 2 * (1 + τ)), hτ]
  · nlinarith only [mul_le_mul_of_nonneg_right hp2 hpos.le,
      mul_le_mul_of_nonneg_left hye (by linarith only [hτ] : 0 ≤ 4 + τ), hτ]

/-- the trapezoid error of one cell `[a,b] ⊂ [0,1]` -/
lemma abs_cell_le {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(1 / 2) * ∫ t in a..b, (t - a) * (b - t) * f2 τ t| ≤ (4 + 2 * τ) / 8 * (b - a) ^ 3 := by
  have hbd : ∀ t ∈ Set.uIoc a b, ‖(t - a) * (b - t) * f2 τ t‖ ≤ (b - a) ^ 2 / 4 * (4 + 2 * τ) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hat : a < t := ht.1
    have htb : t ≤ b := ht.2
    have h1 : 0 ≤ (t - a) * (b - t) :=
      mul_nonneg (by linarith only [hat]) (by linarith only [htb])
    have h2 : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith only [sq_nonneg (2 * t - a - b)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    exact mul_le_mul h2 (abs_f2_le hτ (by linarith only [ha, hat]) (by linarith only [htb, hb]))
      (abs_nonneg _) (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show (4 + 2 * τ) / 8 * (b - a) ^ 3 = 1 / 2 * ((b - a) ^ 2 / 4 * (4 + 2 * τ) * (b - a)) by ring]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-! ### Finite sums -/

lemma sum_shift_eq_Icc (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, g (i + 1) = ∑ j ∈ Icc 1 n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma sum_Icc_B (D : ℝ) (n : ℕ) : ∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) =
    n * D ^ 2 - 3 * D * (n * (n + 1) / 2) + n * (n + 1) * (2 * n + 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-! ### Trapezoid-rule bounds -/

lemma f_zero (τ : ℝ) : f τ 0 = 0 := by simp [f]
lemma f_one (τ : ℝ) : f τ 1 = 0 := by simp [f]

/-- `|S − φ/τ| ≤ (1/2 + τ/4)/D²` with `S = (1/D) Σ_{j=1}^{n} f(j/D)`, `D = n+1`. -/
lemma trap_bounds {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    |(∑ j ∈ Icc 1 n, f τ (j / ((n : ℝ) + 1))) / ((n : ℝ) + 1) - phiC τ / τ|
      ≤ (1 / 2 + τ / 4) / ((n : ℝ) + 1) ^ 2 := by
  set D : ℝ := (n : ℝ) + 1 with hD_def
  have hD : 0 < D := by positivity
  set x : ℕ → ℝ := fun k => (k : ℝ) / D with hx_def
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x (n + 1) = 1 := by simp only [x]; push_cast; exact div_self hD.ne'
  have hstep : ∀ i : ℕ, x (i + 1) - x i = 1 / D := by
    intro i; simp only [x]; push_cast; field_simp; ring
  have hmono : ∀ i : ℕ, x i ≤ x (i + 1) := fun i => by linarith [hstep i, one_div_pos.mpr hD]
  set Sf := ∑ j ∈ Icc 1 n, f τ (j / D) with hSf
  -- the cell decomposition
  have hcells : Sf / D - phiC τ / τ = ∑ i ∈ range (n + 1),
      (1 / 2) * ∫ t in x i..x (i + 1), (t - x i) * (x (i + 1) - t) * f2 τ t := by
    rw [← F_one_sub_F_zero hτ.ne']
    rw [Finset.sum_congr rfl (fun i _ => (cell_identity hτ.ne' (x i) (x (i + 1))).symm)]
    simp only [hstep]
    rw [sum_sub_distrib, Finset.sum_range_sub (fun k => F τ (x k)), ← mul_sum, sum_add_distrib,
      sum_range_succ' (fun i => f τ (x i)), sum_range_succ (fun i => f τ (x (i + 1))),
      sum_shift_eq_Icc (fun i => f τ (x i)), hx0, hxn, f_zero, f_one, hSf]
    simp only [x]
    ring
  have hterm : ∀ i ∈ range (n + 1),
      |(1 / 2) * ∫ t in x i..x (i + 1), (t - x i) * (x (i + 1) - t) * f2 τ t|
        ≤ (4 + 2 * τ) / 8 * (1 / D) ^ 3 := by
    intro i hi
    have h0 : 0 ≤ x i := by simp only [x]; exact div_nonneg (Nat.cast_nonneg i) hD.le
    have h1 : x (i + 1) ≤ 1 := by
      have h : ((i + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      simp only [x]
      rw [div_le_one hD]
      push_cast at h ⊢
      linarith only [h, hD_def]
    have := abs_cell_le hτ.le h0 (hmono i) h1
    rwa [hstep] at this
  have hD3 : D * (1 / D) ^ 3 = 1 / D ^ 2 := by field_simp
  rw [hcells]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← hD_def,
    show D * ((4 + 2 * τ) / 8 * (1 / D) ^ 3) = (4 + 2 * τ) / 8 * (D * (1 / D) ^ 3) by ring, hD3]
  ring

/-! ### The correction term `Q` -/

/-- `|Q| ≤ 2` for `Q = (2/D³) Σ_j (D−j)(D−2j)(1 − e^{−τj/D})`, `D = n+1`: every term is at most `D²` -/
lemma abs_Q_le {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    |2 / ((n : ℝ) + 1) ^ 3 *
        (((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) * (((n : ℝ) + 1) - 2) / 6 -
          ∑ j ∈ Icc 1 n, (((n : ℝ) + 1) - j) * (((n : ℝ) + 1) - 2 * j) *
            exp (-τ * j / ((n : ℝ) + 1)))| ≤ 2 := by
  set D : ℝ := (n : ℝ) + 1 with hD_def
  have hD : 0 < D := by positivity
  have hB : D * (D - 1) * (D - 2) / 6 = ∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) := by
    rw [sum_Icc_B, hD_def]; ring
  have hsum : D * (D - 1) * (D - 2) / 6 - ∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) * exp (-τ * j / D)
      = ∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) * (1 - exp (-τ * j / D)) := by
    rw [hB, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  have hterm : ∀ j ∈ Icc 1 n, |(D - j) * (D - 2 * j) * (1 - exp (-τ * j / D))| ≤ D ^ 2 := by
    intro j hj
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjD : (j : ℝ) ≤ D := by linarith only [hjn, hD_def]
    have hw0 := exp_pos (-τ * j / D)
    have hw1 : exp (-τ * j / D) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ τ * j / D := by positivity
      rw [neg_mul, neg_div]; linarith only [this])
    have h1 : |D - j| ≤ D := abs_le.2 ⟨by linarith only [hjD, hD], by linarith only [hj0]⟩
    have h2 : |D - 2 * j| ≤ D := abs_le.2 ⟨by linarith only [hjD], by linarith only [hj0]⟩
    have h3 : |1 - exp (-τ * j / D)| ≤ 1 :=
      abs_le.2 ⟨by linarith only [hw1], by linarith only [hw0]⟩
    rw [abs_mul, abs_mul, show D ^ 2 = D * D * 1 by ring]
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hD.le) h3 (abs_nonneg _) (mul_pos hD hD).le
  have hS : |∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) * (1 - exp (-τ * j / D))| ≤ n * D ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [hsum, abs_mul, abs_of_pos (by positivity : 0 < 2 / D ^ 3)]
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
  have e : 2 / D ^ 3 * ((n : ℝ) * D ^ 2) = 2 * ((n : ℝ) / D) := by field_simp
  have hnD : (n : ℝ) / D ≤ 1 := (div_le_one hD).2 (by linarith only [hD_def])
  rw [e]
  linarith only [hnD]

/-! ### The exact decomposition -/

lemma phi_identity (τ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    -(τ * (((n : ℝ) + 1) - 1) / (3 * ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) + 2)))
      - τ / ((n : ℝ) + 1) ^ 2 * ∑ j ∈ Icc 1 n, (((n : ℝ) + 1) - j) *
        ((((n : ℝ) + 1) * j - 2) / (((n : ℝ) + 1) ^ 2 - 4)) * exp (-τ * j / ((n : ℝ) + 1)) =
    -(τ * (∑ j ∈ Icc 1 n, f τ (j / ((n : ℝ) + 1))) / ((n : ℝ) + 1) +
      τ / (((n : ℝ) + 1) ^ 2 - 4) * (2 / ((n : ℝ) + 1) ^ 3 *
        (((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) * (((n : ℝ) + 1) - 2) / 6 -
          ∑ j ∈ Icc 1 n, (((n : ℝ) + 1) - j) * (((n : ℝ) + 1) - 2 * j) *
            exp (-τ * j / ((n : ℝ) + 1))))) := by
  set D : ℝ := (n : ℝ) + 1 with hD_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < D := by positivity
  have hD4 : D ^ 2 - 4 ≠ 0 := by nlinarith
  have hterm : ∀ j ∈ Icc 1 n, τ / D ^ 2 * ((D - j) * ((D * j - 2) / (D ^ 2 - 4)) *
      exp (-τ * j / D)) = τ / D * f τ (j / D) - τ / (D ^ 2 - 4) * (2 / D ^ 3) *
        ((D - j) * (D - 2 * j) * exp (-τ * j / D)) := by
    intro j _
    unfold f
    rw [mul_div_assoc (-τ)]
    field_simp
    ring
  rw [mul_sum, sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← mul_sum]
  field_simp
  ring

end PhiGap

/-- `|φ_d(τ) − φ(τ)| ≤ τ(2.6 + τ/4)/d²` for `d ≥ 16`, `φ_d(τ) = −FirstOrderTerm.Phi τ d` -/
theorem abs_Phi_add_phiC_le (d : ℕ) (hd : 16 ≤ d) (τ : ℝ) (hτ : 0 < τ) :
    |FirstOrderTerm.Phi τ d + phiC τ| ≤ τ * (2.6 + τ / 4) / (d : ℝ) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hPhi := PhiGap.phi_identity τ n (by omega)
  have hS := PhiGap.trap_bounds hτ n
  have hQ := PhiGap.abs_Q_le hτ n
  have hn : (15 : ℝ) ≤ n := by exact_mod_cast (show 15 ≤ n by omega)
  unfold FirstOrderTerm.Phi
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [hPhi]
  set D : ℝ := (n : ℝ) + 1 with hD_def
  set Sf := ∑ j ∈ Icc 1 n, PhiGap.f τ (j / D)
  set Q := 2 / D ^ 3 * (D * (D - 1) * (D - 2) / 6 -
    ∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) * exp (-τ * j / D))
  have hD16 : 16 ≤ D := by linarith only [hn, hD_def]
  have hD0 : 0 < D := by linarith only [hD16]
  have hD4 : 0 < D ^ 2 - 4 := by nlinarith only [hD16]
  have hφ : τ * (phiC τ / τ) = phiC τ := by field_simp
  have hX : -(τ * Sf / D + τ / (D ^ 2 - 4) * Q) + phiC τ =
      -(τ * (Sf / D - phiC τ / τ) + τ / (D ^ 2 - 4) * Q) := by
    rw [mul_sub τ (Sf / D), hφ]; ring
  rw [hX, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul τ, abs_mul (τ / (D ^ 2 - 4)), abs_of_pos hτ, abs_of_pos (div_pos hτ hD4)]
  have h1 := mul_le_mul_of_nonneg_left hS hτ.le
  have h2 := mul_le_mul_of_nonneg_left hQ (div_pos hτ hD4).le
  have h3 : τ / (D ^ 2 - 4) * 2 ≤ τ * 2.1 / D ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hD4 (pow_pos hD0 2)]
    nlinarith only [mul_nonneg hτ.le (by nlinarith only [hD16] : 0 ≤ 0.1 * D ^ 2 - 8.4)]
  have h4 : τ * (2.6 + τ / 4) / D ^ 2 = τ * ((1 / 2 + τ / 4) / D ^ 2) + τ * 2.1 / D ^ 2 := by ring
  rw [h4]
  linarith only [h1, h2, h3]

end Profiles
