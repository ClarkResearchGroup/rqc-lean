import EntropyRates.Profiles.PhiG

/-!
# Finite-`d` versus limiting first-order profile

`φ_d(τ) = −FirstOrderTerm.Phi τ d = τ(d−1)/(3d²(d+2)) + (τ/d²) Σ_{j=1}^{d−1} (d−j)(dj−2)/(d²−4) e^{−τj/d}`.
Main result: `|φ_d(τ) − φ(τ)| ≤ τ/(2d²)` for `d ≥ 16`, `τ > 0`
(proof: notes/derivations/phi_gap/phi_gap.tex, with sharper/simpler constants below).

## Proof plan (as formalised)
Write `D = d`, `h = 1/D`, `w_j = e^{−τ j/D}`, `f(x) = x(1−x)e^{−τx}`, `S = h Σ_{j=1}^{d−1} f(j/D)`, and
`F(x) = −e^{−τx}((x−x²)/τ + (1−2x)/τ² − 2/τ³)` (an antiderivative of `f`, `F 1 − F 0 = φ/τ`).
1. (algebra) `−Phi = τ S + τ/(D²−4) · Q`, `Q = (2/D³) Σ_j (D−j)(D−2j)(1−w_j)`, using
   `Σ_{j=1}^{d−1} (D−j)(D−2j) = D(D−1)(D−2)/6`.
2. (Q bounds, termwise) `(D−j)(D−2j)(1−w_j) ≤ (D−j)(D−2j)(1−e^{−τ/2})` gives
   `Q ≤ (D−1)(D−2)/(3D²)`; `(D−j)(D−2j)(1−w_j) ≥ −j²/4` gives `Q ≥ −1/6`.
3. (trapezoid, per cell `[a,b]`) with `ℓ(t) = (t−a)(b−t)`, the function
   `Ψ = ℓ f' − ℓ' f − 2F` has derivative `ℓ f''`, so `(b−a)/2 (f a + f b) − (F b − F a) = ½ ∫_a^b ℓ f''`.
   As `0 ≤ ℓ ≤ h²/4`: `ℓ f'' ≤ h²/4 · max(f'',0)` and `ℓ f'' ≥ h²/4 · min(f'',0)`. Summing cells:
   `(1/8)∫₀¹ min(f'',0) ≤ D²(S − φ/τ) ≤ (1/8)∫₀¹ max(f'',0)`.
4. (sign of `f'' = e^{−τx} q(x)`) `q = −τ²(x−ξ)(x−ξ')`, `ξ,ξ' = (τ+4∓√(τ²+8))/(2τ)`; for `τ ≤ 1`, `q ≤ 0` on
   `[0,1]`; for `τ > 1`, `0 ≤ ξ ≤ 1 ≤ ξ'`. With `−f' ≤ 1` on `[0,1]` (from `(1+y)e^{−y} ≤ 1`) this gives
   `∫₀¹ max(f'',0) ≤ 1`, `∫₀¹ min(f'',0) ≥ −2`, i.e. `−1/4 ≤ D²(S − φ/τ) ≤ 1/8`.
5. Combine: `D²(φ_d − φ)/τ ∈ [−1/4 − (64/63)/6, 1/8 + 1/3] ⊂ [−1/2, 1/2]`.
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

lemma integral_f2 (τ a b : ℝ) : ∫ t in a..b, f2 τ t = f1 τ b - f1 τ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_f1 τ x)
    ((continuous_f2 τ).intervalIntegrable _ _)

lemma cell_upper (τ a b : ℝ) (hab : a ≤ b) :
    (1 / 2) * ∫ t in a..b, (t - a) * (b - t) * f2 τ t ≤
      (b - a) ^ 2 / 8 * ∫ t in a..b, max (f2 τ t) 0 := by
  have hc := continuous_f2 τ
  have key : ∫ t in a..b, (t - a) * (b - t) * f2 τ t ≤
      ∫ t in a..b, (b - a) ^ 2 / 4 * max (f2 τ t) 0 := by
    apply intervalIntegral.integral_mono_on hab
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro t ht
    have h1 : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    have h2 : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - a - b)]
    calc (t - a) * (b - t) * f2 τ t ≤ (t - a) * (b - t) * max (f2 τ t) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) h1
      _ ≤ (b - a) ^ 2 / 4 * max (f2 τ t) 0 := mul_le_mul_of_nonneg_right h2 (le_max_right _ _)
  rw [intervalIntegral.integral_const_mul] at key
  linarith

lemma cell_lower (τ a b : ℝ) (hab : a ≤ b) :
    (b - a) ^ 2 / 8 * ∫ t in a..b, min (f2 τ t) 0 ≤
      (1 / 2) * ∫ t in a..b, (t - a) * (b - t) * f2 τ t := by
  have hc := continuous_f2 τ
  have key : ∫ t in a..b, (b - a) ^ 2 / 4 * min (f2 τ t) 0 ≤
      ∫ t in a..b, (t - a) * (b - t) * f2 τ t := by
    apply intervalIntegral.integral_mono_on hab
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro t ht
    have h1 : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    have h2 : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - a - b)]
    calc (b - a) ^ 2 / 4 * min (f2 τ t) 0 ≤ (t - a) * (b - t) * min (f2 τ t) 0 :=
          mul_le_mul_of_nonpos_right h2 (min_le_right _ _)
      _ ≤ (t - a) * (b - t) * f2 τ t := mul_le_mul_of_nonneg_left (min_le_left _ _) h1
  rw [intervalIntegral.integral_const_mul] at key
  linarith

lemma f1_zero (τ : ℝ) : f1 τ 0 = 1 := by simp [f1]
lemma f1_one (τ : ℝ) : f1 τ 1 = -exp (-τ) := by simp [f1]; ring

/-- `−f' ≤ 1` on `[0,1]` -/
lemma neg_f1_le {τ x : ℝ} (hτ : 0 ≤ τ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : -f1 τ x ≤ 1 := by
  unfold f1
  have he := Real.add_one_le_exp (τ * x)
  have hpos := exp_pos (-τ * x)
  have hprod : exp (-τ * x) * exp (τ * x) = 1 := by rw [← exp_add]; simp
  have hy : 0 ≤ τ * x := mul_nonneg hτ hx0
  have hq : -(1 - (2 + τ) * x + τ * x ^ 2) ≤ τ * x + 1 := by nlinarith [mul_nonneg hy hx0]
  nlinarith [mul_le_mul_of_nonneg_left hq hpos.le, mul_le_mul_of_nonneg_left he hpos.le]

lemma f2_nonpos_of_le_one {τ x : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hx1 : x ≤ 1) :
    f2 τ x ≤ 0 := by
  unfold f2
  apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
  have h1 : 0 ≤ (1 - x) * (τ * (4 - τ * x)) :=
    mul_nonneg (by linarith) (mul_nonneg hτ.le (by nlinarith))
  nlinarith

/-- the sign change point `ξ = (τ + 4 − √(τ²+8))/(2τ)` -/
noncomputable def xi (τ : ℝ) : ℝ := (τ + 4 - √(τ ^ 2 + 8)) / (2 * τ)

lemma xi_facts {τ : ℝ} (hτ : 1 < τ) : 0 ≤ xi τ ∧ xi τ ≤ 1 ∧
    (∀ x, 0 ≤ x → x ≤ xi τ → f2 τ x ≤ 0) ∧ (∀ x, xi τ ≤ x → x ≤ 1 → 0 ≤ f2 τ x) := by
  set s := √(τ ^ 2 + 8) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = τ ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hτ0 : 0 < τ := by linarith
  have h2τ : 0 < 2 * τ := by linarith
  have hξ : 2 * τ * xi τ = τ + 4 - s := by unfold xi; rw [← hs_def]; field_simp
  have hsτ : τ ≤ s := by nlinarith
  have hq : ∀ x, -4 * (-τ ^ 2 * x ^ 2 + (τ ^ 2 + 4 * τ) * x - 2 * (1 + τ)) =
      (2 * τ * x - τ - 4 + s) * (2 * τ * x - τ - 4 - s) := by
    intro x; nlinarith [hs2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ 2 * τ * xi τ := by rw [hξ]; nlinarith
    by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h
    have : 2 * τ < 2 * τ * xi τ := by nlinarith
    rw [hξ] at this; nlinarith
  · intro x _ hx
    unfold f2
    apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
    have hA : 2 * τ * x - τ - 4 + s ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hx h2τ.le]
    have := hq x
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hA (by linarith : 2 * τ * x - τ - 4 - s ≤ 0)]
  · intro x hx hx1
    unfold f2
    apply mul_nonneg _ (exp_pos _).le
    have hA : 0 ≤ 2 * τ * x - τ - 4 + s := by nlinarith [mul_le_mul_of_nonneg_left hx h2τ.le]
    have hB : 2 * τ * x - τ - 4 - s ≤ 0 := by nlinarith
    have := hq x
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hA hB]

/-- `∫₀¹ max(f'',0) ≤ 1` and `∫₀¹ min(f'',0) ≥ −2` -/
lemma integral_pos_neg_parts {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in (0:ℝ)..1, max (f2 τ t) 0 ≤ 1 ∧ -2 ≤ ∫ t in (0:ℝ)..1, min (f2 τ t) 0 := by
  have hc := continuous_f2 τ
  have hM : Continuous fun t => max (f2 τ t) 0 := by fun_prop
  have hm : Continuous fun t => min (f2 τ t) 0 := by fun_prop
  have he : exp (-τ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he0 := exp_pos (-τ)
  rcases le_or_gt τ 1 with h1 | h1
  · have hle : ∀ t ∈ Set.uIcc (0:ℝ) 1, f2 τ t ≤ 0 := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      exact f2_nonpos_of_le_one hτ h1 ht.2
    constructor
    · rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
        (fun t ht => max_eq_right (hle t ht))]
      simp
    · rw [intervalIntegral.integral_congr (g := f2 τ) (fun t ht => min_eq_left (hle t ht)),
        integral_f2, f1_zero, f1_one]
      linarith
  · obtain ⟨hξ0, hξ1, hneg, hpos⟩ := xi_facts h1
    have hf1 := neg_f1_le hτ.le hξ0 hξ1
    constructor
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := xi τ)
        (hM.intervalIntegrable _ _) (hM.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_congr (a := 0) (b := xi τ) (g := fun _ => (0:ℝ))
          (fun t ht => by
            rw [Set.uIcc_of_le hξ0] at ht; exact max_eq_right (hneg t ht.1 ht.2)),
        intervalIntegral.integral_congr (a := xi τ) (b := 1) (g := f2 τ)
          (fun t ht => by
            rw [Set.uIcc_of_le hξ1] at ht; exact max_eq_left (hpos t ht.1 ht.2)),
        integral_f2, f1_one]
      simp; linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := xi τ)
        (hm.intervalIntegrable _ _) (hm.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_congr (a := 0) (b := xi τ) (g := f2 τ)
          (fun t ht => by
            rw [Set.uIcc_of_le hξ0] at ht; exact min_eq_left (hneg t ht.1 ht.2)),
        intervalIntegral.integral_congr (a := xi τ) (b := 1) (g := fun _ => (0:ℝ))
          (fun t ht => by
            rw [Set.uIcc_of_le hξ1] at ht; exact min_eq_right (hpos t ht.1 ht.2)),
        integral_f2, f1_zero]
      simp; linarith

/-! ### Finite sums -/

lemma sum_shift_eq_Icc (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, g (i + 1) = ∑ j ∈ Icc 1 n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma sum_Icc_sq (n : ℕ) : ∑ j ∈ Icc 1 n, ((j : ℝ)) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma sum_Icc_B (D : ℝ) (n : ℕ) : ∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) =
    n * D ^ 2 - 3 * D * (n * (n + 1) / 2) + n * (n + 1) * (2 * n + 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-! ### Trapezoid-rule bounds -/

lemma f_zero (τ : ℝ) : f τ 0 = 0 := by simp [f]
lemma f_one (τ : ℝ) : f τ 1 = 0 := by simp [f]

/-- `−1/4 ≤ D²(S − φ/τ) ≤ 1/8` with `S = (1/D) Σ_{j=1}^{n} f(j/D)`, `D = n+1`. -/
lemma trap_bounds {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    -1 / 4 ≤ ((n : ℝ) + 1) ^ 2 * ((∑ j ∈ Icc 1 n, f τ (j / ((n : ℝ) + 1))) / ((n : ℝ) + 1)
      - phiC τ / τ) ∧
    ((n : ℝ) + 1) ^ 2 * ((∑ j ∈ Icc 1 n, f τ (j / ((n : ℝ) + 1))) / ((n : ℝ) + 1)
      - phiC τ / τ) ≤ 1 / 8 := by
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
  have hint : ∀ g : ℝ → ℝ, Continuous g →
      ∑ i ∈ range (n + 1), ∫ t in x i..x (i + 1), g t = ∫ t in (0:ℝ)..1, g t := by
    intro g hg
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hg.intervalIntegrable _ _),
      hx0, hxn]
  obtain ⟨hP, hN⟩ := integral_pos_neg_parts hτ
  have hc := continuous_f2 τ
  have hD2 : D ^ 2 * (1 / D) ^ 2 = 1 := by field_simp
  constructor
  · have hlow : (1 / D) ^ 2 / 8 * ∫ t in (0:ℝ)..1, min (f2 τ t) 0 ≤ Sf / D - phiC τ / τ := by
      rw [hcells, ← hint _ (by fun_prop), mul_sum]
      apply sum_le_sum; intro i _
      have := cell_lower τ (x i) (x (i + 1)) (hmono i)
      rwa [hstep] at this
    have := mul_le_mul_of_nonneg_left hlow (sq_nonneg D)
    nlinarith
  · have hup : Sf / D - phiC τ / τ ≤ (1 / D) ^ 2 / 8 * ∫ t in (0:ℝ)..1, max (f2 τ t) 0 := by
      rw [hcells, ← hint _ (by fun_prop), mul_sum]
      apply sum_le_sum; intro i _
      have := cell_upper τ (x i) (x (i + 1)) (hmono i)
      rwa [hstep] at this
    have := mul_le_mul_of_nonneg_left hup (sq_nonneg D)
    nlinarith

/-! ### The correction term `Q` -/

/-- `Σ_j (D−j)(D−2j) e^{−τj/D} ≥ 0` (termwise comparison with `e^{−τ/2}`) -/
lemma Sw_nonneg {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ ∑ j ∈ Icc 1 n, ((n : ℝ) + 1 - j) * ((n : ℝ) + 1 - 2 * j) *
      exp (-τ * j / ((n : ℝ) + 1)) := by
  set D : ℝ := (n : ℝ) + 1 with hD_def
  have hD : 0 < D := by positivity
  set ws := exp (-τ / 2)
  have hterm : ∀ j ∈ Icc 1 n, (D - j) * (D - 2 * j) * ws ≤
      (D - j) * (D - 2 * j) * exp (-τ * j / D) := by
    intro j hj
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hDj : 0 ≤ D - j := by linarith
    have key : -τ * j / D - (-τ / 2) = τ * (D - 2 * j) / (2 * D) := by field_simp; ring
    have hmul : 0 ≤ (D - 2 * j) * (exp (-τ * j / D) - ws) := by
      rcases le_or_gt 0 (D - 2 * j) with h | h
      · apply mul_nonneg h
        have : -τ / 2 ≤ -τ * j / D := by
          have : 0 ≤ τ * (D - 2 * j) / (2 * D) := by positivity
          linarith
        linarith [exp_le_exp.mpr this]
      · apply mul_nonneg_of_nonpos_of_nonpos h.le
        have : -τ * j / D ≤ -τ / 2 := by
          have : τ * (D - 2 * j) / (2 * D) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hτ.le h.le) (by positivity)
          linarith
        linarith [exp_le_exp.mpr this]
    nlinarith [mul_nonneg hDj hmul]
  have hsum := sum_le_sum hterm
  rw [← sum_mul, sum_Icc_B] at hsum
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : 0 ≤ n * D ^ 2 - 3 * D * (n * (n + 1) / 2) + n * (n + 1) * (2 * n + 1) / 3 := by
    rw [hD_def]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n) (by linarith : (0:ℝ) ≤ n - 1)]
  exact le_trans (mul_nonneg hB (exp_pos _).le) hsum

/-- `ΣB − Σ B w ≥ −(1/4) Σ j²` (termwise `(D−j)(D−2j)(1−w_j) ≥ −j²/4`) -/
lemma sumB_sub_Sw_ge {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    -(1 / 4) * (n * (n + 1) * (2 * n + 1) / 6) ≤
      ∑ j ∈ Icc 1 n, ((n : ℝ) + 1 - j) * ((n : ℝ) + 1 - 2 * j) -
      ∑ j ∈ Icc 1 n, ((n : ℝ) + 1 - j) * ((n : ℝ) + 1 - 2 * j) *
        exp (-τ * j / ((n : ℝ) + 1)) := by
  set D : ℝ := (n : ℝ) + 1 with hD_def
  have hD : 0 < D := by positivity
  rw [← sum_sub_distrib, ← sum_Icc_sq, mul_sum]
  apply sum_le_sum
  intro j _
  have hw0 := exp_pos (-τ * j / D)
  have hw1 : exp (-τ * j / D) ≤ 1 := exp_le_one_iff.mpr (by
    have : 0 ≤ τ * j / D := by positivity
    rw [neg_mul, neg_div]; linarith)
  have hsq : 0 ≤ (D - 3 / 2 * j) ^ 2 := sq_nonneg _
  rcases le_or_gt 0 ((D - j) * (D - 2 * j)) with h | h
  · nlinarith [mul_nonneg h (by linarith : 0 ≤ 1 - exp (-τ * j / D)), sq_nonneg (j : ℝ)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ -((D - j) * (D - 2 * j))) hw0.le]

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
  have hD2 : D + 2 ≠ 0 := by linarith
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

theorem abs_Phi_add_phiC_le (d : ℕ) (hd : 16 ≤ d) (τ : ℝ) (hτ : 0 < τ) :
    |FirstOrderTerm.Phi τ d + phiC τ| ≤ τ / (2 * (d : ℝ) ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 15 ≤ n := by omega
  have hPhi := PhiGap.phi_identity τ n (by omega)
  obtain ⟨ha1, ha2⟩ := PhiGap.trap_bounds hτ n
  have hSw := PhiGap.Sw_nonneg hτ n (by omega)
  have hQl := PhiGap.sumB_sub_Sw_ge hτ n
  rw [PhiGap.sum_Icc_B] at hQl
  unfold FirstOrderTerm.Phi
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [hPhi]
  set D : ℝ := (n : ℝ) + 1 with hD_def
  set Sf := ∑ j ∈ Icc 1 n, PhiGap.f τ (j / D)
  set Sw := ∑ j ∈ Icc 1 n, (D - j) * (D - 2 * j) * exp (-τ * j / D)
  have hn' : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have hD16 : 16 ≤ D := by linarith
  have hD : 0 < D := by linarith
  have hD4 : 0 < D ^ 2 - 4 := by nlinarith
  set a := D ^ 2 * (Sf / D - phiC τ / τ) with ha
  set Q := 2 / D ^ 3 * (D * (D - 1) * (D - 2) / 6 - Sw) with hQ
  -- bounds on `Q`
  have hQup : Q * D ^ 2 ≤ (D ^ 2 - 4) / 3 := by
    rw [hQ]
    have : 2 / D ^ 3 * (D * (D - 1) * (D - 2) / 6 - Sw) * D ^ 2 =
        (D - 1) * (D - 2) / 3 - 2 * Sw / D := by field_simp; ring
    rw [this]
    have : 0 ≤ 2 * Sw / D := by positivity
    nlinarith
  have hQlo : -(D ^ 2 - 4) / 6 * (64 / 63) ≤ Q * D ^ 2 := by
    have hsq : D * (D - 1) * (D - 2) / 6 - Sw ≥ -(1 / 4) * ((D - 1) * D * (2 * D - 1) / 6) := by
      have e1 : (n : ℝ) = D - 1 := by rw [hD_def]; ring
      have e2 : D * (D - 1) * (D - 2) / 6 = (n : ℝ) * D ^ 2 - 3 * D * (n * (n + 1) / 2) +
          n * (n + 1) * (2 * n + 1) / 3 := by rw [e1]; ring
      rw [e2]
      have e3 : (D - 1) * D * (2 * D - 1) / 6 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
        rw [e1]; ring
      rw [e3]; exact hQl
    have : Q * D ^ 2 = 2 / D * (D * (D - 1) * (D - 2) / 6 - Sw) := by
      rw [hQ]; field_simp
    rw [this]
    have h2 : 2 / D * (D * (D - 1) * (D - 2) / 6 - Sw) ≥
        2 / D * (-(1 / 4) * ((D - 1) * D * (2 * D - 1) / 6)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h3 : 2 / D * (-(1 / 4) * ((D - 1) * D * (2 * D - 1) / 6)) =
        -((D - 1) * (2 * D - 1)) / 12 := by field_simp; ring
    nlinarith
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hX : -(τ * Sf / D + τ / (D ^ 2 - 4) * Q) + phiC τ =
      -(τ / D ^ 2 * (a + Q * D ^ 2 / (D ^ 2 - 4))) := by
    rw [ha]; field_simp; ring
  have hb1 : Q * D ^ 2 / (D ^ 2 - 4) ≤ 1 / 3 := by
    rw [div_le_iff₀ hD4]; linarith
  have hb2 : -(1 / 6) * (64 / 63) ≤ Q * D ^ 2 / (D ^ 2 - 4) := by
    rw [le_div_iff₀ hD4]; linarith
  have habs : |a + Q * D ^ 2 / (D ^ 2 - 4)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [hX, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < τ / D ^ 2)]
  calc τ / D ^ 2 * |a + Q * D ^ 2 / (D ^ 2 - 4)| ≤ τ / D ^ 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = τ / (2 * D ^ 2) := by field_simp

end Profiles
