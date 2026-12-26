import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import EntropyRates.AllTau.Defs
import EntropyRates.Covariance.ExactCov
import EntropyRates.Covariance.Zeta4Moment
import ExactEntropy.LogFree.MeanAllTau
import ExactEntropy.LogFree.VarianceBound

/-!
# The second-order mean of the entropy from its concentration

`Z = tr X_t / d` has mean `1`, `S` is the entropy, `D̂ = Z (log d − S + log Z)`, `ζ = Z − 1`, `V = E ζ²`.
With `h(z) = z(2 − z) log z` there is the exact identity

`S = log d − D̂ (1 − ζ) + h(Z) − ζ² (log d − S)`.

* `abs_h_sub_le`: `|h(z) − (z − 1) + (z − 1)²/2| ≤ (3/2)|z − 1|³` for every `z > 0` (`h` is not singular at `0`, so no
  moment of `log Z` is needed).
* `split_le`: since `ζ²` is small and `S` is concentrated, the factor `log d − S` of `ζ²` may be replaced by its mean:
  `|E S − (log d − E D̂ + (E[D̂Z] − E D̂) − (1/2 + log d − E S) V)| ≤ (3/2)√(V · E ζ⁴) + √(E ζ⁴ · Var S)`.
  No third moment `E[D̂ζ²]` has to be computed.
* `conc_scalar`: with the bounds of `V`, `E ζ⁴` and `Var S`, the right side is at most
  `y(τ)(1.66 τ + 17.7 √(τ(1+τ)))/d³`, `y = yT`.
* `offset_scalar`: `V · |E S − (log d − D(τ))| ≤ 4ε² + 1.2 (1+τ)³/d³`, from `LogFree.mean_all_tau`.
* **`entropy_split`**: the two together on the walk.
-/

open MeasureTheory Real

noncomputable section

namespace AllTau

/-! ## The scalar function `h` -/

/-- `h(z) = z(2 − z) log z` is its second-order Taylor polynomial at `1` up to `(3/2)|z − 1|³`, for every `z > 0`. -/
theorem abs_h_sub_le (z : ℝ) (hz : 0 < z) :
    |z * (2 - z) * log z - (z - 1) + (z - 1) ^ 2 / 2| ≤ 3 / 2 * (|z - 1| * (z - 1) ^ 2) := by
  rcases le_total 1 z with h1 | h1
  · -- `z = 1 + x`, `x ≥ 0`
    obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ z = 1 + x := ⟨z - 1, by linarith, by ring⟩
    have hl0 : 0 ≤ log (1 + x) := log_nonneg h1
    have hlx : log (1 + x) ≤ x := by have := log_le_sub_one_of_pos hz; linarith
    have hlow : x - x ^ 2 / 2 ≤ log (1 + x) := by
      refine le_trans ?_ (le_log_one_add_of_nonneg hx)
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [pow_nonneg hx 3]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    rw [show 1 + x - 1 = x by ring, abs_of_nonneg hx,
      show (1 + x) * (2 - (1 + x)) = 1 - x ^ 2 by ring, show x * x ^ 2 = x ^ 3 by ring]
    rcases le_total x 1 with hx1 | hx1
    · have hc : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx, hx1]
      have a1 := mul_le_mul_of_nonneg_left hlow hc
      have a2 := mul_le_mul_of_nonneg_left hlx hc
      have hx4 : 0 ≤ x ^ 4 := by positivity
      -- `log z ≤ sinh (log z) = (z − 1/z)/2`
      have hs : log (1 + x) * (2 * (1 + x)) ≤ 2 * x + x ^ 2 := by
        have h := Real.self_le_sinh_iff.2 hl0
        rw [Real.sinh_log hz] at h
        have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (1 + x) by linarith)
        have e : (1 + x - (1 + x)⁻¹) / 2 * (2 * (1 + x)) = 2 * x + x ^ 2 := by field_simp; ring
        linarith only [h2, e]
      have a3 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 - x by linarith)
      rw [abs_le]
      constructor <;> nlinarith only [a1, a3, hx3, hx4]
    · have hc : 0 ≤ x ^ 2 - 1 := by nlinarith only [hx1]
      have a1 := mul_nonneg hc hl0
      have a2 := mul_le_mul_of_nonneg_left hlx hc
      have hx23 : x ^ 2 ≤ x ^ 3 := by nlinarith only [mul_nonneg hx2 (show 0 ≤ x - 1 by linarith)]
      rw [abs_le]
      constructor <;> nlinarith only [a1, a2, hx23, hx2, hx3, hx1]
  · -- `z = 1 − u`, `0 ≤ u < 1`
    obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ z = 1 - u := ⟨1 - z, by linarith, by ring⟩
    have hu1 : 0 < 1 - u := hz
    have hl0 : log (1 - u) ≤ 0 := log_nonpos hz.le h1
    have hc : 0 ≤ 1 + u := by linarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
    -- `sinh (log z) ≤ log z`
    have hs : -(2 * u - u ^ 2) ≤ log (1 - u) * (2 * (1 - u)) := by
      have h := Real.sinh_le_self_iff.2 hl0
      rw [Real.sinh_log hz] at h
      have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (1 - u) by linarith)
      have e : (1 - u - (1 - u)⁻¹) / 2 * (2 * (1 - u)) = -(2 * u - u ^ 2) := by field_simp; ring
      linarith only [h2, e]
    have hup : log (1 - u) ≤ -u - u ^ 2 / 2 := by
      have hw : 0 ≤ u / (1 - u) := div_nonneg hu hu1.le
      have h := le_log_one_add_of_nonneg hw
      have e1 : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp; ring
      have e2 : 2 * (u / (1 - u)) / (u / (1 - u) + 2) = 2 * u / (2 - u) := by
        have : (2 - u) ≠ 0 := by linarith
        have : u + 2 * (1 - u) ≠ 0 := by linarith
        field_simp; ring
      rw [e1, e2, log_inv] at h
      have h3 : u + u ^ 2 / 2 ≤ 2 * u / (2 - u) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith only [hu3]
      linarith only [h, h3]
    rw [show 1 - u - 1 = -u by ring, abs_neg, abs_of_nonneg hu,
      show (1 - u) * (2 - (1 - u)) = (1 - u) * (1 + u) by ring, show u * (-u) ^ 2 = u ^ 3 by ring]
    have a1 := mul_le_mul_of_nonneg_left hs hc
    have a2 := mul_le_mul_of_nonneg_left hup (mul_nonneg hu1.le hc)
    have hu4 : u ^ 4 ≤ u ^ 3 := by nlinarith only [mul_nonneg hu3 hu1.le]
    have hu4' : 0 ≤ u ^ 4 := by positivity
    rw [abs_le]
    constructor <;> nlinarith only [a1, a2, hu3, hu4, hu4']

/-! ## The identity on a probability space -/

/-- The mean of `S` up to the error of replacing `L − S` by its mean in the second-order term. `hμ` holds for a finite
measure on a compact space. -/
theorem split_le {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : ∀ f : Ω → ℝ, Continuous f → Integrable f μ) (Z S Dh : Ω → ℝ) (L : ℝ) (hZ : Continuous Z)
    (hS : Continuous S) (hD : Continuous Dh) (hpos : ∀ ω, 0 < Z ω)
    (hpt : ∀ ω, Dh ω = Z ω * (L - S ω + log (Z ω))) (hEZ : ∫ ω, Z ω ∂μ = 1) :
    |∫ ω, S ω ∂μ - (L - ∫ ω, Dh ω ∂μ + (∫ ω, Dh ω * Z ω ∂μ - ∫ ω, Dh ω ∂μ)
        - (1 / 2 + (L - ∫ ω, S ω ∂μ)) * ∫ ω, (Z ω - 1) ^ 2 ∂μ)|
      ≤ 3 / 2 * √((∫ ω, (Z ω - 1) ^ 2 ∂μ) * ∫ ω, (Z ω - 1) ^ 4 ∂μ)
        + √((∫ ω, (Z ω - 1) ^ 4 ∂μ) * (∫ ω, S ω ^ 2 ∂μ - (∫ ω, S ω ∂μ) ^ 2)) := by
  set m := ∫ ω, S ω ∂μ with hm
  have hlog : Continuous fun ω => log (Z ω) := hZ.log fun ω => (hpos ω).ne'
  set r : Ω → ℝ := fun ω => Z ω * (2 - Z ω) * log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2 with hr
  have hrc : Continuous r := by rw [hr]; fun_prop
  -- the pointwise identity, integrated
  have hid : m - (L - ∫ ω, Dh ω ∂μ + (∫ ω, Dh ω * Z ω ∂μ - ∫ ω, Dh ω ∂μ)
        - (1 / 2 + (L - m)) * ∫ ω, (Z ω - 1) ^ 2 ∂μ)
      = ∫ ω, r ω ∂μ + ∫ ω, (Z ω - 1) ^ 2 * (S ω - m) ∂μ := by
    have e : ∀ ω, r ω + (Z ω - 1) ^ 2 * (S ω - m)
        = S ω + 2 * Dh ω - Dh ω * Z ω + (1 / 2 + (L - m)) * (Z ω - 1) ^ 2 - Z ω + (1 - L) := fun ω => by
      simp only [hr]; rw [hpt ω]; ring
    rw [← integral_add (hμ _ hrc) (hμ _ (by fun_prop))]
    simp_rw [e]
    rw [integral_add (hμ _ (by fun_prop)) (hμ _ (by fun_prop)),
      integral_sub (hμ _ (by fun_prop)) (hμ _ (by fun_prop)),
      integral_add (hμ _ (by fun_prop)) (hμ _ (by fun_prop)),
      integral_sub (hμ _ (by fun_prop)) (hμ _ (by fun_prop)),
      integral_add (hμ _ (by fun_prop)) (hμ _ (by fun_prop)), integral_const_mul, integral_const_mul, hEZ]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hm]
    ring
  rw [hid]
  -- the cubic remainder
  have b1 : |∫ ω, r ω ∂μ| ≤ 3 / 2 * √((∫ ω, (Z ω - 1) ^ 2 ∂μ) * ∫ ω, (Z ω - 1) ^ 4 ∂μ) := by
    have h1 : |∫ ω, r ω ∂μ| ≤ ∫ ω, 3 / 2 * (|Z ω - 1| * (Z ω - 1) ^ 2) ∂μ :=
      (abs_integral_le_integral_abs).trans
        (integral_mono (hμ _ hrc.abs) (hμ _ (by fun_prop)) fun ω => abs_h_sub_le (Z ω) (hpos ω))
    rw [integral_const_mul] at h1
    have h2 := LogFree.cs_sq (μ := μ) (fun ω => |Z ω - 1|) (fun ω => (Z ω - 1) ^ 2) (hμ _ (by fun_prop))
      (hμ _ (by fun_prop)) (hμ _ (by fun_prop))
    simp only [sq_abs, ← pow_mul] at h2
    have h3 := (le_abs_self _).trans (abs_le_sqrt h2)
    norm_num at h3 ⊢
    linarith only [h1, h3]
  -- the concentration of `S`
  have b2 : |∫ ω, (Z ω - 1) ^ 2 * (S ω - m) ∂μ|
      ≤ √((∫ ω, (Z ω - 1) ^ 4 ∂μ) * (∫ ω, S ω ^ 2 ∂μ - m ^ 2)) := by
    have h2 := LogFree.cs_sq (μ := μ) (fun ω => (Z ω - 1) ^ 2) (fun ω => S ω - m) (hμ _ (by fun_prop))
      (hμ _ (by fun_prop)) (hμ _ (by fun_prop))
    have e : ∫ ω, (S ω - m) ^ 2 ∂μ = ∫ ω, S ω ^ 2 ∂μ - m ^ 2 := by
      have e : ∀ ω, (S ω - m) ^ 2 = S ω ^ 2 - 2 * m * S ω + m ^ 2 := fun ω => by ring
      simp_rw [e]
      rw [integral_add (hμ _ (by fun_prop)) (hμ _ (by fun_prop)),
        integral_sub (hμ _ (by fun_prop)) (hμ _ (by fun_prop)), integral_const_mul, ← hm]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [e] at h2
    simp only [← pow_mul] at h2
    exact abs_le_sqrt h2
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-! ## The sizes -/

/-- `e^{3/8} ≤ 1.455` -/
private theorem exp38_le : exp (3 / 8 : ℝ) ≤ 1.455 := by
  have h := Real.exp_bound' (x := 3 / 8) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{6.65/8} ≤ 2.3` -/
private theorem exp_665_le : exp (6.65 / 8 : ℝ) ≤ 2.3 := by
  have h := Real.exp_bound' (x := 6.65 / 8) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  norm_num
  linarith

/-- `Var Z ≤ 0.567 τ²/d²` for `τ ≤ d/8` -/
theorem Vb_le (d τ : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) :
    FluctSimple.Vb d τ ≤ 0.567 * (τ / d) ^ 2 := by
  have hd0 : 0 < d := by linarith
  unfold FluctSimple.Vb
  have h1 : exp (τ * (d - 1) / d ^ 2) ≤ 1.1333 := by
    refine (exp_le_exp.2 ?_).trans FluctSimple.exp_eighth
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hτd, hd, hτ, mul_le_mul_of_nonneg_right hτd hd0.le]
  have h2 : (0 : ℝ) ≤ 1 - 1 / d ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith only [hd]
  have h3 : 1 - 1 / d ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / d ^ 2 := by positivity
    linarith only [this]
  calc τ ^ 2 / (2 * d ^ 2) * (1 - 1 / d ^ 2) * exp (τ * (d - 1) / d ^ 2)
      ≤ τ ^ 2 / (2 * d ^ 2) * 1 * 1.1333 := by gcongr
    _ = 0.56665 * (τ / d) ^ 2 := by field_simp; ring
    _ ≤ 0.567 * (τ / d) ^ 2 := by nlinarith only [sq_nonneg (τ / d)]

/-- the algebraic bracket bound `(1+τ)² + 8τ³/(3d) + 4τ⁴/d² + (33/5)τε e^{13τε/d²} ≤ (1+1.19τ)²` -/
private theorem cub_bracket_le (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) :
    (1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2
        + 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2)
      ≤ (1 + 1.19 * τ) ^ 2 := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hexp2 : Real.exp (13 * τ * ε / d ^ 2) ≤ 1.02 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) FluctSimple.exp_small
    rw [div_le_iff₀ hd2]
    nlinarith
  have hA : 8 * τ ^ 3 / (3 * d) ≤ τ ^ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg τ, mul_nonneg hτ (sq_nonneg τ)]
  have hB : 4 * τ ^ 4 / d ^ 2 ≤ τ ^ 2 / 16 := by
    rw [div_le_div_iff₀ hd2 (by norm_num)]
    have : τ ^ 2 ≤ d ^ 2 / 64 := by nlinarith
    nlinarith [sq_nonneg τ]
  have hC : 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2) ≤ 0.21 * τ := by
    have h1 : 33 / 5 * τ * ε ≤ 0.2 * τ := by nlinarith
    calc 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2) ≤ 33 / 5 * τ * ε * 1.02 := by gcongr
      _ ≤ 0.2 * τ * 1.02 := by gcongr
      _ ≤ 0.21 * τ := by linarith
  nlinarith [sq_nonneg τ, hA, hB, hC]

/-- `ℳ ≤ M_τ`: `e^{6τ/d} ≤ e^{3/4}` and the bracket `≤ (1+1.19τ)²`
(`cub_bracket_le`) -/
theorem Mb_le_MT (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) : FluctSimple.Mb d τ ε ≤ Coefficient.MT τ := by
  have hd0 : 0 < d := by linarith
  have hexp : Real.exp (6 * τ / d) ≤ Real.exp (3 / 4) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hd0]
    nlinarith
  unfold FluctSimple.Mb Coefficient.MT
  have hbr := cub_bracket_le d τ ε hd hτ hτd hε0 hε
  have hbr0 : 0 ≤ (1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2
      + 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2) := by positivity
  exact mul_le_mul hexp hbr hbr0 (exp_pos _).le

/-- `E ζ⁴ ≤ (1.455 y(τ)/d²)²` for `τ ≤ d/8` -/
theorem Ub_le (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) :
    Covariance.Ub d τ ε ≤ (1.455 * yT τ / d ^ 2) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hsτ : 0 ≤ √τ := sqrt_nonneg _
  have has : 3.25 * τ + 12.3 * ε * √τ ≤ Coefficient.sT τ := by
    unfold Coefficient.sT; nlinarith only [mul_le_mul_of_nonneg_right hε hsτ, hsτ]
  have hs0 : 0 ≤ Coefficient.sT τ := by unfold Coefficient.sT; positivity
  have hM0 : 0 ≤ FluctSimple.Mb d τ ε := by unfold FluctSimple.Mb; positivity
  have hMT : FluctSimple.Mb d τ ε ≤ (1.455 * (1 + 1.19 * τ)) ^ 2 := by
    refine (Mb_le_MT d τ ε hd hτ hτd hε0 hε).trans ?_
    unfold Coefficient.MT
    rw [show (3 : ℝ) / 4 = 3 / 8 + 3 / 8 by norm_num, exp_add, mul_pow]
    have := mul_le_mul exp38_le exp38_le (exp_pos _).le (by norm_num)
    have h2 : (0 : ℝ) ≤ (1 + 1.19 * τ) ^ 2 := sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right this h2]
  calc Covariance.Ub d τ ε = (3.25 * τ + 12.3 * ε * √τ) ^ 2 * FluctSimple.Mb d τ ε / d ^ 4 := rfl
    _ ≤ Coefficient.sT τ ^ 2 * (1.455 * (1 + 1.19 * τ)) ^ 2 / d ^ 4 := by gcongr
    _ = (1.455 * yT τ / d ^ 2) ^ 2 := by unfold yT; field_simp

/-- `Var S ≤ 147.6 τ(1+τ)/d²` for `τ ≤ d/8` -/
theorem VS3_le (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) :
    LogFree.VS3 d ε τ ≤ 147.6 * (τ * (1 + τ)) / d ^ 2 := by
  have hd0 : 0 < d := by linarith
  have h1 : exp (6.65 * τ / d) ≤ 2.3 := by
    refine (exp_le_exp.2 ?_).trans exp_665_le
    rw [div_le_div_iff₀ hd0 (by norm_num)]
    linarith only [hτd]
  have h2 : (1 + 2.04 * ε) ^ 2 ≤ 1.1275 := by
    have : 1 + 2.04 * ε ≤ 1.06182 := by linarith only [hε]
    exact (pow_le_pow_left₀ (by positivity) this 2).trans (by norm_num)
  unfold LogFree.VS3 LogFree.Gam3
  have h3 : exp (6.65 * τ / d) * (1 + 2.04 * ε) ^ 2 ≤ 2.3 * 1.1275 :=
    mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
  have h4 : 0 ≤ 56.44 * (τ * (1 + τ)) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  apply div_le_div_of_nonneg_right _ (sq_nonneg d)
  nlinarith only [h5, h4]

/-- The error of `split_le` is at most `y(τ)(1.66τ + 17.7√(τ(1+τ)))/d³`. -/
theorem conc_scalar (d τ ε V W VS : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) (hV : V ≤ FluctSimple.Vb d τ) (hW0 : 0 ≤ W) (hW : W ≤ Covariance.Ub d τ ε)
    (hVS : VS ≤ LogFree.VS3 d ε τ) :
    3 / 2 * √(V * W) + √(W * VS) ≤ yT τ * (1.66 * τ + 17.7 * √(τ * (1 + τ))) / d ^ 3 := by
  have hd0 : 0 < d := by linarith
  have hy0 : 0 ≤ yT τ := by unfold yT Coefficient.sT; positivity
  have hW' := hW.trans (Ub_le d τ ε hd hτ hτd hε0 hε)
  have hV' := hV.trans (Vb_le d τ hd hτ hτd)
  have hVS' := hVS.trans (VS3_le d τ ε hd hτ hτd hε0 hε)
  have hr0 : 0 ≤ √(τ * (1 + τ)) := sqrt_nonneg _
  have hr2 : √(τ * (1 + τ)) ^ 2 = τ * (1 + τ) := sq_sqrt (by positivity)
  have h1 : √(V * W) ≤ yT τ * (1.1 * τ) / d ^ 3 := by
    apply sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc V * W ≤ 0.567 * (τ / d) ^ 2 * (1.455 * yT τ / d ^ 2) ^ 2 := mul_le_mul hV' hW' hW0 (by positivity)
      _ = 1.200353175 * (yT τ * τ / d ^ 3) ^ 2 := by field_simp; ring
      _ ≤ 1.21 * (yT τ * τ / d ^ 3) ^ 2 := by nlinarith only [sq_nonneg (yT τ * τ / d ^ 3)]
      _ = (yT τ * (1.1 * τ) / d ^ 3) ^ 2 := by field_simp; ring
  have h2 : √(W * VS) ≤ yT τ * (17.7 * √(τ * (1 + τ))) / d ^ 3 := by
    apply sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hnn : 0 ≤ yT τ ^ 2 * (τ * (1 + τ)) / d ^ 6 := by positivity
    calc W * VS ≤ W * (147.6 * (τ * (1 + τ)) / d ^ 2) := mul_le_mul_of_nonneg_left hVS' hW0
      _ ≤ (1.455 * yT τ / d ^ 2) ^ 2 * (147.6 * (τ * (1 + τ)) / d ^ 2) :=
          mul_le_mul_of_nonneg_right hW' (by positivity)
      _ = 312.47289 * (yT τ ^ 2 * (τ * (1 + τ)) / d ^ 6) := by field_simp; ring
      _ ≤ 313.29 * (yT τ ^ 2 * (τ * (1 + τ)) / d ^ 6) := by nlinarith only [hnn]
      _ = (yT τ * (17.7 * √(τ * (1 + τ))) / d ^ 3) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, hr2]; field_simp; ring
  have e : yT τ * (1.66 * τ + 17.7 * √(τ * (1 + τ))) / d ^ 3
      = 3 / 2 * (yT τ * (1.1 * τ) / d ^ 3) + yT τ * (17.7 * √(τ * (1 + τ))) / d ^ 3
        + 0.01 * (yT τ * τ / d ^ 3) := by field_simp; ring
  have hnn : 0 ≤ yT τ * τ / d ^ 3 := by positivity
  rw [e]
  linarith only [h1, h2, hnn]

/-- `V · β ≤ 4ε² + 1.2(1+τ)³/d³`, `β` the first-order error of `LogFree.mean_all_tau`. -/
theorem offset_scalar (d τ ε V : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) (hV0 : 0 ≤ V) (hV : V ≤ FluctSimple.Vb d τ) :
    V * (FluctSimple.Vb d τ + √(FluctSimple.Vb d τ * LogFree.VS3 d ε τ)
        + ((τ ^ 2 + 10 * τ + 2) / (24 * d ^ 2) + (τ ^ 4 / 1440 + τ ^ 3 / 540) / d ^ 4
          + 1.11 * ε + τ * ε / d ^ 2 + τ * ε ^ 2 / (10 * d)))
      ≤ 4 * ε ^ 2 + 1.2 * (1 + τ) ^ 3 / d ^ 3 := by
  have hd0 : 0 < d := by linarith
  have hVb := Vb_le d τ hd hτ hτd
  have hVS := VS3_le d τ ε hd hτ hτd hε0 hε
  have hVb0 : 0 ≤ FluctSimple.Vb d τ := hV0.trans hV
  -- `x = τ/d ≤ 1/8`, `w = 1/d ≤ 1/16`
  set x := τ / d with hx
  set w := 1 / d with hw
  have hx0 : 0 ≤ x := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hx1 : x ≤ 1 / 8 := by rw [hx, div_le_iff₀ hd0]; linarith only [hτd]
  have hw1 : w ≤ 1 / 16 := by rw [hw]; exact one_div_le_one_div_of_le (by norm_num) hd
  have hsq : √(FluctSimple.Vb d τ * LogFree.VS3 d ε τ) ≤ 9.2 * x * (x + w / 2) := by
    apply sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc FluctSimple.Vb d τ * LogFree.VS3 d ε τ
        ≤ 0.567 * x ^ 2 * (147.6 * (τ * (1 + τ)) / d ^ 2) := mul_le_mul hVb hVS (by
            unfold LogFree.VS3 LogFree.Gam3; positivity) (by positivity)
      _ = 83.6892 * x ^ 2 * (x * (x + w)) := by rw [hx, hw]; field_simp; ring
      _ ≤ (9.2 * x * (x + w / 2)) ^ 2 := by
          have a : 0 ≤ x ^ 2 * (x * (x + w)) := by positivity
          have b : 0 ≤ x ^ 2 * w ^ 2 := by positivity
          nlinarith only [a, b]
  have e1 : (τ ^ 2 + 10 * τ + 2) / (24 * d ^ 2) = (x ^ 2 + 10 * x * w + 2 * w ^ 2) / 24 := by
    rw [hx, hw]; field_simp
  have e2 : (τ ^ 4 / 1440 + τ ^ 3 / 540) / d ^ 4 = x ^ 4 / 1440 + x ^ 3 * w / 540 := by
    rw [hx, hw]; field_simp
  have e3 : τ * ε / d ^ 2 = x * w * ε := by rw [hx, hw]; field_simp
  have e4 : τ * ε ^ 2 / (10 * d) = x * ε ^ 2 / 10 := by rw [hx]; field_simp
  have e5 : 1.2 * (1 + τ) ^ 3 / d ^ 3 = 1.2 * (x + w) ^ 3 := by rw [hx, hw]; field_simp; ring
  rw [e1, e2, e3, e4, e5]
  -- the bracket is at most `2.2 x + 0.2 w + 1.2 ε`
  have hxx : x ^ 2 ≤ x / 8 := by nlinarith only [hx0, hx1]
  have hxw : x * w ≤ w / 8 := by nlinarith only [hw0, hx1]
  have hww : w ^ 2 ≤ w / 16 := by nlinarith only [hw0, hw1]
  have hβ : FluctSimple.Vb d τ + √(FluctSimple.Vb d τ * LogFree.VS3 d ε τ)
        + ((x ^ 2 + 10 * x * w + 2 * w ^ 2) / 24 + (x ^ 4 / 1440 + x ^ 3 * w / 540)
          + 1.11 * ε + x * w * ε + x * ε ^ 2 / 10)
      ≤ 1.3 * x + 0.7 * w + 1.13 * ε := by
    have t1 : x ^ 4 / 1440 + x ^ 3 * w / 540 ≤ 0.001 * x := by
      have h3 : x ^ 3 ≤ x / 64 := by nlinarith only [hx0, hx1, hxx]
      have h4 : x ^ 4 ≤ x / 512 := by nlinarith only [hx0, hx1, h3, pow_nonneg hx0 3]
      have h5 : x ^ 3 * w ≤ x / 64 := by nlinarith only [h3, hw0, hw1, pow_nonneg hx0 3, hx0]
      linarith only [h4, h5, hx0]
    have t2 : x * w * ε ≤ 0.01 * ε := by
      have : x * w ≤ 0.01 := by nlinarith only [hxw, hw1]
      exact mul_le_mul_of_nonneg_right this hε0
    have t3 : x * ε ^ 2 / 10 ≤ 0.01 * ε := by
      have : x * ε ≤ 0.1 := by nlinarith only [hx0, hx1, hε0, hε]
      nlinarith only [mul_le_mul_of_nonneg_right this hε0]
    nlinarith only [hVb, hsq, t1, t2, t3, hxx, hxw, hww, hx0, hw0]
  have hV' : V ≤ 0.567 * x ^ 2 := hV.trans hVb
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  calc V * _ ≤ 0.567 * x ^ 2 * (1.3 * x + 0.7 * w + 1.13 * ε) :=
        mul_le_mul hV' hβ (by positivity) (by positivity)
    _ ≤ 4 * ε ^ 2 + 1.2 * (x + w) ^ 3 := by
        have a1 : 0.567 * x ^ 2 * (1.13 * ε) ≤ 4 * ε ^ 2 + 0.03 * x ^ 4 := by
          nlinarith only [sq_nonneg (2 * ε - 0.16017 * x ^ 2), pow_nonneg hx0 4]
        have a2 : x ^ 4 ≤ x ^ 3 := by nlinarith only [pow_nonneg hx0 3, hx1]
        have a3 : 0 ≤ x ^ 2 * w := by positivity
        have a4 : 0 ≤ x * w ^ 2 := by positivity
        have a5 : 0 ≤ w ^ 3 := by positivity
        nlinarith only [a1, a2, a3, a4, a5, pow_nonneg hx0 3]

/-! ## The walk -/

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- **The mean entropy to second order from the mean and the covariance of `D̂`**:
`|E S − (log d − E D̂ + Cov(D̂,Z) − (1/2 + D(τ)) Var Z)| ≤ 4ε² + (1.2(1+τ)³ + y(τ)(1.66τ + 17.7√(τ(1+τ))))/d³`. -/
theorem entropy_split (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (hτd : Rqc.PowerSums.κ d (Setting.stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (Setting.stepC B)
    let τ := Rqc.PowerSums.κ d (Setting.stepC B) * t
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t) + Covariance.covDZ B t
        - (1 / 2 + EulerMaclaurin.D τ) * ∫ U, (Walk.Z B t U - 1) ^ 2 ∂(Walk.P t))|
      ≤ 4 * ε ^ 2 + 1.2 * (1 + τ) ^ 3 / (d : ℝ) ^ 3
        + yT τ * (1.66 * τ + 17.7 * √(τ * (1 + τ))) / (d : ℝ) ^ 3 := by
  intro ε τ
  have hd0 : 0 < d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ ε := Rqc.PowerSums.eps_nonneg _
  have hτ0 : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have hSc := LogFree.continuous_S B hB t
  have hsplit := split_le (μ := Walk.P t) (fun f hf => Walk.integrable_of_continuous_path hf) (Walk.Z B t)
    (Fluct.S B t) (Walk.Dhat B t) (log d) (Walk.continuous_Z B hB t) hSc (Walk.continuous_Dhat B hB t)
    (Fluct.Z_pos B hd0 hB t) (fun U => LogFree.Dhat_eq_Z B hd0 hB t U) (Walk.EZ B hd0 hB htr t)
  have hVS : Variance.pvar t (Fluct.S B t) ≤ LogFree.VS3 d ε τ := by
    have h := LogFree.var_S_logFree hd B htr hε t
    have e : Fluct.S B t = Rqc.vnEntropy ∘ Walk.X B t := funext fun U => Variance.S_eq_Sm B t U
    rw [e]; exact h
  have hmean := LogFree.mean_all_tau B hB htr hd hε hp2 t ht hVS
  have hV := Fluct.intZsq_le B (by omega) hB htr (hε.trans (by norm_num)) t
  have hW := Covariance.zeta4 B hd hB htr hε t
  simp only at hmean
  set V := ∫ U, (Walk.Z B t U - 1) ^ 2 ∂(Walk.P t) with hVdef
  set W := ∫ U, (Walk.Z B t U - 1) ^ 4 ∂(Walk.P t) with hWdef
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t) with hES
  have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hW0 : 0 ≤ W := integral_nonneg fun _ => by positivity
  have h1 := conc_scalar d τ ε V W (Variance.pvar t (Fluct.S B t)) hdR hτ0 hτd hε0 hε hV hW0 hW hVS
  have h2 := (mul_le_mul_of_nonneg_left hmean hV0).trans (offset_scalar d τ ε V hdR hτ0 hτd hε0 hε hV0 hV)
  have hsplit' : |ES - (log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t) + Covariance.covDZ B t
      - (1 / 2 + (log d - ES)) * V)| ≤ 3 / 2 * √(V * W) + √(W * Variance.pvar t (Fluct.S B t)) := hsplit
  have h3 : |V * (ES - (log d - EulerMaclaurin.D τ))| = V * |ES - (log d - EulerMaclaurin.D τ)| := by
    rw [abs_mul, abs_of_nonneg hV0]
  have key : ES - (log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t) + Covariance.covDZ B t
        - (1 / 2 + EulerMaclaurin.D τ) * V)
      = (ES - (log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t) + Covariance.covDZ B t
        - (1 / 2 + (log d - ES)) * V)) + V * (ES - (log d - EulerMaclaurin.D τ)) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [h3]
  linarith only [h1, h2, hsplit']

end AllTau
