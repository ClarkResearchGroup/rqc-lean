import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Lemma logZ (Chebyshev split at `Z = 1/2`) of `exact_entropy_critical.tex`, parts (i)–(ii)

Abstract setting: a probability space, a real random variable `Z` with `E Z = 1`, `Z ∈ L²`, and a
sure lower bound `Z ≥ z₀ > 0` (in the paper `z₀ = (det A)^{t/d}` and `Λ₀ = −log z₀`).
Let `𝒜 = {Z < 1/2}`.

(i)  `P(𝒜) ≤ 4 Var Z`  (Chebyshev, since `𝒜 ⊆ {|Z − 1| ≥ 1/2}`);
(ii) `|E log Z| ≤ Var Z + (Λ₀ + 1) P(𝒜) ≤ (5 + 4Λ₀) Var Z`.

The proof of (ii) is the paper's: write `log Z = ζ + r(ζ)` with `ζ = Z − 1`, `r(u) = log(1+u) − u`;
`E ζ = 0`; on `𝒜ᶜ` (`ζ ≥ −1/2`) one has `|r(ζ)| ≤ ζ²`; on `𝒜`, `|r(ζ)| ≤ |log Z| + |ζ| ≤ Λ₀ + 1`.
The pointwise bound `|r(u)| ≤ u²` for `u ∈ [−1/2, 0]` is obtained from Mathlib's Taylor estimate
for `log(1 − x)` with five terms (the paper's series argument gives `u²/(2(1+u))`, which is not in
Mathlib in that form).
-/

open MeasureTheory ProbabilityTheory Real

namespace ChebSplit

/-! ## The pointwise inequalities -/

/-- `|log(1+u) − u| ≤ u²` for `u ≥ 0`. -/
theorem abs_r_le_sq_of_nonneg (u : ℝ) (hu : 0 ≤ u) : |log (1 + u) - u| ≤ u ^ 2 := by
  have h1 : log (1 + u) ≤ u := by
    have := log_le_sub_one_of_pos (x := 1 + u) (by linarith)
    linarith
  have h2 : u - u ^ 2 ≤ log (1 + u) := by
    have h := one_sub_inv_le_log_of_pos (x := 1 + u) (by linarith)
    -- 1 - 1/(1+u) = u/(1+u) ≥ u - u²
    have hpos : 0 < 1 + u := by linarith
    have : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [inv_eq_one_div, show (1:ℝ) - 1 / (1 + u) = u / (1 + u) by field_simp; ring, le_div_iff₀ hpos]
      nlinarith
    linarith
  rw [abs_le]; constructor <;> nlinarith

/-- `|log(1+u) − u| ≤ u²` for `−1/2 ≤ u ≤ 0`, from the five-term Taylor estimate. -/
theorem abs_r_le_sq_of_nonpos (u : ℝ) (hu : -1/2 ≤ u) (hu0 : u ≤ 0) : |log (1 + u) - u| ≤ u ^ 2 := by
  -- Mathlib: |Σ_{i<n} x^{i+1}/(i+1) + log(1-x)| ≤ |x|^{n+1}/(1-|x|) for |x| < 1; take x = -u, n = 4
  have hx : |(-u)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := abs_log_sub_add_sum_range_le hx 4
  have hx' : |(-u)| = -u := abs_of_nonneg (by linarith)
  rw [hx'] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  -- h : |(-u + u^2/2 - u^3/3 + u^4/4 - u^5/5) + log (1 + u)| ≤ (-u)^5/(1 + u)   (up to normalisation)
  have hpos : 0 < 1 + u := by linarith
  have htail : (-u) ^ 5 / (1 + u) ≤ 2 * (-u) ^ 5 := by
    rw [div_le_iff₀ hpos]
    have : 0 ≤ (-u) ^ 5 := pow_nonneg (by linarith) 5
    nlinarith
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have hcube : -u ^ 3 ≤ u ^ 2 / 2 := by nlinarith
  have hfour : u ^ 4 ≤ u ^ 2 / 4 := by nlinarith
  have hfive : -u ^ 5 ≤ u ^ 2 / 8 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- Combined: `|log(1+u) − u| ≤ u²` for `u ≥ −1/2`. -/
theorem abs_r_le_sq (u : ℝ) (hu : -1/2 ≤ u) : |log (1 + u) - u| ≤ u ^ 2 := by
  rcases le_or_gt 0 u with h | h
  · exact abs_r_le_sq_of_nonneg u h
  · exact abs_r_le_sq_of_nonpos u hu h.le

/-- On `𝒜`: if `0 < z₀ ≤ z < 1/2` then `|log z − (z − 1)| ≤ −log z₀ + 1`. -/
theorem abs_r_le_of_small (z z0 : ℝ) (hz0 : 0 < z0) (hz : z0 ≤ z) (hz1 : z < 1/2) :
    |log z - (z - 1)| ≤ -log z0 + 1 := by
  have hzpos : 0 < z := lt_of_lt_of_le hz0 hz
  have h1 : log z0 ≤ log z := log_le_log hz0 hz
  have h2 : log z ≤ 0 := log_nonpos hzpos.le (by linarith)
  rw [abs_le]; constructor <;> linarith

/-! ## The probabilistic lemma -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Part (i): `P(Z < 1/2) ≤ 4 Var Z` when `E Z = 1`. -/
theorem prob_small_le (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) (hmean : μ[Z] = 1) :
    (μ {ω | Z ω < 1/2}).toReal ≤ 4 * variance Z μ := by
  have hsub : {ω | Z ω < 1/2} ⊆ {ω | (1/2 : ℝ) ≤ |Z ω - μ[Z]|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hmean, abs_of_nonpos (by linarith)]
    linarith
  have hcheb := meas_ge_le_variance_div_sq (μ := μ) hZ (c := (1/2 : ℝ)) (by norm_num)
  have h := (measure_mono hsub).trans hcheb
  have hfin : μ {ω | Z ω < 1/2} ≠ ⊤ := measure_ne_top _ _
  calc (μ {ω | Z ω < 1/2}).toReal
      ≤ (ENNReal.ofReal (variance Z μ / (1/2) ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = variance Z μ / (1/2) ^ 2 := ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))
    _ = 4 * variance Z μ := by ring

/-- Part (ii), first inequality:
`|E log Z| ≤ Var Z + (Λ₀ + 1) P(Z < 1/2)` with `Λ₀ = −log z₀`, when `Z ≥ z₀ > 0` and `E Z = 1`. -/
theorem abs_integral_log_le (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : MemLp Z 2 μ) (hmean : μ[Z] = 1)
    (z0 : ℝ) (hz0 : 0 < z0) (hZlow : ∀ ω, z0 ≤ Z ω) :
    |μ[fun ω => log (Z ω)]| ≤ variance Z μ + (-log z0 + 1) * (μ {ω | Z ω < 1/2}).toReal := by
  set A : Set Ω := {ω | Z ω < 1/2} with hA
  have hAmeas : MeasurableSet A := hZm measurableSet_Iio
  -- integrability facts
  have hZint : Integrable Z μ := hZ.integrable one_le_two
  have hζint : Integrable (fun ω => Z ω - 1) μ := hZint.sub (integrable_const 1)
  have hζzero : ∫ ω, (Z ω - 1) ∂μ = 0 := by
    rw [integral_sub hZint (integrable_const (1:ℝ)), hmean]; simp
  have hζsq : Integrable (fun ω => (Z ω - 1) ^ 2) μ := by
    have := (hZ.sub (memLp_const (1:ℝ))).integrable_sq
    simpa using this
  have hind : Integrable (fun ω => (-log z0 + 1) * A.indicator (fun _ => (1:ℝ)) ω) μ :=
    ((integrable_const (1:ℝ)).indicator hAmeas).const_mul _
  -- the remainder r ω = log Z − (Z − 1), pointwise bound and integrability
  set r : Ω → ℝ := fun ω => log (Z ω) - (Z ω - 1) with hr
  have hbound : ∀ ω, |r ω| ≤ (Z ω - 1) ^ 2 + (-log z0 + 1) * A.indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    by_cases hω : Z ω < 1/2
    · have hωA : ω ∈ A := hω
      rw [Set.indicator_of_mem hωA]
      have := abs_r_le_of_small (Z ω) z0 hz0 (hZlow ω) hω
      have : 0 ≤ (Z ω - 1) ^ 2 := by positivity
      simp only [hr]; linarith
    · have hωA : ω ∉ A := hω
      rw [Set.indicator_of_notMem hωA]
      push_neg at hω
      have := abs_r_le_sq (Z ω - 1) (by linarith)
      simp only [hr]
      rw [show (1 : ℝ) + (Z ω - 1) = Z ω by ring] at this
      linarith
  have hrmeas : AEStronglyMeasurable r μ :=
    ((hZm.log).sub (hZm.sub measurable_const)).aestronglyMeasurable
  have hrint : Integrable r μ := by
    refine Integrable.mono' (hζsq.add hind) hrmeas (Filter.Eventually.of_forall fun ω => ?_)
    exact hbound ω
  -- E log Z = E r + E (Z − 1) = E r
  have hlog_int : Integrable (fun ω => log (Z ω)) μ := by
    have : (fun ω => log (Z ω)) = fun ω => r ω + (Z ω - 1) := by funext ω; simp [hr]
    rw [this]; exact hrint.add hζint
  have hsplit : ∫ ω, log (Z ω) ∂μ = ∫ ω, r ω ∂μ := by
    have : (fun ω => log (Z ω)) = fun ω => r ω + (Z ω - 1) := by funext ω; simp [hr]
    rw [this, integral_add hrint hζint, hζzero, add_zero]
  show |∫ ω, log (Z ω) ∂μ| ≤ _
  rw [hsplit]
  have step1 : |∫ ω, r ω ∂μ| ≤ ∫ ω, |r ω| ∂μ := abs_integral_le_integral_abs
  have step2 : ∫ ω, |r ω| ∂μ
      ≤ ∫ ω, ((Z ω - 1) ^ 2 + (-log z0 + 1) * A.indicator (fun _ => (1:ℝ)) ω) ∂μ :=
    integral_mono hrint.abs (hζsq.add hind) hbound
  have step3 : ∫ ω, ((Z ω - 1) ^ 2 + (-log z0 + 1) * A.indicator (fun _ => (1:ℝ)) ω) ∂μ
      = ∫ ω, (Z ω - 1) ^ 2 ∂μ + (-log z0 + 1) * (μ A).toReal := by
    rw [integral_add hζsq hind, integral_const_mul]
    congr 2
    have : (A.indicator (fun _ => (1:ℝ))) = A.indicator 1 := rfl
    rw [this, integral_indicator_one hAmeas]
    rfl
  have step4 : ∫ ω, (Z ω - 1) ^ 2 ∂μ = variance Z μ := by
    rw [variance_eq_integral hZm.aemeasurable, hmean]
  linarith

/-- Part (ii), second inequality: `|E log Z| ≤ (5 + 4Λ₀) Var Z` (needs `z₀ ≤ 1`, i.e. `Λ₀ ≥ 0`). -/
theorem abs_integral_log_le' (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : MemLp Z 2 μ) (hmean : μ[Z] = 1)
    (z0 : ℝ) (hz0 : 0 < z0) (hz1 : z0 ≤ 1) (hZlow : ∀ ω, z0 ≤ Z ω) :
    |μ[fun ω => log (Z ω)]| ≤ (5 + 4 * (-log z0)) * variance Z μ := by
  have h1 := abs_integral_log_le Z hZm hZ hmean z0 hz0 hZlow
  have h2 := prob_small_le Z hZ hmean
  have hΛ : 0 ≤ -log z0 := by
    have := log_nonpos hz0.le hz1; linarith
  have hV : 0 ≤ variance Z μ := variance_nonneg _ _
  have hP : 0 ≤ (μ {ω | Z ω < 1/2}).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ -log z0 + 1)]

/-- Part (iii), abstract form.  `D` is a second `L²` random variable (in the paper `D̂`), and the
deterministic input `|D̂|/Z ≤ L` on `𝒜` (in the paper `L = L_𝒜`, from the matrix analysis) is taken
as a hypothesis.  Then
`|E[D (Z−1)/Z]| ≤ 2 (E D²)^{1/2} (Var Z)^{1/2} + L P(Z < 1/2)`. -/
theorem abs_integral_DZ_le (Z D : Ω → ℝ) (hZm : Measurable Z) (hDm : Measurable D)
    (hZ : MemLp Z 2 μ) (hD : MemLp D 2 μ) (hmean : μ[Z] = 1)
    (z0 : ℝ) (hz0 : 0 < z0) (hZlow : ∀ ω, z0 ≤ Z ω)
    (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ ω, Z ω < 1/2 → |D ω| ≤ L * Z ω) :
    |∫ ω, D ω * (Z ω - 1) / Z ω ∂μ|
      ≤ 2 * √(∫ ω, D ω ^ 2 ∂μ) * √(variance Z μ) + L * (μ {ω | Z ω < 1/2}).toReal := by
  set A : Set Ω := {ω | Z ω < 1/2} with hA
  have hAmeas : MeasurableSet A := hZm measurableSet_Iio
  have hζ : MemLp (fun ω => Z ω - 1) 2 μ := hZ.sub (memLp_const 1)
  -- the products
  have hDζ : Integrable (fun ω => D ω * (Z ω - 1)) μ := hD.integrable_mul hζ
  have habs : Integrable (fun ω => |D ω| * |Z ω - 1|) μ := by
    have := hDζ.abs
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [abs_mul]
  have hind : Integrable (fun ω => L * A.indicator (fun _ => (1:ℝ)) ω) μ :=
    ((integrable_const (1:ℝ)).indicator hAmeas).const_mul _
  have hdom : Integrable (fun ω => 2 * (|D ω| * |Z ω - 1|) + L * A.indicator (fun _ => (1:ℝ)) ω) μ :=
    (habs.const_mul 2).add hind
  -- pointwise bound
  set g : Ω → ℝ := fun ω => D ω * (Z ω - 1) / Z ω with hg
  have hbound : ∀ ω, |g ω| ≤ 2 * (|D ω| * |Z ω - 1|) + L * A.indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    have hZpos : 0 < Z ω := lt_of_lt_of_le hz0 (hZlow ω)
    have hprod : 0 ≤ |D ω| * |Z ω - 1| := by positivity
    simp only [hg]
    rw [abs_div, abs_mul, abs_of_pos hZpos, div_le_iff₀ hZpos]
    by_cases hω : Z ω < 1/2
    · have hωA : ω ∈ A := hω
      rw [Set.indicator_of_mem hωA]
      have h1 := hL ω hω
      have h2 : |Z ω - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h3 : |D ω| * |Z ω - 1| ≤ L * Z ω := by
        calc |D ω| * |Z ω - 1| ≤ |D ω| * 1 := by gcongr
          _ = |D ω| := mul_one _
          _ ≤ L * Z ω := h1
      nlinarith [mul_nonneg hprod hZpos.le]
    · have hωA : ω ∉ A := hω
      rw [Set.indicator_of_notMem hωA]
      push_neg at hω
      nlinarith [mul_nonneg hprod hZpos.le]
  have hgmeas : AEStronglyMeasurable g μ :=
    ((hDm.mul (hZm.sub measurable_const)).div hZm).aestronglyMeasurable
  have hgint : Integrable g μ :=
    Integrable.mono' hdom hgmeas (Filter.Eventually.of_forall hbound)
  -- Cauchy–Schwarz
  have hCS : ∫ ω, |D ω| * |Z ω - 1| ∂μ ≤ √(∫ ω, D ω ^ 2 ∂μ) * √(variance Z μ) := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hf : MemLp (fun ω => |D ω|) (ENNReal.ofReal 2) μ := by
      rw [h2]; simpa [Real.norm_eq_abs] using hD.norm
    have hg' : MemLp (fun ω => |Z ω - 1|) (ENNReal.ofReal 2) μ := by
      rw [h2]; simpa [Real.norm_eq_abs] using hζ.norm
    have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun ω => abs_nonneg (D ω))
      (Filter.Eventually.of_forall fun ω => abs_nonneg (Z ω - 1)) hf hg'
    have e1 : ∫ ω, |D ω| ^ (2:ℝ) ∂μ = ∫ ω, D ω ^ 2 ∂μ := by
      congr 1; funext ω; rw [Real.rpow_two, sq_abs]
    have e2 : ∫ ω, |Z ω - 1| ^ (2:ℝ) ∂μ = variance Z μ := by
      rw [variance_eq_integral hZm.aemeasurable, hmean]
      congr 1; funext ω; rw [Real.rpow_two, sq_abs]
    rw [e1, e2] at this
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact this
  -- assemble
  have step1 : |∫ ω, g ω ∂μ| ≤ ∫ ω, |g ω| ∂μ := abs_integral_le_integral_abs
  have step2 : ∫ ω, |g ω| ∂μ
      ≤ ∫ ω, (2 * (|D ω| * |Z ω - 1|) + L * A.indicator (fun _ => (1:ℝ)) ω) ∂μ :=
    integral_mono hgint.abs hdom hbound
  have step3 : ∫ ω, (2 * (|D ω| * |Z ω - 1|) + L * A.indicator (fun _ => (1:ℝ)) ω) ∂μ
      = 2 * ∫ ω, |D ω| * |Z ω - 1| ∂μ + L * (μ A).toReal := by
    rw [integral_add (habs.const_mul 2) hind, integral_const_mul, integral_const_mul]
    congr 2
    have : (A.indicator (fun _ => (1:ℝ))) = A.indicator 1 := rfl
    rw [this, integral_indicator_one hAmeas]
    rfl
  show |∫ ω, g ω ∂μ| ≤ _
  nlinarith [step1, step2, step3, hCS]

end ChebSplit

#print axioms ChebSplit.abs_integral_log_le'
#print axioms ChebSplit.abs_integral_DZ_le
