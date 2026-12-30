import RqcLean.Haar.Weingarten.GateAverage
import RqcLean.Haar.Weingarten.RotationMoments

/-!
# Growth of the Casimir operator of a region under a random rotation

Let a unitary group act on the register `α × (δ₁ × δ₂)`. The region `α × δ₁` does not contain the factor `δ₂`. A
random rotation `h` of `δ₁ × δ₂` raises the normalised Casimir operator of this region almost to the value `w` that it
has for the whole register, up to a power of the size of the rotation. In `GateAverage.lean` the rotation is Haar
random and the constant depends on the dimensions. Here the dimensions enter only in the condition that `w` is large.

## Main result

* **`exists_integral_rotation_le`**: if the moments of the law of `h` are at most `m |δ₂|^(1/4)` and `x` is an
  eigenvector of the normalised Casimir operator of the register with eigenvalue `w ≥ (|δ₁ × δ₂| m)^C₀`, then the mean
  of `⟨x, h† (1 + V)^(-1/1024) h x⟩` is at most `(C m⁸ / w)^(1/1024) ‖x‖²`, where `V` belongs to the region `α × δ₁`.

**Proof idea.** `h† V h` is a quadratic form with bounded coefficients in operators with small commutators. These have
a common approximate eigenvector that almost maximises the mean of the negative power
(`exists_near_joint_eigenvector_split`), and there the mean is a scalar moment, `RotationMoments`.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Rqc.Weingarten

open GateRoot

/-! ### Scalar averages -/

section Scalar

variable {ι S υ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [Fintype υ] {G : GateConst} {C₁ v v' : ℝ} {Y : υ → υ → S →L[ℂ] S} {P : UGι ι → υ → υ → ℝ} {Q : UGι ι → S →L[ℂ] S}
  {μ : Measure (UGι ι)} [IsProbabilityMeasure μ] {m : ℝ}

/-- The moments of order `-1/8` of the scalar functions of a gate form over the law `μ` are at most `m B^(1/8)`. -/
def EighthMoments (G : GateConst) (P : UGι ι → υ → υ → ℝ) (μ : Measure (UGι ι)) (m : ℝ) : Prop :=
  ∀ D : Matrix υ υ ℝ, D.PosSemidef → D.trace = 1 →
    ∫⁻ g, negPow (1 / 8) (∑ s, ∑ t, P g s t * D s t) ∂μ ≤ ENNReal.ofReal (m * G.B ^ (1 / 8 : ℝ))

/-- convexity of the negative power for the two numbers `1` and `x` -/
theorem negPow_add_mul_le {k s x t : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hks : k + s = 1) (hx : 0 ≤ x) (ht : 0 < t) :
    negPow t (k + s * x) ≤ ENNReal.ofReal k + ENNReal.ofReal s * negPow t x := by
  have h1 := negPow_sum_le (κ := Bool) (p := fun i => if i then s else k) (x := fun i => if i then x else 1)
    (fun i => by cases i <;> simpa) (by rw [Fintype.sum_bool]; simpa [add_comm] using hks)
    (fun i => by cases i <;> simp [hx]) ht
  rw [Fintype.sum_bool, Fintype.sum_bool] at h1
  have h2 : negPow t 1 = 1 := by simp [negPow]
  simp only [Bool.false_eq_true, ite_true, ite_false, mul_one, h2] at h1
  rw [add_comm k, add_comm (ENNReal.ofReal k)]
  exact h1

/-- **The scalar moment at a unit vector.** The constant does not depend on the dimensions: the factor `B^(1/8)` of the
moment is compensated by the factor `B` of the quadratic form. -/
theorem lintegral_scalar_le (hD : IsGateForm G C₁ v v' Y P Q) (hm : 1 ≤ m) (hmom : EighthMoments G P μ m) {φ : S}
    (hφ : ‖φ‖ = 1) :
    ∫⁻ g, negPow (1 / 8) (G.B * (v' / (G.A * G.B * v) + quadForm φ (Q g))) ∂μ ≤ ENNReal.ofReal (2 * m) := by
  have hps := posSemidef_quadForm hD φ
  have htr := trace_quadForm hD hφ
  have hs0 := hD.trace_nonneg
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB1 := G.one_le_B
  have hB0 : 0 < G.B := by linarith only [hB1]
  have hk0 : 0 ≤ v' / (G.A * G.B * v) := div_nonneg hD.v'_nonneg (mul_pos (mul_pos hA0 hB0) hD.v_pos).le
  set k : ℝ := v' / (G.A * G.B * v) with hk
  rcases hs0.eq_or_lt with h0 | h0
  · -- the degenerate case: `Q` has vanishing quadratic form at `φ`
    rw [← h0] at htr
    have hz := (Matrix.PosSemidef.trace_eq_zero_iff hps).1 htr
    have hq : ∀ g, quadForm φ (Q g) = 0 := fun g => by
      rw [quadForm_Q hD]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      have : quadForm φ (Y s t) = 0 := congrFun (congrFun hz s) t
      rw [this, mul_zero]
    have hk1 : k = 1 := by linarith only [h0]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 * m)) fun g => ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    rw [hq, add_zero, hk1, mul_one]
    refine (negPow_anti (by norm_num) hB1).trans ?_
    rw [negPow_of_pos one_pos, Real.one_rpow]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hm])
  -- the matrix of `φ`, divided by its trace, is a density matrix
  set s₀ : ℝ := 1 - k with hs
  have hdens : (s₀⁻¹ • Matrix.of fun s t => quadForm φ (Y s t)).PosSemidef := hps.smul (inv_nonneg.2 h0.le)
  have hdens1 : (s₀⁻¹ • Matrix.of fun s t => quadForm φ (Y s t)).trace = 1 := by
    rw [trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ h0.ne']
  have hξ0 := (hD.moments _ hdens hdens1).1
  have hm8 := hmom _ hdens hdens1
  set ξ : UGι ι → ℝ := fun g =>
    ∑ s, ∑ t, P g s t * (s₀⁻¹ • Matrix.of fun s t => quadForm φ (Y s t)) s t with hξ
  have hq : ∀ g, quadForm φ (Q g) = s₀ * ξ g := fun g => by
    rw [hξ, quadForm_Q hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp
  have hpt : ∀ g, negPow (1 / 8) (G.B * (k + quadForm φ (Q g))) ≤
      negPow (1 / 8) G.B * (ENNReal.ofReal k + ENNReal.ofReal s₀ * negPow (1 / 8) (ξ g)) := fun g => by
    rw [negPow_mul hB0.le, hq g]
    exact mul_le_mul' le_rfl (negPow_add_mul_le hk0 h0.le (by rw [hs]; ring) (hξ0 g) (by norm_num))
  have hBtop : negPow (1 / 8) G.B ≠ ⊤ := by
    rw [negPow_of_pos hB0]
    exact ENNReal.ofReal_ne_top
  have hBB : G.B ^ (-(1 / 8) : ℝ) * G.B ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hB0]
    norm_num
  have hBle : G.B ^ (-(1 / 8) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB1 (by norm_num)
  have hBge : 0 ≤ G.B ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg hB0.le _
  have hmB : 0 ≤ m * G.B ^ (1 / 8 : ℝ) := mul_nonneg (by linarith only [hm]) (Real.rpow_nonneg hB0.le _)
  calc _ ≤ ∫⁻ g, negPow (1 / 8) G.B * (ENNReal.ofReal k + ENNReal.ofReal s₀ * negPow (1 / 8) (ξ g)) ∂μ :=
        lintegral_mono hpt
    _ = negPow (1 / 8) G.B * (ENNReal.ofReal k + ENNReal.ofReal s₀ * ∫⁻ g, negPow (1 / 8) (ξ g) ∂μ) := by
        rw [lintegral_const_mul' _ _ hBtop, lintegral_add_left measurable_const, lintegral_const, measure_univ,
          mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ negPow (1 / 8) G.B * (ENNReal.ofReal k + ENNReal.ofReal s₀ * ENNReal.ofReal (m * G.B ^ (1 / 8 : ℝ))) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hm8))
    _ = ENNReal.ofReal (G.B ^ (-(1 / 8) : ℝ) * (k + s₀ * (m * G.B ^ (1 / 8 : ℝ)))) := by
        rw [negPow_of_pos hB0, ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_add hk0 (mul_nonneg h0.le hmB),
          ← ENNReal.ofReal_mul hBge]
    _ ≤ ENNReal.ofReal (2 * m) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : G.B ^ (-(1 / 8) : ℝ) * (k + s₀ * (m * G.B ^ (1 / 8 : ℝ))) =
            G.B ^ (-(1 / 8) : ℝ) * k + s₀ * m := by
          linear_combination s₀ * m * hBB
        have h2 : G.B ^ (-(1 / 8) : ℝ) * k ≤ k := mul_le_of_le_one_left hk0 hBle
        have h3 : s₀ * m ≤ m := mul_le_of_le_one_left (by linarith only [hm]) (by rw [hs]; linarith only [hk0])
        have h4 : k ≤ 1 := by
          rw [hs] at h0
          linarith only [h0]
        rw [h1]
        linarith only [h2, h3, h4, hm]

/-- a moment of order `-1/1024` from one of order `-1/8` -/
theorem lintegral_negPow_tiny_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, negPow (1 / 8) (f x) ∂μ ≤ ENNReal.ofReal M) :
    ∫⁻ x, negPow (1 / 1024) (f x) ∂μ ≤ ENNReal.ofReal (M ^ (1 / 128 : ℝ)) := by
  have hm : Measurable fun x => negPow (1 / 1024) (f x) := (measurable_negPow _).comp hf
  have h5 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 128) (q := 128 / 127)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) hm.aemeasurable
    (aemeasurable_const (b := (1 : ENNReal)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h5
  refine h5.trans ?_
  have h6 : ∀ x, negPow (1 / 1024) (f x) ^ (128 : ℝ) = negPow (1 / 8) (f x) := fun x => by
    unfold negPow
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [h6]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num)]

/-- The two scalar averages, after a positive shift `κ`. -/
theorem integral_scalar_le (hD : IsGateForm G C₁ v v' Y P Q) (hm : 1 ≤ m) (hmom : EighthMoments G P μ m) {κ : ℝ}
    (hκ : 0 < κ) {φ : S} (hφ : ‖φ‖ = 1) :
    ∫ g, (κ + G.B * (v' / (G.A * G.B * v)) + G.B * quadForm φ (Q g)) ^ (-(1 / 8) : ℝ) ∂μ ≤ 2 * m ∧
      ∫ g, (κ + G.B * (v' / (G.A * G.B * v)) + G.B * quadForm φ (Q g)) ^ (-(1 / 1024) : ℝ) ∂μ ≤
        (2 * m) ^ (1 / 128 : ℝ) := by
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  have hk0 : 0 ≤ v' / (G.A * G.B * v) := div_nonneg hD.v'_nonneg (mul_pos (mul_pos hA0 hB0) hD.v_pos).le
  have hm0 : 0 ≤ 2 * m := by linarith only [hm]
  have h1 := lintegral_scalar_le hD hm hmom hφ
  have hc : Continuous fun g => G.B * (v' / (G.A * G.B * v) + quadForm φ (Q g)) :=
    continuous_const.mul (continuous_const.add ((quadForm φ).continuous.comp (continuous_Q hD)))
  have h0 : ∀ g, 0 ≤ G.B * (v' / (G.A * G.B * v) + quadForm φ (Q g)) := fun g => by
    have h2 := quadForm_mono (hD.nonneg g) φ
    rw [map_zero] at h2
    exact mul_nonneg hB0.le (add_nonneg hk0 h2)
  have hform : ∀ g, κ + G.B * (v' / (G.A * G.B * v)) + G.B * quadForm φ (Q g) =
      G.B * (v' / (G.A * G.B * v) + quadForm φ (Q g)) + κ := fun g => by ring
  simp only [hform]
  exact ⟨integral_rpow_neg_le hc h0 hκ (by norm_num) hm0 h1,
    integral_rpow_neg_le hc h0 hκ (by norm_num) (Real.rpow_nonneg hm0 _)
      (lintegral_negPow_tiny_le hc.measurable hm0 h1)⟩

end Scalar

/-! ### Real inequalities -/

/-- the error of the nearly joint eigenvector -/
theorem rotation_error_le {y M K₀ ε J : ℝ} (hy : 1 ≤ y) (hM0 : 0 ≤ M) (hM : M ≤ y ^ 4) (hK0 : 0 ≤ K₀) (hK : K₀ ≤ y)
    (hε : ε = 8 / y ^ 512) (hJ1 : y ^ 128 ≤ J) (hJ2 : J ≤ 2 * y ^ 128) :
    M * (16 / J + J * (y ^ 38 * (K₀ * M * ε) + 4 * M * ε)) ≤ 96 / y ^ 124 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ1
  have h1 : 16 / J ≤ 16 / y ^ 128 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hJ1
  have h2 : K₀ * M * ε ≤ y * y ^ 4 * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul hK hM hM0 hy0.le) hε0
  have h3 : y ^ 38 * (K₀ * M * ε) + 4 * M * ε ≤ 5 * (y ^ 43 * ε) := by
    have h4 : y ^ 38 * (K₀ * M * ε) ≤ y ^ 38 * (y * y ^ 4 * ε) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : M * ε ≤ y ^ 43 * ε :=
      mul_le_mul_of_nonneg_right (hM.trans (pow_le_pow_right₀ hy (by norm_num))) hε0
    have h6 : y ^ 38 * (y * y ^ 4 * ε) = y ^ 43 * ε := by ring
    linarith only [h4, h5, h6]
  have h7 : J * (y ^ 38 * (K₀ * M * ε) + 4 * M * ε) ≤ 80 / y ^ 128 := by
    have h8 : 0 ≤ y ^ 38 * (K₀ * M * ε) + 4 * M * ε := by positivity
    calc _ ≤ 2 * y ^ 128 * (5 * (y ^ 43 * ε)) := mul_le_mul hJ2 h3 h8 (by positivity)
      _ = 80 * (y ^ 171 / y ^ 512) := by rw [hε]; ring
      _ ≤ 80 * (1 / y ^ 128) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ hy (by norm_num)
      _ = 80 / y ^ 128 := by ring
  calc _ ≤ y ^ 4 * (16 / y ^ 128 + 80 / y ^ 128) := by
        refine mul_le_mul hM (add_le_add h1 h7) ?_ (by positivity)
        positivity
    _ = 96 * (y ^ 4 / y ^ 128) := by ring
    _ = 96 / y ^ 124 := by
        rw [show (128 : ℕ) = 4 + 124 by norm_num, pow_add y 4 124]
        field_simp

/-- the error that comes from the coefficients of the form -/
theorem rotation_error_sqrt_le {y M K₀ : ℝ} (hy : 1 ≤ y) (hM : M ≤ y ^ 4) (hK : K₀ ≤ y) :
    y ^ 38 * (K₀ * √(M * (96 / y ^ 124))) ≤ 10 := by
  have hy0 : 0 < y := by linarith only [hy]
  have h1 : √(M * (96 / y ^ 124)) ≤ 10 / y ^ 60 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc M * (96 / y ^ 124) ≤ y ^ 4 * (96 / y ^ 124) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 96 * (y ^ 4 / y ^ 124) := by ring
      _ = 96 / y ^ 120 := by
          rw [show (124 : ℕ) = 4 + 120 by norm_num, pow_add y 4 120]
          field_simp
      _ ≤ 100 / y ^ 120 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ = (10 / y ^ 60) ^ 2 := by
          rw [div_pow, ← pow_mul]
          norm_num
  calc _ ≤ y ^ 38 * (y * (10 / y ^ 60)) := by gcongr
    _ = 10 * (y ^ 39 / y ^ 60) := by ring
    _ ≤ 10 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ hy (by norm_num)
    _ = 10 := by norm_num

/-- the Lipschitz constant of `u ↦ (c + b u)^(-r)` for `c ≥ y^(-32)`, `b ≤ y²` and `r ≤ 1/8` -/
theorem rotation_lipschitz_le {c b r y : ℝ} (hy : 1 ≤ y) (hc : (y ^ 32)⁻¹ ≤ c) (hb : 0 ≤ b) (hby : b ≤ y ^ 2)
    (hr : 0 < r) (hr8 : r ≤ 1 / 8) : r * c ^ (-1 - r) * b ≤ y ^ 38 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h1 : c ^ (-1 - r) ≤ y ^ 36 := by
    calc c ^ (-1 - r) ≤ ((y ^ 32)⁻¹ : ℝ) ^ (-1 - r) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hc (by linarith only [hr])
      _ = (y ^ 32) ^ (1 + r) := by
          rw [show -1 - r = -(1 + r) by ring, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]
      _ ≤ (y ^ 32) ^ (9 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hy) (by linarith only [hr8])
      _ = y ^ 36 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
          norm_num
  have h2 : r * c ^ (-1 - r) ≤ y ^ 36 := by
    refine (mul_le_of_le_one_left (Real.rpow_nonneg hc0.le _) (by linarith only [hr8])).trans h1
  calc _ ≤ y ^ 36 * y ^ 2 := mul_le_mul h2 hby hb (by positivity)
    _ = y ^ 38 := by ring

/-- `(1 + y^1024 x)^(-1/1024)` in terms of the powers of `κ + x` with the larger shift `κ = y^(-32)` -/
theorem root_split_le {y x : ℝ} (hy : 1 ≤ y) (hx : 0 ≤ x) :
    (1 + y ^ 1024 * x) ^ (-(1 / 1024) : ℝ) ≤ 2 * y⁻¹ * ((y ^ 32)⁻¹ + x) ^ (-(1 / 1024) : ℝ) +
      2 * (y ^ 4)⁻¹ * ((y ^ 32)⁻¹ + x) ^ (-(1 / 8) : ℝ) := by
  have hy0 : 0 < y := by linarith only [hy]
  set κ : ℝ := (y ^ 32)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκx : 0 < κ + x := by linarith only [hκ0, hx]
  have hp1 : 0 ≤ 2 * y⁻¹ * (κ + x) ^ (-(1 / 1024) : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hκx.le _)
  have hp2 : 0 ≤ 2 * (y ^ 4)⁻¹ * (κ + x) ^ (-(1 / 8) : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hκx.le _)
  have hyx : 0 ≤ y ^ 1024 * x := by positivity
  rcases le_total κ x with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right hp2)
    have h1 : y ^ 1024 * (1 / 2 * (κ + x)) ≤ 1 + y ^ 1024 * x := by
      have h2 : y ^ 1024 * (1 / 2 * (κ + x)) ≤ y ^ 1024 * x :=
        mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
      linarith only [h2]
    have h3 : (y ^ 1024 : ℝ) ^ (-(1 / 1024) : ℝ) = y⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
      norm_num
    have h4 : (1 / 2 : ℝ) ^ (-(1 / 1024) : ℝ) ≤ 2 := by
      calc (1 / 2 : ℝ) ^ (-(1 / 1024) : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
            rw [Real.rpow_neg_one]
            norm_num
    calc _ ≤ (y ^ 1024 * (1 / 2 * (κ + x))) ^ (-(1 / 1024) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      _ = y⁻¹ * ((1 / 2 : ℝ) ^ (-(1 / 1024) : ℝ) * (κ + x) ^ (-(1 / 1024) : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), h3, Real.mul_rpow (by norm_num) hκx.le]
      _ ≤ y⁻¹ * (2 * (κ + x) ^ (-(1 / 1024) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hκx.le _)) (by positivity)
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left hp1)
    have h1 : (1 + y ^ 1024 * x) ^ (-(1 / 1024) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hyx]) (by norm_num)
    have h2 : κ ^ (-(1 / 8) : ℝ) = y ^ 4 := by
      rw [hκ, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast,
        ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
      norm_num
    have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8) : ℝ) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : 1 / 2 * y ^ 4 ≤ (κ + x) ^ (-(1 / 8) : ℝ) := by
      calc 1 / 2 * y ^ 4 ≤ (2 : ℝ) ^ (-(1 / 8) : ℝ) * κ ^ (-(1 / 8) : ℝ) := by
            rw [h2]
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (2 * κ) ^ (-(1 / 8) : ℝ) := (Real.mul_rpow (by norm_num) hκ0.le).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hκx (by linarith only [h]) (by norm_num)
    refine h1.trans ?_
    calc (1 : ℝ) = 2 * (y ^ 4)⁻¹ * (1 / 2 * y ^ 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### One joint eigenspace -/

section Form

variable {ι S υ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [FiniteDimensional ℂ S] [Fintype υ] {G : GateConst} {v v' : ℝ} {Y : υ → υ → S →L[ℂ] S} {P : UGι ι → υ → υ → ℝ}
  {Q : UGι ι → S →L[ℂ] S} {μ : Measure (UGι ι)} [IsProbabilityMeasure μ] {m : ℝ}

/-- The average of a negative power with the shift `κ = y^(-32)` is the scalar average up to a constant. -/
theorem integral_quadForm_shift_le [Nontrivial S] (hD : IsGateForm G 8 v v' Y P Q) {y : ℝ} (hy : 1 ≤ y)
    (hv : v = y ^ 1024) (hcard : (Fintype.card (υ × υ) : ℝ) ≤ y ^ 4) (hK : G.K ≤ y) (hB : G.B ≤ y ^ 2) (n : ℕ)
    {r R : ℝ} (hr : r = (1 / 2) ^ n) (hr8 : r ≤ 1 / 8)
    (hR : ∀ φ : S, ‖φ‖ = 1 → ∫ g, ((y ^ 32)⁻¹ + G.B * (v' / (G.A * G.B * v)) + G.B * quadForm φ (Q g)) ^ (-r) ∂μ ≤ R)
    {ψ : S} (hψ : ‖ψ‖ = 1) :
    ∫ g, quadForm ψ (cfc (fun u : ℝ => ((y ^ 32)⁻¹ + G.B * (v' / (G.A * G.B * v)) + G.B * u) ^ (-r)) (Q g)) ∂μ ≤
      R + 106 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  have hK0 : 0 ≤ G.K := by linarith only [G.one_le_K]
  have hk0 : 0 ≤ v' / (G.A * G.B * v) := div_nonneg hD.v'_nonneg (mul_pos (mul_pos hA0 hB0) hD.v_pos).le
  have hc : (y ^ 32)⁻¹ ≤ (y ^ 32)⁻¹ + G.B * (v' / (G.A * G.B * v)) :=
    le_add_of_nonneg_right (mul_nonneg hB0.le hk0)
  have hc0 : 0 < (y ^ 32)⁻¹ + G.B * (v' / (G.A * G.B * v)) := lt_of_lt_of_le (by positivity) hc
  have hr0 : 0 < r := by rw [hr]; positivity
  have hM0 : (0 : ℝ) ≤ Fintype.card (υ × υ) := Nat.cast_nonneg _
  have hε : 8 * v ^ (-(1 / 2) : ℝ) ≤ 8 / y ^ 512 := by
    refine le_of_eq ?_
    rw [hv, Real.rpow_neg (by positivity), ← Real.rpow_natCast y 1024, ← Real.rpow_mul hy0.le,
      ← Real.rpow_natCast y 512]
    norm_num
    exact (div_eq_mul_inv _ _).symm
  have hy1 : (1 : ℝ) ≤ y ^ 128 := one_le_pow₀ hy
  have hJ1 : y ^ 128 ≤ (⌈y ^ 128⌉₊ : ℝ) := Nat.le_ceil _
  have hJ2 : (⌈y ^ 128⌉₊ : ℝ) ≤ 2 * y ^ 128 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ y ^ 128)).le
    linarith only [h, hy1]
  have hJ : 1 ≤ ⌈y ^ 128⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have h1 := integral_quadForm_le_of_commutator (μ := μ) hD n hr hc0 hB0.le
    (rotation_lipschitz_le hy hc hB0.le hB hr0 hr8) hε hJ rfl
    (rotation_error_le hy hM0 hcard hK0 hK rfl hJ1 hJ2) hR hψ
  have h2 := rotation_error_sqrt_le hy hcard hK
  have h3 : 96 / y ^ 124 ≤ 96 := div_le_self (by norm_num) (one_le_pow₀ hy)
  linarith only [h1, h2, h3]

/-- **The average on one joint eigenspace.** -/
theorem integral_quadForm_root_le [Nontrivial S] (hD : IsGateForm G 8 v v' Y P Q) (hm : 1 ≤ m)
    (hmom : EighthMoments G P μ m) {y : ℝ} (hy : 1 ≤ y) (hv : v = y ^ 1024)
    (hcard : (Fintype.card (υ × υ) : ℝ) ≤ y ^ 4) (hK : G.K ≤ y) (hB : G.B ≤ y ^ 2) (hmy : m ≤ y) {ψ : S}
    (hψ : ‖ψ‖ = 1) :
    ∫ g, quadForm ψ (cfc (fun u : ℝ => (1 + v' / G.A + G.B * v * u) ^ (-(1 / 1024) : ℝ)) (Q g)) ∂μ ≤
      432 * m ^ (1 / 128 : ℝ) / y := by
  have hy0 : 0 < y := by linarith only [hy]
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  have hv0 := hD.v_pos
  have hv'0 := hD.v'_nonneg
  have hk0 : 0 ≤ v' / (G.A * G.B * v) := div_nonneg hv'0 (mul_pos (mul_pos hA0 hB0) hv0).le
  have hm0 : 0 < m := by linarith only [hm]
  set c : ℝ := (y ^ 32)⁻¹ + G.B * (v' / (G.A * G.B * v)) with hc
  have hc0 : 0 < c := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hB0.le hk0)
  have hcA : 0 < 1 + v' / G.A := by positivity
  have h1 := integral_quadForm_shift_le (μ := μ) hD hy hv hcard hK hB 10 (r := 1 / 1024) (by norm_num) (by norm_num)
    (fun φ hφ => (integral_scalar_le hD hm hmom (by positivity) hφ).2) hψ
  have h2 := integral_quadForm_shift_le (μ := μ) hD hy hv hcard hK hB 3 (r := 1 / 8) (by norm_num) (by norm_num)
    (fun φ hφ => (integral_scalar_le hD hm hmom (by positivity) hφ).1) hψ
  rw [← hc] at h1 h2
  have hreal : ∀ u : ℝ, 0 ≤ u → (1 + v' / G.A + G.B * v * u) ^ (-(1 / 1024) : ℝ) ≤
      2 * y⁻¹ * (c + G.B * u) ^ (-(1 / 1024) : ℝ) + 2 * (y ^ 4)⁻¹ * (c + G.B * u) ^ (-(1 / 8) : ℝ) := by
    intro u hu
    have e1 : 1 + v' / G.A + G.B * v * u = 1 + y ^ 1024 * (G.B * (v' / (G.A * G.B * v)) + G.B * u) := by
      rw [← hv]
      field_simp
      try ring
    have e2 : 0 ≤ G.B * (v' / (G.A * G.B * v)) + G.B * u :=
      add_nonneg (mul_nonneg hB0.le hk0) (mul_nonneg hB0.le hu)
    have e3 := root_split_le hy e2
    rw [← add_assoc, ← hc] at e3
    rw [e1]
    exact e3
  have hop : ∀ g, quadForm ψ (cfc (fun u : ℝ => (1 + v' / G.A + G.B * v * u) ^ (-(1 / 1024) : ℝ)) (Q g)) ≤
      2 * y⁻¹ * quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 1024) : ℝ)) (Q g)) +
        2 * (y ^ 4)⁻¹ * quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 8) : ℝ)) (Q g)) := by
    intro g
    have hct := continuousOn_real_spectrum (Q g)
    have e1 : cfc (fun u : ℝ => 2 * y⁻¹ * (c + G.B * u) ^ (-(1 / 1024) : ℝ) +
          2 * (y ^ 4)⁻¹ * (c + G.B * u) ^ (-(1 / 8) : ℝ)) (Q g)
        = (2 * y⁻¹) • cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 1024) : ℝ)) (Q g) +
          (2 * (y ^ 4)⁻¹) • cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 8) : ℝ)) (Q g) := by
      rw [cfc_add _ _ _ (hct _) (hct _), cfc_const_mul _ _ _ (hct _), cfc_const_mul _ _ _ (hct _)]
    have e2 := quadForm_mono (cfc_mono (a := Q g) (fun u hu => hreal u (spectrum_nonneg_of_nonneg (hD.nonneg g) hu))
      (hct _) (hct _)) ψ
    rw [e1] at e2
    simpa only [map_smul, map_add, smul_eq_mul] using e2
  have hi1 := integrable_quadForm_cfc (μ := μ) hD hc0 hB0.le (-(1 / 1024)) ψ
  have hi2 := integrable_quadForm_cfc (μ := μ) hD hc0 hB0.le (-(1 / 8)) ψ
  have hi0 := integrable_quadForm_cfc (μ := μ) hD hcA (mul_pos hB0 hv0).le (-(1 / 1024)) ψ
  have hsum := integral_mono hi0 ((hi1.const_mul (2 * y⁻¹)).add (hi2.const_mul (2 * (y ^ 4)⁻¹))) hop
  have hsplit : ∫ g, (2 * y⁻¹ * quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 1024) : ℝ)) (Q g)) +
        2 * (y ^ 4)⁻¹ * quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 8) : ℝ)) (Q g))) ∂μ =
      2 * y⁻¹ * ∫ g, quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 1024) : ℝ)) (Q g)) ∂μ +
        2 * (y ^ 4)⁻¹ * ∫ g, quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 8) : ℝ)) (Q g)) ∂μ := by
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  -- the two terms
  set p : ℝ := m ^ (1 / 128 : ℝ) with hp
  have hp1 : 1 ≤ p := Real.one_le_rpow hm (by norm_num)
  have h2p : (2 * m) ^ (1 / 128 : ℝ) ≤ 2 * p := by
    rw [Real.mul_rpow (by norm_num) hm0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm0.le _)
    calc (2 : ℝ) ^ (1 / 128 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h3 : 2 * y⁻¹ * ∫ g, quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 1024) : ℝ)) (Q g)) ∂μ ≤
      216 * p * y⁻¹ := by
    calc _ ≤ 2 * y⁻¹ * (108 * p) := mul_le_mul_of_nonneg_left (by linarith only [h1, h2p, hp1]) (by positivity)
      _ = _ := by ring
  have h4 : 2 * (y ^ 4)⁻¹ * ∫ g, quadForm ψ (cfc (fun u : ℝ => (c + G.B * u) ^ (-(1 / 8) : ℝ)) (Q g)) ∂μ ≤
      216 * p * y⁻¹ := by
    have h5 : (y ^ 4)⁻¹ * y ≤ y⁻¹ := by
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hy0]
      nlinarith only [pow_le_pow_right₀ hy (by norm_num : 2 ≤ 4)]
    calc _ ≤ 2 * (y ^ 4)⁻¹ * (108 * y) :=
          mul_le_mul_of_nonneg_left (by linarith only [h2, hmy, hy]) (by positivity)
      _ = 216 * ((y ^ 4)⁻¹ * y) := by ring
      _ ≤ 216 * y⁻¹ := mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ ≤ 216 * p * y⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [hp1]) (by positivity)
  calc _ ≤ _ := hsum
    _ = _ := hsplit
    _ ≤ 216 * p * y⁻¹ + 216 * p * y⁻¹ := add_le_add h3 h4
    _ = 432 * p / y := by ring

/-- `integral_quadForm_root_le` as an operator inequality -/
theorem integral_cfc_root_le [Nontrivial S] (hD : IsGateForm G 8 v v' Y P Q) (hm : 1 ≤ m)
    (hmom : EighthMoments G P μ m) {y : ℝ} (hy : 1 ≤ y) (hv : v = y ^ 1024)
    (hcard : (Fintype.card (υ × υ) : ℝ) ≤ y ^ 4) (hK : G.K ≤ y) (hB : G.B ≤ y ^ 2) (hmy : m ≤ y) :
    ∫ g, cfc (fun u : ℝ => (1 + v' / G.A + G.B * v * u) ^ (-(1 / 1024) : ℝ)) (Q g) ∂μ ≤
      (432 * m ^ (1 / 128 : ℝ) / y) • (1 : S →L[ℂ] S) := by
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  have hv0 := hD.v_pos
  have hv'0 := hD.v'_nonneg
  exact integral_le_smul_one
    (integrable_of_continuous _ (continuous_cfc_Q hD (by positivity) (by positivity) _))
    (fun g => cfc_predicate _ _) fun φ hφ => integral_quadForm_root_le hD hm hmom hy hv hcard hK hB hmy hφ

end Form

/-! ### All joint eigenspaces -/

namespace LieAction

variable {α δ₁ δ₂ H : Type} [Fintype α] [DecidableEq α] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  (P : LieAction (α × (δ₁ × δ₂)) H) {μ : Measure (UGι (δ₁ × δ₂))} [IsProbabilityMeasure μ]

theorem integrable_gateConj (L s : ℝ) : Integrable (P.gateConj L s) μ :=
  integrable_of_continuous _ (P.continuous_gateConj _ _)

/-- An operator that commutes with the gates and with the Casimir operator of the region commutes with the average. -/
theorem commute_integral_gateConj (L s : ℝ) {Z : H →L[ℂ] H} (hZ : IsSelfAdjoint Z)
    (h1 : ∀ g : UGι (δ₁ × δ₂), Commute (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) Z)
    (h2 : Commute (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) Z) : Commute (∫ g, P.gateConj L s g ∂μ) Z := by
  have h3 : ∀ g, ‖Z * P.gateConj L s g - P.gateConj L s g * Z‖ ≤ 0 := fun g => by
    have h4 : Commute (P.gateConj L s g) Z :=
      ((h1 g).mul_left (commute_shiftRpow h2.symm _).symm).mul_left (commute_star_left_of_isSelfAdjoint hZ (h1 g))
    rw [h4.eq, sub_self, norm_zero]
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (norm_commutator_integral_le (P.integrable_gateConj L s) Z h3))).symm

/-- a conjugated negative power of `1 + V` is at most one -/
theorem gateConj_le_one {s : ℝ} (hs : s ≤ 0) (g : UGι (δ₁ × δ₂)) : P.gateConj 1 s g ≤ 1 := by
  have hV := P.V_nonneg (Equiv.prodAssoc α δ₁ δ₂).symm
  have h1 : shiftRpow 1 (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) s ≤ 1 := cfc_le_one _ _ fun x hx =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [spectrum_nonneg_of_nonneg hV hx]) hs
  have h2 := star_right_conjugate_le_conjugate h1 (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H)
  rw [mul_one, Unitary.mul_star_self_of_mem (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g)).2] at h2
  exact h2

/-- **Growth of the Casimir operator of the region at an eigenvector.** The law `μ` is the one of the inverse of the
rotation. -/
theorem re_inner_integral_gateConj_le [Nonempty α] (h₁ : 2 ≤ Fintype.card δ₁) (h₂ : 2 ≤ Fintype.card δ₂) {m y : ℝ}
    (hm : 1 ≤ m) (hy : (Fintype.card (δ₁ × δ₂) : ℝ) * m ≤ y)
    (hmom : ∀ (W : Type) [Fintype W] [DecidableEq W] (e : W → Matrix δ₁ δ₁ ℂ), IsTracelessBasis e →
      ∀ ω : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, ω.IsHermitian → ω.trace = 0 → (ω * ω).trace = 1 →
        ∫⁻ g, negPow (1 / 8) (siteXi (fun a => siteEmb δ₂ (e a)) ω g) ∂μ ≤
          ENNReal.ofReal (m * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)))
    {x : H} (hx : P.cas x = ((Fintype.card (α × (δ₁ × δ₂)) * y ^ 1024 : ℝ) : ℂ) • x) :
    (⟪x, (∫ g, P.gateConj 1 (-(1 / 1024)) g ∂μ) x⟫_ℂ).re ≤ 432 * m ^ (1 / 128 : ℝ) / y * ‖x‖ ^ 2 := by
  have : Nonempty δ₁ := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty δ₂ := Fintype.card_pos_iff.1 (by omega)
  have ha : (2 : ℝ) ≤ Fintype.card δ₁ := by exact_mod_cast h₁
  have hb : (2 : ℝ) ≤ Fintype.card δ₂ := by exact_mod_cast h₂
  have hab : (Fintype.card (δ₁ × δ₂) : ℝ) = Fintype.card δ₁ * Fintype.card δ₂ := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hN1 : (1 : ℝ) ≤ Fintype.card (δ₁ × δ₂) := by
    rw [hab]
    nlinarith only [ha, hb]
  have hNy : (Fintype.card (δ₁ × δ₂) : ℝ) ≤ y := (le_mul_of_one_le_right (by linarith only [hN1]) hm).trans hy
  have hmy : m ≤ y := (le_mul_of_one_le_left (by linarith only [hm]) hN1).trans hy
  have hy1 : 1 ≤ y := hN1.trans hNy
  have hy0 : 0 < y := by linarith only [hy1]
  have hv0 : 0 < y ^ 1024 := by positivity
  have hM1 : 1 ≤ √(3 * (Fintype.card δ₂ : ℝ)) := Real.one_le_sqrt.2 (by linarith only [hb])
  obtain ⟨e, he⟩ := exists_isTracelessBasis δ₁
  obtain ⟨T, hT⟩ := exists_isTracelessBasis (δ₁ × δ₂)
  let G : GateConst :=
    { A := (Fintype.card δ₁ : ℝ) ^ 2
      B := (Fintype.card δ₂ : ℝ) ^ 2
      K := Fintype.card δ₁
      lam := (√(3 * (Fintype.card δ₂ : ℝ)) ^ 4)⁻¹
      M₄ := √(3 * (Fintype.card δ₂ : ℝ))
      one_le_A := one_le_pow₀ (by linarith only [ha])
      one_le_B := one_le_pow₀ (by linarith only [hb])
      one_le_K := by linarith only [ha]
      lam_pos := inv_pos.2 (pow_pos (by linarith only [hM1]) 4)
      lam_le_one := inv_le_one_of_one_le₀ (one_le_pow₀ hM1)
      one_le_M₄ := hM1 }
  have hsite : SiteMoments (fun a => siteEmb δ₂ (e a)) G.lam G.M₄ :=
    siteMoments_of_quarter (by linarith only [hM1]) fun ω h1 h2 h3 =>
      lintegral_siteXi_rpow_neg_quarter_le h₁ h₂ he h1 h2 h3
  have hKW : (Fintype.card (Fin (Fintype.card δ₁ * Fintype.card δ₁ - 1)) : ℝ) ≤ G.K ^ 2 := by
    rw [Fintype.card_fin]
    change ((Fintype.card δ₁ * Fintype.card δ₁ - 1 : ℕ) : ℝ) ≤ (Fintype.card δ₁ : ℝ) ^ 2
    rw [sq, ← Nat.cast_mul]
    exact Nat.cast_le.2 (Nat.sub_le _ _)
  -- the moments of the form
  have heighth : EighthMoments G (fun g => siteP T (fun a => siteEmb δ₂ (e a)) g) μ m := by
    intro D hD hD1
    obtain ⟨p, ω, h1, h2, h3, h4, h5, h6⟩ :=
      exists_sum_siteP_mul_eq (W := Fin (Fintype.card δ₁ * Fintype.card δ₁ - 1)) hT.toIsTracelessFamily hD
    have h7 : ∀ g, ∑ s, ∑ t, siteP T (fun a => siteEmb δ₂ (e a)) g s t * D s t =
        ∑ i, p i * siteXi (fun a => siteEmb δ₂ (e a)) (ω i) g := fun g => h6 _ g
    simp only [h7]
    have h8 : m * G.B ^ (1 / 8 : ℝ) = m * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ) := by
      change m * ((Fintype.card δ₂ : ℝ) ^ 2) ^ (1 / 8 : ℝ) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hb])]
      norm_num
    rw [h8]
    exact lintegral_convex_siteXi_le h1 (h2.trans hD1) (by norm_num) fun i => hmom _ e he (ω i) (h3 i) (h4 i) (h5 i)
  have hcard4 : (Fintype.card (Fin (Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1) ×
      Fin (Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1)) : ℝ) ≤ y ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have h1 : ((Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1 : ℕ) : ℝ) ≤ y ^ 2 := by
      refine (Nat.cast_le.2 (Nat.sub_le _ _)).trans ?_
      rw [Nat.cast_mul, ← sq]
      exact pow_le_pow_left₀ (by linarith only [hN1]) hNy 2
    calc _ ≤ y ^ 2 * y ^ 2 := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
      _ = y ^ 4 := by ring
  have hKy : G.K ≤ y := by
    refine le_trans ?_ hNy
    change (Fintype.card δ₁ : ℝ) ≤ _
    rw [hab]
    nlinarith only [ha, hb]
  have hBy : G.B ≤ y ^ 2 := by
    refine pow_le_pow_left₀ (by linarith only [hb]) (le_trans ?_ hNy) 2
    rw [hab]
    nlinarith only [ha, hb]
  have hcardR : (0 : ℝ) < Fintype.card (α × (δ₁ × δ₂)) := by exact_mod_cast Fintype.card_pos
  -- the comparison operator: `K` on the eigenspace of `x` and `1` on the others
  set K : ℝ := 432 * m ^ (1 / 128 : ℝ) / y with hK
  set c₀ : ℝ := Fintype.card (α × (δ₁ × δ₂)) * y ^ 1024 with hc₀
  let F : ℝ → ℝ := fun z => if z = c₀ then K else 1
  have hGC : Commute (P.V (Equiv.refl (α × (δ₁ × δ₂)))) P.cas := (P.commute_casOn_cas _).smul_left _
  have hXC : Commute (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) P.cas := (P.commute_casOn_cas _).smul_left _
  have hGX : Commute (P.V (Equiv.refl (α × (δ₁ × δ₂)))) (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) := by
    have h := P.commute_casOn_casOn_of_nested (Equiv.prodAssoc α δ₁ δ₂).symm (Equiv.refl (α × δ₁))
    rw [show nestEquiv (Equiv.prodAssoc α δ₁ δ₂).symm (Equiv.refl (α × δ₁)) = Equiv.refl (α × (δ₁ × δ₂)) from
      Equiv.ext fun _ => rfl] at h
    exact (h.smul_right _).smul_left _
  have hmain : ∫ g, P.gateConj 1 (-(1 / 1024)) g ∂μ ≤ cfc F P.cas := by
    refine le_of_joint_eigenvectors (V := P.cas) (W := P.V (Equiv.refl (α × (δ₁ × δ₂))))
      (isSelfAdjoint_integral fun g => P.isSelfAdjoint_gateConj _ _ g) (cfc_predicate F P.cas)
      P.isSelfAdjoint_cas (P.isSelfAdjoint_V _) hGC.symm
      (P.commute_integral_gateConj _ _ P.isSelfAdjoint_cas (fun g => P.commute_R_cas _) hXC)
      (P.commute_integral_gateConj _ _ (P.isSelfAdjoint_V _) (fun g => P.commute_R_embSnd_V g) hGX.symm)
      ((Commute.refl P.cas).cfc_real F) (hGC.symm.cfc_real F) ?_
    intro c v' ψ hψ0 hψ hψ'
    rw [site_re_inner_eigen (cfc_apply_of_eigenvector P.isSelfAdjoint_cas hψ F)]
    by_cases hcc : c = c₀
    · have hF : F c = K := ite_eq_left hcc
      rw [hF, re_inner_integral_apply (P.integrable_gateConj _ _) ψ]
      have hc : c = Fintype.card (α × (δ₁ × δ₂)) * y ^ 1024 := hcc
      have hmem : ψ ∈ P.casSpace c v' := ⟨hψ, hψ'⟩
      have hform := P.isGateForm (G := G) rfl rfl hKW he hsite hT hv0 hc hψ0 hmem
      have : Nontrivial (P.casSpace c v') := ⟨⟨⟨ψ, hmem⟩, 0, fun h => hψ0 (congrArg Subtype.val h)⟩⟩
      have hA0 : 0 < G.A := by linarith only [G.one_le_A]
      have hB0 : 0 < G.B := by linarith only [G.one_le_B]
      have hv'0 := hform.v'_nonneg
      exact P.integral_re_inner_gateConj_le_of_pos (G := G) rfl rfl he one_pos _ hc hform
        (P.casSpace c v').subtypeₗᵢ (fun x => x.2)
        (fun g x => (coe_compress_apply (P.siteQ_mem_casSpace _ g) x).symm)
        (integral_cfc_root_le hform hm heighth hy1 rfl hcard4 hKy hBy hmy) ⟨ψ, hmem⟩
    · have hF : F c = 1 := ite_eq_right hcc
      rw [hF, one_mul, re_inner_integral_apply (P.integrable_gateConj _ _) ψ]
      have h1 : ∀ g, (⟪ψ, P.gateConj 1 (-(1 / 1024)) g ψ⟫_ℂ).re ≤ ‖ψ‖ ^ 2 := fun g => by
        refine (re_inner_le_of_le (P.gateConj_le_one (by norm_num) g) ψ).trans_eq ?_
        exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ
      have hi : Integrable (fun g => (⟪ψ, P.gateConj 1 (-(1 / 1024)) g ψ⟫_ℂ).re) μ :=
        integrable_of_continuous _ ((quadForm ψ).continuous.comp (P.continuous_gateConj _ _))
      refine (integral_mono hi (integrable_const (‖ψ‖ ^ 2)) h1).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
  refine (re_inner_le_of_le hmain x).trans_eq ?_
  rw [site_re_inner_eigen (cfc_apply_of_eigenvector P.isSelfAdjoint_cas hx F)]
  have hF : F c₀ = K := ite_eq_left rfl
  rw [hF]

end LieAction

/-- the bound in the form of the main theorem -/
theorem rotation_const_eq {D m y : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m) (hy : 0 < y) :
    (D ^ 1024 * m ^ 8 / y ^ 1024) ^ (1 / 1024 : ℝ) = D * m ^ (1 / 128 : ℝ) / y := by
  have h1 : ∀ {z : ℝ}, 0 ≤ z → (z ^ 1024) ^ (1 / 1024 : ℝ) = z := fun {z} hz => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    norm_num
  have h2 : (m ^ 8) ^ (1 / 1024 : ℝ) = m ^ (1 / 128 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), h1 hD, h1 hy.le, h2]

/-- **Growth of the Casimir operator of a region under a random rotation**, with constants that do not depend on the
dimensions. -/
theorem exists_integral_rotation_le : ∃ C C₀ : ℝ, 1 ≤ C ∧ 16 ≤ C₀ ∧ ∀ {α δ₁ δ₂ H : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (α × (δ₁ × δ₂)) H)
    {ν : Measure (UGι (δ₁ × δ₂))} [IsProbabilityMeasure ν] {m w : ℝ} {x : H},
    2 ≤ Fintype.card δ₁ → 2 ≤ Fintype.card δ₂ → 1 ≤ m →
    RotationMoments δ₁ δ₂ ν (m * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)) →
    ((Fintype.card (δ₁ × δ₂) : ℝ) * m) ^ C₀ ≤ w →
    ((((Fintype.card (α × (δ₁ × δ₂)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) x = (w : ℂ) • x →
    ∫ h, (⟪x, (star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h) : H →L[ℂ] H) *
        shiftRpow 1 (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) (-(1 / 1024)) *
        (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h) : H →L[ℂ] H)) x⟫_ℂ).re ∂ν ≤
      (C * m ^ 8 / w) ^ (1 / 1024 : ℝ) * ‖x‖ ^ 2 := by
  refine ⟨432 ^ 1024, 1024, one_le_pow₀ (by norm_num), by norm_num, ?_⟩
  intro α δ₁ δ₂ H _ _ _ _ _ _ _ _ _ _ _ P ν _ m w x h₁ h₂ hm hmom hw hx
  have : Nonempty δ₁ := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty δ₂ := Fintype.card_pos_iff.1 (by omega)
  have hN0 : (0 : ℝ) < Fintype.card (δ₁ × δ₂) := by exact_mod_cast Fintype.card_pos
  have hm0 : 0 < m := by linarith only [hm]
  have hNm : 0 < (Fintype.card (δ₁ × δ₂) : ℝ) * m := mul_pos hN0 hm0
  have hcardR : (0 : ℝ) < Fintype.card (α × (δ₁ × δ₂)) := by exact_mod_cast Fintype.card_pos
  have hw0 : 0 < w := lt_of_lt_of_le (Real.rpow_pos_of_pos hNm _) hw
  set y : ℝ := w ^ (1 / 1024 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hw0 _
  have hyw : y ^ 1024 = w := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
    norm_num
  have hNy : (Fintype.card (δ₁ × δ₂) : ℝ) * m ≤ y := by
    calc (Fintype.card (δ₁ × δ₂) : ℝ) * m = (((Fintype.card (δ₁ × δ₂) : ℝ) * m) ^ (1024 : ℝ)) ^ (1 / 1024 : ℝ) := by
          rw [← Real.rpow_mul hNm.le]
          norm_num
      _ ≤ y := Real.rpow_le_rpow (Real.rpow_nonneg hNm.le _) hw (by norm_num)
  -- the law of the inverse
  have hinv : Measurable fun h : UGι (δ₁ × δ₂) => h⁻¹ := continuous_inv.measurable
  have : IsProbabilityMeasure (ν.map fun h => h⁻¹) := 
    (Measure.isProbabilityMeasure_map_iff hinv.aemeasurable).2 inferInstance
  have hmom' : ∀ (W : Type) [Fintype W] [DecidableEq W] (e : W → Matrix δ₁ δ₁ ℂ), IsTracelessBasis e →
      ∀ ω : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, ω.IsHermitian → ω.trace = 0 → (ω * ω).trace = 1 →
        ∫⁻ g, negPow (1 / 8) (siteXi (fun a => siteEmb δ₂ (e a)) ω g) ∂(ν.map fun h => h⁻¹) ≤
          ENNReal.ofReal (m * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)) := by
    intro W _ _ e he ω h1 h2 h3
    have h4 := lintegral_map (μ := ν)
      ((measurable_negPow (1 / 8)).comp (continuous_siteXi (fun a => siteEmb δ₂ (e a)) ω).measurable) hinv
    exact h4.trans_le (hmom W e he ω h1 h2 h3).2
  have hx' : P.cas x = ((Fintype.card (α × (δ₁ × δ₂)) * y ^ 1024 : ℝ) : ℂ) • x := by
    rw [hyw, Complex.ofReal_mul, mul_smul, ← hx, _root_.smul_apply, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hcardR.ne', Complex.ofReal_one, one_smul]
  have h := P.re_inner_integral_gateConj_le (μ := ν.map fun h => h⁻¹) h₁ h₂ hm hNy hmom' hx'
  rw [re_inner_integral_apply (P.integrable_gateConj _ _) x] at h
  have h4 : ∫ g, quadForm x (P.gateConj 1 (-(1 / 1024)) g) ∂(ν.map fun h => h⁻¹) =
      ∫ g, quadForm x (P.gateConj 1 (-(1 / 1024)) g⁻¹) ∂ν := integral_map hinv.aemeasurable
    ((quadForm x).continuous.comp (P.continuous_gateConj _ _)).aestronglyMeasurable
  have h5 := h4.symm.trans_le h
  have hconj : ∀ h : UGι (δ₁ × δ₂), P.gateConj 1 (-(1 / 1024)) h⁻¹ =
      star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h) : H →L[ℂ] H) *
        shiftRpow 1 (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) (-(1 / 1024)) *
        (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h) : H →L[ℂ] H) := fun h => by
    have h1 : (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h⁻¹) : H →L[ℂ] H) =
        star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h) : H →L[ℂ] H) := by
      rw [map_inv, map_inv]
      rfl
    rw [LieAction.gateConj, h1, star_star]
  simp only [hconj] at h5
  rw [← hyw, rotation_const_eq (by norm_num) hm0.le hy0]
  exact h5

end Rqc.Weingarten

end
