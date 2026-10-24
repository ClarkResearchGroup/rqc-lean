import ExactEntropy.Tools.IncrementTraces
import RqcLean.Probability.Minkowski

open MeasureTheory Matrix Rqc

noncomputable section

namespace ThetaFree

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The averaged increment bound -/

/-- `Λ₀(Γ) = 1 + (2√Ḡ + 1)√q + δ√(d q)` with `q = tr Γ² = m̃₂/d` (so `d q = m̃₂`). -/
def Lam0 (d : ℕ) (Gb q δ : ℝ) : ℝ := 1 + (2 * Real.sqrt Gb + 1) * Real.sqrt q + δ * Real.sqrt (d * q)

/-- The pointwise increment bound of `route2_alt.tex`, Corollary (pointwise), in the form
`(1-ε)⁻² [√tr(ΓC′ΓC′) + √q|tr(C′Y₀)| + δ√q√tr(ΓC′²) + √q|a| + |a|√G]`, `a = tr(ΓC′)`,
`C′ = U C U†`, before squaring. -/
def ptBound (Γ Y₀ C : Mat) (q G δ ε : ℝ) (U : UG d) : ℝ :=
  ((1 - ε)⁻¹ ^ 2) * (Real.sqrt (reTrCpCp Γ Γ C U) + Real.sqrt q * |reTrCp Y₀ C U|
    + δ * Real.sqrt q * Real.sqrt (reTrCpSq Γ C U) + Real.sqrt q * |reTrCp Γ C U|
    + |reTrCp Γ C U| * Real.sqrt G)

/-- The four Haar integrals of the entropy increment: `E t₁`, `E t₂(Y₀)²`, `E a²`, `E t₃` (`tr Γ = 1`,
`tr Y₀ = tr C = 0`; `q = tr Γ²`, `G = tr Y₀²`, `p₂ = tr C²`). -/
theorem incr_integrals (hd : 2 ≤ d) (Γ Y₀ C : Mat) (hΓh : Γ.IsHermitian) (hY : Y₀.IsHermitian)
    (hC : C.IsHermitian) (hΓ1 : Γ.trace = 1) (hY0 : Y₀.trace = 0) (hC0 : C.trace = 0)
    (q G p₂ : ℝ) (hq : (Γ * Γ).trace = q) (hG : (Y₀ * Y₀).trace = G) (hp : (C * C).trace = p₂) :
    ∫ U, reTrCpCp Γ Γ C U ∂haarU = p₂ / ((d : ℝ) ^ 2 - 1) * (1 - q / d)
    ∧ ∫ U, reTrCp Y₀ C U ^ 2 ∂haarU = G * p₂ / ((d : ℝ) ^ 2 - 1)
    ∧ ∫ U, reTrCp Γ C U ^ 2 ∂haarU = (q - 1 / d) * p₂ / ((d : ℝ) ^ 2 - 1)
    ∧ ∫ U, reTrCpSq Γ C U ∂haarU = p₂ / d := by
  have hΓre : Γ.trace.re = 1 := by rw [hΓ1]; simp
  have hqre : (Γ * Γ).trace.re = q := by rw [hq, Complex.ofReal_re]
  have hGre : (Y₀ * Y₀).trace.re = G := by rw [hG, Complex.ofReal_re]
  have hpre : (C * C).trace.re = p₂ := by rw [hp, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [int_reTrCpCp_sq Γ C hd hΓh hC hC0, hΓre, hqre, hpre]; ring
  · rw [int_reTrCp_sq Y₀ C hd hY hC hC0, hY0, Complex.zero_re, hpre, hGre]; ring
  · rw [int_reTrCp_sq Γ C hd hΓh hC hC0, hΓre, hqre, hpre]; ring
  · rw [int_reTrCpSq Γ C (by omega), hΓ1, hp]
    have : (1 * (p₂ : ℂ) / d) = ((p₂ / d : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]

/-- **Haar-averaged increment bound.** If `N_ρ(D(U C U†)) ≤ (pointwise bound)²` for every unitary
`U` (hypothesis `hD`; `Nv U` stands for `N_ρ(D(U C U†))`), then
`∫_U N_ρ(D(U C U†)) ≤ p₂/(d²-1) · (1-ε)⁻⁴ · Λ₀(Γ)²`. -/
theorem EU_D_sq_le (hd : 2 ≤ d) (M Y₀ C : Mat)
    (hY : Y₀.IsHermitian) (hC : C.IsHermitian)
    (hΓ1 : (Mᴴ * M).trace = 1) (hY0 : Y₀.trace = 0) (hC0 : C.trace = 0)
    (q G Gb p₂ δ ε : ℝ)
    (hq : (Mᴴ * M * (Mᴴ * M)).trace = q) (hq1 : q ≤ 1)
    (hG : (Y₀ * Y₀).trace = G) (hG0 : 0 ≤ G) (hGb : G ≤ Gb)
    (hp : (C * C).trace = p₂) (hp0 : 0 < p₂) (hδ : 0 ≤ δ) (hε : ε < 1)
    (Nv : UG d → ℝ) (hN0 : ∀ U, 0 ≤ Nv U)
    (hD : ∀ U : UG d, Nv U ≤ ptBound (Mᴴ * M) Y₀ C q G δ ε U ^ 2) :
    ∫ U, Nv U ∂haarU ≤ p₂ / ((d : ℝ) ^ 2 - 1) * (1 - ε)⁻¹ ^ 4 * Lam0 d Gb q δ ^ 2 := by
  set Γ : Mat := Mᴴ * M with hΓdef
  have hΓh : Γ.IsHermitian := by
    unfold Matrix.IsHermitian; simp [hΓdef, Matrix.conjTranspose_mul]
  have hq0 : 0 ≤ q := by
    have := trace_herm_sq_re_nonneg Γ hΓh
    rw [hq] at this; simpa using this
  have hGb0 : 0 ≤ Gb := hG0.trans hGb
  have hd1 : 0 < (d : ℝ) ^ 2 - 1 := by
    have := sq_sub_one_ne_zero_real hd
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set P : ℝ := p₂ / ((d : ℝ) ^ 2 - 1) with hP
  have hP0 : 0 < P := div_pos hp0 hd1
  set s : ℝ := Real.sqrt P with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = P := Real.sq_sqrt hP0.le
  have hε1 : 0 < 1 - ε := by linarith
  set κ : ℝ := (1 - ε)⁻¹ ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  -- integrals
  obtain ⟨I1, I2, I3, I4⟩ := incr_integrals hd Γ Y₀ C hΓh hY hC hΓ1 hY0 hC0 q G p₂ hq hG hp
  -- the family
  let y : Fin 5 → UG d → ℝ := ![fun U => Real.sqrt (reTrCpCp Γ Γ C U),
    fun U => Real.sqrt q * |reTrCp Y₀ C U|,
    fun U => δ * Real.sqrt q * Real.sqrt (reTrCpSq Γ C U),
    fun U => Real.sqrt q * |reTrCp Γ C U|,
    fun U => |reTrCp Γ C U| * Real.sqrt G]
  let τ : Fin 5 → ℝ := ![s, s * Real.sqrt q * Real.sqrt Gb, s * δ * Real.sqrt (d * q),
    s * q, s * Real.sqrt Gb * Real.sqrt q]
  have hcont : ∀ i, Continuous (y i) := by
    intro i
    have c1 := continuous_reTrCpCp (d := d) Γ Γ C
    have c2 := continuous_reTrCp (d := d) Y₀ C
    have c2' := continuous_reTrCp (d := d) Γ C
    have c3 := continuous_reTrCpSq (d := d) Γ C
    fin_cases i
    · exact Real.continuous_sqrt.comp c1
    · exact continuous_const.mul (continuous_abs.comp c2)
    · exact continuous_const.mul (Real.continuous_sqrt.comp c3)
    · exact continuous_const.mul (continuous_abs.comp c2')
    · exact (continuous_abs.comp c2').mul continuous_const
  have hτ0 : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ τ i := by
    intro i _
    fin_cases i <;> simp [τ] <;> positivity
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 5)), Integrable (fun U => y i U ^ 2) (haarU (d := d)) :=
    fun i _ => integrable_haarU_of_continuous _ ((hcont i).pow 2)
  have hsq1 : ∀ U, (Real.sqrt (reTrCpCp Γ Γ C U)) ^ 2 = reTrCpCp Γ Γ C U :=
    fun U => Real.sq_sqrt (reTrCpCp_nonneg M C hC U)
  have hsq3 : ∀ U, (Real.sqrt (reTrCpSq Γ C U)) ^ 2 = reTrCpSq Γ C U :=
    fun U => Real.sq_sqrt (reTrCpSq_nonneg M C hC U)
  have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hsqG : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0
  have hsqGb : Real.sqrt Gb ^ 2 = Gb := Real.sq_sqrt hGb0
  have hdq : Real.sqrt (d * q) ^ 2 = d * q := Real.sq_sqrt (by positivity)
  have hE : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∫ U, y i U ^ 2 ∂haarU ≤ τ i ^ 2 := by
    intro i _
    fin_cases i
    · show ∫ U, (Real.sqrt (reTrCpCp Γ Γ C U)) ^ 2 ∂haarU ≤ s ^ 2
      simp_rw [hsq1]
      rw [I1, hs2]
      have : 0 ≤ q / d := by positivity
      nlinarith
    · show ∫ U, (Real.sqrt q * |reTrCp Y₀ C U|) ^ 2 ∂haarU ≤ (s * Real.sqrt q * Real.sqrt Gb) ^ 2
      simp_rw [mul_pow, hsqq, sq_abs]
      rw [integral_const_mul, I2]
      simp only [hs2, hsqGb]
      have : G * p₂ / ((d : ℝ) ^ 2 - 1) = G * P := by rw [hP]; ring
      rw [this]
      nlinarith [mul_nonneg hq0 hP0.le]
    · show ∫ U, (δ * Real.sqrt q * Real.sqrt (reTrCpSq Γ C U)) ^ 2 ∂haarU ≤ (s * δ * Real.sqrt (d * q)) ^ 2
      simp_rw [mul_pow, hsq3, hsqq]
      rw [integral_const_mul, I4]
      simp only [hs2, hdq]
      have : p₂ / d ≤ P * d := by
        rw [hP, div_le_iff₀ hdpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd1]
        nlinarith [hp0]
      have h2 : 0 ≤ δ ^ 2 * q := by positivity
      calc δ ^ 2 * q * (p₂ / d) ≤ δ ^ 2 * q * (P * d) := mul_le_mul_of_nonneg_left this h2
        _ = _ := by ring
    · show ∫ U, (Real.sqrt q * |reTrCp Γ C U|) ^ 2 ∂haarU ≤ (s * q) ^ 2
      simp_rw [mul_pow, hsqq, sq_abs]
      rw [integral_const_mul, I3]
      simp only [hs2]
      have : (q - 1 / d) * p₂ / ((d : ℝ) ^ 2 - 1) = (q - 1 / d) * P := by rw [hP]; ring
      rw [this]
      have : 0 ≤ 1 / (d : ℝ) := by positivity
      nlinarith [mul_nonneg hq0 hP0.le, mul_nonneg (mul_nonneg hq0 hP0.le) this]
    · show ∫ U, (|reTrCp Γ C U| * Real.sqrt G) ^ 2 ∂haarU ≤ (s * Real.sqrt Gb * Real.sqrt q) ^ 2
      simp_rw [mul_pow, hsqG, sq_abs]
      rw [integral_mul_const, I3]
      simp only [hs2, hsqGb, hsqq]
      have : (q - 1 / d) * p₂ / ((d : ℝ) ^ 2 - 1) = (q - 1 / d) * P := by rw [hP]; ring
      rw [this]
      have : 0 ≤ 1 / (d : ℝ) := by positivity
      have h1 : G * q ≤ Gb * q := mul_le_mul_of_nonneg_right hGb hq0
      nlinarith [mul_nonneg hG0 this, mul_nonneg (mul_nonneg hG0 this) hP0.le, mul_le_mul_of_nonneg_left h1 hP0.le,
        mul_nonneg hG0 hP0.le]
  have hF := Rqc.integral_le_sq_sum_of_integral_sq_le (haarU (d := d)) Finset.univ y τ hτ0 hint hE (fun U => Nv U / κ ^ 2)
    (fun U => div_nonneg (hN0 U) (by positivity))
    (fun U => by
      have h := hD U
      rw [div_le_iff₀ (by positivity)]
      have hsum : (∑ i : Fin 5, y i U) = Real.sqrt (reTrCpCp Γ Γ C U) + Real.sqrt q * |reTrCp Y₀ C U|
          + δ * Real.sqrt q * Real.sqrt (reTrCpSq Γ C U) + Real.sqrt q * |reTrCp Γ C U|
          + |reTrCp Γ C U| * Real.sqrt G := by
        simp [Fin.sum_univ_five, y]
      rw [hsum]
      calc Nv U ≤ _ := h
        _ = _ := by unfold ptBound; ring)
  -- numerical comparison of the sum of the τ's
  have hq_le : q ≤ Real.sqrt q := by
    have h1 : Real.sqrt q ≤ 1 := by rw [Real.sqrt_le_one]; exact hq1
    calc q = Real.sqrt q * Real.sqrt q := by rw [← sq, hsqq]
      _ ≤ 1 * Real.sqrt q := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have hSum : ∑ i, τ i ≤ s * Lam0 d Gb q δ := by
    have e : ∑ i, τ i = s + s * Real.sqrt q * Real.sqrt Gb + s * δ * Real.sqrt (d * q) + s * q
        + s * Real.sqrt Gb * Real.sqrt q := by
      simp [Fin.sum_univ_five, τ]
    rw [e]
    unfold Lam0
    have := mul_le_mul_of_nonneg_left hq_le hs0
    linarith [this]
  have hSum0 : 0 ≤ ∑ i, τ i := Finset.sum_nonneg hτ0
  have hSum2 : (∑ i, τ i) ^ 2 ≤ (s * Lam0 d Gb q δ) ^ 2 := pow_le_pow_left₀ hSum0 hSum 2
  have hint_eq : ∫ U, Nv U ∂haarU = κ ^ 2 * ∫ U, Nv U / κ ^ 2 ∂haarU := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    field_simp
  rw [hint_eq]
  have hfin : κ ^ 2 * (s * Lam0 d Gb q δ) ^ 2 = p₂ / ((d : ℝ) ^ 2 - 1) * (1 - ε)⁻¹ ^ 4 * Lam0 d Gb q δ ^ 2 := by
    rw [mul_pow, hs2, hκ, ← pow_mul]; norm_num; ring
  calc κ ^ 2 * ∫ U, Nv U / κ ^ 2 ∂haarU ≤ κ ^ 2 * (∑ i, τ i) ^ 2 :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ κ ^ 2 * (s * Lam0 d Gb q δ) ^ 2 := mul_le_mul_of_nonneg_left hSum2 (by positivity)
    _ = _ := hfin

end ThetaFree

