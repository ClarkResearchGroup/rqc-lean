import ExactEntropy.PoincareProof.TwirlReal

open MeasureTheory Matrix HaarTwirl

noncomputable section

namespace Route2

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `U C U†` -/
def cp (C : Mat) (U : UG d) : Mat := (U : Mat) * C * star (U : Mat)

theorem continuous_cp (C : Mat) : Continuous (cp (d := d) C) :=
  (continuous_coe.matrix_mul continuous_const).matrix_mul continuous_coe.matrix_conjTranspose

theorem cp_herm {C : Mat} (hC : C.IsHermitian) (U : UG d) : (cp C U).IsHermitian := by
  unfold Matrix.IsHermitian cp
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hC.eq, Matrix.mul_assoc]

theorem cp_mul_cp (C : Mat) (U : UG d) : cp C U * cp C U = cp (C * C) U := by
  have h : star (U : Mat) * (U : Mat) = 1 := by
    simp
  unfold cp
  calc (U : Mat) * C * star (U : Mat) * ((U : Mat) * C * star (U : Mat))
      = (U : Mat) * C * (star (U : Mat) * (U : Mat)) * C * star (U : Mat) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem trace_cp (C : Mat) (U : UG d) : (cp C U).trace = C.trace := by
  have h : star (U : Mat) * (U : Mat) = 1 := by
    simp
  unfold cp
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem int_cp_AVAV (Γ C : Mat) (hd : 2 ≤ d) :
    ∫ U : UG d, (Γ * cp C U * Γ * cp C U).trace ∂haarU
      = ((d * Γ.trace ^ 2 - (Γ * Γ).trace) / (d * (d ^ 2 - 1))) * (C * C).trace
        + ((d * (Γ * Γ).trace - Γ.trace ^ 2) / (d * (d ^ 2 - 1))) * C.trace ^ 2 := by
  have h := integral_trace_conj_AVAV Γ C hd
  rw [← integral_inv_eq_self (fun U : UG d => (Γ * (star (U : Mat) * C * (U : Mat)) * Γ *
    (star (U : Mat) * C * (U : Mat))).trace)] at h
  simpa [UnitaryGroup.inv_apply, star_star, cp] using h

theorem int_cp_lin (A X : Mat) (hd : 0 < d) :
    ∫ U : UG d, (A * cp X U).trace ∂haarU = A.trace * X.trace / d := by
  have h := integral_trace_conj A X hd
  rw [← integral_inv_eq_self (fun U : UG d => (A * (star (U : Mat) * X * (U : Mat))).trace)] at h
  simpa [UnitaryGroup.inv_apply, star_star, cp] using h

/-! ## Real-valued integrands and their Haar averages -/

theorem continuous_trace_re' (F : UG d → Mat) (hF : Continuous F) :
    Continuous fun U => (F U).trace.re :=
  Complex.continuous_re.comp (hF.matrix_trace)

theorem integrable_of_continuous_real (f : UG d → ℝ) (hf : Continuous f) :
    Integrable f (haarU (d := d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem d2_ne (hd : 2 ≤ d) : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- `t1 = tr(Γ C′ Γ C′)` (real part) -/
def t1 (Γ C : Mat) (U : UG d) : ℝ := (Γ * cp C U * Γ * cp C U).trace.re
/-- `t2 = tr(Y C′)` (real part) -/
def t2 (Y C : Mat) (U : UG d) : ℝ := (Y * cp C U).trace.re
/-- `t3 = tr(Γ C′²)` (real part) -/
def t3 (Γ C : Mat) (U : UG d) : ℝ := (Γ * cp C U * cp C U).trace.re

theorem continuous_t1 (Γ C : Mat) : Continuous (t1 (d := d) Γ C) :=
  continuous_trace_re' _ (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
    continuous_const).matrix_mul (continuous_cp C))

theorem continuous_t2 (Y C : Mat) : Continuous (t2 (d := d) Y C) :=
  continuous_trace_re' _ (continuous_const.matrix_mul (continuous_cp C))

theorem continuous_t3 (Γ C : Mat) : Continuous (t3 (d := d) Γ C) :=
  continuous_trace_re' _ ((continuous_const.matrix_mul (continuous_cp C)).matrix_mul (continuous_cp C))

theorem int_re {f : UG d → ℂ} (hf : Continuous f) :
    ∫ U, (f U).re ∂haarU = (∫ U, f U ∂haarU).re :=
  integral_re (integrable_of_continuous f hf)

theorem int_t1 (Γ C : Mat) (hd : 2 ≤ d) (hΓ1 : Γ.trace = 1) (hC0 : C.trace = 0) (q p₂ : ℝ)
    (hq : (Γ * Γ).trace = q) (hp : (C * C).trace = p₂) :
    ∫ U, t1 Γ C U ∂haarU = p₂ / ((d : ℝ) ^ 2 - 1) * (1 - q / d) := by
  have hc : Continuous fun U : UG d => (Γ * cp C U * Γ * cp C U).trace :=
    (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
      continuous_const).matrix_mul (continuous_cp C)).matrix_trace
  have h := int_re hc
  unfold t1
  rw [h, int_cp_AVAV Γ C hd, hΓ1, hq, hp, hC0]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2 : ((d : ℝ) ^ 2 - 1) ≠ 0 := d2_ne hd
  have hd1 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hd2
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have : ((d * (1:ℂ) ^ 2 - (q:ℂ)) / (d * (d ^ 2 - 1)) * (p₂:ℂ) +
      (d * (q:ℂ) - 1 ^ 2) / (d * (d ^ 2 - 1)) * 0 ^ 2)
      = ((p₂ / ((d : ℝ) ^ 2 - 1) * (1 - q / d) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.ofReal_re]

theorem int_t2_sq (Y C : Mat) (hd : 2 ≤ d) (hY : Y.IsHermitian) (hC : C.IsHermitian)
    (hY0 : Y.trace = 0) (hC0 : C.trace = 0) (G p₂ : ℝ)
    (hG : (Y * Y).trace = G) (hp : (C * C).trace = p₂) :
    ∫ U, t2 Y C U ^ 2 ∂haarU = G * p₂ / ((d : ℝ) ^ 2 - 1) := by
  have h := PoincareProof.integral_trace_conj_sq_real Y C hY hC hY0 hd
  have e1 : (Y * Y).trace.re = G := by rw [hG]; simp
  have e2 : (C * C).trace.re = p₂ := by rw [hp]; simp
  rw [e1, e2, hC0] at h
  simpa [t2, cp] using h

theorem herm_shift (Γ : Mat) (hΓ : Γ.IsHermitian) (c : ℝ) :
    (Γ - ((c : ℝ) : ℂ) • (1 : Mat)).IsHermitian := by
  refine hΓ.sub ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

theorem int_a_sq (Γ C : Mat) (hd : 2 ≤ d) (hΓ : Γ.IsHermitian) (hC : C.IsHermitian)
    (hΓ1 : Γ.trace = 1) (hC0 : C.trace = 0) (q p₂ : ℝ)
    (hq : (Γ * Γ).trace = q) (hp : (C * C).trace = p₂) :
    ∫ U, t2 Γ C U ^ 2 ∂haarU = (q - 1 / d) * p₂ / ((d : ℝ) ^ 2 - 1) := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  set Φ : Mat := Γ - (((1 / d : ℝ) : ℝ) : ℂ) • (1 : Mat) with hΦ
  have hpt : ∀ U : UG d, t2 Φ C U = t2 Γ C U := by
    intro U
    simp only [t2, hΦ, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, trace_cp, hC0]
    simp
  have hΦ0 : Φ.trace = 0 := by
    simp only [hΦ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hΓ1]
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp
    rw [inv_mul_cancel₀ hdc]; ring
  have hΦΦ : (Φ * Φ).trace = ((q - 1 / d : ℝ) : ℂ) := by
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp only [hΦ, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hΓ1, hq]
    push_cast
    simp only [smul_eq_mul, Fintype.card_fin, mul_one]
    field_simp
    ring
  have h := int_t2_sq Φ C hd (herm_shift Γ hΓ _) hC hΦ0 hC0 (q - 1 / d) p₂ hΦΦ hp
  simp_rw [hpt] at h
  rw [h]

theorem int_t3 (Γ C : Mat) (hd : 2 ≤ d) (hΓ1 : Γ.trace = 1) (p₂ : ℝ) (hp : (C * C).trace = p₂) :
    ∫ U, t3 Γ C U ∂haarU = p₂ / d := by
  have hc : Continuous fun U : UG d => (Γ * cp (C * C) U).trace :=
    (continuous_const.matrix_mul (continuous_cp _)).matrix_trace
  have hpt : ∀ U : UG d, t3 Γ C U = (Γ * cp (C * C) U).trace.re := by
    intro U; simp only [t3, Matrix.mul_assoc, cp_mul_cp]
  simp_rw [hpt]
  rw [int_re hc, int_cp_lin Γ (C * C) (by omega), hΓ1, hp]
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have : (1 * (p₂ : ℂ) / d) = ((p₂ / d : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

/-! ## Minkowski in `L²(U)` for a finite family -/

theorem mink {ι : Type*} (s : Finset ι) (y : ι → UG d → ℝ) (τ : ι → ℝ)
    (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hint : ∀ i ∈ s, Integrable (fun U => y i U ^ 2) (haarU (d := d)))
    (hE : ∀ i ∈ s, ∫ U, y i U ^ 2 ∂haarU ≤ τ i ^ 2)
    (F : UG d → ℝ) (hF0 : ∀ U, 0 ≤ F U) (hF : ∀ U, F U ≤ (∑ i ∈ s, y i U) ^ 2) :
    ∫ U, F U ∂haarU ≤ (∑ i ∈ s, τ i) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have : ∀ U, F U ≤ 0 := fun U => by simpa using hF U
    simpa using integral_nonpos (μ := haarU (d := d)) (f := F) this
  set S := ∑ i ∈ s, τ i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg hτ
  set n : ℝ := (s.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have key : ∀ η : ℝ, 0 < η → ∫ U, F U ∂haarU ≤ (S + n * η) * S := by
    intro η hη
    have hw : ∀ i ∈ s, 0 < τ i + η := fun i hi => by linarith [hτ i hi]
    set W := ∑ i ∈ s, (τ i + η) with hW
    have hW0 : 0 < W := Finset.sum_pos hw hs
    have hWe : W = S + n * η := by
      simp [hW, hS, hn, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hpt : ∀ U, F U ≤ W * ∑ i ∈ s, y i U ^ 2 / (τ i + η) := by
      intro U
      have h := Finset.sq_sum_div_le_sum_sq_div s (fun i => y i U) hw
      rw [div_le_iff₀ hW0] at h
      calc F U ≤ _ := hF U
        _ ≤ _ := by rw [mul_comm]; exact h
    have hI : Integrable (fun U => W * ∑ i ∈ s, y i U ^ 2 / (τ i + η)) (haarU (d := d)) := by
      refine Integrable.const_mul (integrable_finsetSum _ fun i hi => ?_) _
      exact (hint i hi).div_const _
    calc ∫ U, F U ∂haarU ≤ ∫ U, W * ∑ i ∈ s, y i U ^ 2 / (τ i + η) ∂haarU :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) hI (Filter.Eventually.of_forall hpt)
      _ = W * ∑ i ∈ s, (∫ U, y i U ^ 2 ∂haarU) / (τ i + η) := by
          rw [integral_const_mul, integral_finsetSum _ fun i hi => (hint i hi).div_const _]
          simp_rw [integral_div]
      _ ≤ W * S := by
          refine mul_le_mul_of_nonneg_left ?_ hW0.le
          refine Finset.sum_le_sum fun i hi => ?_
          rw [div_le_iff₀ (hw i hi)]
          have := hE i hi
          nlinarith [hτ i hi]
      _ = (S + n * η) * S := by rw [hWe]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < n * S + 1 := by positivity
  have := key (ε / (n * S + 1)) (by positivity)
  refine this.trans ?_
  have e : (S + n * (ε / (n * S + 1))) * S = S ^ 2 + ε * ((n * S) / (n * S + 1)) := by
    field_simp
  rw [e]
  have : (n * S) / (n * S + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
  nlinarith

/-! ## Nonnegativity -/

open scoped ComplexOrder in
theorem trace_herm_sq_re_nonneg (Z : Mat) (hZ : Z.IsHermitian) : 0 ≤ (Z * Z).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [hZ.eq] at h
  exact (Complex.nonneg_iff.mp h).1

open scoped ComplexOrder in
theorem trace_mul_conjTranspose_re_nonneg (X : Mat) : 0 ≤ (X * Xᴴ).trace.re := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

theorem t1_nonneg (M C : Mat) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ t1 (Mᴴ * M) C U := by
  have hH := cp_herm hC U
  set Z : Mat := M * cp C U * Mᴴ with hZ
  have hZh : Z.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have : (Mᴴ * M * cp C U * (Mᴴ * M) * cp C U).trace = (Z * Z).trace := by
    calc (Mᴴ * M * cp C U * (Mᴴ * M) * cp C U).trace
        = (Mᴴ * (M * cp C U * (Mᴴ * M) * cp C U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * cp C U * (Mᴴ * M) * cp C U) * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Z * Z).trace := by simp only [hZ, Matrix.mul_assoc]
  unfold t1
  rw [this]
  exact trace_herm_sq_re_nonneg Z hZh

theorem t3_nonneg (M C : Mat) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ t3 (Mᴴ * M) C U := by
  have hH := cp_herm hC U
  have : (Mᴴ * M * cp C U * cp C U).trace = ((M * cp C U) * (M * cp C U)ᴴ).trace := by
    calc (Mᴴ * M * cp C U * cp C U).trace
        = (Mᴴ * (M * cp C U * cp C U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * cp C U * cp C U) * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by
        rw [Matrix.conjTranspose_mul, hH.eq]
        simp only [Matrix.mul_assoc]
  unfold t3
  rw [this]
  exact trace_mul_conjTranspose_re_nonneg _

/-! ## The averaged increment bound -/

/-- `Λ₀(Γ) = 1 + (2√Ḡ + 1)√q + δ√(d q)` with `q = tr Γ² = m̃₂/d` (so `d q = m̃₂`). -/
def Lam0 (d : ℕ) (Gb q δ : ℝ) : ℝ := 1 + (2 * Real.sqrt Gb + 1) * Real.sqrt q + δ * Real.sqrt (d * q)

/-- The pointwise increment bound of `route2_alt.tex`, Corollary (pointwise), in the form
`(1-ε)⁻² [√tr(ΓC′ΓC′) + √q|tr(C′Y₀)| + δ√q√tr(ΓC′²) + √q|a| + |a|√G]`, `a = tr(ΓC′)`,
`C′ = U C U†`, before squaring. -/
def ptBound (Γ Y₀ C : Mat) (q G δ ε : ℝ) (U : UG d) : ℝ :=
  ((1 - ε)⁻¹ ^ 2) * (Real.sqrt (t1 Γ C U) + Real.sqrt q * |t2 Y₀ C U|
    + δ * Real.sqrt q * Real.sqrt (t3 Γ C U) + Real.sqrt q * |t2 Γ C U| + |t2 Γ C U| * Real.sqrt G)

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
    have := d2_ne hd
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
  have I1 := int_t1 Γ C hd hΓ1 hC0 q p₂ hq hp
  have I2 := int_t2_sq Y₀ C hd hY hC hY0 hC0 G p₂ hG hp
  have I3 := int_a_sq Γ C hd hΓh hC hΓ1 hC0 q p₂ hq hp
  have I4 := int_t3 Γ C hd hΓ1 p₂ hp
  -- the family
  let y : Fin 5 → UG d → ℝ := ![fun U => Real.sqrt (t1 Γ C U),
    fun U => Real.sqrt q * |t2 Y₀ C U|,
    fun U => δ * Real.sqrt q * Real.sqrt (t3 Γ C U),
    fun U => Real.sqrt q * |t2 Γ C U|,
    fun U => |t2 Γ C U| * Real.sqrt G]
  let τ : Fin 5 → ℝ := ![s, s * Real.sqrt q * Real.sqrt Gb, s * δ * Real.sqrt (d * q),
    s * q, s * Real.sqrt Gb * Real.sqrt q]
  have hcont : ∀ i, Continuous (y i) := by
    intro i
    have c1 := continuous_t1 (d := d) Γ C
    have c2 := continuous_t2 (d := d) Y₀ C
    have c2' := continuous_t2 (d := d) Γ C
    have c3 := continuous_t3 (d := d) Γ C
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
    fun i _ => integrable_of_continuous_real _ ((hcont i).pow 2)
  have hsq1 : ∀ U, (Real.sqrt (t1 Γ C U)) ^ 2 = t1 Γ C U := fun U => Real.sq_sqrt (t1_nonneg M C hC U)
  have hsq3 : ∀ U, (Real.sqrt (t3 Γ C U)) ^ 2 = t3 Γ C U := fun U => Real.sq_sqrt (t3_nonneg M C hC U)
  have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hsqG : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0
  have hsqGb : Real.sqrt Gb ^ 2 = Gb := Real.sq_sqrt hGb0
  have hdq : Real.sqrt (d * q) ^ 2 = d * q := Real.sq_sqrt (by positivity)
  have hE : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∫ U, y i U ^ 2 ∂haarU ≤ τ i ^ 2 := by
    intro i _
    fin_cases i
    · show ∫ U, (Real.sqrt (t1 Γ C U)) ^ 2 ∂haarU ≤ s ^ 2
      simp_rw [hsq1]
      rw [I1, hs2]
      have : 0 ≤ q / d := by positivity
      nlinarith
    · show ∫ U, (Real.sqrt q * |t2 Y₀ C U|) ^ 2 ∂haarU ≤ (s * Real.sqrt q * Real.sqrt Gb) ^ 2
      simp_rw [mul_pow, hsqq, sq_abs]
      rw [integral_const_mul, I2]
      simp only [hs2, hsqGb]
      have : G * p₂ / ((d : ℝ) ^ 2 - 1) = G * P := by rw [hP]; ring
      rw [this]
      nlinarith [mul_nonneg hq0 hP0.le]
    · show ∫ U, (δ * Real.sqrt q * Real.sqrt (t3 Γ C U)) ^ 2 ∂haarU ≤ (s * δ * Real.sqrt (d * q)) ^ 2
      simp_rw [mul_pow, hsq3, hsqq]
      rw [integral_const_mul, I4]
      simp only [hs2, hdq]
      have : p₂ / d ≤ P * d := by
        rw [hP, div_le_iff₀ hdpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd1]
        nlinarith [hp0]
      have h2 : 0 ≤ δ ^ 2 * q := by positivity
      calc δ ^ 2 * q * (p₂ / d) ≤ δ ^ 2 * q * (P * d) := mul_le_mul_of_nonneg_left this h2
        _ = _ := by ring
    · show ∫ U, (Real.sqrt q * |t2 Γ C U|) ^ 2 ∂haarU ≤ (s * q) ^ 2
      simp_rw [mul_pow, hsqq, sq_abs]
      rw [integral_const_mul, I3]
      simp only [hs2]
      have : (q - 1 / d) * p₂ / ((d : ℝ) ^ 2 - 1) = (q - 1 / d) * P := by rw [hP]; ring
      rw [this]
      have : 0 ≤ 1 / (d : ℝ) := by positivity
      nlinarith [mul_nonneg hq0 hP0.le, mul_nonneg (mul_nonneg hq0 hP0.le) this]
    · show ∫ U, (|t2 Γ C U| * Real.sqrt G) ^ 2 ∂haarU ≤ (s * Real.sqrt Gb * Real.sqrt q) ^ 2
      simp_rw [mul_pow, hsqG, sq_abs]
      rw [integral_mul_const, I3]
      simp only [hs2, hsqGb, hsqq]
      have : (q - 1 / d) * p₂ / ((d : ℝ) ^ 2 - 1) = (q - 1 / d) * P := by rw [hP]; ring
      rw [this]
      have : 0 ≤ 1 / (d : ℝ) := by positivity
      have h1 : G * q ≤ Gb * q := mul_le_mul_of_nonneg_right hGb hq0
      nlinarith [mul_nonneg hG0 this, mul_nonneg (mul_nonneg hG0 this) hP0.le, mul_le_mul_of_nonneg_left h1 hP0.le,
        mul_nonneg hG0 hP0.le]
  have hF := mink (d := d) Finset.univ y τ hτ0 hint hE (fun U => Nv U / κ ^ 2)
    (fun U => div_nonneg (hN0 U) (by positivity))
    (fun U => by
      have h := hD U
      rw [div_le_iff₀ (by positivity)]
      have hsum : (∑ i : Fin 5, y i U) = Real.sqrt (t1 Γ C U) + Real.sqrt q * |t2 Y₀ C U|
          + δ * Real.sqrt q * Real.sqrt (t3 Γ C U) + Real.sqrt q * |t2 Γ C U| + |t2 Γ C U| * Real.sqrt G := by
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

end Route2

