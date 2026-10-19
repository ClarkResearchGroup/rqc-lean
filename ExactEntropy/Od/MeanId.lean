import ExactEntropy.Fluct.Process
import ExactEntropy.Variance.Tier1
import ExactEntropy.Walk.Moments

/-!
# o(d) upgrade: the exact mean identity and the log-free offset bound

For the monitored process (`Walk.P t`, `Walk.Z`, `Walk.Dhat`, `Fluct.S`) with `S = log d + log Z − D̂/Z`:

* `Od.mean_identity`:  `E S = log d − E D̂ + E[Z log Z] + ∫ (Z − 1)(E S − S)`
  (the last term is `Cov(Z, log d − S)`);
* `Od.mean_offset_le`: `|E S − (log d − E D̂)| ≤ E(Z−1)² + √(E(Z−1)² · Var S)`, `Var S = pvar t (Fluct.S B t)`;
* `Od.mean_offset_le'`: the same with `E(Z−1)² ≤ Vz`, `Var S ≤ VS` supplied.

The measure-theoretic core is proved for an abstract probability space (`Od.abstract_identity`,
`Od.abstract_offset_le`), using `z − 1 ≤ z log z ≤ z (z − 1)` and Cauchy–Schwarz via the discriminant.
-/

open MeasureTheory Real Matrix

noncomputable section

namespace Od

section abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Cauchy–Schwarz in `L²`, by the discriminant of `s ↦ ∫ (s f + g)²`. -/
theorem cs_sq (f g : Ω → ℝ) (hf : Integrable (fun ω => f ω ^ 2) μ) (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  have key : ∀ s : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂μ) * (s * s) + (2 * ∫ ω, f ω * g ω ∂μ) * s
      + ∫ ω, g ω ^ 2 ∂μ := by
    intro s
    have e : ∀ ω, (s * f ω + g ω) ^ 2 = s ^ 2 * f ω ^ 2 + (2 * s) * (f ω * g ω) + g ω ^ 2 := fun ω => by ring
    have h : 0 ≤ ∫ ω, (s * f ω + g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    simp_rw [e] at h
    have i1 : Integrable (fun ω => s ^ 2 * f ω ^ 2) μ := hf.const_mul _
    have i2 : Integrable (fun ω => (2 * s) * (f ω * g ω)) μ := hfg.const_mul _
    have i3 : Integrable (fun ω => s ^ 2 * f ω ^ 2 + (2 * s) * (f ω * g ω)) μ := i1.add i2
    rw [integral_add i3 hg, integral_add i1 i2, integral_const_mul, integral_const_mul] at h
    nlinarith [h]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

variable (Z S : Ω → ℝ) (L : ℝ)

/-- **Exact identity** (abstract form). `Dh = Z (L − S + log Z)` pointwise, `Z > 0`, `E Z = 1`. -/
theorem abstract_identity (Dh : Ω → ℝ)
    (hpt : ∀ ω, Dh ω = Z ω * (L - S ω + Real.log (Z ω)))
    (hZi : Integrable Z μ) (hSi : Integrable S μ) (hZSi : Integrable (fun ω => Z ω * S ω) μ)
    (hZli : Integrable (fun ω => Z ω * Real.log (Z ω)) μ) (hEZ : ∫ ω, Z ω ∂μ = 1) :
    ∫ ω, S ω ∂μ = L - ∫ ω, Dh ω ∂μ + ∫ ω, Z ω * Real.log (Z ω) ∂μ
      + ∫ ω, (Z ω - 1) * (∫ ω', S ω' ∂μ - S ω) ∂μ := by
  set m := ∫ ω, S ω ∂μ with hm
  have hD : ∫ ω, Dh ω ∂μ = L - ∫ ω, Z ω * S ω ∂μ + ∫ ω, Z ω * Real.log (Z ω) ∂μ := by
    have e : ∀ ω, Dh ω = L * Z ω - Z ω * S ω + Z ω * Real.log (Z ω) := fun ω => by rw [hpt]; ring
    simp_rw [e]
    have i1 : Integrable (fun ω => L * Z ω) μ := hZi.const_mul L
    have i2 : Integrable (fun ω => L * Z ω - Z ω * S ω) μ := i1.sub hZSi
    rw [integral_add i2 hZli, integral_sub i1 hZSi, integral_const_mul, hEZ]
    ring
  have hC : ∫ ω, (Z ω - 1) * (m - S ω) ∂μ = m - ∫ ω, Z ω * S ω ∂μ := by
    have e : ∀ ω, (Z ω - 1) * (m - S ω) = m * Z ω - Z ω * S ω - m + S ω := fun ω => by ring
    simp_rw [e]
    have i1 : Integrable (fun ω => m * Z ω) μ := hZi.const_mul m
    have i2 : Integrable (fun ω => m * Z ω - Z ω * S ω) μ := i1.sub hZSi
    have i3 : Integrable (fun ω => m * Z ω - Z ω * S ω - m) μ := i2.sub (integrable_const m)
    rw [integral_add i3 hSi, integral_sub i2 (integrable_const m), integral_sub i1 hZSi,
      integral_const_mul, hEZ]
    simp [← hm]
    ring
  rw [hC, hD]
  ring

/-- **Offset bound** (abstract form). -/
theorem abstract_offset_le (Dh : Ω → ℝ) (hZpos : ∀ ω, 0 < Z ω)
    (hpt : ∀ ω, Dh ω = Z ω * (L - S ω + Real.log (Z ω)))
    (hZi : Integrable Z μ) (hZ2i : Integrable (fun ω => Z ω ^ 2) μ)
    (hSi : Integrable S μ) (hS2i : Integrable (fun ω => S ω ^ 2) μ)
    (hZSi : Integrable (fun ω => Z ω * S ω) μ)
    (hZli : Integrable (fun ω => Z ω * Real.log (Z ω)) μ) (hEZ : ∫ ω, Z ω ∂μ = 1) :
    |∫ ω, S ω ∂μ - (L - ∫ ω, Dh ω ∂μ)|
      ≤ ∫ ω, (Z ω - 1) ^ 2 ∂μ
        + √((∫ ω, (Z ω - 1) ^ 2 ∂μ) * ((∫ ω, S ω ^ 2 ∂μ) - (∫ ω, S ω ∂μ) ^ 2)) := by
  set m := ∫ ω, S ω ∂μ with hm
  have hid := abstract_identity Z S L Dh hpt hZi hSi hZSi hZli hEZ
  set VZ := ∫ ω, (Z ω - 1) ^ 2 ∂μ with hVZ
  -- `VZ = E Z² − 1`
  have hVZ' : VZ = ∫ ω, Z ω ^ 2 ∂μ - 1 := by
    have e : ∀ ω, (Z ω - 1) ^ 2 = (Z ω ^ 2 - 2 * Z ω) + 1 := fun ω => by ring
    rw [hVZ]; simp_rw [e]
    have i1 : Integrable (fun ω => 2 * Z ω) μ := hZi.const_mul 2
    have i2 : Integrable (fun ω => Z ω ^ 2 - 2 * Z ω) μ := hZ2i.sub i1
    rw [integral_add i2 (integrable_const 1), integral_sub hZ2i i1, integral_const_mul, hEZ]
    simp
    ring
  -- `0 ≤ E[Z log Z] ≤ VZ`
  have hlog0 : 0 ≤ ∫ ω, Z ω * Real.log (Z ω) ∂μ := by
    have h1 : ∀ ω, Z ω - 1 ≤ Z ω * Real.log (Z ω) := fun ω => by
      have := Real.one_sub_inv_le_log_of_pos (hZpos ω)
      have h2 := mul_le_mul_of_nonneg_left this (hZpos ω).le
      have h3 : Z ω * (1 - (Z ω)⁻¹) = Z ω - 1 := by field_simp [(hZpos ω).ne']
      linarith
    have i1 : Integrable (fun ω => Z ω - 1) μ := hZi.sub (integrable_const 1)
    have h := integral_mono i1 hZli h1
    rw [integral_sub hZi (integrable_const 1), hEZ] at h
    simpa using h
  have hlog1 : ∫ ω, Z ω * Real.log (Z ω) ∂μ ≤ VZ := by
    have h1 : ∀ ω, Z ω * Real.log (Z ω) ≤ Z ω ^ 2 - Z ω := fun ω => by
      have := Real.log_le_sub_one_of_pos (hZpos ω)
      have h2 := mul_le_mul_of_nonneg_left this (hZpos ω).le
      nlinarith
    have i1 : Integrable (fun ω => Z ω ^ 2 - Z ω) μ := hZ2i.sub hZi
    have h := integral_mono hZli i1 h1
    rw [integral_sub hZ2i hZi, hEZ] at h
    rw [hVZ']; linarith
  -- Cauchy–Schwarz for the covariance term
  have hf2 : Integrable (fun ω => (Z ω - 1) ^ 2) μ := by
    have e : ∀ ω, (Z ω - 1) ^ 2 = (Z ω ^ 2 - 2 * Z ω) + 1 := fun ω => by ring
    simp_rw [e]; exact (hZ2i.sub (hZi.const_mul 2)).add (integrable_const 1)
  have hg2 : Integrable (fun ω => (m - S ω) ^ 2) μ := by
    have e : ∀ ω, (m - S ω) ^ 2 = (m ^ 2 - 2 * m * S ω) + S ω ^ 2 := fun ω => by ring
    simp_rw [e]; exact ((integrable_const _).sub (hSi.const_mul _)).add hS2i
  have hfg : Integrable (fun ω => (Z ω - 1) * (m - S ω)) μ := by
    have e : ∀ ω, (Z ω - 1) * (m - S ω) = m * Z ω - Z ω * S ω - m + S ω := fun ω => by ring
    simp_rw [e]
    exact (((hZi.const_mul m).sub hZSi).sub (integrable_const m)).add hSi
  have hcs := cs_sq (μ := μ) (fun ω => Z ω - 1) (fun ω => m - S ω) hf2 hg2 hfg
  have hVS : ∫ ω, (m - S ω) ^ 2 ∂μ = (∫ ω, S ω ^ 2 ∂μ) - m ^ 2 := by
    have e : ∀ ω, (m - S ω) ^ 2 = (m ^ 2 - 2 * m * S ω) + S ω ^ 2 := fun ω => by ring
    simp_rw [e]
    have i1 : Integrable (fun ω => 2 * m * S ω) μ := hSi.const_mul _
    have i2 : Integrable (fun ω => m ^ 2 - 2 * m * S ω) μ := (integrable_const _).sub i1
    rw [integral_add i2 hS2i, integral_sub (integrable_const _) i1, integral_const_mul]
    simp [← hm]
    ring
  rw [hVS] at hcs
  have hcov := Real.abs_le_sqrt hcs
  -- combine
  have hab := abs_le.mp hcov
  have hid' : m - (L - ∫ ω, Dh ω ∂μ) = ∫ ω, Z ω * Real.log (Z ω) ∂μ
      + ∫ ω, (Z ω - 1) * (m - S ω) ∂μ := by
    linarith
  rw [hid', abs_le]
  constructor <;> linarith [hab.1, hab.2]

end abstract

/-! ## The walk -/

section walk

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `S` is continuous on the path space. -/
theorem continuous_S (hB : IsUnit B.det) (hd : 0 < d) (t : ℕ) : Continuous (Fluct.S B t) := by
  have h := (Variance.winCont_Sm hd).comp_X B hB t
  convert h using 1
  funext V
  rw [Variance.S_eq_Sm]

theorem Z_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → HaarTwirl.UG d) :
    0 < Walk.Z B t U :=
  lt_of_lt_of_le (Real.exp_pos _) (Fluct.det_floor B hd hB t U)

theorem continuous_Zlog (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun U => Walk.Z B t U * Real.log (Walk.Z B t U) :=
  (Walk.continuous_Z B hB t).mul
    ((Walk.continuous_Z B hB t).log fun U => (Z_pos B hd hB t U).ne')

/-- pointwise: `D̂ = Z (log d − S + log Z)` -/
theorem Dhat_eq_Z (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → HaarTwirl.UG d) :
    Walk.Dhat B t U
      = Walk.Z B t U * (Real.log d - Fluct.S B t U + Real.log (Walk.Z B t U)) := by
  have h := Fluct.entropy_identity B hd hB t U
  have hZ := (Z_pos B hd hB t U).ne'
  have : Walk.Dhat B t U / Walk.Z B t U = Real.log d - Fluct.S B t U + Real.log (Walk.Z B t U) := by
    linarith
  rw [← this]
  field_simp

/-- **Exact mean identity**: `E S = log d − E D̂ + E[Z log Z] + ∫ (Z − 1)(E S − S)`
(the last term is `Cov(Z, log d − S)`). -/
theorem mean_identity (hd : 0 < d) (hB : IsUnit B.det) (htr : (Bᴴ * B).trace.re = d) (t : ℕ) :
    ∫ U, Fluct.S B t U ∂(Walk.P t)
      = Real.log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t)
        + ∫ U, Walk.Z B t U * Real.log (Walk.Z B t U) ∂(Walk.P t)
        + ∫ U, (Walk.Z B t U - 1) * (∫ V, Fluct.S B t V ∂(Walk.P t) - Fluct.S B t U) ∂(Walk.P t) := by
  have hSc := continuous_S B hB hd t
  exact abstract_identity (μ := Walk.P t) (Walk.Z B t) (Fluct.S B t) (Real.log d) (Walk.Dhat B t)
    (fun U => Dhat_eq_Z B hd hB t U) (Walk.integrable_Z B hB t)
    (Walk.integrable_of_continuous_path hSc)
    (Walk.integrable_of_continuous_path ((Walk.continuous_Z B hB t).mul hSc))
    (Walk.integrable_of_continuous_path (continuous_Zlog B hd hB t)) (Walk.EZ B hd hB htr t)

/-- **Log-free mean offset**: `|E S − (log d − E D̂)| ≤ E(Z−1)² + √(E(Z−1)² · Var S)`,
`Var S = pvar t (Fluct.S B t)`. -/
theorem mean_offset_le (hd : 0 < d) (hB : IsUnit B.det) (htr : (Bᴴ * B).trace.re = d) (t : ℕ) :
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (Real.log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t))|
      ≤ ∫ U, (Walk.Z B t U - 1) ^ 2 ∂(Walk.P t)
        + √((∫ U, (Walk.Z B t U - 1) ^ 2 ∂(Walk.P t)) * Variance.pvar t (Fluct.S B t)) := by
  have hSc := continuous_S B hB hd t
  exact abstract_offset_le (μ := Walk.P t) (Walk.Z B t) (Fluct.S B t) (Real.log d) (Walk.Dhat B t)
    (Z_pos B hd hB t) (fun U => Dhat_eq_Z B hd hB t U) (Walk.integrable_Z B hB t)
    (Walk.integrable_Z_sq B hB t)
    (Walk.integrable_of_continuous_path hSc) (Walk.integrable_of_continuous_path (hSc.pow 2))
    (Walk.integrable_of_continuous_path ((Walk.continuous_Z B hB t).mul hSc))
    (Walk.integrable_of_continuous_path (continuous_Zlog B hd hB t)) (Walk.EZ B hd hB htr t)

/-- `mean_offset_le` with the two variances replaced by upper bounds. -/
theorem mean_offset_le' (hd : 0 < d) (hB : IsUnit B.det) (htr : (Bᴴ * B).trace.re = d) (t : ℕ)
    {Vz VS : ℝ} (hVz : ∫ U, (Walk.Z B t U - 1) ^ 2 ∂(Walk.P t) ≤ Vz)
    (hVS : Variance.pvar t (Fluct.S B t) ≤ VS) :
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (Real.log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t))|
      ≤ Vz + √(Vz * VS) := by
  have h := mean_offset_le B hd hB htr t
  have h0 : 0 ≤ ∫ U, (Walk.Z B t U - 1) ^ 2 ∂(Walk.P t) := integral_nonneg fun _ => sq_nonneg _
  have hs : √((∫ U, (Walk.Z B t U - 1) ^ 2 ∂(Walk.P t)) * Variance.pvar t (Fluct.S B t))
      ≤ √(Vz * VS) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul hVz hVS (by
      -- `pvar ≥ 0`
      have hSc := continuous_S B hB hd t
      have hpv : 0 ≤ Variance.pvar t (Fluct.S B t) := by
        have := cs_sq (μ := Walk.P t) (fun _ => (1 : ℝ)) (Fluct.S B t) (integrable_const _)
          (Walk.integrable_of_continuous_path (hSc.pow 2)) (by simpa using Walk.integrable_of_continuous_path hSc)
        simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul] at this
        unfold Variance.pvar; linarith
      exact hpv) (h0.trans hVz)
  linarith

end walk

end Od

#print axioms Od.mean_identity
#print axioms Od.mean_offset_le
#print axioms Od.mean_offset_le'
