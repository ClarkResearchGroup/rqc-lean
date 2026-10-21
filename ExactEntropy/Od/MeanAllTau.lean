import ExactEntropy.Od.MeanId
import ExactEntropy.Main
import ExactEntropy.Fluct.VarZ
import ExactEntropy.EulerMaclaurinJ
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi

/-!
# o(d) upgrade: the mean for all `τ`, log-free

* `Od.mean_vs_D_gen_tilde`: `MeanVsD.mean_vs_D_gen` with the Euler–Maclaurin constant `K` replaced by `K̃`
  (`EulerMaclaurin.EDbound_tilde`, valid for all `τ > 0`).
* `Od.ED_all_tau`: `|E D̂ − D(τ)| ≤ (τ²+10τ+2)/(24d²) + (τ⁴/1440 + τ³/540)/d⁴ + 1.11ε + τε/d² + τε²/(10d)`.
* `Od.mean_all_tau`: combined with `Od.mean_offset_le'`, `Fluct.varZ_le` (via `Fluct.intZsq_le`) and a hypothesis
  `Var S ≤ VS`:
  `|E S − (log d − D(τ))| ≤ Vb + √(Vb · VS) + (same six terms)`.
-/

open MeasureTheory Real Matrix Setting

noncomputable section

namespace Od

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `MeanVsD.mean_vs_D_gen` with `K̃` in place of `K`. -/
theorem mean_vs_D_gen_tilde (H : Rqc.Spectral.HarishChandra d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (ηb : ℝ)
    (hηb : ∀ m, 2 ≤ m → m ≤ d →
      CChannel.ρmP d m (Setting.stepC B)
        + Rqc.PowerSums.κ d (Setting.stepC B) * (1 + CChannel.ρmP d m (Setting.stepC B)) ^ 2 ≤ ηb)
    (hηb1 : ηb < 1) :
    |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D (Rqc.PowerSums.κ d (Setting.stepC B) * t)|
      ≤ |EulerMaclaurin.δD (Rqc.PowerSums.κ d (Setting.stepC B) * t)| / (d : ℝ) ^ 2
        + EulerMaclaurin.Ktilde (Rqc.PowerSums.κ d (Setting.stepC B) * t) / (d : ℝ) ^ 4
        + ηb / (1 - ηb)
        + Rqc.PowerSums.κ d (Setting.stepC B) * t * ((d : ℝ) - 1) * CChannel.ρ₁P d (Setting.stepC B)
            / (2 * (d : ℝ) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  set τ := Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * t with hτ
  have hκpos : 0 < Rqc.PowerSums.κ (k + 1) (Setting.stepC B) :=
    Rqc.PowerSums.κ_pos (by omega) _ hp2
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτpos : 0 < τ := by positivity
  have h1 := MeanVsD.comparison B H hB htr hd hε hp2 t ht ηb hηb hηb1
  rw [Brownian.ED_brownian (by omega)] at h1
  have h2 := EulerMaclaurin.EDbound_tilde τ hτpos (k + 1) (by omega)
  have hdpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h3 : |EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2|
      = |EulerMaclaurin.δD τ| / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2)]
  have htri : |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ|
      ≤ |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM τ (k + 1)|
        + |EulerMaclaurin.EDEM τ (k + 1) - EulerMaclaurin.D τ
            - EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2|
        + |EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2| := by
    have e : ∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ
        = (∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM τ (k + 1))
          + (EulerMaclaurin.EDEM τ (k + 1) - EulerMaclaurin.D τ
            - EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2)
          + EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  rw [h3] at htri
  linarith

/-- **Mean of `D̂`, all `τ`, log-free**: for `d ≥ 16`, `ε ≤ 1/33`, `p₂ > 0`, `t ≥ 1`, `τ = κ t`:
`|E D̂ − D(τ)| ≤ (τ²+10τ+2)/(24d²) + (τ⁴/1440 + τ³/540)/d⁴ + 1.11ε + τε/d² + τε²/(10d)`. -/
theorem ED_all_tau (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ|
      ≤ (τ ^ 2 + 10 * τ + 2) / (24 * (d : ℝ) ^ 2) + (τ ^ 4 / 1440 + τ ^ 3 / 540) / (d : ℝ) ^ 4
        + 1.11 * ε + τ * ε / (d : ℝ) ^ 2 + τ * ε ^ 2 / (10 * d) := by
  intro ε τ
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set c := stepC B with hc
  have hε0 : 0 ≤ ε := Rqc.PowerSums.eps_nonneg c
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d c := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hτ0 : 0 ≤ τ := mul_nonneg hκ0 (Nat.cast_nonneg t)
  set q := |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 with hq
  set cc := CleanFromExplicit.cPivot ε (Rqc.PowerSums.κ d c) (ε + ε ^ 2 / (1 - ε)) with hcc
  have hqε : q ≤ ε := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  have hρ0 : 0 ≤ ε + ε ^ 2 / (1 - ε) := add_nonneg hε0 (div_nonneg (sq_nonneg _) (by linarith))
  have hccle : cc ≤ 2.1 * ε ^ 2 :=
    CleanFromExplicit.cPivot_le _ _ _ hε0 hε hκ0 (Rqc.PowerSums.κ_le_eps hd c) hρ0 le_rfl
  have hcc0 : 0 ≤ cc := by
    rw [hcc]; unfold CleanFromExplicit.cPivot
    have : 0 ≤ ε ^ 2 / (1 - ε) := div_nonneg (sq_nonneg _) (by linarith)
    have : 0 ≤ Rqc.PowerSums.κ d c * (1 + (ε + ε ^ 2 / (1 - ε))) ^ 2 := by positivity
    linarith
  have he2 : ε ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hηb1 : q + cc < 1 := by nlinarith
  have hmain := mean_vs_D_gen_tilde B (Rqc.HC.harishChandra d) hB htr (by omega) hε hp2 t ht (q + cc)
    (fun m hm hmd => MeanVsD.ηb_le (by omega) c hε hp2 m hm hmd) hηb1
  rw [Main.Main_δD] at hmain
  have hsmall : q + cc ≤ 1 / 11 := by nlinarith
  have h3 := Main.Main_frac_le _ hsmall
  have h4 := CChannel.ρ₁P_term (d := d) (by omega) c hε hp2 hτ0
  have h5 := CleanFromExplicit.abs_deltaD_le τ hτ0
  have h6 := EulerMaclaurin.Ktilde_le τ hτ0
  have h7 : |CleanFromExplicit.deltaD τ| / (d : ℝ) ^ 2 ≤ (τ ^ 2 + 10 * τ + 2) / (24 * (d : ℝ) ^ 2) := by
    rw [show (τ ^ 2 + 10 * τ + 2) / (24 * (d : ℝ) ^ 2) = (τ ^ 2 + 10 * τ + 2) / 24 / (d : ℝ) ^ 2 by
      field_simp]
    exact div_le_div_of_nonneg_right h5 (by positivity)
  have h8 : EulerMaclaurin.Ktilde τ / (d : ℝ) ^ 4 ≤ (τ ^ 4 / 1440 + τ ^ 3 / 540) / (d : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right h6 (by positivity)
  have h9 : q + cc + 1.1 * (q + cc) ^ 2 ≤ 1.11 * ε := by
    have hs : q + cc ≤ ε + 2.1 * ε ^ 2 := by linarith
    have hs0 : 0 ≤ q + cc := by linarith
    have hsq : (q + cc) ^ 2 ≤ (ε + 2.1 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hs0 hs 2
    nlinarith [mul_nonneg hε0 (show (0:ℝ) ≤ 1 / 33 - ε by linarith),
      mul_nonneg (mul_nonneg hε0 hε0) (show (0:ℝ) ≤ 1 / 33 - ε by linarith),
      mul_nonneg (mul_nonneg hε0 (mul_nonneg hε0 hε0)) (show (0:ℝ) ≤ 1 / 33 - ε by linarith)]
  linarith

/-- **Mean entropy, all `τ`, log-free**, with the variance of `S` supplied as a hypothesis `Var S ≤ VS`:
`|E S − (log d − D(τ))| ≤ Vb + √(Vb·VS) + (τ²+10τ+2)/(24d²) + (τ⁴/1440+τ³/540)/d⁴ + 1.11ε + τε/d² + τε²/(10d)`,
`Vb = FluctSimple.Vb d τ`. -/
theorem mean_all_tau (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    {VS : ℝ} (hVS : Variance.pvar t (Fluct.S B t) ≤ VS) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (Real.log d - EulerMaclaurin.D τ)|
      ≤ FluctSimple.Vb d τ + √(FluctSimple.Vb d τ * VS)
        + ((τ ^ 2 + 10 * τ + 2) / (24 * (d : ℝ) ^ 2) + (τ ^ 4 / 1440 + τ ^ 3 / 540) / (d : ℝ) ^ 4
          + 1.11 * ε + τ * ε / (d : ℝ) ^ 2 + τ * ε ^ 2 / (10 * d)) := by
  intro ε τ
  have hd0 : 0 < d := by omega
  have hvar := Fluct.intZsq_le B (by omega) hB htr (hε.trans (by norm_num)) t
  have h1 := mean_offset_le' B hd0 hB htr t hvar hVS
  have h2 := ED_all_tau B hB htr hd hε hp2 t ht
  simp only at h2
  have htri := abs_sub (∫ U, Fluct.S B t U ∂(Walk.P t) - (Real.log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t)))
    (∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ)
  have heq : ∫ U, Fluct.S B t U ∂(Walk.P t) - (Real.log d - EulerMaclaurin.D τ)
      = (∫ U, Fluct.S B t U ∂(Walk.P t) - (Real.log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t)))
        - (∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ) := by ring
  rw [heq]
  linarith

end Od

#print axioms Od.mean_vs_D_gen_tilde
#print axioms Od.ED_all_tau
#print axioms Od.mean_all_tau
