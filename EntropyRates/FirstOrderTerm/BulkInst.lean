import EntropyRates.FirstOrderTerm.Bulk
import ExactEntropy.Tools.PowerSumBounds
import EntropyRates.FirstOrderTerm.Theta
import EntropyRates.FirstOrderTerm.Brackets
import EntropyRates.FirstOrderTerm.Drift
import EntropyRates.FirstOrderTerm.BulkInstScalar
import RqcLean.Spectral.PowerSums

/-!
# Rate note 3, Corollary 6.2: the two bulk brackets (l. 296–318)

`d = k + 3`, `τ = tau3 B t`, `q = |p₃|/p₂`:
* `bulk_beta`: `Σ_{m≥3} W_m|ζ_m^tβ_m − z_mβ_m^B| ≤ (τq/d²)(2.45 + 11.46 log d) + 8.426ε²`;
* `bulk_gamma`: `Σ_{m≥3} W_m|ζ_m^tγ_m − z_mγ_m^B| ≤ (τq/d²)(0.508 + 2.354 log d + 0.508τ) + 1.692ε²`.

Proof: `bulk_comparison` with `ι = Fin 3` (β: `c = (P₂ρ₂, 1_{m≥4}P₁₁ρ₁₁, −2ρ₁)`, `c₀ = 1`, `Θ = (Θ₂, Θ₁₁, θ_B)`) resp.
`ι = Unit` (γ: `c = ρ₁`, `c₀ = −1`), the ratio lemmas `theta2_sharp`, `theta11_sharp`, `Covariance.P3_theta`
(`θ^t = e^{t log θ}`), `drift`, `betaB_three`/`betaB_bound` resp. `gammaB_bound` for `b(m)`, and the scalar evaluation
of `Q₁, Q₂, E₁, E₂, E₄` at the worst case (`d = 16`, `ξ = 1/8`, `ε = 1/33`; sups `P₂ ≤ 17/32`, `P₁₁ ≤ 1/2`):
`formal_checks/assemble3_lean.py` (`K_A = 5.428`, `K_ν = 6.9994ε²`, `K_Θ = 3.7224`, `C₁ = 5.9264`; β: `2.4496`,
`11.4546`, `8.4257`; γ: `0.508`, `2.3533`, `0.508`, `1.6919`). **Deviation:** the note's `8.43` and `1.70` are replaced
by `8.426` and `1.692` so that Propositions 8.1–8.2 add up with the stated totals (the note adds the unrounded values).

Implementation (pure-real helpers in `FirstOrderTerm/BulkInstScalar.lean`): `b(m)` is `bBetaInst` (`0.917` at `m = 3`, else `0.571τ²/d² + 5.93/m²`) resp. `bGammaInst`; the maxima used are
`K_A = 5.428`, `K_ν = 6.9995ε²`, `K_B = 3.638ε²`, `K_Θ = 3.7224` (β, `bi_Kbeta`) and `1.336`, `1.3827ε²`, `0.0107ε²`,
`4/3` (γ); `ν_* = 3.175ε²`, `A_* = 2.173`, `B_* = 2.9ε²` (β) resp. `1.037ε²`, `1.002`, `0.008ε²` (γ). The sums:
`Σ_{m≥4} 1/m² ≤ 0.28402` (`bi_inv_sq`), `L_λ ≤ 0.03396` for `λ ≥ 0.96776` (`bi_L_le`), `log d/d ≤ 0.1732868`
(`bi_logd_div`), `e^{1/8} ≤ 1.13315`; with `η̄ ≤ ε + 2.1ε²` the `ε²`-parts are `E₁ ≤ 0.83771ε²`, `E₂ + E₄ ≤ 7.5882ε²`
(β, total `8.42591`) and `E₁ ≤ 0.2442ε²`, `E₂ + E₄ ≤ 1.4449ε²` (γ); the `q`-parts `(τq/d²)(2.4435 + 11.4583 log d)` and
`(τq/d²)(0.508 + 2.3534 log d + 0.508τ)`.
-/

open Real Finset

noncomputable section

namespace FirstOrderTerm

section process

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ) (hB : IsUnit B.det)
  (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ)) (hd : 16 ≤ k + 3)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
  (t : ℕ) (ht : 1 ≤ t) (hτd : Coefficient.tau3 B t ≤ ((k + 3 : ℕ) : ℝ) / 8)

include hd hp2 ht hτd in
private theorem bi_facts :
    0 < Coefficient.tau3 B t ∧ 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B)
      ∧ 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) ∧ 0 ≤ Coefficient.qq (Setting.stepC B)
      ∧ Coefficient.qq (Setting.stepC B) ≤ Rqc.PowerSums.ε (Setting.stepC B)
      ∧ Rqc.PowerSums.κ (k + 3) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 128
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / 128
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ≤ 1 / 8
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2 * Real.log ((k + 3 : ℕ) : ℝ) ≤ 1 / 8 * 0.1732868
      ∧ 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) := by
  set c := Setting.stepC B with hc
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) c := Rqc.PowerSums.κ_pos (by omega) c hp2
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτ0 : 0 < Coefficient.tau3 B t := by
    show 0 < Rqc.PowerSums.κ (k + 3) c * t
    exact mul_pos hκ0 (by linarith only [htR])
  have hdR : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by linarith only [hdR]
  have hξ : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hd0]; linarith only [hτd]
  have hξ0 : 0 ≤ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) := by positivity
  have h2 : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2
      = Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) := by ring
  have h3 : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / 128 := by
    rw [div_le_iff₀ hd0]
    calc Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ≤ 1 / 8 := hξ
      _ ≤ 1 / 128 * ((k + 3 : ℕ) : ℝ) := by linarith only [hdR]
  have hlog0 : 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) := Real.log_nonneg (by linarith only [hdR])
  have h4 : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2 * Real.log ((k + 3 : ℕ) : ℝ)
      = Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) * (Real.log ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) := by
    ring
  have hL := bi_logd_div hdR
  have hL0 : 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) := by positivity
  refine ⟨hτ0, hκ0, Rqc.PowerSums.eps_nonneg c, div_nonneg (abs_nonneg _) hp2.le,
    (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le c), PowerSums.κ_le_eps hd c,
    h2 ▸ h3, h3, hξ, ?_, hlog0⟩
  rw [h4]
  exact mul_le_mul hξ hL hL0 (by norm_num)

include hB htr hd hε hp2 ht hτd

omit hB in
theorem bulk_gamma :
    ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
        * |OneStep.zeta B m ^ t * gammaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * gammaB (k + 3) (Coefficient.tau3 B t) m|
      ≤ Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2
          * (0.508 + 2.354 * Real.log ((k + 3 : ℕ) : ℝ) + 0.508 * Coefficient.tau3 B t)
        + 1.692 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
  obtain ⟨hτ0, hκ0, hε0, hq0, hqε, hκε, ht2, ht2', hξ8, htl, hlog0⟩ :=
    bi_facts B hd hp2 t ht hτd
  set c := Setting.stepC B with hc
  set τ := Coefficient.tau3 B t with hτdef
  set ε := Rqc.PowerSums.ε c with hεdef
  set q := Coefficient.qq c with hqdef
  set D : ℝ := ((k + 3 : ℕ) : ℝ) with hDdef
  obtain ⟨hc0, hcle⟩ := cE_le hd c hε
  obtain ⟨hη0, hηle, hη1⟩ := etab_le hd c hε hp2
  have he2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith only [hε, hε0]
  have hθ : ∀ m ∈ Icc 3 (k + 3), 0 < Covariance.thetaP B m ∧
      |(t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)|
        ≤ xm (k + 3) τ m * (1.037 * ε ^ 2) + τ / D ^ 2 * (1.002 * q + 0.008 * ε ^ 2) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hP, hz, hb⟩ := Covariance.P3_theta B htr hd hε hp2 t m hm1 hm2
    refine ⟨div_pos hP hz, ?_⟩
    have e : (t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)
        = t * Real.log (Covariance.Psi B m / OneStep.zeta B m) + τ / D ^ 2 := by
      simp only [Covariance.thetaP]; ring
    rw [e]
    exact hb
  have hl2 : 0 < 1 - etab (k + 3) c - 1.037 * ε ^ 2 := by linarith only [hη1, he2]
  have hsmall : exp (τ / D ^ 2 * (1.002 * q + 0.008 * ε ^ 2)) ≤ 1.001 := by
    apply bi_exp_small (by positivity)
    have : 1.002 * q + 0.008 * ε ^ 2 ≤ 0.0304 := by linarith only [hqε, hε, he2]
    linarith only [mul_le_mul ht2 this (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 128)]
  have hrho : ∀ m ∈ Icc 3 (k + 3), 0 ≤ rho1 m ∧ rho1 m ≤ 4 / 3 := by
    intro m hm
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    unfold rho1
    have h2 : 0 < (m : ℝ) * ((m : ℝ) - 2) := by nlinarith only [hmR]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ h2]
    nlinarith only [mul_nonneg (sub_nonneg.2 hmR) (show (0 : ℝ) ≤ (m : ℝ) + 1 by linarith only [hmR])]
  have hθB0 : 0 ≤ Covariance.thetaB (k + 3) τ := (exp_pos _).le
  have hθB1 : Covariance.thetaB (k + 3) τ ≤ 1 := by
    unfold Covariance.thetaB; rw [exp_le_one_iff]
    have : 0 ≤ τ / D ^ 2 := by positivity
    rw [neg_div]; linarith only [this]
  have H := bulk_comparison (d := k + 3) hd hτ0 hτd hq0 (qsv := qs c) (le_of_eq (abs_qs c)) hc0
    (ηb := etab (k + 3) c) rfl hη1 (fun m => OneStep.zeta B m ^ t)
    (fun m hm => drift B htr hd hε hp2 t m (by have := (Finset.mem_Icc.mp hm).1; omega)
      (Finset.mem_Icc.mp hm).2)
    (ι := Unit) (fun _ m => rho1 m) (fun _ => -1)
    (fun _ m => Covariance.thetaB (k + 3) τ * exp ((t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)))
    (fun _ => Covariance.thetaB (k + 3) τ) (fun _ => 1.037 * ε ^ 2) (fun _ => 1.002)
    (fun _ => 0.008 * ε ^ 2)
    (fun _ m => (t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)) (fun _ => hθB0)
    (fun _ _ _ => rfl) (fun _ m hm => (hθ m hm).2) (νs := 1.037 * ε ^ 2) (As := 1.002)
    (Bs := 0.008 * ε ^ 2) (fun _ => ⟨by positivity, le_rfl⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
    (fun _ => ⟨by positivity, le_rfl⟩) hsmall hl2 (bGammaInst (k + 3) τ) ?hb
    (KA := 4 / 3 * 1.002) (Kν := 1.3827 * ε ^ 2) (KB := 0.0107 * ε ^ 2) (KΘ := 4 / 3) ?hKA ?hKν ?hKB ?hKΘ
  case hb =>
    intro m hm
    obtain ⟨hm1, -⟩ := Finset.mem_Icc.mp hm
    have h := gammaB_bound (k + 3) τ hτ0.le m hm1
    simp only [Finset.univ_unique, Finset.sum_singleton, gammaB, bGammaInst] at h ⊢
    rw [← sub_eq_add_neg]
    exact h
  case hKA =>
    intro m hm
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [abs_of_nonneg (hrho m hm).1]
    have := mul_le_mul (hrho m hm).2 hθB1 hθB0 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 1.002)
    linarith only [h2]
  case hKν =>
    intro m hm
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [abs_of_nonneg (hrho m hm).1]
    have := mul_le_mul (hrho m hm).2 hθB1 hθB0 (by norm_num)
    have he : 0 ≤ ε ^ 2 := sq_nonneg ε
    have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1.037 * ε ^ 2)
    linarith only [h2, he]
  case hKB =>
    intro m hm
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [abs_of_nonneg (hrho m hm).1]
    have := mul_le_mul (hrho m hm).2 hθB1 hθB0 (by norm_num)
    have he : 0 ≤ ε ^ 2 := sq_nonneg ε
    have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 0.008 * ε ^ 2)
    linarith only [h2, he]
  case hKΘ =>
    intro m hm
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [abs_of_nonneg (hrho m hm).1]
    have := mul_le_mul (hrho m hm).2 hθB1 hθB0 (by norm_num)
    linarith only [this]
  -- the left sides agree
  have hL : ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
        * |OneStep.zeta B m ^ t * gammaP B t m - Covariance.zB (k + 3) τ m * gammaB (k + 3) τ m|
      = ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
        * |OneStep.zeta B m ^ t * (∑ _i : Unit, rho1 m * (Covariance.thetaB (k + 3) τ
              * exp ((t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2))) + -1)
            - Covariance.zB (k + 3) τ m * (∑ _i : Unit, rho1 m * Covariance.thetaB (k + 3) τ + -1)| := by
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hp := bi_pow_eq (hθ m hm).1 t (-τ / D ^ 2)
    unfold gammaP gammaB
    rw [hp]
    simp only [Covariance.thetaB, sub_eq_add_neg]
    rfl
  rw [hL]
  refine H.trans ?_
  -- evaluate
  have hSb := bi_Sb_gamma hd hτ0
  have hE1 := bi_E1_gamma hd hτ0 hτd (l := 1 - etab (k + 3) c) (cc := cE (k + 3) c)
    (ηb := etab (k + 3) c) (by linarith only [hη1]) (by linarith only [hη0]) hc0
  have hN1 := bi_num_E1_gamma hε0 hε hc0 hcle hη0 hηle (by positivity) hξ8 (by positivity) ht2'
  have hN2 := bi_num_E24_gamma hε0 hε hq0 hqε hη0 hηle ht2 htl
  have hP : 0 ≤ q * (τ / D ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hSb hP
  have h2 : 0 ≤ q * (τ / D ^ 2) * Real.log D := by positivity
  have e1 : q * (1.016 * (τ / D ^ 2) * ∑ m ∈ Icc 3 (k + 3), ((m : ℝ) - 1) * Covariance.zB (k + 3) τ m
        * bGammaInst (k + 3) τ m + 1.001 * (4 / 3 * 1.002) * (τ / D ^ 2) * Real.log D)
      = 1.016 * (q * (τ / D ^ 2) * ∑ m ∈ Icc 3 (k + 3), ((m : ℝ) - 1) * Covariance.zB (k + 3) τ m
        * bGammaInst (k + 3) τ m) + 1.001 * (4 / 3 * 1.002) * (q * (τ / D ^ 2) * Real.log D) := by ring
  have e2 : τ * q / D ^ 2 * (0.508 + 2.354 * Real.log D + 0.508 * τ)
      = 0.508 * (q * (τ / D ^ 2)) + 2.354 * (q * (τ / D ^ 2) * Real.log D)
        + 0.508 * (q * (τ / D ^ 2) * τ) := by ring
  rw [e1, e2]
  have e3 : q * (τ / D ^ 2) * (Real.log D + 1 / 2 + τ / 2)
      = q * (τ / D ^ 2) * Real.log D + 1 / 2 * (q * (τ / D ^ 2)) + 1 / 2 * (q * (τ / D ^ 2) * τ) := by
    ring
  rw [e3] at h1
  linarith only [hκ0, hκε, hE1, hN1, hN2, h1, h2]

omit hB in
theorem bulk_beta :
    ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
        * |OneStep.zeta B m ^ t * betaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * betaB (k + 3) (Coefficient.tau3 B t) m|
      ≤ Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2
          * (2.45 + 11.46 * Real.log ((k + 3 : ℕ) : ℝ))
        + 8.426 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
  obtain ⟨hτ0, hκ0, hε0, hq0, hqε, hκε, ht2, ht2', hξ8, htl, hlog0⟩ :=
    bi_facts B hd hp2 t ht hτd
  set c := Setting.stepC B with hc
  set τ := Coefficient.tau3 B t with hτdef
  set ε := Rqc.PowerSums.ε c with hεdef
  set q := Coefficient.qq c with hqdef
  set κ := Rqc.PowerSums.κ (k + 3) c with hκdef
  set D : ℝ := ((k + 3 : ℕ) : ℝ) with hDdef
  obtain ⟨hc0, hcle⟩ := cE_le hd c hε
  obtain ⟨hη0, hηle, hη1⟩ := etab_le hd c hε hp2
  have he2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith only [hε, hε0]
  -- the three ratio lemmas
  have hθ2 : ∀ m ∈ Icc 3 (k + 3), 0 < theta2P B m ∧
      |(t : ℝ) * Real.log (theta2P B m) - τ * ((D - 3) / D ^ 2)|
        ≤ xm (k + 3) τ m * (3.163 * ε ^ 2) + τ / D ^ 2 * (2.137 * q + 2.021 * κ) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hP, hz, hb⟩ := theta2_sharp B htr hd hε hp2 t m hm1 hm2
    refine ⟨div_pos hP hz, ?_⟩
    have e : (t : ℝ) * Real.log (theta2P B m) - τ * ((D - 3) / D ^ 2)
        = t * Real.log (Coefficient.Psi2 B m / OneStep.zeta B m) - τ * (D - 3) / D ^ 2 := by
      simp only [theta2P]; ring
    rw [e]
    exact hb
  have hθ11 : ∀ m ∈ Icc 4 (k + 3), 0 < theta11P B m ∧
      |(t : ℝ) * Real.log (theta11P B m) - -(τ * ((D + 3) / D ^ 2))|
        ≤ xm (k + 3) τ m * (3.175 * ε ^ 2) + τ / D ^ 2 * (2.173 * q + 2.86 * κ) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hP, hz, hb⟩ := theta11_sharp B htr hd hε hp2 t m hm1 hm2
    refine ⟨div_pos hP hz, ?_⟩
    have e : (t : ℝ) * Real.log (theta11P B m) - -(τ * ((D + 3) / D ^ 2))
        = t * Real.log (Coefficient.Psi11 B m / OneStep.zeta B m) + τ * (D + 3) / D ^ 2 := by
      simp only [theta11P]; ring
    rw [e]
    exact hb
  have hθ1 : ∀ m ∈ Icc 3 (k + 3), 0 < Covariance.thetaP B m ∧
      |(t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)|
        ≤ xm (k + 3) τ m * (1.037 * ε ^ 2) + τ / D ^ 2 * (1.002 * q + 0.008 * ε ^ 2) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hP, hz, hb⟩ := Covariance.P3_theta B htr hd hε hp2 t m hm1 hm2
    refine ⟨div_pos hP hz, ?_⟩
    have e : (t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)
        = t * Real.log (Covariance.Psi B m / OneStep.zeta B m) + τ / D ^ 2 := by
      simp only [Covariance.thetaP]; ring
    rw [e]
    exact hb
  have hl2 : 0 < 1 - etab (k + 3) c - 3.175 * ε ^ 2 := by linarith only [hη1, he2]
  have hsmall : exp (τ / D ^ 2 * (2.173 * q + 2.9 * ε ^ 2)) ≤ 1.001 := by
    apply bi_exp_small (by positivity)
    have : 2.173 * q + 2.9 * ε ^ 2 ≤ 0.07 := by linarith only [hqε, hε, he2]
    linarith only [mul_le_mul ht2 this (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 128)]
  have H := bulk_comparison (d := k + 3) hd hτ0 hτd hq0 (qsv := qs c) (le_of_eq (abs_qs c)) hc0
    (ηb := etab (k + 3) c) rfl hη1 (fun m => OneStep.zeta B m ^ t)
    (fun m hm => drift B htr hd hε hp2 t m (by have := (Finset.mem_Icc.mp hm).1; omega)
      (Finset.mem_Icc.mp hm).2)
    (ι := Fin 3)
    (fun i m => ![P2 D * rho2 m, if 4 ≤ m then P11 D * rho11 m else 0, -2 * rho1 m] i)
    (fun _ => 1)
    (fun i m => ![Coefficient.Theta2B (k + 3) τ, Coefficient.Theta11B (k + 3) τ, Covariance.thetaB (k + 3) τ] i
      * exp (![(t : ℝ) * Real.log (theta2P B m) - τ * ((D - 3) / D ^ 2),
          if 4 ≤ m then (t : ℝ) * Real.log (theta11P B m) - -(τ * ((D + 3) / D ^ 2)) else 0,
          (t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)] i))
    ![Coefficient.Theta2B (k + 3) τ, Coefficient.Theta11B (k + 3) τ, Covariance.thetaB (k + 3) τ]
    ![3.163 * ε ^ 2, 3.175 * ε ^ 2, 1.037 * ε ^ 2] ![2.137, 2.173, 1.002]
    ![2.021 * κ, 2.86 * κ, 0.008 * ε ^ 2]
    (fun i m => ![(t : ℝ) * Real.log (theta2P B m) - τ * ((D - 3) / D ^ 2),
          if 4 ≤ m then (t : ℝ) * Real.log (theta11P B m) - -(τ * ((D + 3) / D ^ 2)) else 0,
          (t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2)] i)
    ?hΘ (fun _ _ _ => rfl) ?hεν (νs := 3.175 * ε ^ 2) (As := 2.173) (Bs := 2.9 * ε ^ 2)
    ?hnu ?hA ?hBc hsmall hl2 (bBetaInst (k + 3) τ) ?hb
    (KA := 5.428) (Kν := 6.9995 * ε ^ 2) (KB := 3.638 * ε ^ 2) (KΘ := 3.7224) ?hKA ?hKν ?hKB ?hKΘ
  case hΘ =>
    intro i; fin_cases i <;> exact (exp_pos _).le
  case hεν =>
    intro i m hm
    fin_cases i
    · exact (hθ2 m hm).2
    · show |(if 4 ≤ m then (t : ℝ) * Real.log (theta11P B m) - -(τ * ((D + 3) / D ^ 2)) else 0)|
        ≤ xm (k + 3) τ m * (3.175 * ε ^ 2) + τ / D ^ 2 * (2.173 * q + 2.86 * κ)
      split_ifs with h4
      · exact (hθ11 m (Finset.mem_Icc.mpr ⟨h4, (Finset.mem_Icc.mp hm).2⟩)).2
      · rw [abs_zero]
        have := (Finset.mem_Icc.mp hm).1
        have hx : 0 ≤ xm (k + 3) τ m := by
          unfold xm
          have : (3 : ℝ) ≤ m := by exact_mod_cast this
          have : 0 ≤ (m : ℝ) - 1 := by linarith only [this]
          positivity
        positivity
    · exact (hθ1 m hm).2
  case hnu =>
    intro i; fin_cases i <;> refine ⟨?_, ?_⟩ <;> (try simp) <;> nlinarith only [sq_nonneg ε]
  case hA =>
    intro i; fin_cases i <;> refine ⟨?_, ?_⟩ <;> (try simp) <;> norm_num
  case hBc =>
    intro i; fin_cases i <;> refine ⟨?_, ?_⟩ <;> (try simp) <;>
      nlinarith only [hκ0, hκε, sq_nonneg ε]
  case hb =>
    intro m hm
    obtain ⟨hm1, -⟩ := Finset.mem_Icc.mp hm
    rw [Fin.sum_univ_three]
    show |P2 D * rho2 m * Coefficient.Theta2B (k + 3) τ
        + (if 4 ≤ m then P11 D * rho11 m else 0) * Coefficient.Theta11B (k + 3) τ
        + -2 * rho1 m * Covariance.thetaB (k + 3) τ + 1| ≤ bBetaInst (k + 3) τ m
    have e : P2 D * rho2 m * Coefficient.Theta2B (k + 3) τ
        + (if 4 ≤ m then P11 D * rho11 m else 0) * Coefficient.Theta11B (k + 3) τ
        + -2 * rho1 m * Covariance.thetaB (k + 3) τ + 1 = betaB (k + 3) τ m := by
      unfold betaB; split_ifs <;> ring
    rw [e]
    rcases Nat.lt_or_ge m 4 with h4 | h4
    · have hm3 : m = 3 := by omega
      subst hm3
      obtain ⟨h1, h2⟩ := betaB_three (k + 3) τ hd hτ0.le hτd
      rw [show bBetaInst (k + 3) τ 3 = 0.917 by simp [bBetaInst], abs_le]
      constructor <;> linarith only [h1, h2]
    · have h := betaB_bound (k + 3) τ hd hτ0.le hτd m h4
      rw [show bBetaInst (k + 3) τ m = 0.571 * τ ^ 2 / ((k + 3 : ℕ) : ℝ) ^ 2 + 5.93 / (m : ℝ) ^ 2 by
        simp [bBetaInst, show m ≠ 3 by omega]]
      exact h
  case hKA =>
    intro m hm
    rw [Fin.sum_univ_three]
    exact bi_Kbeta hd hτ0.le hτd (Finset.mem_Icc.mp hm).1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  case hKν =>
    intro m hm
    rw [Fin.sum_univ_three]
    exact bi_Kbeta hd hτ0.le hτd (Finset.mem_Icc.mp hm).1 (w0 := 3.163 * ε ^ 2) (w1 := 3.175 * ε ^ 2)
      (w2 := 1.037 * ε ^ 2) (by positivity) (by positivity)
      (by positivity) (by linarith only [sq_nonneg ε]) (by linarith only [sq_nonneg ε])
  case hKB =>
    intro m hm
    rw [Fin.sum_univ_three]
    exact bi_Kbeta hd hτ0.le hτd (Finset.mem_Icc.mp hm).1 (w0 := 2.021 * κ) (w1 := 2.86 * κ)
      (w2 := 0.008 * ε ^ 2) (by positivity) (by positivity)
      (by positivity) (by linarith only [hκε, hκ0, sq_nonneg ε]) (by linarith only [hκε, hκ0, sq_nonneg ε])
  case hKΘ =>
    intro m hm
    rw [Fin.sum_univ_three]
    have h := bi_Kbeta hd hτ0.le hτd (Finset.mem_Icc.mp hm).1 (w0 := 1) (w1 := 1) (w2 := 1)
      (K := 3.7224) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [mul_one] at h
    exact h
  refine le_trans (le_of_eq ?_) (H.trans ?_)
  · apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    show _ = Covariance.Wm (k + 3) m * |OneStep.zeta B m ^ t * (P2 D * rho2 m * (Coefficient.Theta2B (k + 3) τ
          * exp ((t : ℝ) * Real.log (theta2P B m) - τ * ((D - 3) / D ^ 2)))
        + (if 4 ≤ m then P11 D * rho11 m else 0) * (Coefficient.Theta11B (k + 3) τ
          * exp (if 4 ≤ m then (t : ℝ) * Real.log (theta11P B m) - -(τ * ((D + 3) / D ^ 2)) else 0))
        + -2 * rho1 m * (Covariance.thetaB (k + 3) τ
          * exp ((t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2))) + 1)
      - Covariance.zB (k + 3) τ m * (P2 D * rho2 m * Coefficient.Theta2B (k + 3) τ
        + (if 4 ≤ m then P11 D * rho11 m else 0) * Coefficient.Theta11B (k + 3) τ
        + -2 * rho1 m * Covariance.thetaB (k + 3) τ + 1)|
    have eB : betaB (k + 3) τ m = P2 D * rho2 m * Coefficient.Theta2B (k + 3) τ
        + (if 4 ≤ m then P11 D * rho11 m else 0) * Coefficient.Theta11B (k + 3) τ
        + -2 * rho1 m * Covariance.thetaB (k + 3) τ + 1 := by
      unfold betaB; split_ifs <;> ring
    have eP : betaP B t m = P2 D * rho2 m * (Coefficient.Theta2B (k + 3) τ
          * exp ((t : ℝ) * Real.log (theta2P B m) - τ * ((D - 3) / D ^ 2)))
        + (if 4 ≤ m then P11 D * rho11 m else 0) * (Coefficient.Theta11B (k + 3) τ
          * exp (if 4 ≤ m then (t : ℝ) * Real.log (theta11P B m) - -(τ * ((D + 3) / D ^ 2)) else 0))
        + -2 * rho1 m * (Covariance.thetaB (k + 3) τ
          * exp ((t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2))) + 1 := by
      unfold betaP
      rw [bi_pow_eq' (hθ2 m hm).1 t (a := τ * ((D - 3) / D ^ 2)) (Θ := Coefficient.Theta2B (k + 3) τ) rfl,
        bi_pow_eq' (hθ1 m hm).1 t (a := -τ / D ^ 2) (Θ := Covariance.thetaB (k + 3) τ) rfl]
      split_ifs with h4
      · rw [bi_pow_eq' (hθ11 m (Finset.mem_Icc.mpr ⟨h4, hm2⟩)).1 t (a := -(τ * ((D + 3) / D ^ 2)))
          (Θ := Coefficient.Theta11B (k + 3) τ) rfl]
        ring
      · ring
    rw [eB, eP]
  · have hSb := bi_Sb_beta hd hτ0 hτd
    have hE1 := bi_E1_beta hd hτ0 hτd (l := 1 - etab (k + 3) c) (cc := cE (k + 3) c)
      (ηb := etab (k + 3) c) (by linarith only [hη1]) (by linarith only [hη0]) hc0
    have hN1 := bi_num_E1_beta hε0 hε hc0 hcle hη0 hηle (ξ := τ / D) (by positivity) hξ8
    have hN2 := bi_num_E24_beta hε0 hε hq0 hqε hη0 hηle (t2 := τ / D ^ 2) (LD := Real.log D) ht2 htl
    have hP : 0 ≤ q * (τ / D ^ 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hSb hP
    have h2 : 0 ≤ q * (τ / D ^ 2) * Real.log D := by positivity
    have e1 : q * (1.016 * (τ / D ^ 2) * ∑ m ∈ Icc 3 (k + 3), ((m : ℝ) - 1) * Covariance.zB (k + 3) τ m
          * bBetaInst (k + 3) τ m + 1.001 * 5.428 * (τ / D ^ 2) * Real.log D)
        = 1.016 * (q * (τ / D ^ 2) * ∑ m ∈ Icc 3 (k + 3), ((m : ℝ) - 1) * Covariance.zB (k + 3) τ m
          * bBetaInst (k + 3) τ m) + 1.001 * 5.428 * (q * (τ / D ^ 2) * Real.log D) := by ring
    have e2 : τ * q / D ^ 2 * (2.45 + 11.46 * Real.log D)
        = 2.45 * (q * (τ / D ^ 2)) + 11.46 * (q * (τ / D ^ 2) * Real.log D) := by ring
    rw [e1, e2]
    have e3 : q * (τ / D ^ 2) * (2.405 + 5.93 * Real.log D)
        = 2.405 * (q * (τ / D ^ 2)) + 5.93 * (q * (τ / D ^ 2) * Real.log D) := by ring
    rw [e3] at h1
    linarith only [hκ0, hκε, hE1, hN1, hN2, hP, h1, h2]

end process
end FirstOrderTerm
