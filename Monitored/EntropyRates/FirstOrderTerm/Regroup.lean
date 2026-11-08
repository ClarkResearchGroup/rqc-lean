import EntropyRates.FirstOrderTerm.Defs
import RqcLean.Spectral.Master
import EntropyRates.Coefficient.BrownianComparison
import EntropyRates.Coefficient.BrownianClosedForms
import RqcLean.Spectral.PowerSums

/-!
# Rate note 3, §2 and §5: the comparison quantities and the bulk regrouping (eq. (regroup), `lem:regroup`, l. 126–224)

For general `d`, `τ = κt`:
* `dT0 = E D̂ − EDEM` (`ΔT₀`), `dCov = Cov(D̂,Z) − Cov_B` (`ΔCov`, `Covariance.covDZ`, `Covariance.covB`),
  `dZ2 = (T₂ − 2Cov − E D̂) − E_B[D̂ζ²]` (`ΔE[D̂ζ²] = ΔT₂ − 2ΔT₁ + ΔT₀`, since `T₁ = T₀ + Cov`);
* `regroup_T` (eq. (regroup)): `𝒯 − 𝒯_B = ΔT₀ + ΔE[D̂ζ²] − ΔCov` — **proved**.

For `d = k + 3` (the process brackets need `Covariance.thetaP`, `Coefficient.Psi2`, …):
* `theta2P = Ψ^{(2)}_m/ζ_m`, `theta11P = Ψ^{(11)}_m/ζ_m` (`θ^{(1)}_m = Covariance.thetaP`), and the brackets
  `betaP t m = P₂ρ₂(θ^{(2)}_m)^t + 1_{m≥4}P₁₁ρ₁₁(θ^{(11)}_m)^t − 2ρ₁(θ^{(1)}_m)^t + 1`, `gammaP t m = ρ₁(θ^{(1)}_m)^t − 1`;
* weight relations `w2_eq`, `w11_eq`, `Vm_eq` (`c^{(2)′}_m = −d³P₂ρ₂W_m`, `c^{(11)′}_m = −d³P₁₁ρ₁₁W_m`,
  `V_m = ρ₁W_m`) — scalar algebra;
* **`regroup_cov`**, **`regroup_dz2`** (Lemma 5.1). Proof: `Covariance.covComp_split` with `Covariance.ΔIII`'s definition
  (`Ψ_m = ζ_mθ_m`, `ζ_m > 0` from `OneStep.rel_log`) and `ΔIV = −d²t(g₁ − κ(d−1)/(2d²))`; `Coefficient.T2_split` with
  `GD2`, `GD11` rewritten by `w2_eq`, `w11_eq`, `Ψ^{(2)}_m = ζ_mθ^{(2)}_m` (`ζ_m ≠ 0` from
  `OneStep.rel_log`); `MeanChannel.gap` for `ΔT₀` (reindex `j = m − 1`, `Process_reindex`).
-/

open MeasureTheory Finset Real

noncomputable section

namespace FirstOrderTerm

section general

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `ΔT₀ = E D̂ − EDEM` -/
def dT0 (t : ℕ) : ℝ :=
  ∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM (Rqc.PowerSums.κ d (Setting.stepC B) * t) d

/-- `ΔCov = Cov(D̂,Z) − Cov_B` -/
def dCov (t : ℕ) : ℝ := Covariance.covDZ B t - Covariance.covB d (Rqc.PowerSums.κ d (Setting.stepC B) * t)

/-- `ΔE[D̂ζ²] = (T₂ − 2Cov − T₀) − E_B[D̂ζ²]` -/
def dZ2 (t : ℕ) : ℝ :=
  (Coefficient.T2 B t - 2 * Covariance.covDZ B t - ∫ U, Walk.Dhat B t U ∂(Walk.P t))
    - Coefficient.dz2B d (Rqc.PowerSums.κ d (Setting.stepC B) * t)

/-- eq. (regroup): `𝒯 − 𝒯_B = ΔT₀ + ΔE[D̂ζ²] − ΔCov` -/
theorem regroup_T (t : ℕ) :
    (Coefficient.T2 B t - 3 * Covariance.covDZ B t) - Coefficient.calTB d (Rqc.PowerSums.κ d (Setting.stepC B) * t)
      = dT0 B t + dZ2 B t - dCov B t := by
  unfold dT0 dZ2 dCov Coefficient.calTB Coefficient.dz2B; ring

end general

/-! ## Weight relations -/

theorem w2_eq (d m : ℕ) (hm : 3 ≤ m) (hmd : m ≤ d) :
    Coefficient.w2 d m = -((d : ℝ) ^ 3 * P2 d * rho2 m * Covariance.Wm d m) := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (d : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hm.trans hmd
    positivity
  have h1 : (m : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (m : ℝ) - 1).ne'
  unfold Coefficient.w2 Coefficient.nW2 P2 rho2 Covariance.Wm
  field_simp

theorem w11_eq (d m : ℕ) (hm : 4 ≤ m) (hmd : m ≤ d) :
    Coefficient.w11 d m = -((d : ℝ) ^ 3 * P11 d * rho11 m * Covariance.Wm d m) := by
  have h3 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (d : ℝ) ≠ 0 := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hm.trans hmd
    positivity
  have h1 : (m : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (m : ℝ) - 1).ne'
  unfold Coefficient.w11 Coefficient.nW11 P11 rho11 Covariance.Wm
  field_simp

theorem Vm_eq (d m : ℕ) (hm : 3 ≤ m) : Covariance.Vm d m = rho1 m * Covariance.Wm d m := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) - 2 ≠ 0 := (by linarith : (0 : ℝ) < (m : ℝ) - 2).ne'
  unfold Covariance.Vm rho1
  field_simp
  ring

/-! ## Process brackets and Lemma 5.1 -/

section process

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ)

/-- `θ^{(2)}_m = Ψ^{(2)}_m/ζ_m` -/
def theta2P (m : ℕ) : ℝ := Coefficient.Psi2 B m / OneStep.zeta B m

/-- `θ^{(11)}_m = Ψ^{(11)}_m/ζ_m` -/
def theta11P (m : ℕ) : ℝ := Coefficient.Psi11 B m / OneStep.zeta B m

/-- `β_m = P₂ρ₂(θ^{(2)}_m)^t + 1_{m≥4}P₁₁ρ₁₁(θ^{(11)}_m)^t − 2ρ₁(θ^{(1)}_m)^t + 1` -/
def betaP (t m : ℕ) : ℝ :=
  P2 ((k + 3 : ℕ) : ℝ) * rho2 m * theta2P B m ^ t
    + (if 4 ≤ m then P11 ((k + 3 : ℕ) : ℝ) * rho11 m * theta11P B m ^ t else 0)
    - 2 * rho1 m * Covariance.thetaP B m ^ t + 1

/-- `γ_m = ρ₁(θ^{(1)}_m)^t − 1` -/
def gammaP (t m : ℕ) : ℝ := rho1 m * Covariance.thetaP B m ^ t - 1

/-- reindex `Icc 1 (k+2)` to `Icc 2 (k+3)` (`j = m − 1`; copy of `Covariance.cc_reindex1`) -/
private theorem rg_reindex (k : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (k + 2), F j = ∑ m ∈ Icc 2 (k + 3), F (m - 1) := by
  rw [show Icc 2 (k + 3) = (Icc 1 (k + 2)).image (fun i => i + 1) by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega]
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  simp

/-- split off `m = 2` from `Icc 2 (k+3)` -/
private theorem rg_split2 (k : ℕ) (F : ℕ → ℝ) :
    ∑ m ∈ Icc 2 (k + 3), F m = F 2 + ∑ m ∈ Icc 3 (k + 3), F m := by
  rw [show Icc 2 (k + 3) = insert 2 (Icc 3 (k + 3)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]

/-- `ΔT₀` in `W`-form: `E D̂ − EDEM = t(g₁ − κ(d−1)/(2d²)) − Σ_{m=2}^d W_m(ζ_m^t − z_m)` -/
private theorem rg_dT0 (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ))
    (t : ℕ) :
    dT0 B t = t * (Covariance.g1 B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (((k + 3 : ℕ) : ℝ) - 1)
          / (2 * ((k + 3 : ℕ) : ℝ) ^ 2))
      - ∑ m ∈ Icc 2 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m) := by
  have hg := MeanChannel.gap (k := k + 2) B hB htr t (g₁ := Covariance.g1 B)
    (OneStep.g1_hasDerivAt (k := k + 2) B hB)
  rw [Brownian.ED_brownian (by omega)] at hg
  have hg' : ∫ U, Walk.Dhat B t U ∂(Walk.P t)
        - EulerMaclaurin.EDEM (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t) (k + 3)
      = t * (Covariance.g1 B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (((k + 3 : ℕ) : ℝ) - 1)
            / (2 * ((k + 3 : ℕ) : ℝ) ^ 2))
        - 1 / ((k + 3 : ℕ) : ℝ) * ∑ j ∈ Icc 1 (k + 2), (((k + 3 : ℕ) : ℝ) - j) / j
            * (OneStep.zeta B (j + 1) ^ t
              - Real.exp (-(Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * j / ((k + 3 : ℕ) : ℝ)))) :=
    hg
  unfold dT0
  rw [hg', rg_reindex k, mul_sum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [mem_Icc] at hm
  have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc, show m - 1 + 1 = m by omega]
  unfold Covariance.Wm Covariance.zB Coefficient.tau3
  rw [show -(Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * ((m : ℝ) - 1) / ((k + 3 : ℕ) : ℝ))
      = -(Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t) * ((m : ℝ) - 1) / ((k + 3 : ℕ) : ℝ) by ring]
  field_simp
  ring

/-- `ΔCov` in the form of `Covariance.covComp_split` divided by `d²` -/
private theorem rg_dCov (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ))
    (t : ℕ) :
    dCov B t = (Covariance.ΔI B t + Covariance.ΔII B t) / ((k + 3 : ℕ) : ℝ) ^ 2
      - t * (Covariance.g1 B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (((k + 3 : ℕ) : ℝ) - 1)
          / (2 * ((k + 3 : ℕ) : ℝ) ^ 2))
      + (∑ m ∈ Icc 2 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m)
        - ∑ m ∈ Icc 3 (k + 3), Covariance.Vm (k + 3) m
          * (Covariance.Psi B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m
              * Covariance.thetaB (k + 3) (Coefficient.tau3 B t))) := by
  have hs : ((k + 3 : ℕ) : ℝ) ^ 2 * (Covariance.covDZ B t
        - Covariance.covB (k + 3) (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t))
      = Covariance.ΔI B t + Covariance.ΔII B t + Covariance.ΔIII B t + Covariance.ΔIV B t :=
    Covariance.covComp_split B hB (by exact htr) t
  have h3 : Covariance.ΔIII B t = ((k + 3 : ℕ) : ℝ) ^ 2 *
      (∑ m ∈ Icc 2 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m)
        - ∑ m ∈ Icc 3 (k + 3), Covariance.Vm (k + 3) m
          * (Covariance.Psi B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m
              * Covariance.thetaB (k + 3) (Coefficient.tau3 B t))) := rfl
  have h4 : Covariance.ΔIV B t = -(((k + 3 : ℕ) : ℝ) ^ 2 * (t * Covariance.g1 B
      - Covariance.alphaB (k + 3) (Coefficient.tau3 B t) / 2)) := rfl
  have hD : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold dCov
  rw [h3, h4] at hs
  unfold Covariance.alphaB at hs
  generalize (∑ m ∈ Icc 2 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m)) = S1 at hs ⊢
  generalize (∑ m ∈ Icc 3 (k + 3), Covariance.Vm (k + 3) m
          * (Covariance.Psi B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m
              * Covariance.thetaB (k + 3) (Coefficient.tau3 B t))) = S2 at hs ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  rw [hs]
  field_simp
  ring

variable (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ)) (hd : 16 ≤ k + 3)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
include hB htr hd hε hp2

/-- **Lemma 5.1**, covariance: `ΔCov = (Δ_I + Δ_II)/d² − t(g₁ − κ(d−1)/(2d²)) + W₂(ζ₂^t − z₂)
− Σ_{m≥3} W_m(ζ_m^tγ_m − z_mγ_m^B)` -/
theorem regroup_cov (t : ℕ) :
    dCov B t = (Covariance.ΔI B t + Covariance.ΔII B t) / ((k + 3 : ℕ) : ℝ) ^ 2
      - t * (Covariance.g1 B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (((k + 3 : ℕ) : ℝ) - 1)
          / (2 * ((k + 3 : ℕ) : ℝ) ^ 2))
      + Covariance.Wm (k + 3) 2 * (OneStep.zeta B 2 ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) 2)
      - ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t * gammaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * gammaB (k + 3) (Coefficient.tau3 B t) m) := by
  rw [rg_dCov B hB htr t, rg_split2 k]
  have hsum : ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m)
        - ∑ m ∈ Icc 3 (k + 3), Covariance.Vm (k + 3) m
          * (Covariance.Psi B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m
              * Covariance.thetaB (k + 3) (Coefficient.tau3 B t))
      = -∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t * gammaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * gammaB (k + 3) (Coefficient.tau3 B t) m) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Icc] at hm
    have hz := (OneStep.rel_log B htr (by omega) m (by omega) hm.2 hε hp2).1
    have hΨ : Covariance.Psi B m ^ t = OneStep.zeta B m ^ t * Covariance.thetaP B m ^ t := by
      rw [← mul_pow, Covariance.thetaP, mul_div_cancel₀ _ hz.ne']
    rw [Vm_eq _ _ hm.1, hΨ]
    unfold gammaP gammaB
    ring
  linear_combination hsum

/-- **Lemma 5.1**, curvature term: `ΔE[D̂ζ²] = (G_A+G_B+G_C)/d³ − 2(Δ_I+Δ_II)/d² + t(g₁ − κ(d−1)/(2d²))
− W₂(ζ₂^t − z₂) − Σ_{m≥3} W_m(ζ_m^tβ_m − z_mβ_m^B)` -/
theorem regroup_dz2 (t : ℕ) :
    dZ2 B t = (Coefficient.GA B t + Coefficient.GB B t + Coefficient.GC B t) / ((k + 3 : ℕ) : ℝ) ^ 3
      - 2 * ((Covariance.ΔI B t + Covariance.ΔII B t) / ((k + 3 : ℕ) : ℝ) ^ 2)
      + t * (Covariance.g1 B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (((k + 3 : ℕ) : ℝ) - 1)
          / (2 * ((k + 3 : ℕ) : ℝ) ^ 2))
      - Covariance.Wm (k + 3) 2 * (OneStep.zeta B 2 ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) 2)
      - ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t * betaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * betaB (k + 3) (Coefficient.tau3 B t) m) := by
  have hzpos : ∀ m ∈ Icc 3 (k + 3), 0 < OneStep.zeta B m := fun m hm => by
    rw [mem_Icc] at hm
    exact (OneStep.rel_log B htr (by omega) m (by omega) hm.2 hε hp2).1
  -- `ΔE[D̂ζ²] = (T₂ − T₂^B) − 2ΔCov − ΔT₀`
  have hdz : dZ2 B t = (Coefficient.T2 B t - Coefficient.T2B (k + 3) (Coefficient.tau3 B t)) - 2 * dCov B t
      - dT0 B t := by
    unfold dZ2 dCov dT0 Coefficient.dz2B; ring
  have hT : Coefficient.T2 B t - Coefficient.T2B (k + 3) (Coefficient.tau3 B t)
      = (Coefficient.GA B t + Coefficient.GB B t + Coefficient.GC B t + Coefficient.GD2 B t + Coefficient.GD11 B t)
        / ((k + 3 : ℕ) : ℝ) ^ 3 := by
    rw [← Coefficient.T2_split B hB t]; field_simp
  have hc := regroup_cov B hB htr hd hε hp2 t
  have h0 := rg_dT0 B hB htr t
  rw [rg_split2 k] at h0
  -- group (D), `μ = (2)`
  have hGD2 : Coefficient.GD2 B t / ((k + 3 : ℕ) : ℝ) ^ 3
      = -∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m * (P2 ((k + 3 : ℕ) : ℝ) * rho2 m
          * (OneStep.zeta B m ^ t * theta2P B m ^ t
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * Coefficient.Theta2B (k + 3) (Coefficient.tau3 B t))) := by
    unfold Coefficient.GD2
    rw [sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hz := hzpos m hm
    rw [mem_Icc] at hm
    have hΨ : Coefficient.Psi2 B m ^ t = OneStep.zeta B m ^ t * theta2P B m ^ t := by
      rw [← mul_pow, theta2P, mul_div_cancel₀ _ hz.ne']
    rw [w2_eq _ _ hm.1 hm.2, hΨ]
    field_simp
  -- group (D), `μ = (1,1)`
  have hGD11 : Coefficient.GD11 B t / ((k + 3 : ℕ) : ℝ) ^ 3
      = -∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m * (if 4 ≤ m then P11 ((k + 3 : ℕ) : ℝ) * rho11 m
          * (OneStep.zeta B m ^ t * theta11P B m ^ t
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * Coefficient.Theta11B (k + 3) (Coefficient.tau3 B t))
          else 0) := by
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter,
      show (Icc 3 (k + 3)).filter (fun m => 4 ≤ m) = Icc 4 (k + 3) by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    unfold Coefficient.GD11
    rw [sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Icc] at hm
    have hz := hzpos m (mem_Icc.2 ⟨by omega, hm.2⟩)
    have hΨ : Coefficient.Psi11 B m ^ t = OneStep.zeta B m ^ t * theta11P B m ^ t := by
      rw [← mul_pow, theta11P, mul_div_cancel₀ _ hz.ne']
    rw [w11_eq _ _ hm.1 hm.2, hΨ]
    field_simp
  -- collect the bulk per `m`: `β_m = P₂ρ₂θ₂^t + 1_{m≥4}P₁₁ρ₁₁θ₁₁^t − 2γ_m − 1`
  have hsum : ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t * betaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * betaB (k + 3) (Coefficient.tau3 B t) m)
      = ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m * (P2 ((k + 3 : ℕ) : ℝ) * rho2 m
          * (OneStep.zeta B m ^ t * theta2P B m ^ t
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * Coefficient.Theta2B (k + 3) (Coefficient.tau3 B t)))
        + ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m * (if 4 ≤ m then P11 ((k + 3 : ℕ) : ℝ) * rho11 m
          * (OneStep.zeta B m ^ t * theta11P B m ^ t
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * Coefficient.Theta11B (k + 3) (Coefficient.tau3 B t))
          else 0)
        - 2 * ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t * gammaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * gammaB (k + 3) (Coefficient.tau3 B t) m)
        - ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
          * (OneStep.zeta B m ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) m) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    unfold betaP betaB gammaP gammaB
    split_ifs <;> ring
  rw [hdz, hT, hc, h0, hsum]
  linear_combination hGD2 + hGD11

end process

end FirstOrderTerm
