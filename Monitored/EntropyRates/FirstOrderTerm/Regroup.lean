import EntropyRates.FirstOrderTerm.Defs
import RqcLean.Spectral.Master
import EntropyRates.Covariance.ExactCov
import RqcLean.Spectral.PowerSums

/-!
# The covariance against its Brownian value: the bulk regrouping

* `dCov = Cov(D̂,Z) − Cov_B` (`Covariance.covDZ`, `Covariance.covB`), for general `d`, `τ = κt`;
* for `d = k + 3`: `gammaP t m = ρ₁(θ^{(1)}_m)^t − 1` (`θ^{(1)}_m = Covariance.thetaP`), and `Vm_eq` (`V_m = ρ₁W_m`);
* **`regroup_cov`**: by `Covariance.covComp_split` with `Covariance.ΔIII`'s definition (`Ψ_m = ζ_mθ_m`, `ζ_m > 0` from
  `OneStep.rel_log`) and `ΔIV = −d²t(g₁ − κ(d−1)/(2d²))`.
-/

open MeasureTheory Finset Real

noncomputable section

namespace FirstOrderTerm

section general

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `ΔCov = Cov(D̂,Z) − Cov_B` -/
def dCov (t : ℕ) : ℝ := Covariance.covDZ B t - Covariance.covB d (Rqc.PowerSums.κ d (Setting.stepC B) * t)

end general

/-! ## Weight relations -/

theorem Vm_eq (d m : ℕ) (hm : 3 ≤ m) : Covariance.Vm d m = rho1 m * Covariance.Wm d m := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) - 2 ≠ 0 := (by linarith : (0 : ℝ) < (m : ℝ) - 2).ne'
  unfold Covariance.Vm rho1
  field_simp
  ring

/-! ## Process brackets and Lemma 5.1 -/

section process

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ)

/-- `γ_m = ρ₁(θ^{(1)}_m)^t − 1` -/
def gammaP (t m : ℕ) : ℝ := rho1 m * Covariance.thetaP B m ^ t - 1

/-- split off `m = 2` from `Icc 2 (k+3)` -/
private theorem rg_split2 (k : ℕ) (F : ℕ → ℝ) :
    ∑ m ∈ Icc 2 (k + 3), F m = F 2 + ∑ m ∈ Icc 3 (k + 3), F m := by
  rw [show Icc 2 (k + 3) = insert 2 (Icc 3 (k + 3)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]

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

end process

end FirstOrderTerm
