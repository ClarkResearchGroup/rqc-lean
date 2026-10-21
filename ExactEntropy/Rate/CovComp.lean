import ExactEntropy.Rate.CovB
import ExactEntropy.Rate.OneStep2
import ExactEntropy.MeanVsD.Process
import ExactEntropy.Fluct.Process
import RqcLean.Spectral.HarishChandra.Assembly
import ExactEntropy.Rate.CovCompT
import RqcLean.Analysis.EulerMaclaurin
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi

/-!
# Rate note §6: comparison of the covariances

`d² (Cov − Cov_B) = Δ_I + Δ_II + Δ_III + Δ_IV` (`covComp_split`, used by `Rate3.regroup_cov`)
with (note's 1-indexed `m`)
* `Δ_I  = c^{1′}₁(1)[ζ_{(2)}^t − e^α] + c^{1′}₂(1)[ζ_{(1,1)}^t − e^{−α′}]`,
* `Δ_II = n_{(2)}[t ζ_{(2)}^{t−1} Ψ₁′ − (3/2) α e^α] + n_{(1,1)}[t ζ_{(1,1)}^{t−1} Ψ₂′ + (τ/2d)(1+3/d) e^{−α′}]`,
* `Δ_III = d²[Σ_{m≥2} W_m(ζ_m^t − z_m) − Σ_{m≥3} V_m(Ψ_m^t − z_m θ_B)]`,
* `Δ_IV = −d²(t g₁ − α/2)`,
where `ζ_{(2)} = 1 + y`, `ζ_{(1,1)} = 1 − y′` (`Fluct.zeta2_stepMat`, `Fluct.zeta11_stepMat`),
`W_m = (d−m+1)/(d(m−1))`, `V_m = W_m(1 + 1/(m(m−2)))`, `z_m = e^{−τ(m−1)/d}`, `θ_B = e^{−τ/d²}`,
`θ_m = Ψ_m/ζ_m` (`thetaP`, used by `Rate3.Regroup`).

`abs_ΔI_le`: `|Δ_I|/d² ≤ 0.017 κ` (`(1+y)e^{−y} ≥ 1 − y²/2` via `Real.exp_bound`,
`(1−y′)e^{y′} ≥ 1 − y′²(1+y′)/2`, `0 ≤ H_{d+1} − 3/2, H_{d−1} − 2 ≤ 0.2152 d`); used by
`Rate3.Boundary`. `covComp_split` needs `tr A = d` (it uses `Walk.E_Dhat`).

The scalar lemmas (sums, exponential bounds) are in `Rate/CovCompT.lean`.
-/

open MeasureTheory Matrix Finset Real
open Rqc.Spherical (staircase shift)

noncomputable section

namespace Rate

/-! ## Brownian ingredients -/

/-- `α = τ(d−1)/d²` -/
def alphaB (d : ℕ) (τ : ℝ) : ℝ := τ * ((d : ℝ) - 1) / (d : ℝ) ^ 2

/-- `α′ = τ(d+1)/d²` -/
def alphaB' (d : ℕ) (τ : ℝ) : ℝ := τ * ((d : ℝ) + 1) / (d : ℝ) ^ 2

/-- `z_m = e^{−τ(m−1)/d}` (1-indexed `m`) -/
def zB (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ := Real.exp (-τ * ((m : ℝ) - 1) / d)

/-- `θ_B = e^{−τ/d²}` -/
def thetaB (d : ℕ) (τ : ℝ) : ℝ := Real.exp (-τ / (d : ℝ) ^ 2)

/-- `W_m = (d−m+1)/(d(m−1))` -/
def Wm (d : ℕ) (m : ℕ) : ℝ := ((d : ℝ) - m + 1) / ((d : ℝ) * ((m : ℝ) - 1))

/-- `V_m = W_m(1 + 1/(m(m−2)))` (so `−c^{1′}_m(1)/d² = V_m`, `m ≥ 3`) -/
def Vm (d : ℕ) (m : ℕ) : ℝ := Wm d m * (1 + 1 / ((m : ℝ) * ((m : ℝ) - 2)))

section process

variable {k : ℕ} (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)

/-- `τ = κ t` for the step matrix -/
abbrev tauB (t : ℕ) : ℝ := Rqc.PowerSums.κ (k + 2) (Setting.stepC B) * t

/-- `Δ_I` -/
def ΔI (t : ℕ) : ℝ :=
  n2 k * (Rqc.EulerMaclaurin.H (k + 3) - 3 / 2) * (Walk.zeta2 B ^ t - Real.exp (alphaB (k + 2) (tauB B t)))
    + n11 k * (Rqc.EulerMaclaurin.H (k + 1) - 2)
      * (Walk.zeta11 B ^ t - Real.exp (-alphaB' (k + 2) (tauB B t)))

/-- `Δ_II` -/
def ΔII (t : ℕ) : ℝ :=
  n2 k * (t * Walk.zeta2 B ^ (t - 1) * Psi1' B
      - 3 / 2 * alphaB (k + 2) (tauB B t) * Real.exp (alphaB (k + 2) (tauB B t)))
    + n11 k * (t * Walk.zeta11 B ^ (t - 1) * Psi2' B
      + tauB B t / (2 * ((k + 2 : ℕ) : ℝ)) * (1 + 3 / ((k + 2 : ℕ) : ℝ))
        * Real.exp (-alphaB' (k + 2) (tauB B t)))

/-- `Δ_III` -/
def ΔIII (t : ℕ) : ℝ :=
  ((k + 2 : ℕ) : ℝ) ^ 2 *
    (∑ m ∈ Icc 2 (k + 2), Wm (k + 2) m * (OneStep.zeta B m ^ t - zB (k + 2) (tauB B t) m)
      - ∑ m ∈ Icc 3 (k + 2), Vm (k + 2) m
          * (Psi B m ^ t - zB (k + 2) (tauB B t) m * thetaB (k + 2) (tauB B t)))

/-- `Δ_IV` -/
def ΔIV (t : ℕ) : ℝ := -(((k + 2 : ℕ) : ℝ) ^ 2 * (t * g1 B - alphaB (k + 2) (tauB B t) / 2))

/-- `θ_m = Ψ_m/ζ_m` -/
def thetaP (m : ℕ) : ℝ := Psi B m / OneStep.zeta B m

/-! ## The splitting -/

/-- reindex `Fin (k+1)` shifted by `2` to `Icc 2 (k+2)` -/
private theorem cc_reindex2 (k : ℕ) (F : ℕ → ℝ) :
    ∑ i : Fin (k + 1), F ((i : ℕ) + 2) = ∑ m ∈ Icc 2 (k + 2), F m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 2))]
  rw [show Icc 2 (k + 2) = (Finset.range (k + 1)).image (fun i => i + 2) by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega]
  rw [Finset.sum_image (fun a _ b _ h => by omega)]

/-- reindex `Icc 1 (k+1)` to `Icc 2 (k+2)` (`j = m − 1`) -/
private theorem cc_reindex1 (k : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (k + 1), F j = ∑ m ∈ Icc 2 (k + 2), F (m - 1) := by
  rw [show Icc 2 (k + 2) = (Icc 1 (k + 1)).image (fun i => i + 1) by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega]
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  simp

/-- `c^{1′}_m(1) = −d² V_m` for `3 ≤ m ≤ d` -/
private theorem cc_w1_eq (m : ℕ) (hm : m ∈ Icc 3 (k + 2)) :
    w1 (k + 2) m = -(((k + 2 : ℕ) : ℝ) ^ 2 * Vm (k + 2) m) := by
  rw [mem_Icc] at hm
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm.1
  have h0 : (m : ℝ) ≠ 0 := by positivity
  have h1 : (m : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (m : ℝ) - 1).ne'
  have h2 : (m : ℝ) - 2 ≠ 0 := (by linarith : (0 : ℝ) < (m : ℝ) - 2).ne'
  have hD : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold w1 Vm Wm
  field_simp
  ring

/-- `d²(Cov − Cov_B) = Δ_I + Δ_II + Δ_III + Δ_IV` (`exactCov` with `hasDerivAt_Psi1'`,
`hasDerivAt_Psi2'`; `Walk.E_Dhat` with `OneStep.g1_hasDerivAt`; `covB`; the `H_d` terms cancel).
Deviation: the hypothesis `tr A = d` is needed (for `Walk.E_Dhat`) and was added. -/
theorem covComp_split (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = (k + 2 : ℕ))
    (t : ℕ) :
    ((k + 2 : ℕ) : ℝ) ^ 2 * (covDZ B t - covB (k + 2) (tauB B t))
      = ΔI B t + ΔII B t + ΔIII B t + ΔIV B t := by
  have H := Rqc.HC.harishChandra (k + 2)
  have hEC := exactCov B H hB t (hasDerivAt_Psi1' (k := k + 1) B hB) (hasDerivAt_Psi2' B hB)
  have hED := Walk.E_Dhat (k := k + 1) B H hB htr t (OneStep.g1_hasDerivAt (k := k + 1) B hB)
  have hD0 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  set τ := tauB B t with hτ
  have ha : ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * Psi B m ^ t
      = -(((k + 2 : ℕ) : ℝ) ^ 2 * ∑ m ∈ Icc 3 (k + 2), Vm (k + 2) m * Psi B m ^ t) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun m hm => by rw [cc_w1_eq m hm]; ring
  have hb : ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * Real.exp (-τ * ((m : ℝ) - 1) / ((k + 2 : ℕ) : ℝ))
        * Real.exp (-τ / ((k + 2 : ℕ) : ℝ) ^ 2)
      = -(((k + 2 : ℕ) : ℝ) ^ 2 * ∑ m ∈ Icc 3 (k + 2),
          Vm (k + 2) m * (zB (k + 2) τ m * thetaB (k + 2) τ)) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun m hm => by rw [cc_w1_eq m hm]; unfold zB thetaB; ring
  have hc : 1 / (((k + 1 : ℕ) : ℝ) + 1) * ∑ i : Fin (k + 1),
        ((((k + 1 : ℕ) : ℝ) - i) / ((i : ℝ) + 1))
          * Rqc.Spectral.psi (shift (staircase (k + 1 + 1)) 1 i.succ) (Bᴴ * B) ^ t
      = ∑ m ∈ Icc 2 (k + 2), Wm (k + 2) m * OneStep.zeta B m ^ t := by
    rw [← cc_reindex2 k (fun m => Wm (k + 2) m * OneStep.zeta B m ^ t), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e := OneStep.psi_shift_one_eq_zeta B i.succ
    simp only [Setting.stepMat] at e
    rw [e, Fin.val_succ, show (i : ℕ) + 1 + 1 = (i : ℕ) + 2 from rfl]
    have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h1 : ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((i : ℕ) : ℝ) + 2 - 1 ≠ 0 := (by linarith : (0 : ℝ) < ((i : ℕ) : ℝ) + 2 - 1).ne'
    unfold Wm
    push_cast
    field_simp
    ring
  have hEDEM : EulerMaclaurin.EDEM τ (k + 2)
      = Rqc.EulerMaclaurin.H (k + 2) - 1 + alphaB (k + 2) τ / 2
        - ∑ m ∈ Icc 2 (k + 2), Wm (k + 2) m * zB (k + 2) τ m := by
    unfold EulerMaclaurin.EDEM alphaB
    rw [show k + 2 - 1 = k + 1 by omega,
      cc_reindex1 k (fun j => (((k + 2 : ℕ) : ℝ) - j) / j * Real.exp (-τ * j / ((k + 2 : ℕ) : ℝ))),
      mul_sum]
    have hs : ∑ m ∈ Icc 2 (k + 2), 1 / ((k + 2 : ℕ) : ℝ) *
          ((((k + 2 : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)
            * Real.exp (-τ * ((m - 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)))
        = ∑ m ∈ Icc 2 (k + 2), Wm (k + 2) m * zB (k + 2) τ m := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      have h1 : (m : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (m : ℝ) - 1).ne'
      unfold Wm zB
      field_simp
      ring
    rw [hs]
    ring
  have hcovB : ((k + 2 : ℕ) : ℝ) ^ 2 * covB (k + 2) τ
      = n2 k * (Rqc.EulerMaclaurin.H (k + 3) - 3 / 2) * Real.exp (alphaB (k + 2) τ)
        + n11 k * (Rqc.EulerMaclaurin.H (k + 1) - 2) * Real.exp (-alphaB' (k + 2) τ)
        - ((k + 2 : ℕ) : ℝ) ^ 2 * ∑ m ∈ Icc 3 (k + 2),
            Vm (k + 2) m * (zB (k + 2) τ m * thetaB (k + 2) τ)
        + n2 k * (3 / 2 * alphaB (k + 2) τ * Real.exp (alphaB (k + 2) τ))
        - n11 k * (τ / (2 * ((k + 2 : ℕ) : ℝ)) * (1 + 3 / ((k + 2 : ℕ) : ℝ))
            * Real.exp (-alphaB' (k + 2) τ))
        - ((k + 2 : ℕ) : ℝ) ^ 2 * EulerMaclaurin.EDEM τ (k + 2) := by
    simp only [covB]
    rw [hb, show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega,
      ← show alphaB (k + 2) τ = τ * (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) ^ 2 from rfl,
      ← show alphaB' (k + 2) τ = τ * (((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) ^ 2 from rfl]
    unfold n2 n11
    push_cast
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    ring
  rw [mul_sub, hEC, hcovB, hED, hc, hEDEM, ha,
    show Rqc.EulerMaclaurin.H (k + 1 + 1) = Rqc.EulerMaclaurin.H (k + 2) from rfl]
  unfold ΔI ΔII ΔIII ΔIV
  rw [mul_sub (((k + 2 : ℕ) : ℝ) ^ 2) _ _]
  simp only [mul_sub, sum_sub_distrib]
  have hg : (∫ U, (1 + CChannel.pm1u (Setting.stepC B) U)
      * Real.log (1 + CChannel.pm1u (Setting.stepC B) U) ∂Rqc.haarU) = g1 B := rfl
  rw [hg]
  ring

/-! ## Standing facts on the process -/

/-- `κ > 0`, `κ ≤ 1.004ε²`, `ε ≥ 0`, `0 ≤ q ≤ ε` -/
private theorem cc_basic (hd : 16 ≤ k + 2) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) :
    0 < Rqc.PowerSums.κ (k + 2) (Setting.stepC B) ∧
    Rqc.PowerSums.κ (k + 2) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 ∧
    0 ≤ Rqc.PowerSums.ε (Setting.stepC B) ∧
    0 ≤ |Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2 ∧
    |Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2
      ≤ Rqc.PowerSums.ε (Setting.stepC B) :=
  ⟨Rqc.PowerSums.κ_pos (by omega) _ hp2, Rqc.PowerSums.κ_le_eps hd _, norm_nonneg _,
    div_nonneg (abs_nonneg _) hp2.le, by rw [div_le_iff₀ hp2]; exact Rqc.PowerSums.abs_p3_le _⟩

/-- harmonic facts: `0 ≤ H_{d+1} − 3/2 ≤ 0.2152d`, `0 ≤ H_{d−1} − 2 ≤ 0.2152d`, `H_{d−1} − 1 ≤ 0.15d` -/
private theorem cc_H_facts (k : ℕ) (hk : 16 ≤ k + 2) :
    0 ≤ Rqc.EulerMaclaurin.H (k + 3) - 3 / 2 ∧
      Rqc.EulerMaclaurin.H (k + 3) - 3 / 2 ≤ 0.2152 * ((k + 2 : ℕ) : ℝ) ∧
    0 ≤ Rqc.EulerMaclaurin.H (k + 1) - 2 ∧
      Rqc.EulerMaclaurin.H (k + 1) - 2 ≤ 0.2152 * ((k + 2 : ℕ) : ℝ) ∧
    Rqc.EulerMaclaurin.H (k + 1) - 1 ≤ 0.15 * ((k + 2 : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := cc_H_bounds k (by omega)
  have e3 : Rqc.EulerMaclaurin.H (k + 3) = Rqc.EulerMaclaurin.H (k + 2) + 1 / ((k : ℝ) + 3) := by
    rw [show k + 3 = (k + 2) + 1 by omega, cc_H_succ (k + 2)]; push_cast; ring
  have e1 : Rqc.EulerMaclaurin.H (k + 2) = Rqc.EulerMaclaurin.H (k + 1) + 1 / ((k : ℝ) + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, cc_H_succ (k + 1)]; push_cast; ring
  have hk' : (14 : ℝ) ≤ k := by exact_mod_cast (by omega : 14 ≤ k)
  have i3 : 1 / ((k : ℝ) + 3) ≤ 1 / 17 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have i2 : 1 / ((k : ℝ) + 2) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have p3 : 0 ≤ 1 / ((k : ℝ) + 3) := by positivity
  have p2 : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
  push_cast
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The four bounds (standing hypotheses) -/

variable (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = (k + 2 : ℕ)) (hd : 16 ≤ k + 2)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
  (t : ℕ) (ht : 1 ≤ t) (hτd : tauB B t ≤ ((k + 2 : ℕ) : ℝ) / 8)
include hB htr hd hε hp2 ht hτd

/-- `|Δ_I|/d² ≤ 0.017 κ` (`(1+y)e^{−y} ≥ 1 − y²/2`, `(1−y′)e^{y′} ≥ 1 − y′²(1+y′)/2`,
`0 ≤ H_{d+1} − 3/2, H_{d−1} − 2 ≤ 0.2152 d`) -/
theorem abs_ΔI_le :
    |ΔI B t| ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * (0.017 * Rqc.PowerSums.κ (k + 2) (Setting.stepC B)) := by
  obtain ⟨hκ0, hκε, hε0, -, -⟩ := cc_basic B hd hp2
  obtain ⟨hA0, hA1, hB0, hB1, -⟩ := cc_H_facts k hd
  have hz2 : Walk.zeta2 B = 1 + Rqc.PowerSums.p (Setting.stepC B) 2
      / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1)) :=
    Fluct.zeta2_stepMat B (Rqc.HC.harishChandra _) (by omega) hB htr
  have hz11 : Walk.zeta11 B = 1 - Rqc.PowerSums.p (Setting.stepC B) 2
      / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) :=
    Fluct.zeta11_stepMat B (Rqc.HC.harishChandra _) (by omega) hB htr
  have hκp : Rqc.PowerSums.κ (k + 2) (Setting.stepC B) = ((k + 2 : ℕ) : ℝ)
      * Rqc.PowerSums.p (Setting.stepC B) 2 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1) := rfl
  have hn2 : n2 k = ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) / 2 := by
    unfold n2; push_cast; ring
  have hn11 : n11 k = ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 := by
    unfold n11; push_cast; ring
  have hD16 : (16 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hd
  have hτd' : Rqc.PowerSums.κ (k + 2) (Setting.stepC B) * t ≤ ((k + 2 : ℕ) : ℝ) / 8 := hτd
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold ΔI alphaB alphaB' tauB
  rw [hz2, hz11, hn2, hn11]
  generalize Rqc.EulerMaclaurin.H (k + 3) - 3 / 2 = A at *
  generalize Rqc.EulerMaclaurin.H (k + 1) - 2 = A' at *
  generalize Rqc.PowerSums.p (Setting.stepC B) 2 = p at *
  generalize Rqc.PowerSums.κ (k + 2) (Setting.stepC B) = κ at *
  generalize ((k + 2 : ℕ) : ℝ) = D at *
  have hD0 : 0 < D := by linarith
  have hD1 : D - 1 ≠ 0 := by linarith
  have hD2 : D ^ 2 - 1 ≠ 0 := by
    have h := pow_le_pow_left₀ (by norm_num) hD16 2
    exact (by linarith : (0 : ℝ) < D ^ 2 - 1).ne'
  have hy : p / (D * (D + 1)) = κ * (D - 1) / D ^ 2 := by
    rw [hκp]; field_simp; ring
  have hy' : p / (D * (D - 1)) = κ * (D + 1) / D ^ 2 := by
    rw [hκp]; field_simp; ring
  rw [hy, hy']
  set y := κ * (D - 1) / D ^ 2 with hydef
  set y' := κ * (D + 1) / D ^ 2 with hy'def
  have ea : κ * t * (D - 1) / D ^ 2 = t * y := by rw [hydef]; ring
  have ea' : κ * t * (D + 1) / D ^ 2 = t * y' := by rw [hy'def]; ring
  rw [ea, ea']
  have hε2 : Rqc.PowerSums.ε (Setting.stepC B) ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hκs : κ ≤ 1 / 1000 := by linarith
  have hr1 : (D - 1) / D ≤ 1 := by rw [div_le_one hD0]; linarith
  have hr1' : 0 ≤ (D - 1) / D := div_nonneg (by linarith) hD0.le
  have hr2 : (D + 1) / D ≤ 17 / 16 := by rw [div_le_iff₀ hD0]; linarith
  have hr2' : 0 ≤ (D + 1) / D := by positivity
  have eyy : y = κ / D * ((D - 1) / D) := by rw [hydef]; field_simp
  have eyy' : y' = κ / D * ((D + 1) / D) := by rw [hy'def]; field_simp
  have hsκ : 0 ≤ κ / D := by positivity
  have hsκ1 : κ / D ≤ κ := div_le_self hκ0.le (by linarith)
  have hτs : t * (κ / D) ≤ 1 / 8 := by
    rw [← mul_div_assoc, div_le_iff₀ hD0]; linarith
  have hy0 : 0 ≤ y := by rw [eyy]; positivity
  have hyκ : y ≤ κ / D := by rw [eyy]; exact mul_le_of_le_one_right hsκ hr1
  have hy'0 : 0 ≤ y' := by rw [eyy']; positivity
  have hy'κ : y' ≤ 17 / 16 * (κ / D) := by
    rw [eyy', mul_comm (17 / 16 : ℝ)]; exact mul_le_mul_of_nonneg_left hr2 hsκ
  have hy1 : y ≤ 1 := by linarith
  have hsκ16 : κ / D ≤ κ / 16 := div_le_div_of_nonneg_left hκ0.le (by norm_num) hD16
  have hy'1 : y' ≤ 1 / 1000 := by linarith
  have hty : t * y ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hyκ ht0; linarith
  have hty' : t * y' ≤ 17 / 128 := by
    have := mul_le_mul_of_nonneg_left hy'κ ht0
    have e : (t : ℝ) * (17 / 16 * (κ / D)) = 17 / 16 * (t * (κ / D)) := by ring
    linarith
  have hty0 : 0 ≤ t * y := mul_nonneg ht0 hy0
  have hty'0 : 0 ≤ t * y' := mul_nonneg ht0 hy'0
  obtain ⟨p1, p2⟩ := cc_pow_plus hy0 hy1 t
  obtain ⟨m1, m2⟩ := cc_pow_minus hy'0 (by linarith) t
  have hE : Real.exp (t * y) ≤ 1.1333 :=
    (Real.exp_le_exp.2 hty).trans (by simpa using FluctSimple.exp_eighth)
  have hE0 := Real.exp_pos (t * y)
  have hE'1 : Real.exp (-(t * y')) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hE'0 := Real.exp_pos (-(t * y'))
  have b1 : |(1 + y) ^ t - Real.exp (t * y)| ≤ Real.exp (t * y) * (t * y) * y / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 p2)]
    have e : Real.exp (t * y) * (1 - t * (y ^ 2 / 2))
        = Real.exp (t * y) - Real.exp (t * y) * (t * y) * y / 2 := by ring
    linarith only [p1, e]
  have b2 : |(1 - y') ^ t - Real.exp (-(t * y'))| ≤ (t * y') * (y' * (1 + y')) / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 m2)]
    have h : Real.exp (-(t * y')) * (t * (y' ^ 2 * (1 + y') / 2)) ≤ t * (y' ^ 2 * (1 + y') / 2) :=
      mul_le_of_le_one_left (by positivity) hE'1
    have e : Real.exp (-(t * y')) * (1 - t * (y' ^ 2 * (1 + y') / 2))
        = Real.exp (-(t * y')) - Real.exp (-(t * y')) * (t * (y' ^ 2 * (1 + y') / 2)) := by ring
    have e2 : (t : ℝ) * (y' ^ 2 * (1 + y') / 2) = (t * y') * (y' * (1 + y')) / 2 := by ring
    linarith only [m1, e, h, e2]
  have t1 : |D * (D + 1) / 2 * A * ((1 + y) ^ t - Real.exp (t * y))|
      ≤ D ^ 2 * (0.0081 * κ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb1 : Real.exp (t * y) * (t * y) * y / 2 ≤ 1.1333 * (1 / 8) * (κ / D) / 2 := by
      have := mul_le_mul (mul_le_mul hE hty hty0 (by norm_num)) hyκ hy0 (by norm_num)
      linarith only [this]
    calc D * (D + 1) / 2 * A * |(1 + y) ^ t - Real.exp (t * y)|
        ≤ D * (D + 1) / 2 * (0.2152 * D) * (1.1333 * (1 / 8) * (κ / D) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA1 (by positivity)) (b1.trans hb1)
            (abs_nonneg _) (by positivity)
      _ = (D + 1) * (0.2152 * 1.1333 / 32) * (D * κ) := by field_simp; ring
      _ ≤ (17 / 16 * D) * (0.2152 * 1.1333 / 32) * (D * κ) := by
          gcongr; linarith only [hD16]
      _ = D ^ 2 * (17 / 16 * (0.2152 * 1.1333 / 32) * κ) := by ring
      _ ≤ D ^ 2 * (0.0081 * κ) := by gcongr; norm_num
  have t2 : |D * (D - 1) / 2 * A' * ((1 - y') ^ t - Real.exp (-(t * y')))|
      ≤ D ^ 2 * (0.0077 * κ) := by
    have hDD : 0 ≤ D * (D - 1) / 2 := div_nonneg (mul_nonneg hD0.le (by linarith only [hD16]))
      (by norm_num)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hDD hB0)]
    have hb2 : (t * y') * (y' * (1 + y')) / 2
        ≤ (17 / 128) * ((17 / 16 * (κ / D)) * (1 + 1 / 1000)) / 2 := by
      have h1 : y' * (1 + y') ≤ (17 / 16 * (κ / D)) * (1 + 1 / 1000) :=
        mul_le_mul hy'κ (by linarith only [hy'1]) (by linarith only [hy'0]) (by positivity)
      have := mul_le_mul hty' h1 (by positivity) (by norm_num)
      linarith only [this]
    have hDD' : D * (D - 1) / 2 ≤ D * D / 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith only : D - 1 ≤ D) hD0.le
      linarith only [this]
    calc D * (D - 1) / 2 * A' * |(1 - y') ^ t - Real.exp (-(t * y'))|
        ≤ D * D / 2 * (0.2152 * D) * ((17 / 128) * ((17 / 16 * (κ / D)) * (1 + 1 / 1000)) / 2) :=
          mul_le_mul (mul_le_mul hDD' hB1 hB0 (by positivity)) (b2.trans hb2) (abs_nonneg _)
            (by positivity)
      _ = D ^ 2 * (0.2152 * (17 / 128) * (17 / 16) * (1 + 1 / 1000) / 4 * κ) := by
          field_simp; ring
      _ ≤ D ^ 2 * (0.0077 * κ) := by gcongr; norm_num
  calc |D * (D + 1) / 2 * A * ((1 + y) ^ t - Real.exp (t * y))
        + D * (D - 1) / 2 * A' * ((1 - y') ^ t - Real.exp (-(t * y')))|
      ≤ D ^ 2 * (0.0081 * κ) + D ^ 2 * (0.0077 * κ) := (abs_add_le _ _).trans (add_le_add t1 t2)
    _ = D ^ 2 * (0.0158 * κ) := by ring
    _ ≤ D ^ 2 * (0.017 * κ) := by gcongr; norm_num

end process

end Rate
