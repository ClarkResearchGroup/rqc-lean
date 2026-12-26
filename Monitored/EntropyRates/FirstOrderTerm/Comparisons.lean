import EntropyRates.FirstOrderTerm.BulkInst
import EntropyRates.FirstOrderTerm.Boundary
import RqcLean.Spectral.PowerSums

/-!
# The covariance `Cov(D̂,Z)` against its Brownian value

`cov3`: `|Cov(D̂,Z) − Cov_B| ≤ (τq/d²)(2.93 + 2.36 log d + 0.51τ) + 2.222ε²` (`regroup_cov`; rows `Δ_I, Δ_II, g₁, W₂` of
`Boundary`; `bulk_gamma`): `1.081 + 1/3 + 1 + 0.508 = 2.9223`, `0.01707 + 0.2297 + 0.01143 + 0.2714 + 1.692 = 2.2216`.
-/

open Real Finset

noncomputable section

namespace FirstOrderTerm

private theorem sum_abs_W {d : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (f : ℕ → ℝ) :
    |∑ m ∈ Icc 3 d, Covariance.Wm d m * f m| ≤ ∑ m ∈ Icc 3 d, Covariance.Wm d m * |f m| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun m hm => ?_))
  rw [mem_Icc] at hm
  rw [abs_mul, abs_of_nonneg (Wm_facts d m (by omega) hm.2 τ hτ).1]

theorem cov3 {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (hτd : Rqc.PowerSums.κ d (Setting.stepC B) * t ≤ (d : ℝ) / 8) :
    |dCov B t| ≤ Rqc.PowerSums.κ d (Setting.stepC B) * t * Coefficient.qq (Setting.stepC B) / (d : ℝ) ^ 2
        * (2.93 + 2.36 * Real.log d + 0.51 * (Rqc.PowerSums.κ d (Setting.stepC B) * t))
      + 2.222 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hr := regroup_cov B hB htr hd hε hp2 t
  have hI := dI_q B hB htr hd hε hp2 t ht hτd
  have hII := dII_q B hB htr hd hε hp2 t ht hτd
  have hg := g1_q B hB htr hd hε hp2 t ht hτd
  have hW := W2_q B hB htr hd hε hp2 t ht hτd
  have hγ := bulk_gamma B htr hd hε hp2 t ht hτd
  set D : ℝ := ((k + 3 : ℕ) : ℝ) with hDdef
  have hD : (16 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hD2 : (0 : ℝ) < D ^ 2 := by positivity
  have hκ0 := (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2).le
  set τ := Coefficient.tau3 B t with hτdef
  have hτ0 : 0 ≤ τ := mul_nonneg hκ0 (Nat.cast_nonneg t)
  set q := Coefficient.qq (Setting.stepC B)
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  set ε := Rqc.PowerSums.ε (Setting.stepC B)
  set X := τ * q / D ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hL : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hS := sum_abs_W (d := k + 3) τ hτ0 (fun m => OneStep.zeta B m ^ t * gammaP B t m
      - Covariance.zB (k + 3) τ m * gammaB (k + 3) τ m)
  have hI' : |Covariance.ΔI B t| / D ^ 2 ≤ 0.01707 * ε ^ 2 := by
    rw [div_le_iff₀ hD2]; linarith
  have hII' : |Covariance.ΔII B t| / D ^ 2 ≤ X * 1.081 + 0.2297 * ε ^ 2 := by
    rw [div_le_iff₀ hD2]; linarith
  have hsplit : |(Covariance.ΔI B t + Covariance.ΔII B t) / D ^ 2| ≤ |Covariance.ΔI B t| / D ^ 2 + |Covariance.ΔII B t| / D ^ 2 := by
    rw [abs_div, abs_of_pos hD2, ← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) hD2.le
  rw [hr]
  have tri : ∀ a b c e : ℝ, |a - b + c - e| ≤ |a| + |b| + |c| + |e| := fun a b c e => by
    have := abs_sub (a - b + c) e; have := abs_add_le (a - b) c; have := abs_sub a b; linarith
  refine (tri _ _ _ _).trans ?_
  nlinarith [hsplit, hI', hII', hg, hW, hγ, hS]

end FirstOrderTerm
