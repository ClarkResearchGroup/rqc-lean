import ExactEntropy.ConcStatement
import ExactEntropy.Proof
import ExactEntropy.VarianceProof
import ExactEntropy.VarianceFinal
import ExactEntropy.Final.Profiles
import RqcLean.Spectral.PowerSums
import RqcLean.Probability.Integrable
import RqcLean.Probability.Tail

/-!
# Proof of the concentration bound `TheoremConc`

From `theorem4` (mean, second order) and `theoremVar2_final` (variance) by Chebyshev:
* `|E S_t − (log d − D(τ))| ≤ β`, using `|p₃| ≤ ε p₂` (`Rqc.PowerSums.abs_p3_le`), `0 ≤ φ ≤ 1/5`
  (`Final.phiC_nonneg`, `Final.phiC_le`) and `0 ≤ g(τ) ≤ (11/24)(1+τ)²` (`Final.g_nonneg`, `Final.g_le`);
* the shifted Chebyshev inequality `Rqc.tail_le_of_mean_var`, whose integrability hypothesis on `(S − E S)²` holds
  because `S` is continuous on the compact path space (`integrable_centred_sq`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

theorem continuous_S (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det) (hd : 0 < d) (t : ℕ) :
    Continuous (S B t) := by
  have h := (Variance.winCont_Sm hd).comp_X B hB t
  convert h using 1
  funext V
  rw [S_eq, Variance.S_eq_Sm]

instance (t : ℕ) : IsProbabilityMeasure (pathMeasure (d := d) t) := by
  rw [pathMeasure_eq]; infer_instance

/-- the mean offset `|E S_t − (log d − D(τ))| ≤ β` (from `theorem4`), shared by `theoremConc` and `theoremConc2` -/
theorem mean_offset_le (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ) (htr : (Bᴴ * B).trace.re = d) (hd : 16 ≤ d)
    (hε : ε B ≤ 1 / 33) (hp2 : 0 < p B 2) (t : ℕ) (ht : 1 ≤ t) :
    |∫ V, S B t V ∂pathMeasure t - (Real.log d - D (κ B * t))| ≤ betaB d (ε B) (κ B * t) := by
  have hκpos : 0 < κ B * (t : ℝ) :=
    mul_pos (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2) (by exact_mod_cast ht)
  have h4 := theorem4 d B htr hd hε hp2 t ht
  set τ := κ B * (t : ℝ) with hτ
  set β := betaB d (ε B) τ with hβ
  set L := Real.log d - D τ with hL
  set m := ∫ V, S B t V ∂pathMeasure t with hm
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp3 : |p B 3| ≤ ε B * p B 2 := Rqc.PowerSums.abs_p3_le (Setting.stepC B)
  have hφ0 : 0 ≤ φ τ := Final.phiC_nonneg τ hκpos
  have hφ1 : φ τ ≤ 1 / 5 := Final.phiC_le τ hκpos
  have hg0 : 0 ≤ g τ := Final.g_nonneg τ hκpos.le
  have hg1 : g τ ≤ 11 / 24 * (1 + τ) ^ 2 := Final.g_le τ hκpos.le
  have hq : |p B 3 / p B 2 * φ τ| ≤ ε B / 5 := by
    rw [abs_mul, abs_div, abs_of_pos hp2, abs_of_nonneg hφ0]
    have h1 : |p B 3| / p B 2 ≤ ε B := (div_le_iff₀ hp2).2 hp3
    calc |p B 3| / p B 2 * φ τ ≤ ε B * (1 / 5) :=
          mul_le_mul h1 hφ1 hφ0 (norm_nonneg _)
      _ = ε B / 5 := by ring
  have hgd : |g τ / (d : ℝ) ^ 2| ≤ 11 / 24 * (1 + τ) ^ 2 / (d : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hg1 (by positivity)
  have htri : |m - L| ≤ |m - (L + p B 3 / p B 2 * φ τ + g τ / (d : ℝ) ^ 2)|
      + |p B 3 / p B 2 * φ τ| + |g τ / (d : ℝ) ^ 2| := by
    have e : m - L = (m - (L + p B 3 / p B 2 * φ τ + g τ / (d : ℝ) ^ 2))
        + p B 3 / p B 2 * φ τ + g τ / (d : ℝ) ^ 2 := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  simp only [hβ, betaB]
  linarith

/-- `S_t` has an integrable centred square on the path space (`S_t` is continuous on a compact space) -/
theorem integrable_centred_sq (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det) (hd : 0 < d) (t : ℕ) (m : ℝ) :
    Integrable (fun V => (S B t V - m) ^ 2) (pathMeasure t) := by
  rw [pathMeasure_eq]
  exact Rqc.integrable_of_continuous _ (((continuous_S B hB hd t).sub continuous_const).pow 2)

theorem theoremConc : TheoremConc := by
  intro d B htr hd hε hp2 t ht x hx
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hvar := theoremVar2_final d B htr hd hε t
  dsimp only at hvar
  exact Rqc.tail_le_of_mean_var (pathMeasure t)
    (integrable_centred_sq B hB (by omega) t _) (mean_offset_le d B htr hd hε hp2 t ht) hvar hx

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theoremConc
