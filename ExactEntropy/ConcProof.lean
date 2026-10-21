import ExactEntropy.ConcStatement
import ExactEntropy.Proof
import ExactEntropy.VarianceProof
import ExactEntropy.VarianceFinal
import ExactEntropy.Final.Profiles
import RqcLean.Spectral.PowerSums
import RqcLean.Probability.Integrable

/-!
# Proof of the concentration bound `TheoremConc`

From `theorem4` (mean, second order) and `theoremVar2_final` (variance) by Chebyshev:
* `|E S_t − (log d − D(τ))| ≤ β`, using `|p₃| ≤ ε p₂` (`Rqc.PowerSums.abs_p3_le`), `0 ≤ φ ≤ 1/5`
  (`Final.phiC_nonneg`, `Final.phiC_le`) and `0 ≤ g(τ) ≤ (11/24)(1+τ)²` (`Final.g_nonneg`, `Final.g_le`);
* `|S − L| ≥ x ⇒ (S − E S)² ≥ (x − β)²`, then Markov's inequality (`mul_meas_ge_le_integral_of_nonneg`)
  for `(S − E S)²`, which is integrable because `S` is continuous on the compact path space.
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

theorem theoremConc : TheoremConc := by
  intro d B htr hd hε hp2 t ht x hx
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hκpos : 0 < κ B * (t : ℝ) :=
    mul_pos (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2) (by exact_mod_cast ht)
  have h4 := theorem4 d B htr hd hε hp2 t ht
  have hvar := theoremVar2_final d B htr hd hε t
  dsimp only at hvar
  set τ := κ B * (t : ℝ) with hτ
  set β := betaB d (ε B) τ with hβ
  set L := Real.log d - D τ with hL
  set m := ∫ V, S B t V ∂pathMeasure t with hm
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- the mean offset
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
  have hmean : |m - L| ≤ β := by
    have htri : |m - L| ≤ |m - (L + p B 3 / p B 2 * φ τ + g τ / (d : ℝ) ^ 2)|
        + |p B 3 / p B 2 * φ τ| + |g τ / (d : ℝ) ^ 2| := by
      have e : m - L = (m - (L + p B 3 / p B 2 * φ τ + g τ / (d : ℝ) ^ 2))
          + p B 3 / p B 2 * φ τ + g τ / (d : ℝ) ^ 2 := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    simp only [hβ, betaB]
    linarith
  -- Chebyshev
  have hc := continuous_S B hB (by omega) t
  have hint : Integrable (fun V => (S B t V - m) ^ 2) (pathMeasure t) := by
    rw [pathMeasure_eq]
    exact Rqc.integrable_of_continuous _ ((hc.sub continuous_const).pow 2)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun V => sq_nonneg (S B t V - m)) hint ((x - β) ^ 2)
  have hsub : {V | x ≤ |S B t V - L|} ⊆ {V | (x - β) ^ 2 ≤ (S B t V - m) ^ 2} := by
    intro V hV
    simp only [Set.mem_ofPred_eq] at hV ⊢
    have h1 : |S B t V - L| ≤ |S B t V - m| + |m - L| := abs_sub_le _ _ _
    have h2 : x - β ≤ |S B t V - m| := by linarith
    rw [← sq_abs (S B t V - m)]
    exact pow_le_pow_left₀ (by linarith) h2 2
  have hmono : (pathMeasure t {V | x ≤ |S B t V - L|}).toReal
      ≤ (pathMeasure t).real {V | (x - β) ^ 2 ≤ (S B t V - m) ^ 2} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hpos : 0 < (x - β) ^ 2 := by have : 0 < x - β := by linarith
                                    positivity
  rw [le_div_iff₀ hpos]
  calc (pathMeasure t {V | x ≤ |S B t V - L|}).toReal * (x - β) ^ 2
      ≤ (x - β) ^ 2 * (pathMeasure t).real {V | (x - β) ^ 2 ≤ (S B t V - m) ^ 2} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmono hpos.le
    _ ≤ ∫ V, (S B t V - m) ^ 2 ∂pathMeasure t := hmk
    _ ≤ VB d (ε B) t τ := hvar

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theoremConc
