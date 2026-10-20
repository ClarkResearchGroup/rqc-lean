import ExactEntropy.ConcStatement3
import ExactEntropy.ConcProof
import ExactEntropy.MeanAllTauProof
import RqcLean.Probability.Integrable

/-!
# Proof of `TheoremConc3`

Chebyshev from `theoremMeanAllTau` and `theoremVar3_final`, exactly as `theoremConc2`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

theorem theoremConc3 : TheoremConc3 := by
  intro d B htr hd hε hp2 t ht x hx
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hmean := theoremMeanAllTau d B htr hd hε hp2 t ht
  have hvar := theoremVar3_final d B htr hd hε t
  set τ := κ B * (t : ℝ) with hτ
  set β := betaOd d (ε B) τ with hβ
  set L := Real.log d - D τ with hL
  set m := ∫ V, S B t V ∂pathMeasure t with hm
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
  have hpos : 0 < (x - β) ^ 2 := by
    have : 0 < x - β := by linarith
    positivity
  rw [le_div_iff₀ hpos]
  calc (pathMeasure t {V | x ≤ |S B t V - L|}).toReal * (x - β) ^ 2
      ≤ (x - β) ^ 2 * (pathMeasure t).real {V | (x - β) ^ 2 ≤ (S B t V - m) ^ 2} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmono hpos.le
    _ ≤ ∫ V, (S B t V - m) ^ 2 ∂pathMeasure t := hmk
    _ ≤ VS3 d (ε B) τ := hvar

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theoremConc3
