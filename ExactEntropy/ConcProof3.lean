import ExactEntropy.ConcStatement3
import ExactEntropy.ConcProof
import ExactEntropy.MeanAllTauProof
import RqcLean.Probability.Tail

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
  exact Rqc.tail_le_of_mean_var (pathMeasure t)
    (integrable_centred_sq B hB (by omega) t _) (theoremMeanAllTau d B htr hd hε hp2 t ht)
    (theoremVar3_final d B htr hd hε t) hx

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theoremConc3
