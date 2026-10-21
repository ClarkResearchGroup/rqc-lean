import ExactEntropy.ConcStatement2
import ExactEntropy.Bridge
import ExactEntropy.ConcProof
import ExactEntropy.VarianceFinal2
import ExactEntropy.Proof
import ExactEntropy.VarianceProof
import ExactEntropy.Final.Profiles
import RqcLean.Spectral.PowerSums
import RqcLean.Probability.Tail

/-!
# Proof of the θ-free concentration bound `TheoremConc2`

From `theorem4` (mean, second order) and `theoremVar2'_final` (θ-free variance) by Chebyshev,
exactly as `theoremConc` (`continuous_S` and the probability instance are reused from `Bridge`):
* `|E S_t − (log d − D(τ))| ≤ β` is `mean_offset_le` (`ConcProof`);
* the shifted Chebyshev inequality `Rqc.tail_le_of_mean_var` with `integrable_centred_sq` (`Bridge`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

theorem theoremConc2 : TheoremConc2 := by
  intro d B htr hd hε hp2 t ht x hx
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hvar := theoremVar2'_final d B htr hd hε t
  dsimp only at hvar
  exact Rqc.tail_le_of_mean_var (pathMeasure t)
    (integrable_centred_sq B hB (by omega) t _) (mean_offset_le d B htr hd hε hp2 t ht) hvar hx

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theoremConc2
