import ExactEntropy.VarianceLogFreeStatement
import ExactEntropy.Bridge
import ExactEntropy.LogFree.VarianceBound

/-!
# Proof of the log-free variance bound `TheoremVar3Final`

From `LogFree.var_S_logFree` (`ExactEntropy/LogFree/VarianceBound.lean`) via `VarS_eq` (`ExactEntropy/Bridge.lean`).
-/

open Real

namespace ExactEntropyStatement

theorem theoremVar3_final : TheoremVar3Final := by
  intro d B htr hd hε t
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  show VarS B t ≤ _
  rw [VarS_eq B hB t]
  exact LogFree.var_S_logFree hd B htr hε t

end ExactEntropyStatement
