import ExactEntropy.VarianceStatementFinal3
import ExactEntropy.Bridge
import ExactEntropy.Od.VarOd

/-!
# Proof of the log-free variance bound `TheoremVar3Final`

From `Od.var_S_od` (`ExactEntropy/Od/VarOd.lean`) via `VarS_eq` (`ExactEntropy/Bridge.lean`).
-/

open Real

namespace ExactEntropyStatement

theorem theoremVar3_final : TheoremVar3Final := by
  intro d B htr hd hε t
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  show VarS B t ≤ _
  rw [VarS_eq B hB (by omega) t]
  exact Od.var_S_od hd B htr hε t

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theoremVar3_final
