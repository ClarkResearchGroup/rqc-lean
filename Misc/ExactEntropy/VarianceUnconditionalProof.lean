import Misc.ExactEntropy.VarianceUnconditionalStatement
import Misc.ExactEntropy.VarianceConditionalProof
import Misc.ExactEntropy.PoincareBridge

/-!
# Unconditional variance bounds

`TheoremVar1Final`, `TheoremVar2Final` (`Misc/ExactEntropy/VarianceUnconditionalStatement.lean`): the Poincaré
hypothesis of `theoremVar1` / `theoremVar2` is discharged by `ExactEntropyStatement.poincareU'`.
-/

namespace ExactEntropyStatement

theorem theoremVar1_final : TheoremVar1Final := fun d B hd hε t =>
  theoremVar1 d B hd (ExactEntropyStatement.poincareU' d) hε t

theorem theoremVar2_final : TheoremVar2Final := fun d B htr hd hε t =>
  theoremVar2 d B htr hd (ExactEntropyStatement.poincareU' d) hε t

end ExactEntropyStatement
