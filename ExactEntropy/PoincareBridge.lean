import RqcLean.Haar.Poincare.Main
import ExactEntropy.VarianceStatement

/-!
# The Statement-layer Poincaré hypothesis is a theorem

`ExactEntropyStatement.PoincareU' d` (the self-contained hypothesis of `theoremVar1`/`theoremVar2`) is literally
`Rqc.PoincareU d` (`ExactEntropyStatement.PoincareU'_iff` is `Iff.rfl`, `ExactEntropy/VarianceProof.lean`), so the core theorem
`Rqc.poincareU` (`RqcLean.Haar.Poincare.Main`) proves it.  The bridge lives here, and not in the core, because the core must
not import project or Statement files.
-/

namespace ExactEntropyStatement

theorem poincareU' (d : ℕ) : ExactEntropyStatement.PoincareU' d := Rqc.poincareU d

end ExactEntropyStatement

#print axioms ExactEntropyStatement.poincareU'
