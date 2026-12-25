import Designs.TwoCopies.VoterReduction.SupportChain
import Designs.TwoCopies.VoterReduction.VoterBounds
import Designs.TwoCopies.VoterReduction.SameTypes
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.TwoCopies.VoterReduction.MixedTypes
import Designs.Model.TwoQueries.WindowStatement
import Designs.TwoCopies.ConflictCounts.MatchingConflicts
import Designs.Model.TwoQueries.WindowLists

/-!
# Proofs of the statements of `Designs/Model/TwoQueries/Statement.lean`

* `theorem2 : Theorem2` (note §3): `τ = tauSupp` (`tau_eq_tauSupp`, `SupportChain.lean`) and the voter sandwich for
  `tauSupp` (`theorem2_supp`, `VoterBounds.lean`);
* `theorem1Mixed : Theorem1Mixed` (note §2): `theorem1Mixed_of` (`MixedTypes.lean`) applied to the Pauli twirls
  `haarPauliTwirl` (`Designs/Model/TwoQueries/GateTwirl.lean`) and `circuitPauliTwirl`
  (`Designs/Model/TwoQueries/CircuitTwirl.lean`);
* `supportLumping : SupportLumping` (`SupportChain.lean`) and `theorem1Same : Theorem1Same` (`SameTypes.lean`) are
  proved in their own files.
-/

namespace StrongDesign

/-- Theorem 2: `α(S)/(2n) − q^{−2n} ≤ τ(S) ≤ ∑_y α_y(S) ≤ n α(S)`. -/
theorem theorem2 : Theorem2 := by
  intro n q _ hq hn L S hS
  rw [tau_eq_tauSupp n q hq L S hS]
  exact theorem2_supp hq hn S

/-- Theorem 1, mixed types: the best advantage is exactly `τ(S)` or `τ(S^rev)`. -/
theorem theorem1Mixed : Theorem1Mixed := theorem1Mixed_of haarPauliTwirl circuitPauliTwirl

end StrongDesign
