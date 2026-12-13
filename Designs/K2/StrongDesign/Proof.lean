import StrongDesign.Lumping
import StrongDesign.Voter
import StrongDesign.SameTypes
import StrongDesign.CircuitTwirl
import StrongDesign.MixedTypes
import StrongDesign.Theorem3b
import StrongDesign.WindowLists

/-!
# Proofs of the statements of `StrongDesign/Statement.lean`

* `theorem2 : Theorem2` (note §3): `τ = tauSupp` (`tau_eq_tauSupp`, `Lumping.lean`) and the voter sandwich for
  `tauSupp` (`theorem2_supp`, `Voter.lean`);
* `theorem1Mixed : Theorem1Mixed` (note §2): `theorem1Mixed_of` (`MixedTypes.lean`) applied to the Pauli twirls
  `haarPauliTwirl` (`GateTwirl.lean`) and `circuitPauliTwirl` (`CircuitTwirl.lean`);
* `corollary3b : Corollary3b` is proved in `Theorem3b.lean`; the 2D brickwork bound `gridBrickwork` that uses it
  with Theorem 2 is in `Architectures/Grid/GridProof.lean`;
* `supportLumping : SupportLumping` (`Lumping.lean`) and `theorem1Same : Theorem1Same` (`SameTypes.lean`) are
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
