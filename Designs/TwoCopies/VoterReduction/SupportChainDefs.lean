import Designs.Model.TwoQueries.Statement

/-!
# The support-chain form of `τ`

Definitions shared by the two halves of the proof of Theorem 2 (note §3):

* `pihat q n T = (q² − 1)^{|T|}/(q^{2n} − 1)` for `T ≠ ∅` and `0` for `T = ∅`: the law of the support of a
  uniform non-identity Pauli string;
* `tauSupp q S = max_{T ≠ ∅} TV(k_S(T, ·), pihat)`.

`SupportChain.lean` proves `tau S = tauSupp q S` when every site is touched; `VoterBounds.lean` bounds `tauSupp` by the
voter model.
-/

noncomputable section

namespace StrongDesign

/-- The law of the support of a uniform non-identity Pauli string. -/
def pihat (q n : ℕ) (T : Finset (Fin n)) : ℝ :=
  if T = ∅ then 0 else ((q : ℝ) ^ 2 - 1) ^ T.card / ((q : ℝ) ^ (2 * n) - 1)

/-- `τ` in support-chain form: `max_{T ≠ ∅} TV(k_S(T, ·), pihat)`. -/
def tauSupp {n L : ℕ} (q : ℕ) (S : Fin L → Edge n) : ℝ :=
  ⨆ T : {T : Finset (Fin n) // T.Nonempty}, tv (suppKernel q S T.1) (pihat q n)

end StrongDesign
