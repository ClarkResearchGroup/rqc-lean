import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.PatternLaw
import Designs.Strong.Additive.HigherMoments.Sweeps.SeedFilter

/-!
# Pair marginals after a seed of random gates

`T` independent gates with edges drawn from a weight `w`, applied to a traceless state (the sector projection `harmProj`
fixes it), give every pair of a forward and a conjugate copy a marginal close to that of a random state: every effect
`M` on the pair has probability at most `tr(M τ) + η`, `η` the `(1,1)` parallel error of the `T` gates. These are the
versions for the averaged channel `annChanW` of `pairMarg_of_seed` and `margH_seed`, which treat a fixed circuit.

## Main results

* `pairMarg_annChanW`: a normalized state of the sector `(r + 1, r' + 1)`;
* **`margH_annChanW`**: any positive semidefinite matrix of any sector, with the error weighted by its trace.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q : ℕ}

/-- **Pair marginals after a random seed**, for a normalized traceless state. -/
theorem pairMarg_annChanW (hq : 2 ≤ q) (hn : 1 ≤ n) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {T : ℕ} {η : ℝ}
    (hW : ParErrLe (iidLawW n q w T) 1 1 η) {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    PairMarg (annChanW (r + 1) (r' + 1) α w T ρ) η := by
  sorry

/-- **Pair marginals after a random seed**, in every sector, the error weighted by the trace. -/
theorem margH_annChanW (hq : 2 ≤ q) (hn : 1 ≤ n) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {T : ℕ} {η : ℝ}
    (hW : ParErrLe (iidLawW n q w T) 1 1 η) (p r : ℕ) (β : Type) [Fintype β] [DecidableEq β]
    (Y : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ) (hY : Y.PosSemidef)
    (hh : harmProj n q p r β * Y = Y) :
    MargH n q η p r β (annChanW p r β w T Y) := by
  sorry

end StrongKDesign

end
