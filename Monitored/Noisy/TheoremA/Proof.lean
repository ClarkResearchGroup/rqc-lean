import Noisy.TheoremA.MomentProof
import Noisy.TheoremA.EntropyProof
import Noisy.TheoremA.MuExists

/-!
# Theorem A (leading order, noisy random channel compositions): final theorems

Statements: `Noisy/TheoremA/Statement.lean` (blueprint `writeups/noisy/moment_theorem.tex`, plan
`writeups/noisy/thmA_formal_plan.md`).

* `theoremA_b` / `theoremA_a`: L² convergence of the normalised moments `m̃_k(ρ_t)` to the hierarchy solution
  `m_k(vt, γt)`, uniformly in `t` when `θ = 2γ/v ≥ θ₀` (case b) or for `(v+γ)t ≤ T` (case a), under (H).
* `theoremA_entropy_b` / `theoremA_entropy_a`: `S(ρ_t) − (log d − ∫ x log x dμ_{vt,γt}) → 0` in probability,
  for any family of laws `μ` with the hierarchy moments.
* `muExists`: such a family of laws exists (so the entropy statements are not vacuous).
-/

namespace NoisyA

theorem theoremA_b : TheoremA_b := MomentProof.theoremA_b
theorem theoremA_a : TheoremA_a := MomentProof.theoremA_a
theorem theoremA_entropy_b : TheoremA_entropy_b := entropy_b_of_moments MomentProof.theoremA_b
theorem theoremA_entropy_a : TheoremA_entropy_a := entropy_a_of_moments MomentProof.theoremA_a

end NoisyA
