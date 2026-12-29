import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Strong.Relative

/-!
# Weak `k`-designs with relative error from one-dimensional brickwork, without the factor `log k`

* `RelBrickworkQubits`: for qubits, depth of order `k + log n + log (1/ε)`. `RelKDesign`
  (`Results/Weak/Relative/HigherMoments.lean`) gives order `k min(L, n) + L log n + log (1/ε)` with `L = log (2k)`, for every
  local dimension. The order in `k` is optimal: by `RelBrickworkOrderLower`
  (`Results/LowerBounds/RelativeErrorBrickwork.lean`) depth of order `k` is necessary for `120 ≤ k ≤ 2^⌊n/2⌋`.

It is in a file of its own because `chainBrickwork` is defined in `Results/Strong/Relative.lean`, which imports
`Results/Weak/Relative/HigherMoments.lean`. The theorem is Theorem 2 of Li, arXiv 2612.28380, for one-dimensional brickwork.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error `k`-designs from qubit brickwork in depth of order `k + log n + log (1/ε)`.** There is a constant
`C > 0` such that for all `n ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1` and either parity `s` of the first layer,
`T ≥ C (k + log n + log (1/ε))` layers form a weak `k`-design with relative error `ε`. -/
def RelBrickworkQubits : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n k s T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    C * (k + Real.log n + Real.log (1 / ε)) ≤ T →
    IsRelativeDesign (circuitLaw 2 (chainBrickwork n s T).get) k ε

end StrongKDesign

end
