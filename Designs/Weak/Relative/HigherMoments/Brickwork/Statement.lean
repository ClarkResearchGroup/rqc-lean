import Designs.Strong.Relative.DegreeDecay.Statement

/-!
# Weak relative-error `k`-designs from one-dimensional brickwork in depth `k + log (n/ε)`: statements

`RelKDesign` gives weak relative-error `k`-designs from every architecture, with a number of layers of order
`k min(L, n) + L log n + log (1/ε)`, `L = log (2k)`. For one-dimensional brickwork the factor `L` can be removed (Li,
arXiv 2612.28380, Theorem 2), if two brickwork layers have norm at most `C (1 + j)^(-c)` on traceless operators on `j`
copies.

This file has definitions only. It imports other statement files.

## Main definitions

* `RelBrickworkOfDegreeDecay`: for every `q ≥ 2`, the bound `BrickworkDegreeDecay q C c` implies weak relative-error
  `k`-designs in depth of order `k + log n + log (1/ε)`;
* `RelBrickworkQubits`: the consequence for qubits, where `theorem19` gives the hypothesis.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error `k`-designs from the decay with the number of copies.** Let `q ≥ 2`. If two brickwork layers
have norm at most `C (1 + j)^(-c)` on traceless operators on `j` copies, for all `j ≥ 1` and all lengths of the chain,
then there is a constant `C'` such that `T ≥ C' (k + log n + log (1/ε))` layers of one-dimensional brickwork form a weak
`k`-design with relative error `ε`, for all `n ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1` and either parity `s` of the first layer.
`C'` depends on `q`, `C` and `c` only. -/
def RelBrickworkOfDegreeDecay : Prop :=
  ∀ (q : ℕ) (C c : ℝ), 2 ≤ q → 1 ≤ C → 0 < c → BrickworkDegreeDecay q C c →
    ∃ C' : ℝ, 0 < C' ∧ ∀ (n k s T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      C' * (k + Real.log n + Real.log (1 / ε)) ≤ T →
      IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

/-- **Weak relative-error `k`-designs from qubit brickwork in depth of order `k + log n + log (1/ε)`.** -/
def RelBrickworkQubits : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n k s T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    C * (k + Real.log n + Real.log (1 / ε)) ≤ T →
    IsRelativeDesign (circuitLaw 2 (chainBrickwork n s T).get) k ε

end StrongKDesign

end
