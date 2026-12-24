import PathGap.BrickworkStatement

/-!
# Qubits: the brickwork norm and the gap of the path Hamiltonian at every order: statements

This file imports only Mathlib (through `PathGap/BrickworkStatement.lean`) and is part of the audit surface. The
definitions are those of `PathGap/Statement.lean` and `PathGap/BrickworkStatement.lean`, at local dimension `q = 2`.

The results are due to Z. Dong and X. Fan, *Spectral gaps and slow modes of Pauli rotations and random quantum
circuits*, arXiv:2609.40164. For `q = 2` the three-site bound `ThreeSiteBound 2 t` fails for `t ≥ 4`, so the theorems
for `q ≥ 3` do not extend to qubits by the same proof.

Only `QubitBrickworkLargeTheorem` and `QubitGapLargeTheorem` are proved in full, in `PathGap/Qubit/Main.lean`. The other
three statements are proved here only at the orders two and three, in `PathGap/Qubit/LowOrder.lean`; the case
`3 ≤ n ≤ 15`, `t ≥ 4` is open in this library.

* `qubitCos n t`: the value of the norm. It is `(4/5) cos (π / n)`, except for three sites and `t ≥ 4`, where it is
  `1/2`.
* `QubitBrickworkTheorem`: for `t ≥ 2` and `n ≥ 2` the norm of `E_even E_odd − G` is `qubitCos n t`.
* `QubitGapTheorem`: for `t ≥ 2` and `n ≥ 2` the gap of the path Hamiltonian is `1 − qubitCos n t`.
* `QubitPathGapTheorem`: `pathGap 2 k = 1/5` for every `k ≥ 2`.
* `QubitBrickworkLargeTheorem`, `QubitGapLargeTheorem`: the first two statements for `n ≥ 16`, where the values are
  `(4/5) cos (π / n)` and `1 − (4/5) cos (π / n)`.
-/

noncomputable section

namespace PathGap

/-- `(4/5) cos (π / n)`, except that the value is `1/2` for `n = 3` and `t ≥ 4`. -/
def qubitCos (n t : ℕ) : ℝ := if n = 3 ∧ 4 ≤ t then 1 / 2 else 4 / 5 * Real.cos (Real.pi / n)

/-- For qubits, `t ≥ 2` and `n ≥ 2`, the smallest `c ≥ 0` with `‖E_even E_odd − G‖ ≤ c` is `qubitCos n t`. -/
def QubitBrickworkTheorem : Prop :=
  ∀ t n : ℕ, 2 ≤ t → 2 ≤ n → IsLeast {c : ℝ | 0 ≤ c ∧ BrickworkBound 2 t n c} (qubitCos n t)

/-- For qubits, `t ≥ 2` and `n ≥ 2`, the gap of the path Hamiltonian is `1 − qubitCos n t`. -/
def QubitGapTheorem : Prop :=
  ∀ t n : ℕ, 2 ≤ t → 2 ≤ n → IsGreatest {Δ : ℝ | PathGapAt 2 t n Δ} (1 - qubitCos n t)

/-- For qubits the path gap of every order `k ≥ 2` is `1/5`. -/
def QubitPathGapTheorem : Prop := ∀ k : ℕ, 2 ≤ k → pathGap 2 k = 1 / 5

/-- For qubits, `t ≥ 2` and `n ≥ 16`, the smallest `c ≥ 0` with `‖E_even E_odd − G‖ ≤ c` is `(4/5) cos (π / n)`. -/
def QubitBrickworkLargeTheorem : Prop :=
  ∀ t n : ℕ, 2 ≤ t → 16 ≤ n → IsLeast {c : ℝ | 0 ≤ c ∧ BrickworkBound 2 t n c} (4 / 5 * Real.cos (Real.pi / n))

/-- For qubits, `t ≥ 2` and `n ≥ 16`, the gap of the path Hamiltonian is `1 − (4/5) cos (π / n)`. -/
def QubitGapLargeTheorem : Prop :=
  ∀ t n : ℕ, 2 ≤ t → 16 ≤ n → IsGreatest {Δ : ℝ | PathGapAt 2 t n Δ} (1 - 4 / 5 * Real.cos (Real.pi / n))

end PathGap

end
