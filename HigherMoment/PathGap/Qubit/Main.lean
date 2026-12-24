import PathGap.Qubit.CliffordBound
import PathGap.Qubit.Criterion
import PathGap.Qubit.LargeCertificate
import PathGap.Qubit.LowOrder

/-!
# Qubits: the brickwork norm and the gap of the path Hamiltonian for `n ≥ 16`

The results are due to Z. Dong and X. Fan, arXiv:2609.40164.

## Main results

* **`qubitBrickworkLargeTheorem`**: for `q = 2`, `t ≥ 2` and `n ≥ 16`, the smallest `c ≥ 0` with
  `‖E_even E_odd − G‖ ≤ c` is `(4/5) cos (π / n)`;
* **`qubitGapLargeTheorem`**: for `q = 2`, `t ≥ 2` and `n ≥ 16`, the gap of the path Hamiltonian is
  `1 − (4/5) cos (π / n)`;
* `brickworkBound_two_large`: the upper bound on the norm, at every order `t`;
* `qubitBrickworkLarge_of_bound`, `qubitGapLarge_of_bound`: for `t ≥ 2` and `n ≥ 2`, both values follow from the
  upper bound on the norm.

## Proof

The upper bound compares the Haar layers with Clifford layers. The Clifford layers satisfy the bound
`(4/5) cos (π / n)` (`opSystem_cliffordBound`), and `labelCertificate_large` supplies the certificate on Pauli labels
from which the same bound follows for the Haar layers (`haarBound_of_layerForm`). The certificate is where `n ≥ 16`
is used. The lower bound is `sharpTheorem`: the gap is at most `1 − (4/5) cos (π / n)`, and a bound `c` on the norm
gives the gap `1 − c`.
-/

open Matrix Rqc

noncomputable section

namespace PathGap.Qubit

variable {n t : ℕ}

/-- `(4/5) cos (π / n)` is nonnegative for `n ≥ 2`. -/
theorem four_fifths_cos_nonneg (hn : 2 ≤ n) : 0 ≤ 4 / 5 * Real.cos (Real.pi / n) := by
  have h := qubitCos_nonneg hn 0
  rwa [qubitCos, ite_eq_right (by omega)] at h

/-- **The upper bound.** For qubits and `n ≥ 16`, `‖E_even E_odd − G‖ ≤ (4/5) cos (π / n)` at every order `t`. -/
theorem brickworkBound_two_large (hn : 16 ≤ n) (t : ℕ) :
    BrickworkBound 2 t n (4 / 5 * Real.cos (Real.pi / n)) := by
  have hc := four_fifths_cos_nonneg (n := n) (by omega)
  have hL := labelGap (n := n) (by omega)
  exact (brickworkBound_iff_haarBound (by omega) hc).2
    (haarBound_of_layerForm (opSystem n t) (by omega) hc (opSystem_cliffordBound (by omega) t) hL
      (layerForm_of_certificate (by omega) hL (labelCertificate_large hn)))

/-- For qubits, `t ≥ 2` and `n ≥ 2`, no constant larger than `1 − (4/5) cos (π / n)` is a gap of the path
Hamiltonian. -/
theorem le_of_pathGapAt_two (ht : 2 ≤ t) (hn : 2 ≤ n) {Δ : ℝ} (h : PathGapAt 2 t n Δ) :
    Δ ≤ 1 - 4 / 5 * Real.cos (Real.pi / n) := by
  have h' := sharpTheorem 2 t n le_rfl ht hn Δ h
  rwa [two_mul_overlap_two] at h'

/-- For qubits, `t ≥ 2` and `n ≥ 2`, the upper bound `(4/5) cos (π / n)` on the norm of `E_even E_odd − G` is the
value of the norm. -/
theorem qubitBrickworkLarge_of_bound (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : BrickworkBound 2 t n (4 / 5 * Real.cos (Real.pi / n))) :
    IsLeast {c : ℝ | 0 ≤ c ∧ BrickworkBound 2 t n c} (4 / 5 * Real.cos (Real.pi / n)) := by
  refine ⟨⟨four_fifths_cos_nonneg hn, h⟩, fun c hc => ?_⟩
  have h' := le_of_pathGapAt_two ht hn (pathGapAt_of_brickworkBound hc.1 hc.2)
  linarith only [h']

/-- For qubits, `t ≥ 2` and `n ≥ 2`, the upper bound `(4/5) cos (π / n)` on the norm of `E_even E_odd − G` gives the
value of the gap of the path Hamiltonian. -/
theorem qubitGapLarge_of_bound (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : BrickworkBound 2 t n (4 / 5 * Real.cos (Real.pi / n))) :
    IsGreatest {Δ : ℝ | PathGapAt 2 t n Δ} (1 - 4 / 5 * Real.cos (Real.pi / n)) :=
  ⟨pathGapAt_of_brickworkBound (four_fifths_cos_nonneg hn) h, fun _ hΔ => le_of_pathGapAt_two ht hn hΔ⟩

/-- **The brickwork norm for qubits** (arXiv:2609.40164, for `n ≥ 16`): for `t ≥ 2` the smallest `c ≥ 0` with
`‖E_even E_odd − G‖ ≤ c` is `(4/5) cos (π / n)`. -/
theorem qubitBrickworkLargeTheorem : QubitBrickworkLargeTheorem :=
  fun t _ ht hn => qubitBrickworkLarge_of_bound ht (by omega) (brickworkBound_two_large hn t)

/-- **The gap of the path Hamiltonian for qubits** (arXiv:2609.40164, for `n ≥ 16`): for `t ≥ 2` it is
`1 − (4/5) cos (π / n)`. -/
theorem qubitGapLargeTheorem : QubitGapLargeTheorem :=
  fun t _ ht hn => qubitGapLarge_of_bound ht (by omega) (brickworkBound_two_large hn t)

end PathGap.Qubit

end
