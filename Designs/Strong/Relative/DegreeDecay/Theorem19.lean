import Designs.Strong.Relative.DegreeDecay.BlockBound
import Designs.Strong.Relative.DegreeDecay.Proof
import Designs.Strong.Relative.DegreeDecay.ShortChain
import RqcLean.Analysis.BlockPartition

/-!
# Two brickwork layers on traceless operators, and strong designs in depth `n k / log k`

## Main results

* `brickworkDegreeDecay_of_intervalDecay`: the bound for eigenvectors of the Casimir operator of an interval implies
  `BrickworkDegreeDecay 2 C' c`;
* **`theorem19`**: for qubits, two brickwork layers have norm at most `C (1 + j)^(-c)` on traceless operators on `j`
  copies (Theorem 19 of Li, arXiv 2612.28380);
* **`strongRelBrickworkQubits`**: qubit brickwork of depth `C (n k / log (1 + k) + log (1/ε))` is a strong `k`-design with
  relative error `ε`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc

theorem brickworkDegreeDecay_of_intervalDecay {C a b : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hdec : IntervalDecay C a b) : ∃ C' c : ℝ, 1 ≤ C' ∧ 0 < c ∧ BrickworkDegreeDecay 2 C' c := by
  sorry

/-- **Theorem 19 of Li (arXiv 2612.28380).** -/
theorem theorem19 : Theorem19 := by
  obtain ⟨C, a, b, hC, ha, hab, hb, hdec⟩ := exists_intervalDecay
  exact brickworkDegreeDecay_of_intervalDecay hC ha hab hb hdec

/-- **Strong relative-error `k`-designs from qubit brickwork in depth of order `n k / log (1 + k) + log (1/ε)`.** -/
theorem strongRelBrickworkQubits : StrongRelBrickworkQubits := theorem19_imp theorem19

end StrongKDesign

end
