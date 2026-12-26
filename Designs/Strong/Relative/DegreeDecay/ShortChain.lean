import Designs.Strong.Relative.DegreeDecay.Regions
import RqcLean.Haar.Weingarten.GateAverage

/-!
# The two layers of an interval on eigenvectors of its Casimir operator

## Main result

* **`exists_intervalDecay`**: there are absolute constants `C ≥ 1` and `0 < a < b ≤ 1` such that, on an eigenvector with
  eigenvalue `2^m v` of the Casimir operator of an interval of `m` qubits, the two brickwork layers inside the interval
  have quadratic form at most `C 2^(a m) (1 + v)^(-b)`. This is Proposition 30 of Li (arXiv 2612.28380).
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten

theorem exists_intervalDecay : ∃ C a b : ℝ, 1 ≤ C ∧ 0 < a ∧ a < b ∧ b ≤ 1 ∧ IntervalDecay C a b := by
  sorry

end StrongKDesign

end
