import Misc.Designs.Sharpenings.GridWeakAdditive.LineAlong
import Misc.Designs.Sharpenings.GridWeakAdditive.Rows

/-!
# The block along the side

`B` is a nonempty set in the plane whose rows meet at most `m` pairs of the second layer. The columns of `B` are independent
in the two layers along the side, so the weight of the nonempty outcomes is `∏ t - ∏ z` over the columns, `t` the total weight
and `z` the weight of the empty set.

* `free_two_le`, `free_two_twin_le`: qubits. The second bound holds if two columns of `B` are equal and nonempty.
* `free_large_le`: `q ≥ 3`, one bound for all sets.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run ne hop)

/-- **Qubits, any set.** -/
theorem free_two_le (p : Fin 2) {B : Finset (ℤ × ℤ)} (hB : B.Nonempty) {m : ℕ} (hm : rowPairs p B ≤ m) :
    run (2 / 5) (freeBlock p) ne B ≤ if m ≤ 1 then 32 / 125 else if m = 2 then 12 / 25 else 82 / 125 := by
  sorry

/-- **Qubits, two equal columns.** -/
theorem free_two_twin_le (p : Fin 2) {B : Finset (ℤ × ℤ)} {x x' : ℤ} (hx : x ≠ x') (hB : (col B x).Nonempty)
    (h : col B x = col B x') {m : ℕ} (hm : rowPairs p B ≤ m) :
    run (2 / 5) (freeBlock p) ne B ≤ if m ≤ 1 then 672 / 3125 else if m = 2 then 48 / 125 else 6724 / 15625 := by
  sorry

/-- **`q ≥ 3`, any set.** -/
theorem free_large_le {q : ℕ} (hq : 3 ≤ q) (p : Fin 2) {B : Finset (ℤ × ℤ)} (hB : B.Nonempty) {m : ℕ}
    (hm : rowPairs p B ≤ m) :
    run (hop q) (freeBlock p) ne B ≤
      if m ≤ 1 then 1 / (q : ℝ) ^ 2 else if m = 2 then (1 + 1 / (q : ℝ) ^ 2) ^ 2 / 4 else 1 / 2 := by
  sorry

end StrongDesign.GridAdditive.Side

end
