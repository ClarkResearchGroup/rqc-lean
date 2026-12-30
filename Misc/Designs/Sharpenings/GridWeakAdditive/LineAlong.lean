import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# The set process on a line, the two layers along the side

`c` is the factor of a gate, `0 ≤ c ≤ 2/5`.

* `tot_free_le`: the total weight of a nonempty set is at most `c + 4 c³`.
* `free_single`, `free_double`: the values for one site and for a pair of the second layer.
* `free_two_pairs`: the bounds for a set inside two pairs of the second layer.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run cf)

/-! ## Along the side -/

/-- A nonempty set on the line: the first layer has no conflict and the second one at least two, or the first layer has at
least one conflict. -/
theorem tot_free_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) {s : Finset ℤ} (hs : s.Nonempty) :
    tot c (freeL p) s ≤ c + 4 * c ^ 3 := by
  sorry

theorem free_single (c : ℝ) (p : Fin 2) (y : ℤ) :
    tot c (freeL p) {y} = c + 4 * c ^ 3 ∧ emp c (freeL p) {y} = c + c ^ 3 := by
  sorry

theorem free_double (c : ℝ) (p : Fin 2) (y : ℤ) :
    tot c (freeL p) {y, lineStep (p + 1) y} = c ^ 2 + 12 * c ^ 4 ∧
      emp c (freeL p) {y, lineStep (p + 1) y} = c ^ 2 + 2 * c ^ 4 := by
  sorry

/-- A set inside the two pairs `{y, y'}`, `{z, z'}` of the second layer. -/
theorem free_two_pairs {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) (y z : ℤ) {s : Finset ℤ} (hs : s.Nonempty)
    (h : s ⊆ {y, lineStep (p + 1) y, z, lineStep (p + 1) z}) :
    tot c (freeL p) s - emp c (freeL p) s ≤ 3 * c ^ 2 ∧
      tot c (freeL p) s ^ 2 - emp c (freeL p) s ^ 2 ≤ 15 * c ^ 4 := by
  sorry

end StrongDesign.GridAdditive.Side

end
