import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# The set process on a half line, the two layers across the side

`c` is the factor of a gate, `0 ≤ c ≤ 2/5`. All sets lie in `x ≥ 0`.

* `tot_cut_le`: the total weight of a nonempty set is at most `2 c`.
* `cut_zero_conflict`, `cut_zero_free`: the layer of parity `0` first. If it has a conflict, the total weight is at most
  `c + 2 c²`. If not, the weight of the outcomes inside `{0}` is at most `c`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run cf)

/-! ## Across the side -/

theorem tot_cut_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) {s : Finset ℤ} (hs : s.Nonempty)
    (h0 : ∀ x ∈ s, 0 ≤ x) : tot c (cutL p) s ≤ 2 * c := by
  sorry

/-- The layer of parity `0` comes first and has a conflict. -/
theorem cut_zero_conflict {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) {s : Finset ℤ} (h0 : ∀ x ∈ s, 0 ≤ x)
    (h : (cf (halfStep 0) s).Nonempty) : tot c (cutL 0) s ≤ c + 2 * c ^ 2 := by
  sorry

/-- The layer of parity `0` comes first and has no conflict. -/
theorem cut_zero_free {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) {s : Finset ℤ} (hs : s.Nonempty) (h0 : ∀ x ∈ s, 0 ≤ x)
    (h : cf (halfStep 0) s = ∅) : edg c (cutL 0) s ≤ c := by
  sorry

end StrongDesign.GridAdditive.Side

end
