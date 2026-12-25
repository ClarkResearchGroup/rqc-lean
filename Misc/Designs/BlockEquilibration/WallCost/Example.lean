import Misc.Designs.BlockEquilibration.WallCost.Basic

/-!
# Superadditivity of `m*` can be strict

Theorem 2(c) of the note: on `n = 3` sites, `S₁ = (01)` and `S₂ = (12)` have `m*(S₁) = m*(S₂) = 0` but
`m*(S₁ S₂) = 1` (`mstarNotAdditive`).
-/

noncomputable section

namespace BlockEquilibration

/-- The gate `(0, 1)` on three sites. -/
def gate01 : Gate 3 := ⟨0, 1, by decide⟩

/-- The gate `(1, 2)` on three sites. -/
def gate12 : Gate 3 := ⟨1, 2, by decide⟩

theorem mstarNotAdditive : MstarNotAdditive := by
  refine ⟨gate01, gate12, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact le_antisymm (le_trans (mstar_le _ {2}) (by decide)) zero_le
  · exact le_antisymm (le_trans (mstar_le _ {0}) (by decide)) zero_le
  · refine le_antisymm (le_trans (mstar_le _ {2}) (by decide)) (le_mstar fun A => ?_)
    revert A
    decide

end BlockEquilibration
