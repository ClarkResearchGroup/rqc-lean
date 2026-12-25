import StrongDesign.RandomEdge.StrongStatement
import StrongDesign.RandomEdge.Restart

/-!
# Inactive sites of a voter configuration

`inactive D` is the number of sites outside `D`, set to `0` at `∅`; it is at least `1` until absorption. The influence
criterion (`StrongDesign/Core/Voter.lean`) bounds its expectation. The 2-design theorem from a hitting time that used to
be proved here (`strongDesignRandomEdgeHit`) is in `Misc/StrongDesign/RandomEdge/Hit.lean`.

## Main results (namespace `StrongDesign`)

* `inactive`, `inactive_le`, `notAbs_le_inactive`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ} {w : Edge n → ℝ}

/-! ## The number of inactive sites -/

theorem notAbs_le_inactive (D : Finset (Fin n)) : Coins.notAbs D ≤ inactive D := by
  by_cases hD : Absorbed D
  · simpa [Coins.notAbs, hD] using inactive_nonneg D
  · have h1 : D ≠ ∅ := fun h => hD (Or.inl h)
    have h2 : ((D.card + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (card_of_not_absorbed hD).2
    push_cast at h2
    simp only [Coins.notAbs, inactive, hD, h1, ↓reduceIte]
    linarith

theorem coefP_ratio (hq : 1 ≤ q) : (2 * coefP q - 1) / coefP q = 1 - 1 / (q : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold coefP
  field_simp
  ring

end StrongDesign

end
