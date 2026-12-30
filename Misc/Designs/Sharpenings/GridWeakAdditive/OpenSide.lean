import Misc.Designs.Sharpenings.GridWeakAdditive.OpenMap
import Misc.Designs.Sharpenings.GridWeakAdditive.SideWeight

/-!
# The open two-dimensional grid near one side

`wt_side_le`: a box that comes near at most one side keeps at most the weight `(2/(q² + 1)) ^ (2 P)` over `P + 1` periods, for
every order of the layers in which the two layers of one direction are next to each other. The proof maps the box to the half
plane.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open GridWeak (dg wt box slab cuts)
open StrongKDesign (brickPartner)
open StrongDesign.WeakRelativeLower (schedAct)
open TorusWeak (run ne hop Paired lift)

variable {q L : ℕ}

/-- **One side**, two dimensions, over whole periods. -/
theorem wt_side_le (hq : 2 ≤ q) {σ : ℕ → Fin 2 × Fin 2} (hσ : Paired 2 σ) (z : Fin (L ^ 2)) {ρ a P R : ℕ} {i : Fin 2}
    (hR : ρ + 2 * 2 * (P + 1) ≤ R) (hL : 2 * R + 2 ≤ L) (hcut : cuts z R ⊆ {i}) {A : Finset (Fin (L ^ 2))}
    (hA : A ⊆ box z ρ) :
    wt (q : ℝ) (slab L 2 σ (2 * 2 * a) (2 * 2 * (P + 1))) A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  sorry

end StrongDesign.GridAdditive.Side

end
