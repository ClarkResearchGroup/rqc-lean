import Misc.Designs.Sharpenings.GridWeak.Conflicts
import Misc.Designs.Sharpenings.TorusWeakRel.TorusMap
import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# The open grid and the infinite grid

* `schedAct_slab`: the circuit on the open grid as a set process; `opartner` leaves the sites without a gate fixed.
* `proj_opartner`: away from the sides this is the process of the infinite grid.
* `wt_interior_le`: the weight of a set in a box that stays away from all sides is at most `supWeight`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open GridWeak (dg wt box slab cuts)
open StrongKDesign (brickPartner)
open StrongDesign.WeakRelativeLower (schedAct)
open TorusWeak (run hop supWeight Paired lift)

variable {q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- The partner of a site in the layer `(i, p)` of the open grid, the site itself if it has no gate. -/
def opartner [NeZero L] (i : Fin D) (p : Fin 2) (x : Fin (L ^ D)) : Fin (L ^ D) :=
  if 0 ≤ brickPartner i p (lift x) i ∧ brickPartner i p (lift x) i < L then
    TorusWeak.proj L D (brickPartner i p (lift x)) else x

/-- The layers of the open grid as a set process. -/
theorem schedAct_slab [NeZero L] (a s : ℕ) (f : Finset (Fin (L ^ D)) → ℝ) :
    schedAct (q : ℝ) (slab L D σ a s) f =
      run (hop q) ((List.range' a s).map fun t => opartner (σ t).1 (σ t).2) f := by
  sorry

/-- Away from the sides. -/
theorem proj_opartner [NeZero L] (i : Fin D) (p : Fin 2) {v : Fin D → ℤ} (hv : ∀ j, 0 < v j ∧ v j + 1 < L) :
    TorusWeak.proj L D (brickPartner i p v) = opartner i p (TorusWeak.proj L D v) := by
  sorry

/-- **Interior**: a box that stays away from all sides. -/
theorem wt_interior_le (hq : 2 ≤ q) (hσ : Paired D σ) (z : Fin (L ^ D)) {ρ a s R : ℕ} (hR : ρ + s ≤ R)
    (hL : 2 * R + 2 ≤ L) (hcut : cuts z R = ∅) {A : Finset (Fin (L ^ D))} (hA : A ⊆ box z ρ) :
    wt (q : ℝ) (slab L D σ (2 * D * a) s) A ≤ supWeight q σ s := by
  sorry

end StrongDesign.GridAdditive.Side

end
