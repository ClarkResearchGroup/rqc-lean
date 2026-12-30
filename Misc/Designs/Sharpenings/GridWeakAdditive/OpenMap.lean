import Misc.Designs.Sharpenings.GridWeak.Conflicts
import Misc.Designs.Sharpenings.TorusWeakRel.TorusMap
import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# The open grid and the infinite grid

* `schedAct_slab`: the circuit on the open grid as a set process; `opartner` leaves the sites without a gate fixed.
* `proj_opartner`: away from the sides this is the process of the infinite grid.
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

/-- The `i`-th coordinate of the partner on the infinite grid. -/
private theorem partner_lift_self (i : Fin D) (p : Fin 2) (x : Fin (L ^ D)) :
    brickPartner i p (lift x) i = if (dg x i : ℤ) % 2 = (p.1 : ℤ) then (dg x i : ℤ) + 1 else (dg x i : ℤ) - 1 :=
  TorusWeak.partner_self i p (lift x)

/-- If the partner of `x` has `i`-th coordinate `b` inside the grid, then `opartner` moves only this coordinate. -/
private theorem opartner_eq [NeZero L] {i : Fin D} {p : Fin 2} {x : Fin (L ^ D)} {b : ℕ} (hb : b < L)
    (h : brickPartner i p (lift x) i = (b : ℤ)) : opartner i p x = GridWeak.st x i b := by
  have hc : 0 ≤ brickPartner i p (lift x) i ∧ brickPartner i p (lift x) i < L := by
    rw [h]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  rw [opartner, ite_eq_left hc]
  refine GridWeak.dg_ext fun j => ?_
  have h1 := TorusWeak.dg_proj (L := L) (brickPartner i p (lift x)) j
  by_cases hj : j = i
  · subst hj
    rw [h, Int.emod_eq_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb)] at h1
    rw [GridWeak.dg_st_self x j hb]
    exact_mod_cast h1
  · have h2 : brickPartner i p (lift x) j = (dg x j : ℤ) := TorusWeak.partner_of_ne i p (lift x) hj
    have h3 := GridWeak.dg_lt x j
    rw [h2, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h3)] at h1
    rw [GridWeak.dg_st_ne x hj]
    exact_mod_cast h1

/-- `opartner` exchanges the ends of each gate of the layer. -/
private theorem opartner_gate [NeZero L] {i : Fin D} {p : Fin 2} {e : Edge (L ^ D)}
    (he : e ∈ StrongDesign.brickLayer L D i p) : opartner i p e.1.1 = e.1.2 ∧ opartner i p e.1.2 = e.1.1 := by
  obtain ⟨hp, hlt, h2⟩ := GridWeak.of_gate he
  have hp2 := p.2
  constructor
  · rw [h2]
    refine opartner_eq hlt ?_
    rw [partner_lift_self, ite_eq_left (by omega)]
    push_cast
    rfl
  · have h3 : dg e.1.2 i = dg e.1.1 i + 1 := by rw [h2, GridWeak.dg_st_self _ _ hlt]
    have h4 : opartner i p e.1.2 = GridWeak.st e.1.2 i (dg e.1.1 i) := by
      refine opartner_eq (GridWeak.dg_lt _ _) ?_
      rw [partner_lift_self, h3, ite_eq_right (by omega)]
      push_cast
      ring
    rw [h4, h2, GridWeak.st_st _ _ _ (GridWeak.dg_lt _ _), GridWeak.st_dg]

/-- A site that no gate of the layer touches is fixed by `opartner`. -/
private theorem opartner_fix [NeZero L] {i : Fin D} {p : Fin 2} {x : Fin (L ^ D)}
    (hx : ∀ e ∈ StrongDesign.brickLayer L D i p, x ≠ e.1.1 ∧ x ≠ e.1.2) : opartner i p x = x := by
  by_cases hc : 0 ≤ brickPartner i p (lift x) i ∧ brickPartner i p (lift x) i < L
  swap
  · rw [opartner, ite_eq_right hc]
  exfalso
  have hp2 := p.2
  have hxL := GridWeak.dg_lt x i
  rw [partner_lift_self] at hc
  by_cases hp : (dg x i : ℤ) % 2 = (p.1 : ℤ)
  · rw [ite_eq_left hp] at hc
    obtain ⟨e, he, h1, -⟩ := GridWeak.exists_gate (j := i) (p := p) (x := x) (by omega) (by omega)
    exact (hx e he).1 h1.symm
  · rw [ite_eq_right hp] at hc
    have hy : dg x i - 1 < L := by omega
    have h3 : dg (GridWeak.st x i (dg x i - 1)) i = dg x i - 1 := GridWeak.dg_st_self _ _ hy
    obtain ⟨e, he, -, h2⟩ := GridWeak.exists_gate (j := i) (p := p) (x := GridWeak.st x i (dg x i - 1))
      (by rw [h3]; omega) (by rw [h3]; omega)
    have h4 : dg x i - 1 + 1 = dg x i := by omega
    rw [h3, h4, GridWeak.st_st _ _ _ hxL, GridWeak.st_dg] at h2
    exact (hx e he).2 h2.symm

/-- The layers of the open grid as a set process. -/
theorem schedAct_slab [NeZero L] (a s : ℕ) (f : Finset (Fin (L ^ D)) → ℝ) :
    schedAct (q : ℝ) (slab L D σ a s) f =
      run (hop q) ((List.range' a s).map fun t => opartner (σ t).1 (σ t).2) f :=
  StrongDesign.TorusWeak.schedAct_layers (q := (q : ℝ))
    (fun t => StrongDesign.brickLayer L D (σ t).1 (σ t).2) (fun t => opartner (σ t).1 (σ t).2)
    (fun _ => ⟨StrongDesign.GridDBrick.brickLayer_pairwise _ _, fun _ he => opartner_gate he,
      fun _ hx => opartner_fix hx⟩) (List.range' a s) f

/-- Away from the sides. -/
theorem proj_opartner [NeZero L] (i : Fin D) (p : Fin 2) {v : Fin D → ℤ} (hv : ∀ j, 0 < v j ∧ v j + 1 < L) :
    TorusWeak.proj L D (brickPartner i p v) = opartner i p (TorusWeak.proj L D v) := by
  have hl : lift (TorusWeak.proj L D v) = v := funext fun j => by
    have h := hv j
    change ((dg (TorusWeak.proj L D v) j : ℕ) : ℤ) = v j
    rw [TorusWeak.dg_proj, Int.emod_eq_of_lt (by omega) (by omega)]
  have h := hv i
  have hc : 0 ≤ brickPartner i p v i ∧ brickPartner i p v i < L := by
    rw [TorusWeak.partner_self]
    split_ifs <;> omega
  rw [opartner, hl, ite_eq_left hc]

end StrongDesign.GridAdditive.Side

end
