import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import Designs.KCopies.Step2GatesToRegion.PathGapValue

/-!
# The two layers of gates on a path

The edges `(s i, s (i + 1))` of a path of `b` sites split into those with `i` even and those with `i` odd. Each of the
two layers consists of disjoint gates. The library `PathGap` bounds the distance between the product of the two layer
twirls and the twirl of the whole path. This file transfers that bound to the gates of a circuit on `n` sites, for every
sector `(p, p')` and every reference `α`.

## Main results

* `chanList_chanList_of_subset`: a list of disjoint gates absorbs every list of gates taken from it;
* `chanList_eq_self_of_fixed`, `chanList_eq_gateCE_of_fixed`: a list of disjoint gates acts on `V` like its gate `e`, if
  all its other gates fix `V`;
* `parityIdx`, `parityLayer`, `pairwise_parityLayer_reverse`: the two layers, and that their gates are disjoint;
* **`hsN_parityLayers_sub_blockTwirl_le`**: a bound `‖E_even E_odd − G‖ ≤ c` of the library `PathGap` holds for the two
  layers of a path of sites and its block twirl.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Let `S w` be linear maps that preserve the summed Hilbert–Schmidt pairing. If `‖S w Y‖² ≤ C ‖S w X‖²` for every `w`,
then `‖Y‖² ≤ C ‖X‖²`. -/
theorem hsN_le_of_slices {ι κ W : Type*} [Fintype ι] [Fintype κ] [Fintype W]
    (S : W → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hS : ∀ X Y : Matrix ι ι ℂ, ∑ w, ((S w X)ᴴ * S w Y).trace = (Xᴴ * Y).trace) {C : ℝ} (X Y : Matrix ι ι ℂ)
    (h : ∀ w, hsN (S w Y) ≤ C * hsN (S w X)) : hsN Y ≤ C * hsN X := by
  have hre : ∀ Z : Matrix ι ι ℂ, hsN Z = ∑ w, hsN (S w Z) := fun Z => by
    show (Zᴴ * Z).trace.re = ∑ w, ((S w Z)ᴴ * S w Z).trace.re
    rw [← hS Z Z, Complex.re_sum]
  rw [hre X, hre Y, mul_sum]
  exact sum_le_sum fun w _ => h w

/-! ## Lists of disjoint gates -/

section Lists

variable {n q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A list of disjoint gates absorbs the twirl of each of its gates. -/
theorem chanList_gateCE_of_mem {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) {e : Edge n}
    (he : e ∈ l) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (gateCE p p' α e X) = chanList p p' α l X := by
  induction l generalizing X with
  | nil => exact absurd he List.not_mem_nil
  | cons f l ih =>
    rw [List.pairwise_cons] at hl
    rw [chanList_cons, chanList_cons]
    rcases List.mem_cons.1 he with h | h
    · rw [h, (isCondExp_gateCE (q := q) p p' α f).idem]
    · rw [gateCE_comm p p' α (hl.1 e h), ih hl.2 h]

/-- A list of disjoint gates absorbs every list of gates taken from it. -/
theorem chanList_chanList_of_subset {l l' : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f)
    (hsub : ∀ e ∈ l', e ∈ l) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (chanList p p' α l' X) = chanList p p' α l X := by
  induction l' generalizing X with
  | nil => rfl
  | cons e l' ih =>
    rw [chanList_cons, ih fun f hf => hsub f (List.mem_cons_of_mem e hf),
      chanList_gateCE_of_mem hl (hsub e List.mem_cons_self)]

/-- A list of gates that all fix `V` fixes `V`. -/
theorem chanList_eq_self_of_fixed {l : List (Edge n)} {V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (h : ∀ f ∈ l, gateCE p p' α f V = V) : chanList p p' α l V = V := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [chanList_cons, h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem f hg)]

/-- If `e` belongs to a list of disjoint gates and all other gates of the list fix `V`, the list acts on `V` like the
gate `e`. -/
theorem chanList_eq_gateCE_of_fixed {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) {e : Edge n}
    (he : e ∈ l) {V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (h : ∀ f ∈ l, f ≠ e → gateCE p p' α f V = V) : chanList p p' α l V = gateCE p p' α e V := by
  induction l with
  | nil => exact absurd he List.not_mem_nil
  | cons f l ih =>
    rw [List.pairwise_cons] at hl
    rw [chanList_cons]
    by_cases hf : f = e
    · subst hf
      refine chanList_eq_self_of_fixed fun g hg => ?_
      have hT : ¬ Touches f g := hl.1 g hg
      have hgf : g ≠ f := fun e => hT (by rw [e]; exact Or.inl rfl)
      rw [← gateCE_comm p p' α hT, h g (List.mem_cons_of_mem f hg) hgf]
    · rw [h f List.mem_cons_self hf]
      exact ih hl.2 ((List.mem_cons.1 he).resolve_left (Ne.symm hf)) fun g hg => h g (List.mem_cons_of_mem f hg)

/-- The adjoint relation for a list of gates that all fix `V`: `⟨P_l X, V⟩ = ⟨X, V⟩`. -/
theorem trace_chanList_mul_of_fixed {l : List (Edge n)} {V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (h : ∀ f ∈ l, gateCE p p' α f V = V) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ((chanList p p' α l X)ᴴ * V).trace = (Xᴴ * V).trace := by
  induction l generalizing X with
  | nil => rfl
  | cons f l ih =>
    rw [chanList_cons, ih fun g hg => h g (List.mem_cons_of_mem f hg),
      ← (isCondExp_gateCE (q := q) p p' α f).map_conjTranspose, (isCondExp_gateCE (q := q) p p' α f).trace_mul,
      h f List.mem_cons_self]

end Lists

/-! ## The even and the odd edges of a path -/

section Parity

variable {n b q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The positions `i < b − 1` with `i % 2 = r`, in increasing order. -/
def parityIdx (b r : ℕ) : List (Fin (b - 1)) := (List.finRange (b - 1)).filter fun i => i.1 % 2 = r

/-- The edges `(s i, s (i + 1))` of the path `s` with `i % 2 = r`. -/
def parityLayer (s : Fin b ↪ Fin n) (r : ℕ) : List (Edge n) := (parityIdx b r).map (blockEdge s)

/-- Membership in `parityIdx b r` is the parity condition. -/
theorem mem_parityIdx {r : ℕ} {i : Fin (b - 1)} : i ∈ parityIdx b r ↔ i.1 % 2 = r := PathGap.mem_layer

/-- `parityIdx b r` has no repeated entries. -/
theorem nodup_parityIdx (b r : ℕ) : (parityIdx b r).Nodup := (List.nodup_finRange _).filter _

/-- Two different path edges of the same parity have no common site. -/
theorem not_touches_blockEdge (s : Fin b ↪ Fin n) {i j : Fin (b - 1)} (h : i ≠ j) (hp : i.1 % 2 = j.1 % 2) :
    ¬ Touches (blockEdge s i) (blockEdge s j) := by
  have h' : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  unfold Touches blockEdge mapEdge pathEdge
  simp only [s.injective.eq_iff, Fin.mk.injEq]
  omega

/-- The path edges over a list of distinct positions of the same parity are pairwise disjoint. -/
theorem pairwise_map_blockEdge (s : Fin b ↪ Fin n) {r : ℕ} {l : List (Fin (b - 1))} (hl : l.Nodup)
    (hr : ∀ i ∈ l, i.1 % 2 = r) : (l.map (blockEdge s)).Pairwise fun e f => ¬ Touches e f := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun e he => ?_, ih hl.2 fun j hj => hr j (List.mem_cons_of_mem i hj)⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact not_touches_blockEdge s (fun h => hl.1 (by rw [h]; exact hj))
      ((hr i List.mem_cons_self).trans (hr j (List.mem_cons_of_mem i hj)).symm)

/-- The gates of `parityLayer s r` are pairwise disjoint. -/
theorem pairwise_parityLayer (s : Fin b ↪ Fin n) (r : ℕ) :
    (parityLayer s r).Pairwise fun e f => ¬ Touches e f :=
  pairwise_map_blockEdge s (nodup_parityIdx b r) fun _ hi => mem_parityIdx.1 hi

/-- The gates of `parityLayer s r` in decreasing order are pairwise disjoint. -/
theorem pairwise_parityLayer_reverse (s : Fin b ↪ Fin n) (r : ℕ) :
    ((parityIdx b r).reverse.map (blockEdge s)).Pairwise fun e f => ¬ Touches e f :=
  pairwise_map_blockEdge s (List.nodup_reverse.2 (nodup_parityIdx b r)) fun _ hi =>
    mem_parityIdx.1 (List.mem_reverse.1 hi)

/-- The slices turn a composition of twirls over path edges into the composition of the edge twirls of `PathGap`. -/
theorem sliceMap_chanList_reverse (s : Fin b ↪ Fin n) (w : RestReg s p p' α q × RestReg s p p' α q)
    (l : List (Fin (b - 1))) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w (chanList p p' α (l.reverse.map (blockEdge s)) X) =
      l.foldr (fun i Y => PathGap.edgeTwirl q (p + p') i Y) (sliceMap (sliceEquiv s p p' α q) w X) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := sliceMap_groupTwirl_edge s p p' α w i ((parRepA p p' α).comp (gateRep (blockEdge s i))) (fun _ => rfl)
      (chanList p p' α (l.reverse.map (blockEdge s)) X)
    rw [ih] at h
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, chanList_append, chanList_cons, chanList_nil,
      List.foldr_cons]
    exact h

/-- The slices turn the twirl of a parity layer into the layer twirl of `PathGap`. -/
theorem sliceMap_parityLayer (s : Fin b ↪ Fin n) (w : RestReg s p p' α q × RestReg s p p' α q) (r : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w (chanList p p' α ((parityIdx b r).reverse.map (blockEdge s)) X) =
      PathGap.layerTwirl q (p + p') b r (sliceMap (sliceEquiv s p p' α q) w X) :=
  sliceMap_chanList_reverse s w (parityIdx b r) X

/-- **The brickwork bound on the `(p, p')` register**: the bound `‖E_even E_odd − G‖ ≤ c` on the path of `b` sites with
`p + p'` copies gives the same bound for the two parity layers of a path `s` and its block twirl. -/
theorem hsN_parityLayers_sub_blockTwirl_le (s : Fin b ↪ Fin n) {c : ℝ}
    (h : PathGap.BrickworkBound q (p + p') b c) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α ((parityIdx b 0).reverse.map (blockEdge s))
        (chanList p p' α ((parityIdx b 1).reverse.map (blockEdge s)) X) - blockTwirl s p p' α X) ≤
      c ^ 2 * hsN X := by
  refine hsN_le_of_slices (fun w => sliceMap (sliceEquiv s p p' α q) w) (fun Y Z => sum_trace_sliceMap _ Y Z) X _
    fun w => ?_
  show hsN (sliceMap (sliceEquiv s p p' α q) w (_ - blockTwirl s p p' α X)) ≤
    c ^ 2 * hsN (sliceMap (sliceEquiv s p p' α q) w X)
  rw [map_sub, sliceMap_parityLayer, sliceMap_parityLayer, sliceMap_blockTwirl]
  exact h (sliceMap (sliceEquiv s p p' α q) w X)

end Parity

end StrongKDesign

end
