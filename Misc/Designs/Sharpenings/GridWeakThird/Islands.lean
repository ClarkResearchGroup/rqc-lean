import Misc.Designs.Sharpenings.GridWeakThird.Words

/-!
# Islands of bad sites

Let `P` be flat off `J`. A site of `J` is tame if one of the `m` rings of width `w` around it contains no site of `J`. In
dimension `D ≥ 2` a ring is connected, so a ring without bad sites is inside one block of `P`.

`exists_islands`: the tame sites of `J` that are not in the block of their ring lie in sets `S x`, the islands. The
neighbourhood of `S x` up to the distance `h ≤ w` consists of `S x` and sites of one block `G x`. Different islands are at a
distance of more than `h`.

## Proof

For a tame site `x` choose the first ring without bad sites. Let `I x` be the box inside it, `R x` the ring, and `B x` the
block that contains `R x`. Consider the sites `x` for which `I x` is maximal under inclusion.

1. If `y ∈ I x'` is in `I x ∪ R x`, for `x` and `x'` maximal, then `B x = B x'`: the rings have a common site. Otherwise the
   ring `R x'` is inside `I x` or disjoint from it, because it is connected. In the first case `I x'` is a proper part of
   `I x`. In the second case, and in the same case with `x` and `x'` exchanged, `y` is in both boxes. The box
   `I x ∪ R x` is connected and contains `y ∈ I x'` and the sites of `R x`, which are not in `I x'`. So it has an edge
   that enters `I x'`, and the outer end of this edge is in both rings.
2. `S x` is the set of the sites of `I x` that are not in `B x` and not in `I x'` for a maximal `x' < x`.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)

variable {L D : ℕ}

/-! ## Boxes and rings -/

private theorem mem_box_self (x : Fin (L ^ D)) (ρ : ℕ) : x ∈ box x ρ :=
  GridWeak.mem_box.2 fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private theorem mem_box_swap {x z : Fin (L ^ D)} {ρ : ℕ} (h : x ∈ box z ρ) : z ∈ box x ρ :=
  GridWeak.mem_box.2 fun i => (GridWeak.mem_box.1 h i).symm

private theorem mem_box_add {x y z : Fin (L ^ D)} {a b : ℕ} (hx : x ∈ box z a) (hy : y ∈ box x b) :
    y ∈ box z (a + b) :=
  GridWeak.mem_box.2 fun i => by
    have h1 := GridWeak.mem_box.1 hx i
    have h2 := GridWeak.mem_box.1 hy i
    omega

private theorem mem_ann {x v : Fin (L ^ D)} {w i : ℕ} :
    v ∈ ann x w i ↔ v ∈ box x ((i + 1) * w) ∧ v ∉ box x (i * w) := by
  rw [ann, mem_sdiff]

private theorem ring_lt {w : ℕ} (hw : 1 ≤ w) (i : ℕ) : i * w < (i + 1) * w := by
  rw [add_mul, one_mul]
  omega

/-- If a site is in two blocks of a partition, then the blocks are equal. -/
theorem validP_block_unique {n : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) {A B : Finset (Fin n)} (hA : A ∈ P)
    (hB : B ∈ P) {u : Fin n} (hu : u ∈ A) (hu' : u ∈ B) : A = B := by
  by_contra hne
  exact Finset.disjoint_left.1 (hP.disjoint_of_ne hA hB hne) hu hu'

/-- One step from `x` towards `y`. -/
private theorem exists_toward {x y : Fin (L ^ D)} (hxy : x ≠ y) : ∃ w : Fin (L ^ D), gridDAdj L D x w ∧
    (∀ j, (dg x j ≤ dg w j ∧ dg w j ≤ dg y j) ∨ (dg y j ≤ dg w j ∧ dg w j ≤ dg x j)) ∧
    ∑ j, ((dg w j - dg y j) + (dg y j - dg w j)) < ∑ j, ((dg x j - dg y j) + (dg y j - dg x j)) := by
  obtain ⟨u, rfl⟩ := finFunctionFinEquiv.surjective x
  obtain ⟨v, rfl⟩ := finFunctionFinEquiv.surjective y
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
    by_contra hc
    push Not at hc
    exact hxy (by rw [funext hc])
  have hi' : (u i).1 ≠ (v i).1 := fun e => hi (Fin.ext e)
  obtain ⟨t, ht⟩ : ∃ t : Fin L, ((u i).1 + 1 = t.1 ∧ t.1 ≤ (v i).1) ∨ (t.1 + 1 = (u i).1 ∧ (v i).1 ≤ t.1) := by
    have h1 := (u i).2
    have h2 := (v i).2
    rcases Nat.lt_or_gt_of_ne hi' with h3 | h3
    · have h4 : (u i).1 + 1 < L := by omega
      exact ⟨⟨(u i).1 + 1, h4⟩, Or.inl ⟨rfl, h3⟩⟩
    · have h4 : (u i).1 - 1 < L := by omega
      have h5 : (u i).1 - 1 + 1 = (u i).1 := by omega
      have h6 : (v i).1 ≤ (u i).1 - 1 := by omega
      exact ⟨⟨(u i).1 - 1, h4⟩, Or.inr ⟨h5, h6⟩⟩
  obtain ⟨x', hx'⟩ : ∃ x' : Fin (L ^ D), x' = finFunctionFinEquiv (Function.update u i t) := ⟨_, rfl⟩
  have hs : dg x' i = t.1 := by rw [hx', GridWeak.dg_equiv, Function.update_self]
  have ho : ∀ j, j ≠ i → dg x' j = (u j).1 := fun j hj => by
    rw [hx', GridWeak.dg_equiv, Function.update_of_ne hj]
  have hu : ∀ j, dg (finFunctionFinEquiv u) j = (u j).1 := fun j => GridWeak.dg_equiv u j
  have hv : ∀ j, dg (finFunctionFinEquiv v) j = (v j).1 := fun j => GridWeak.dg_equiv v j
  refine ⟨x', ⟨i, fun j hj => ?_, ?_⟩, fun j => ?_, ?_⟩
  · change dg (finFunctionFinEquiv u) j = dg x' j
    rw [hu, ho j hj]
  · change dg (finFunctionFinEquiv u) i + 1 = dg x' i ∨ dg x' i + 1 = dg (finFunctionFinEquiv u) i
    rw [hu, hs]
    exact ht.imp And.left And.left
  · rw [hu, hv]
    rcases eq_or_ne j i with hj | hj
    · rw [hj, hs]
      omega
    · rw [ho j hj]
      omega
  · refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [hu, hv]
      rcases eq_or_ne j i with hj | hj
      · rw [hj, hs]
        omega
      · exact le_of_eq (by rw [ho j hj])
    · rw [hu, hv, hs]
      omega

/-- A box is connected: between a site `u` outside `A` and a site `y` in `A` there is an edge into `A`. -/
private theorem exists_edge_box {z : Fin (L ^ D)} {ρ : ℕ} {A : Finset (Fin (L ^ D))} {y : Fin (L ^ D)}
    (hy : y ∈ box z ρ) (hyA : y ∈ A) : ∀ (N : ℕ) (u : Fin (L ^ D)),
      ∑ j, ((dg u j - dg y j) + (dg y j - dg u j)) ≤ N → u ∈ box z ρ → u ∉ A →
        ∃ v v', v ∈ box z ρ ∧ v' ∈ box z ρ ∧ v ∉ A ∧ v' ∈ A ∧ gridDAdj L D v v' := by
  intro N
  induction N with
  | zero =>
    intro u hN hu huA
    have hne : u ≠ y := fun e => huA (by rw [e]; exact hyA)
    obtain ⟨w, -, -, hw⟩ := exists_toward hne
    exact absurd (hw.trans_le hN) (Nat.not_lt_zero _)
  | succ N ih =>
    intro u hN hu huA
    have hne : u ≠ y := fun e => huA (by rw [e]; exact hyA)
    obtain ⟨w, hadj, hbet, hw⟩ := exists_toward hne
    have hwb : w ∈ box z ρ := GridWeak.mem_box.2 fun j => by
      have h1 := GridWeak.mem_box.1 hu j
      have h2 := GridWeak.mem_box.1 hy j
      have h3 := hbet j
      omega
    by_cases hwA : w ∈ A
    · exact ⟨u, w, hu, hwb, huA, hwA, hadj⟩
    · exact ih w (Nat.le_of_lt_succ (hw.trans_le hN)) hwb hwA

/-- A nonempty set in a box that is smaller than the grid has an edge to its complement. -/
theorem exists_edge_of_subset_box (hD : 2 ≤ D) {x : Fin (L ^ D)} {ρ b : ℕ} (hρ : ρ < b) (hb : 2 * b + 2 ≤ L)
    {S : Finset (Fin (L ^ D))} (hS : S ⊆ box x ρ) (hS0 : S.Nonempty) :
    ∃ v v', v ∉ S ∧ v' ∈ S ∧ gridDAdj L D v v' := by
  obtain ⟨y, hy⟩ := hS0
  obtain ⟨u, hu⟩ := (GridWeak.shell_connected hD (z := x) hρ hb (fun _ => ()) fun _ _ _ _ _ => rfl).1
  rw [mem_sdiff] at hu
  obtain ⟨v, v', -, -, h1, h2, h3⟩ :=
    exists_edge_box (GridWeak.box_mono x hρ.le (hS hy)) hy _ u le_rfl hu.1 fun hc => hu.2 (hS hc)
  exact ⟨v, v', h1, h2, h3⟩

private theorem ann_nonempty (hD : 2 ≤ D) {w i : ℕ} (hw : 1 ≤ w) (hb : 2 * ((i + 1) * w) + 2 ≤ L) (x : Fin (L ^ D)) :
    (ann x w i).Nonempty := by
  unfold ann
  exact (GridWeak.shell_connected hD (z := x) (ring_lt hw i) hb (fun _ => ()) fun _ _ _ _ _ => rfl).1

/-- A ring that is inside the box of `x` surrounds a smaller box: if all sites at distance between `a + 1` and `b` from `x'`
are in the box of radius `ρ` around `x`, then the box of radius `b` around `x'` is in it too. -/
theorem box_subset_of_ring_subset (hD : 2 ≤ D) {x x' : Fin (L ^ D)} {a b ρ : ℕ} (hab : a < b) (hb : 2 * b + 2 ≤ L)
    (h : box x' b \ box x' a ⊆ box x ρ) : box x' b ⊆ box x ρ := by
  intro y hy
  obtain ⟨v, rfl⟩ := finFunctionFinEquiv.surjective y
  have hv := GridWeak.mem_box.1 hy
  simp only [GridWeak.dg_equiv] at hv
  have hc : ∀ i, ∃ c : Fin L, c.1 = dg x' i + b ∨ c.1 + b = dg x' i := fun i => by
    have h1 := GridWeak.dg_lt x' i
    by_cases h2 : dg x' i + b < L
    · exact ⟨⟨_, h2⟩, Or.inl rfl⟩
    · have h3 : dg x' i - b < L := by omega
      have h4 : dg x' i - b + b = dg x' i := by omega
      exact ⟨⟨dg x' i - b, h3⟩, Or.inr h4⟩
  choose c hc using hc
  have hnt : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
  refine GridWeak.mem_box.2 fun i => ?_
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨p, hp⟩ : ∃ p : Fin (L ^ D), p = finFunctionFinEquiv (Function.update c i (v i)) := ⟨_, rfl⟩
  have hs : dg p i = (v i).1 := by rw [hp, GridWeak.dg_equiv, Function.update_self]
  have ho : ∀ k, k ≠ i → dg p k = (c k).1 := fun k hk => by
    rw [hp, GridWeak.dg_equiv, Function.update_of_ne hk]
  have hmem : p ∈ box x' b \ box x' a := by
    rw [mem_sdiff, GridWeak.mem_box, GridWeak.mem_box]
    refine ⟨fun k => ?_, fun h' => ?_⟩
    · rcases eq_or_ne k i with hk | hk
      · rw [hk, hs]
        exact hv i
      · rw [ho k hk]
        have h1 := hc k
        omega
    · have h1 := h' j
      rw [ho j hji] at h1
      have h2 := hc j
      omega
  have h2 := GridWeak.mem_box.1 (h hmem) i
  rw [hs] at h2
  rw [GridWeak.dg_equiv]
  exact h2

/-- A ring without bad sites is inside one block. -/
theorem exists_block_ann (hD : 2 ≤ D) {w i : ℕ} (hw : 1 ≤ w) (hb : 2 * ((i + 1) * w) + 2 ≤ L)
    {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P) {J : Finset (Fin (L ^ D))} (hJ : FlatOff P J) {x : Fin (L ^ D)}
    (h : Disjoint (ann x w i) J) : ∃ A ∈ P, ann x w i ⊆ A := by
  choose B hBP hB using hP.2
  have hf : ∀ u ∈ box x ((i + 1) * w) \ box x (i * w), ∀ v ∈ box x ((i + 1) * w) \ box x (i * w),
      gridDAdj L D u v → B u = B v := by
    intro u hu v hv huv
    rcases hJ u v huv with ⟨A, hA, hu', hv'⟩ | ⟨huJ, -⟩
    · exact (validP_block_unique hP (hBP u) hA (hB u) hu').trans (validP_block_unique hP hA (hBP v) hv' (hB v))
    · exact absurd huJ (Finset.disjoint_left.1 h (mem_ann.2 (mem_sdiff.1 hu)))
  obtain ⟨⟨u, hu⟩, hconn⟩ := GridWeak.shell_connected hD (z := x) (ring_lt hw i) hb B hf
  refine ⟨B u, hBP u, fun v hv => ?_⟩
  rw [hconn u hu v (mem_sdiff.2 (mem_ann.1 hv))]
  exact hB v

/-- If two rings have no common site and the inner box of the second one is maximal, then the second ring avoids the inner
box of the first one. -/
private theorem ring_avoids_box (hD : 2 ≤ D) {x x' : Fin (L ^ D)} {w i i' : ℕ} (hw : 1 ≤ w)
    (hb' : 2 * ((i' + 1) * w) + 2 ≤ L) (hdis : ∀ v ∈ ann x w i, v ∉ ann x' w i')
    (hmax : box x' (i' * w) ⊆ box x (i * w) → box x (i * w) ⊆ box x' (i' * w)) :
    ∀ v ∈ ann x' w i', v ∉ box x (i * w) := by
  intro v hv hvI
  have key : ∀ u u', u' ∈ ann x' w i' → gridDAdj L D u u' → u ∈ box x (i * w) → u' ∈ box x (i * w) := by
    intro u u' hu' ha h1
    by_contra h2
    exact hdis u' (mem_ann.2 ⟨GridWeak.box_mono x (Nat.succ_le_of_lt (ring_lt hw i)) (GridWeak.mem_box_of_adj ha h1), h2⟩) hu'
  have hf : ∀ u ∈ box x' ((i' + 1) * w) \ box x' (i' * w), ∀ u' ∈ box x' ((i' + 1) * w) \ box x' (i' * w),
      gridDAdj L D u u' → (fun s => s ∈ box x (i * w)) u = (fun s => s ∈ box x (i * w)) u' := by
    intro u hu u' hu' ha
    exact propext ⟨key u u' (mem_ann.2 (mem_sdiff.1 hu')) ha,
      key u' u (mem_ann.2 (mem_sdiff.1 hu)) (GridD.gridDAdj_symm ha)⟩
  have hall : box x' ((i' + 1) * w) \ box x' (i' * w) ⊆ box x (i * w) := by
    intro u hu
    have h1 := (GridWeak.shell_connected hD (z := x') (ring_lt hw i') hb' (fun s => s ∈ box x (i * w)) hf).2 v
      (mem_sdiff.2 (mem_ann.1 hv)) u hu
    exact Eq.mp h1 hvI
  have hsub := box_subset_of_ring_subset hD (ring_lt hw i') hb' hall
  exact (mem_ann.1 hv).2 (hmax ((GridWeak.box_mono x' (ring_lt hw i').le).trans hsub) hvI)

/-- The blocks of two rings with maximal inner boxes agree, if the second inner box meets the first outer box. -/
private theorem block_eq_of_boxes (hD : 2 ≤ D) {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P)
    {x x' y : Fin (L ^ D)} {w i i' : ℕ} (hw : 1 ≤ w) (hb : 2 * ((i + 1) * w) + 2 ≤ L)
    (hb' : 2 * ((i' + 1) * w) + 2 ≤ L) {B B' : Finset (Fin (L ^ D))} (hB : B ∈ P) (hB' : B' ∈ P)
    (hR : ann x w i ⊆ B) (hR' : ann x' w i' ⊆ B')
    (hmax : box x' (i' * w) ⊆ box x (i * w) → box x (i * w) ⊆ box x' (i' * w))
    (hmax' : box x (i * w) ⊆ box x' (i' * w) → box x' (i' * w) ⊆ box x (i * w))
    (hy : y ∈ box x ((i + 1) * w)) (hy' : y ∈ box x' (i' * w)) : B = B' := by
  by_contra hne
  have hdis : ∀ v ∈ ann x w i, v ∉ ann x' w i' := fun v hv hv' =>
    hne (validP_block_unique hP hB hB' (hR hv) (hR' hv'))
  have h1 := ring_avoids_box hD hw hb' hdis hmax
  have h2 := ring_avoids_box hD hw hb (fun v hv hv' => hdis v hv' hv) hmax'
  obtain ⟨u, hu⟩ := ann_nonempty hD hw hb x
  obtain ⟨v, v', hv, -, hvA, hvA', ha⟩ := exists_edge_box hy hy' _ u le_rfl (mem_ann.1 hu).1 (h2 u hu)
  have hvR : v ∈ ann x' w i' := mem_ann.2
    ⟨GridWeak.box_mono x' (Nat.succ_le_of_lt (ring_lt hw i'))
      (GridWeak.mem_box_of_adj (GridD.gridDAdj_symm ha) hvA'), hvA⟩
  exact hdis v (mem_ann.2 ⟨hv, h1 v hvR⟩) hvR

private theorem mem_wild {J : Finset (Fin (L ^ D))} {m w : ℕ} {x : Fin (L ^ D)} :
    x ∈ wild J m w ↔ x ∈ J ∧ ¬ Tame J m w x := by
  unfold wild
  exact @mem_filter _ _ (_) _ _

/-- **The islands.** -/
theorem exists_islands (hD : 2 ≤ D) {m w h : ℕ} (hw : 1 ≤ w) (hh : h ≤ w) (hL : 2 * (m * w) + 2 ≤ L)
    {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P) {J : Finset (Fin (L ^ D))} (hJ : FlatOff P J) :
    ∃ S G : Fin (L ^ D) → Finset (Fin (L ^ D)), (∀ x, S x ⊆ box x (m * w)) ∧
      (∀ x, (S x).Nonempty → G x ∈ P ∧ (G x).Nonempty ∧ Disjoint (S x) (G x) ∧ thick (S x) h ⊆ S x ∪ G x) ∧
      (∀ x x', x ≠ x' → Disjoint (thick (S x) h) (S x')) ∧
      ∀ y y', gridDAdj L D y y' →
        Together P y y' ∨ (y ∈ wild J m w ∧ y' ∈ wild J m w) ∨ ∃ x, y ∈ S x ∨ y' ∈ S x := by
  classical
  have hmw : ∀ i, i < m → (i + 1) * w ≤ m * w := fun i hi => Nat.mul_le_mul (Nat.succ_le_of_lt hi) le_rfl
  have hiw : ∀ i, i < m → 2 * ((i + 1) * w) + 2 ≤ L := fun i hi => by
    have h1 := hmw i hi
    omega
  -- the first ring without bad sites, and its block
  have hch : ∀ x, ∃ (i : ℕ) (B : Finset (Fin (L ^ D))), Tame J m w x → i < m ∧ B ∈ P ∧ ann x w i ⊆ B := fun x => by
    by_cases hx : Tame J m w x
    · obtain ⟨i, hi, hd⟩ := hx
      obtain ⟨A, hA, hs⟩ := exists_block_ann hD hw (hiw i hi) hP hJ hd
      exact ⟨i, A, fun _ => ⟨hi, hA, hs⟩⟩
    · exact ⟨0, ∅, fun hc => absurd hc hx⟩
  choose r B hrB using hch
  have hgrow : ∀ x : Fin (L ^ D), ∀ a ≤ w, r x * w + a ≤ (r x + 1) * w := fun x a ha => by
    rw [add_mul, one_mul]
    omega
  -- the sites whose box is maximal
  obtain ⟨M, hM⟩ : ∃ M : Fin (L ^ D) → Prop, ∀ x, M x ↔ (x ∈ J ∧ Tame J m w x) ∧ ∀ x', x' ∈ J → Tame J m w x' →
      box x (r x * w) ⊆ box x' (r x' * w) → box x' (r x' * w) ⊆ box x (r x * w) := ⟨_, fun _ => Iff.rfl⟩
  have hMB : ∀ x, M x → r x < m ∧ B x ∈ P ∧ ann x w (r x) ⊆ B x := fun x hx => hrB x ((hM x).1 hx).1.2
  have hclaim : ∀ x x' y, M x → M x' → y ∈ box x ((r x + 1) * w) → y ∈ box x' (r x' * w) → B x = B x' := by
    intro x x' y hx hx' hy hy'
    obtain ⟨h1, h2, h3⟩ := hMB x hx
    obtain ⟨h1', h2', h3'⟩ := hMB x' hx'
    obtain ⟨⟨hxJ, hxT⟩, hxm⟩ := (hM x).1 hx
    obtain ⟨⟨hxJ', hxT'⟩, hxm'⟩ := (hM x').1 hx'
    exact block_eq_of_boxes hD hP hw (hiw _ h1) (hiw _ h1') h2 h2' h3 h3' (hxm' x hxJ hxT) (hxm x' hxJ' hxT') hy hy'
  obtain ⟨S, hS⟩ : ∃ S : Fin (L ^ D) → Finset (Fin (L ^ D)), ∀ x y, y ∈ S x ↔
      M x ∧ y ∈ box x (r x * w) ∧ y ∉ B x ∧ ∀ x', M x' → x' < x → y ∉ box x' (r x' * w) :=
    ⟨fun x => univ.filter fun y => M x ∧ y ∈ box x (r x * w) ∧ y ∉ B x ∧
      ∀ x', M x' → x' < x → y ∉ box x' (r x' * w), fun x y => by simp only [mem_filter, mem_univ, true_and]⟩
  -- what is near an island and not in its block is in the island
  have hiso : ∀ x y z, y ∈ S x → z ∈ box y h → z ∈ box x ((r x + 1) * w) ∧ (z ∈ S x ∨ z ∈ B x) := by
    intro x y z hy hz
    obtain ⟨hx, hyI, hyB, hymin⟩ := (hS x y).1 hy
    obtain ⟨h1, h2, h3⟩ := hMB x hx
    have hz1 : z ∈ box x ((r x + 1) * w) := GridWeak.box_mono x (hgrow x h hh) (mem_box_add hyI hz)
    refine ⟨hz1, ?_⟩
    by_contra hc
    obtain ⟨hc1, hc2⟩ := not_or.1 hc
    have hzI : z ∈ box x (r x * w) := by
      by_contra hzI
      exact hc2 (h3 (mem_ann.2 ⟨hz1, hzI⟩))
    refine hc1 ((hS x z).2 ⟨hx, hzI, hc2, fun x' hx' hlt hzI' => ?_⟩)
    obtain ⟨h1', h2', h3'⟩ := hMB x' hx'
    have hy1 : y ∈ box x' ((r x' + 1) * w) :=
      GridWeak.box_mono x' (hgrow x' h hh) (mem_box_add hzI' (mem_box_swap hz))
    have hBB := hclaim x' x y hx' hx hy1 hyI
    refine hymin x' hx' hlt ?_
    by_contra hyI'
    refine hyB ?_
    rw [← hBB]
    exact h3' (mem_ann.2 ⟨hy1, hyI'⟩)
  have hmaxex : ∀ y ∈ J, Tame J m w y → ∃ x, M x ∧ y ∈ box x (r x * w) := by
    intro y hyJ hyT
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
      (univ.filter fun x => (x ∈ J ∧ Tame J m w x) ∧ y ∈ box x (r x * w)) (fun x => (box x (r x * w)).card)
      ⟨y, mem_filter.2 ⟨mem_univ _, ⟨hyJ, hyT⟩, mem_box_self y _⟩⟩
    obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
    refine ⟨x, (hM x).2 ⟨hx1, fun x' hJ' hT' hsub => ?_⟩, hx2⟩
    have hle := hmax x' (mem_filter.2 ⟨mem_univ _, ⟨hJ', hT'⟩, hsub hx2⟩)
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm.subset
  have hminex : ∀ y, (∃ x, M x ∧ y ∈ box x (r x * w)) →
      ∃ x, M x ∧ y ∈ box x (r x * w) ∧ ∀ x', M x' → x' < x → y ∉ box x' (r x' * w) := by
    rintro y ⟨x₀, hx₀, hy₀⟩
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (univ.filter fun x => M x ∧ y ∈ box x (r x * w)) (fun x => x)
      ⟨x₀, mem_filter.2 ⟨mem_univ _, hx₀, hy₀⟩⟩
    obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
    refine ⟨x, hx1, hx2, fun x' hx' hlt hy' => ?_⟩
    have hle : x ≤ x' := hmin x' (mem_filter.2 ⟨mem_univ _, hx', hy'⟩)
    exact absurd hlt (not_lt.2 hle)
  have hkey : ∀ y y', gridDAdj L D y y' → ¬ Together P y y' → y ∈ J → Tame J m w y → ∃ x, y ∈ S x ∨ y' ∈ S x := by
    intro y y' ha hnt hyJ hyT
    obtain ⟨x, hx, hyI, hymin⟩ := hminex y (hmaxex y hyJ hyT)
    by_cases hyB : y ∈ B x
    swap
    · exact ⟨x, Or.inl ((hS x y).2 ⟨hx, hyI, hyB, hymin⟩)⟩
    obtain ⟨h1, h2, h3⟩ := hMB x hx
    have hyB' : y' ∉ B x := fun hc => hnt ⟨B x, h2, hyB, hc⟩
    have hy1 : y' ∈ box x ((r x + 1) * w) := GridWeak.box_mono x (hgrow x 1 hw) (GridWeak.mem_box_of_adj ha hyI)
    have hyI' : y' ∈ box x (r x * w) := by
      by_contra hc
      exact hyB' (h3 (mem_ann.2 ⟨hy1, hc⟩))
    obtain ⟨x', hx', hyI2, hymin'⟩ := hminex y' ⟨x, hx, hyI'⟩
    have hBB := hclaim x x' y' hx hx' hy1 hyI2
    refine ⟨x', Or.inr ((hS x' y').2 ⟨hx', hyI2, ?_, hymin'⟩)⟩
    rw [← hBB]
    exact hyB'
  refine ⟨S, B, fun x y hy => ?_, fun x hne => ?_, fun x x' hne => ?_, fun y y' ha => ?_⟩
  · obtain ⟨hx, hyI, -, -⟩ := (hS x y).1 hy
    exact GridWeak.box_mono x (Nat.mul_le_mul (hMB x hx).1.le le_rfl) hyI
  · obtain ⟨y, hy⟩ := hne
    have hx := ((hS x y).1 hy).1
    obtain ⟨h1, h2, h3⟩ := hMB x hx
    refine ⟨h2, (ann_nonempty hD hw (hiw _ h1) x).mono h3,
      Finset.disjoint_left.2 fun z hz => ((hS x z).1 hz).2.2.1, fun z hz => ?_⟩
    obtain ⟨y', hy', hzy⟩ := mem_thick.1 hz
    exact mem_union.2 (hiso x y' z hy' hzy).2
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨y, hy, hzy⟩ := mem_thick.1 hz
    obtain ⟨hz1, hz2⟩ := hiso x y z hy hzy
    have hx := ((hS x y).1 hy).1
    obtain ⟨hx', hzI', hzB', hzmin'⟩ := (hS x' z).1 hz'
    have hBB := hclaim x x' z hx hx' hz1 hzI'
    rcases hz2 with h2 | h2
    · obtain ⟨-, hzI, -, hzmin⟩ := (hS x z).1 h2
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact hzmin' x hx hl hzI
      · exact hzmin x' hx' hl hzI'
    · rw [hBB] at h2
      exact hzB' h2
  · by_cases hT : Together P y y'
    · exact Or.inl hT
    refine Or.inr ?_
    obtain ⟨hyJ, hyJ'⟩ := (hJ y y' ha).resolve_left hT
    by_cases hy : Tame J m w y
    · exact Or.inr (hkey y y' ha hT hyJ hy)
    by_cases hy' : Tame J m w y'
    · have hT' : ¬ Together P y' y := fun hc => by
        obtain ⟨A, hA, h1, h2⟩ := hc
        exact hT ⟨A, hA, h2, h1⟩
      obtain ⟨x, hx⟩ := hkey y' y (GridD.gridDAdj_symm ha) hT' hyJ' hy'
      exact Or.inr ⟨x, hx.symm⟩
    · exact Or.inl ⟨mem_wild.2 ⟨hyJ, hy⟩, mem_wild.2 ⟨hyJ', hy'⟩⟩

end StrongKDesign.GridK

end
