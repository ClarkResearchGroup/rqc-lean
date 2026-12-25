import Designs.Strong.Relative.BrickworkNorm
import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.Weak.Relative.HigherMoments.Merging.PathPair
import Misc.Designs.Sharpenings.Sharp1D.RunSum

/-!
# Partitions of a chain into intervals, and layers of gates across their walls

A finite set `S` of integers, the walls, divides the sites `0, …, n - 1` into intervals: the wall `c` separates the
sites `c` and `c + 1`. `wallCE S` is the product of the Haar twirls of these intervals. Integers outside
`0, …, n - 2` have no effect. `cutWord n C` is the list of the gates `(c, c + 1)` with `c ∈ C`.

## Main results

* `hsN_wallCE_mono`: more walls, larger norm. `hsN_wallCE_le`: at most `κ ^ |S|` times the norm of the global twirl.
* `wallCE_chanList_of_avoid`, `chanList_wallCE_of_avoid`: a gate away from the walls is absorbed.
* `wallCE_chainLayer`: from a layer of brickwork, `wallCE S` absorbs all gates except those at the walls.
* **`wallCE_cutWord_wallCE`**: before the gates at the walls `C`, the walls `C` can be replaced by the walls `dil C`,
  the two neighbours of every wall. `wallCE_cutWord_fixed` is the adjoint statement.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.BrickWalls

open StrongDesign

/-! ## Intervals between walls -/

section Blocks

variable {n : ℕ}

/-- The number of walls to the left of the site `x`. -/
def wallIdx (S : Finset ℤ) (x : Fin n) : ℕ := #(S.filter fun c : ℤ => 0 ≤ c ∧ c < (x : ℕ))

/-- The intervals between the walls `S`, as a list of sets of sites. -/
def blocks (n : ℕ) (S : Finset ℤ) : List (Finset (Fin n)) :=
  (List.range (n + 1)).map fun j => univ.filter fun x => wallIdx S x = j

theorem wallIdx_mono (S : Finset ℤ) {x y : Fin n} (h : x ≤ y) : wallIdx S x ≤ wallIdx S y :=
  card_le_card fun c hc => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
    have : (x : ℕ) ≤ (y : ℕ) := h
    exact mem_filter.2 ⟨h1, h2, by omega⟩

/-- Two sites are in the same interval if and only if there is no wall between them. -/
theorem wallIdx_eq_iff {S : Finset ℤ} {x y : Fin n} (h : x ≤ y) :
    wallIdx S x = wallIdx S y ↔ ∀ c ∈ S, ((x : ℕ) : ℤ) ≤ c → (y : ℕ) ≤ c := by
  have hxy : (x : ℕ) ≤ (y : ℕ) := h
  have hsub : (S.filter fun c : ℤ => 0 ≤ c ∧ c < (x : ℕ)) ⊆ S.filter fun c : ℤ => 0 ≤ c ∧ c < (y : ℕ) := fun c hc => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨h1, h2, by omega⟩
  constructor
  · intro he c hc hxc
    by_contra hcy
    have h1 := eq_of_subset_of_card_le hsub he.ge
    have h2 : c ∈ S.filter fun c : ℤ => 0 ≤ c ∧ c < (x : ℕ) := by
      rw [h1]
      exact mem_filter.2 ⟨hc, by omega, by omega⟩
    have := (mem_filter.1 h2).2.2
    omega
  · intro hc
    refine congrArg card (hsub.antisymm fun c h => ?_)
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
    refine mem_filter.2 ⟨h1, h2, ?_⟩
    by_contra h4
    have := hc c h1 (by omega)
    omega

theorem mem_blocks {S : Finset ℤ} {B : Finset (Fin n)} (hB : B ∈ blocks n S) {x y : Fin n} (hx : x ∈ B)
    (hy : y ∈ B) : wallIdx S x = wallIdx S y := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hB
  exact (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm

/-- No wall lies between two sites of an interval. -/
theorem le_of_mem_blocks {S : Finset ℤ} {B : Finset (Fin n)} (hB : B ∈ blocks n S) {x y : Fin n} (hx : x ∈ B)
    (hy : y ∈ B) {c : ℤ} (hc : c ∈ S) (hxc : ((x : ℕ) : ℤ) ≤ c) : ((y : ℕ) : ℤ) ≤ c := by
  rcases le_total x y with h | h
  · exact (wallIdx_eq_iff h).1 (mem_blocks hB hx hy) c hc hxc
  · have : (y : ℕ) ≤ (x : ℕ) := h
    omega

theorem wallIdx_lt (S : Finset ℤ) (x : Fin n) : wallIdx S x < n + 1 := by
  have h : wallIdx S x ≤ #(Ico (0 : ℤ) (x : ℕ)) :=
    card_le_card fun c hc => mem_Ico.2 (mem_filter.1 hc).2
  rw [Int.card_Ico] at h
  have := x.2
  omega

/-- The interval that contains the site `x`. -/
theorem block_mem (S : Finset ℤ) (x : Fin n) : (univ.filter fun y => wallIdx S y = wallIdx S x) ∈ blocks n S :=
  List.mem_map.2 ⟨_, List.mem_range.2 (wallIdx_lt S x), rfl⟩

theorem validP_blocks (n : ℕ) (S : Finset ℤ) : ValidP (blocks n S) := by
  refine ⟨List.pairwise_map.2 (List.nodup_range.imp fun h => disjoint_left.2 fun x hx hy => ?_), fun x =>
    ⟨_, block_mem S x, by simp⟩⟩
  exact h ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2)

/-- A set of sites with no wall between any two of its sites lies in an interval. -/
theorem exists_block {S : Finset ℤ} {A : Finset (Fin n)}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ c ∈ S, ((x : ℕ) : ℤ) ≤ c → ((y : ℕ) : ℤ) ≤ c) : ∃ B ∈ blocks n S, A ⊆ B := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨_, List.mem_map.2 ⟨0, by simp, rfl⟩, empty_subset _⟩
  · refine ⟨_, block_mem S x, fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rcases le_total x y with hxy | hxy
    · exact ((wallIdx_eq_iff hxy).2 fun c hc hc' => h x hx y hy c hc hc').symm
    · exact (wallIdx_eq_iff hxy).2 fun c hc hc' => h y hy x hx c hc hc'

/-- There are at most `|S| + 1` nonempty intervals. -/
theorem nBlocks_blocks_le (n : ℕ) (S : Finset ℤ) : nBlocks (blocks n S) - 1 ≤ #S := by
  have h : ∀ j ∈ List.range (n + 1), decide ((univ.filter fun x : Fin n => wallIdx S x = j) ≠ ∅) = true →
      decide (j ∈ range (#S + 1)) = true := by
    intro j _ hj
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (of_decide_eq_true hj)
    rw [← (mem_filter.1 hx).2]
    exact decide_eq_true (mem_range.2 (Nat.lt_succ_of_le (card_le_card (filter_subset _ _))))
  have h1 : nBlocks (blocks n S) ≤ (List.range (n + 1)).countP fun j => decide (j ∈ range (#S + 1)) := by
    rw [nBlocks, blocks, List.countP_map]
    exact List.countP_mono_left h
  have h2 : ((List.range (n + 1)).countP fun j => decide (j ∈ range (#S + 1))) ≤ #S + 1 := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine (card_le_card (t := range (#S + 1)) fun j hj => ?_).trans (card_range _).le
    exact of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hj)).2
  omega

end Blocks

/-! ## Gates at a set of walls -/

section Gates

variable {n : ℕ}

/-- The gates `(c, c + 1)` with `c ∈ C`. -/
def cutWord (n : ℕ) (C : Finset ℤ) : List (Edge n) :=
  ((List.finRange (n - 1)).filter fun i : Fin (n - 1) => ((i : ℕ) : ℤ) ∈ C).map (pathEdge n)

theorem mem_cutWord {C : Finset ℤ} {e : Edge n} :
    e ∈ cutWord n C ↔ ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) ∈ C ∧ pathEdge n i = e := by
  simp [cutWord]

theorem coe_pathEdge_fst (i : Fin (n - 1)) : (((pathEdge n i).1.1 : Fin n) : ℕ) = i := rfl

theorem coe_pathEdge_snd (i : Fin (n - 1)) : (((pathEdge n i).1.2 : Fin n) : ℕ) = i + 1 := rfl

theorem not_touches_pathEdge {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    ¬ Touches (pathEdge n i) (pathEdge n j) := by
  simp only [Touches, Fin.ext_iff, coe_pathEdge_fst, coe_pathEdge_snd]
  omega

/-- No two neighbours. -/
def Spaced (C : Finset ℤ) : Prop := ∀ c ∈ C, c + 1 ∉ C

theorem pairwise_map_pathEdge {l : List (Fin (n - 1))} (hl : l.Nodup)
    (h : ∀ i ∈ l, ∀ j ∈ l, (i : ℕ) + 1 ≠ j) : (l.map (pathEdge n)).Pairwise fun e f => ¬ Touches e f := by
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i j} hi hj hij => not_touches_pathEdge ?_) hl)
  have h1 := h i hi j hj
  have h2 := h j hj i hi
  have h3 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  omega

theorem pairwise_cutWord {C : Finset ℤ} (hC : Spaced C) :
    (cutWord n C).Pairwise fun e f => ¬ Touches e f := by
  refine pairwise_map_pathEdge ((List.nodup_finRange _).filter _) fun i hi j hj h => ?_
  have h1 := of_decide_eq_true (List.mem_filter.1 hi).2
  have h2 := of_decide_eq_true (List.mem_filter.1 hj).2
  exact hC _ h1 (by rw [← h] at h2; exact_mod_cast h2)

end Gates

/-! ## Lists of disjoint gates -/

section Lists

variable {n q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The order of disjoint gates does not matter. -/
theorem chanList_perm {l l' : List (Edge n)} (h : l.Perm l') (hl : l.Pairwise fun e f => ¬ Touches e f) :
    chanList (q := q) p p' α l = chanList p p' α l' := by
  have e : ∀ l : List (Edge n), chanList (q := q) p p' α l = ceComp (gateCE p p' α) l := fun l => by
    induction l with
    | nil => rfl
    | cons f l ih => exact congrArg (· ∘ₗ gateCE p p' α f) ih
  rw [e, e]
  refine ceComp_perm h fun a ha b hb => ?_
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · have : Std.Symm fun e f : Edge n => ¬ Touches e f := ⟨fun _ _ h => not_touches_comm h⟩
    exact LinearMap.ext fun X => gateCE_comm p p' α (hl.forall ha hb hab) X

/-- The output of a list of disjoint gates is fixed by each of them. -/
theorem gateCE_chanList_of_mem {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) {e : Edge n}
    (he : e ∈ l) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (chanList p p' α l X) = chanList p p' α l X := by
  induction l generalizing X with
  | nil => exact absurd he List.not_mem_nil
  | cons f l ih =>
    rw [List.pairwise_cons] at hl
    rw [chanList_cons]
    rcases List.mem_cons.1 he with rfl | h
    · rw [← gateCE_comm_chanList p p' α hl.1, (isCondExp_gateCE (q := q) p p' α e).idem]
    · exact ih hl.2 h _

/-- Two lists of disjoint gates act in the same way on `V` if the first contains the second and its other gates fix
`V`. -/
theorem chanList_eq_of_fixed {l l' : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f)
    (hl' : l'.Pairwise fun e f => ¬ Touches e f) (hsub : ∀ e ∈ l', e ∈ l)
    {V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (h : ∀ e ∈ l, e ∉ l' → gateCE p p' α e V = V) :
    chanList p p' α l V = chanList p p' α l' V := by
  have : Std.Symm fun e f : Edge n => ¬ Touches e f := ⟨fun _ _ h => not_touches_comm h⟩
  rw [← chanList_chanList_of_subset hl hsub V]
  refine chanList_eq_self_of_fixed fun e he => ?_
  by_cases h' : e ∈ l'
  · exact gateCE_chanList_of_mem hl' h' V
  · rw [← gateCE_comm_chanList p p' α (fun f hf => hl.forall he (hsub f hf) fun e => h' (e ▸ hf)), h e he h']

/-- A region away from all gates commutes with them. -/
theorem chanList_regionCE_comm {l : List (Edge n)} {B : Finset (Fin n)}
    (h : ∀ e ∈ l, Disjoint B ({e.1.1, e.1.2} : Finset (Fin n)))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (regionCE p p' α B X) = regionCE p p' α B (chanList p p' α l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) p p' α (h e (by simp))) X
    simp only [LinearMap.comp_apply] at hc
    rw [chanList_cons, chanList_cons, gateCE_eq_regionCE_pair, ← hc, ih fun f hf => h f (List.mem_cons_of_mem e hf)]

end Lists

/-! ## The twirl of the intervals -/

section Twirl

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- The product of the Haar twirls of the intervals between the walls `S`. -/
def wallCE (S : Finset ℤ) : MatA →ₗ[ℂ] MatA := partCE t α (blocks n S)

theorem isCondExp_wallCE (S : Finset ℤ) : Rqc.IsCondExp (wallCE (n := n) (q := q) t α S) :=
  isCondExp_partCE t α (validP_blocks n S).1

/-- A matrix that is fixed by the twirl of every block is fixed by `partCE`. -/
theorem partCE_eq_self {P : List (Finset (Fin n))} {V : MatA} (h : ∀ B ∈ P, regionCE t 0 α B V = V) :
    partCE t α P V = V := by
  induction P with
  | nil => rfl
  | cons B P ih => rw [siteTw_partCE_cons, h B (by simp), ih fun B' hB' => h B' (by simp [hB'])]

/-- `wallCE S'` fixes the image of `wallCE S` if every wall of `S` between two sites is a wall of `S'`. -/
theorem wallCE_wallCE_of {S S' : Finset ℤ} (h : ∀ c ∈ S, 0 ≤ c → c + 1 < n → c ∈ S') (X : MatA) :
    wallCE t α S' (wallCE t α S X) = wallCE t α S X := by
  refine partCE_partCE_of_refines t α (validP_blocks n S).1 (fun B hB => exists_block fun x hx y hy c hc hxc => ?_) X
  by_contra h'
  have := y.2
  exact h' (le_of_mem_blocks hB hx hy (h c hc (by omega) (by omega)) hxc)

theorem wallCE_wallCE {S S' : Finset ℤ} (h : S ⊆ S') (X : MatA) :
    wallCE t α S' (wallCE t α S X) = wallCE t α S X := wallCE_wallCE_of t α (fun _ hc _ _ => h hc) X

/-- With more walls the squared norm is larger. -/
theorem hsN_wallCE_mono_of {S S' : Finset ℤ} (h : ∀ c ∈ S, 0 ≤ c → c + 1 < n → c ∈ S') (X : MatA) :
    hsN (wallCE t α S X) ≤ hsN (wallCE t α S' X) := by
  rw [← (isCondExp_wallCE t α S').comp_eq_of_comp_eq (isCondExp_wallCE t α S) (wallCE_wallCE_of t α h) X]
  exact hsN_map_le (isCondExp_wallCE t α S) _

theorem hsN_wallCE_mono {S S' : Finset ℤ} (h : S ⊆ S') (X : MatA) :
    hsN (wallCE t α S X) ≤ hsN (wallCE t α S' X) := hsN_wallCE_mono_of t α (fun _ hc _ _ => h hc) X

variable {t} in
/-- Every wall costs at most the factor `relKappa q k`. -/
theorem hsN_wallCE_le {k : ℕ} (hq : 2 ≤ q) (ht : t ≤ k) (S : Finset ℤ) {Z : MatA} (hZ : Z.PosSemidef) :
    hsN (wallCE t α S Z) ≤ relKappa q k ^ #S * hsN (haarCE t 0 α Z) :=
  (hsN_partCE_le α hq ht (validP_blocks n S) hZ).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_relKappa (by omega)) (nBlocks_blocks_le n S)) (hsN_nonneg _))

/-! ## Gates away from the walls -/

/-- Both ends of a gate that is not at a wall lie in one interval. -/
theorem exists_block_pathEdge {S : Finset ℤ} {i : Fin (n - 1)} (hi : ((i : ℕ) : ℤ) ∉ S) :
    ∃ B ∈ blocks n S, ({(pathEdge n i).1.1, (pathEdge n i).1.2} : Finset (Fin n)) ⊆ B := by
  refine exists_block fun x hx y hy c hc hxc => ?_
  have hne : c ≠ (i : ℕ) := fun h => hi (h ▸ hc)
  simp only [mem_insert, mem_singleton, Fin.ext_iff, coe_pathEdge_fst, coe_pathEdge_snd] at hx hy
  omega

theorem gateCE_wallCE {S : Finset ℤ} {i : Fin (n - 1)} (hi : ((i : ℕ) : ℤ) ∉ S) (X : MatA) :
    gateCE t 0 α (pathEdge n i) (wallCE t α S X) = wallCE t α S X := by
  obtain ⟨B, hB, h⟩ := exists_block_pathEdge hi
  rw [gateCE_eq_regionCE_pair]
  exact regionCE_partCE t α (validP_blocks n S).1 hB h X

/-- A word of gates that are not at walls fixes the image of `wallCE S`. -/
theorem chanList_wallCE_of_avoid {S : Finset ℤ} {w : List (Edge n)}
    (hw : ∀ e ∈ w, ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) ∉ S ∧ pathEdge n i = e) (X : MatA) :
    chanList t 0 α w (wallCE t α S X) = wallCE t α S X :=
  chanList_eq_self_of_fixed fun e he => by
    obtain ⟨i, hi, rfl⟩ := hw e he
    exact gateCE_wallCE t α hi X

/-- `wallCE S` absorbs a word of gates that are not at walls. -/
theorem wallCE_chanList_of_avoid {S : Finset ℤ} {w : List (Edge n)}
    (hw : ∀ e ∈ w, ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) ∉ S ∧ pathEdge n i = e) (X : MatA) :
    wallCE t α S (chanList t 0 α w X) = wallCE t α S X := by
  induction w generalizing X with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨i, hi, rfl⟩ := hw _ List.mem_cons_self
    rw [chanList_cons, ih fun f hf => hw f (List.mem_cons_of_mem _ hf)]
    exact (isCondExp_gateCE t 0 α _).comp_eq_of_comp_eq (isCondExp_wallCE t α S) (gateCE_wallCE t α hi) X

/-- From a layer of brickwork, `wallCE S` absorbs all gates except those at the walls. -/
theorem wallCE_chainLayer {S : Finset ℤ} {r : ℕ} (hS : ∀ c ∈ S, c % 2 = r) (X : MatA) :
    wallCE t α S (chanList t 0 α (chainLayer n r) X) = wallCE t α S (chanList t 0 α (cutWord n S) X) := by
  set L := (List.finRange (n - 1)).filter fun i => i.1 % 2 = r with hL
  have h1 : L.filter (fun i : Fin (n - 1) => ((i : ℕ) : ℤ) ∈ S) =
      (List.finRange (n - 1)).filter fun i : Fin (n - 1) => ((i : ℕ) : ℤ) ∈ S := by
    rw [hL, List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases h : ((i : ℕ) : ℤ) ∈ S
    · have := hS _ h
      simp only [h, decide_true, Bool.true_and, decide_eq_true_eq]
      omega
    · simp [h]
  have hp := (List.filter_append_perm (fun i : Fin (n - 1) => decide (((i : ℕ) : ℤ) ∈ S)) L).map (pathEdge n)
  rw [List.map_append, h1] at hp
  have e : chainLayer n r = L.map (pathEdge n) := rfl
  rw [e, chanList_perm hp.symm (by rw [← e]; exact pairwise_chainLayer n r), chanList_append]
  refine wallCE_chanList_of_avoid t α (fun e he => ?_) _
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  exact ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

/-! ## The gates at the walls -/

/-- An interval between the walls `S ∪ dil C` either lies inside a gate at a wall of `C`, or it is away from all these
gates and lies in an interval between the walls `S ∪ C`. -/
theorem blocks_dil_cases {S C : Finset ℤ} {B : Finset (Fin n)} (hB : B ∈ blocks n (S ∪ dil C)) :
    (∃ e ∈ cutWord n C, B ⊆ {e.1.1, e.1.2}) ∨
      ((∀ e ∈ cutWord n C, Disjoint B ({e.1.1, e.1.2} : Finset (Fin n))) ∧ ∃ A ∈ blocks n (S ∪ C), B ⊆ A) := by
  by_cases h : ∃ e ∈ cutWord n C, ¬ Disjoint B ({e.1.1, e.1.2} : Finset (Fin n))
  · obtain ⟨e, he, hd⟩ := h
    refine Or.inl ⟨e, he, fun z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_cutWord.1 he
    obtain ⟨x, hx, hxe⟩ := not_disjoint_iff.1 hd
    have d1 : ((i : ℕ) : ℤ) - 1 ∈ S ∪ dil C := mem_union_right _ (mem_dil.2 (Or.inl (by simpa using hi)))
    have d2 : ((i : ℕ) : ℤ) + 1 ∈ S ∪ dil C := mem_union_right _ (mem_dil.2 (Or.inr (by simpa using hi)))
    have h1 := le_of_mem_blocks hB hz hx d1
    have h2 := le_of_mem_blocks hB hx hz d2
    simp only [mem_insert, mem_singleton, Fin.ext_iff, coe_pathEdge_fst, coe_pathEdge_snd] at hxe ⊢
    omega
  · push Not at h
    refine Or.inr ⟨h, exists_block fun x hx y hy c hc hxc => ?_⟩
    rcases mem_union.1 hc with hc | hc
    · exact le_of_mem_blocks hB hx hy (mem_union_left _ hc) hxc
    · by_contra hcy
      have hy2 := y.2
      obtain ⟨i, rfl⟩ : ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) = c := ⟨⟨c.toNat, by omega⟩, by
        show ((c.toNat : ℕ) : ℤ) = c
        omega⟩
      have h1 := disjoint_left.1 (h _ (mem_cutWord.2 ⟨i, hc, rfl⟩)) hx
      simp only [mem_insert, mem_singleton, Fin.ext_iff, coe_pathEdge_fst, coe_pathEdge_snd] at h1
      have h2 := le_of_mem_blocks hB hx hy
        (mem_union_right _ (mem_dil.2 (Or.inl (by simpa using hc))) : ((i : ℕ) : ℤ) - 1 ∈ S ∪ dil C) (by omega)
      omega

/-- **The gates at walls loosen them.** Before the gates at the walls `C`, one can insert the twirl of the intervals in
which the walls `C` are replaced by their neighbours. -/
theorem wallCE_cutWord_wallCE (S : Finset ℤ) {C : Finset ℤ} (hC : Spaced C) (X : MatA) :
    wallCE t α (S ∪ C) (chanList t 0 α (cutWord n C) (wallCE t α (S ∪ dil C) X)) =
      wallCE t α (S ∪ C) (chanList t 0 α (cutWord n C) X) := by
  have hw := pairwise_cutWord (n := n) hC
  have key : ∀ L : List (Finset (Fin n)), (∀ B ∈ L, B ∈ blocks n (S ∪ dil C)) → ∀ X : MatA,
      wallCE t α (S ∪ C) (chanList t 0 α (cutWord n C) (partCE t α L X)) =
        wallCE t α (S ∪ C) (chanList t 0 α (cutWord n C) X) := by
    intro L
    induction L with
    | nil => exact fun _ _ => rfl
    | cons B L ih =>
      intro hL X
      rw [siteTw_partCE_cons, ih fun B' hB' => hL B' (by simp [hB'])]
      rcases blocks_dil_cases (hL B (by simp)) with ⟨e, he, hBe⟩ | ⟨hd, A, hA, hBA⟩
      · rw [← chanList_gateCE_of_mem hw he, gateCE_eq_regionCE_pair, regionCE_regionCE_of_subset' α t 0 hBe,
          ← gateCE_eq_regionCE_pair, chanList_gateCE_of_mem hw he]
      · rw [chanList_regionCE_comm hd]
        exact partCE_regionCE t α (validP_blocks n _).1 hA hBA _
  exact key _ (fun _ h => h) X

/-- The adjoint of `wallCE_cutWord_wallCE`: the gates at the walls `C` map a matrix that is fixed by the twirl of the
intervals to one that is fixed by the twirl with the neighbours of `C` as walls. -/
theorem wallCE_cutWord_fixed (S : Finset ℤ) {C : Finset ℤ} (hC : Spaced C) {V : MatA}
    (hV : wallCE t α (S ∪ C) V = V) :
    wallCE t α (S ∪ dil C) (chanList t 0 α (cutWord n C) V) = chanList t 0 α (cutWord n C) V := by
  have hw := pairwise_cutWord (n := n) hC
  refine partCE_eq_self t α fun B hB => ?_
  rcases blocks_dil_cases hB with ⟨e, he, hBe⟩ | ⟨hd, A, hA, hBA⟩
  · rw [← gateCE_chanList_of_mem hw he, gateCE_eq_regionCE_pair, siteTw_regionCE_subset_fix α t 0 hBe]
  · rw [← chanList_regionCE_comm hd, ← hV]
    exact congrArg _ (regionCE_partCE t α (validP_blocks n _).1 hA hBA V)

end Twirl

end StrongKDesign.BrickWalls

end
