import Misc.Designs.Sharpenings.GridWeakAdditive.Lower
import Misc.Designs.Sharpenings.TorusWeakRel.Gates
import Misc.Designs.Sharpenings.TorusWeakRel.Translates

/-!
# Independent translates on the open and on the periodic grid

* `hasTranslates_slab`: the open grid. The translates and all they reach stay inside the grid, so the sides
  do not matter.
* `hasTranslates_tslab`: the periodic grid (`exists_translates`).
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open GridWeak (slab dg st dg_lt dg_ext dg_st_self dg_st_ne exists_gate of_gate)
open TorusWeak (Paired tslab cube mem_cube run run_image run_union run_empty Reach dirs hop)
open StrongKDesign (brickPartner)
open StrongDesign (brickLayer)
open StrongDesign.WeakRelativeLower (schedAct)

variable {q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## The partner maps of the open grid -/

/-- The other end of the gate of the layer `(i, p)` at `x`, and `x` itself if there is none. -/
private def gpartner (i : Fin D) (p : Fin 2) (x : Fin (L ^ D)) : Fin (L ^ D) :=
  if dg x i % 2 = p.1 then (if dg x i + 1 < L then st x i (dg x i + 1) else x)
  else (if 1 ≤ dg x i then st x i (dg x i - 1) else x)

private theorem gpartner_gate (i : Fin D) (p : Fin 2) :
    ∀ e ∈ brickLayer L D i p, gpartner i p e.1.1 = e.1.2 ∧ gpartner i p e.1.2 = e.1.1 := by
  intro e he
  obtain ⟨hp, h, h2⟩ := of_gate he
  have hd : dg e.1.2 i = dg e.1.1 i + 1 := by rw [h2, dg_st_self _ _ h]
  constructor
  · rw [gpartner, ite_eq_left hp, ite_eq_left h, ← h2]
  · have h3 : ¬dg e.1.2 i % 2 = p.1 := by omega
    have h4 : 1 ≤ dg e.1.2 i := by omega
    rw [gpartner, ite_eq_right h3, ite_eq_left h4, hd, Nat.add_sub_cancel]
    refine dg_ext fun j => ?_
    by_cases hj : j = i
    · rw [hj, dg_st_self _ _ (dg_lt _ _)]
    · rw [dg_st_ne _ hj, h2, dg_st_ne _ hj]

private theorem gpartner_free (i : Fin D) (p : Fin 2) (x : Fin (L ^ D))
    (hx : ∀ e ∈ brickLayer L D i p, x ≠ e.1.1 ∧ x ≠ e.1.2) : gpartner i p x = x := by
  unfold gpartner
  split_ifs with hp h h
  · obtain ⟨e, he, h1, -⟩ := exists_gate hp h
    exact absurd h1.symm (hx e he).1
  · rfl
  · have hlt := dg_lt x i
    have hd : dg (st x i (dg x i - 1)) i = dg x i - 1 := dg_st_self x i (by omega)
    have hp2 := p.2
    obtain ⟨e, he, -, h2⟩ := exists_gate (p := p) (x := st x i (dg x i - 1)) (j := i) (by rw [hd]; omega) (by omega)
    refine absurd ?_ (hx e he).2
    rw [h2, hd, Nat.sub_add_cancel h]
    refine dg_ext fun j => ?_
    by_cases hj : j = i
    · rw [hj, dg_st_self _ _ hlt]
    · rw [dg_st_ne _ hj, dg_st_ne _ hj]
  · rfl

private theorem schedAct_slab (T : ℕ) (f : Finset (Fin (L ^ D)) → ℝ) :
    schedAct (q : ℝ) (slab L D σ 0 T) f =
      run (hop q) ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) f :=
  TorusWeak.schedAct_layers (q := (q : ℝ)) (fun t => brickLayer L D (σ t).1 (σ t).2)
    (fun t => gpartner (σ t).1 (σ t).2)
    (fun _ => ⟨GridDBrick.brickLayer_pairwise _ _, gpartner_gate _ _, gpartner_free _ _⟩) (List.range' 0 T) f

/-! ## Sites inside the grid -/

/-- All coordinates of `x` lie in `[0, L)`. -/
private def Inside (L : ℕ) (x : Fin D → ℤ) : Prop := ∀ i, 0 ≤ x i ∧ x i < L

private theorem dg_inside [NeZero L] {x : Fin D → ℤ} (h : Inside L x) (i : Fin D) :
    (dg (TorusWeak.proj L D x) i : ℤ) = x i := by
  rw [TorusWeak.dg_proj, Int.emod_eq_of_lt (h i).1 (h i).2]

private theorem proj_inside_inj [NeZero L] {x y : Fin D → ℤ} (hx : Inside L x) (hy : Inside L y)
    (h : TorusWeak.proj L D x = TorusWeak.proj L D y) : x = y := by
  funext i
  rw [← dg_inside hx i, ← dg_inside hy i, h]

private theorem gpartner_proj [NeZero L] (i : Fin D) (p : Fin 2) {x : Fin D → ℤ} (hx : Inside L x)
    (hy : Inside L (brickPartner i p x)) :
    gpartner i p (TorusWeak.proj L D x) = TorusWeak.proj L D (brickPartner i p x) := by
  have hd := dg_inside hx i
  have hy' := dg_inside hy
  have hself : brickPartner i p x i = if x i % 2 = (p.1 : ℤ) then x i + 1 else x i - 1 := Function.update_self _ _ _
  have hne : ∀ j, j ≠ i → dg (TorusWeak.proj L D (brickPartner i p x)) j = dg (TorusWeak.proj L D x) j := fun j hj => by
    have h1 : brickPartner i p x j = x j := Function.update_of_ne hj _ _
    have h2 := hy' j
    rw [h1, ← dg_inside hx j] at h2
    exact_mod_cast h2
  have hi := hy' i
  have hb := hy i
  unfold gpartner
  by_cases hp : dg (TorusWeak.proj L D x) i % 2 = p.1
  · have hp' : x i % 2 = (p.1 : ℤ) := by omega
    rw [hself, ite_eq_left hp'] at hi hb
    have hlt : dg (TorusWeak.proj L D x) i + 1 < L := by omega
    rw [ite_eq_left hp, ite_eq_left hlt]
    refine dg_ext fun j => ?_
    by_cases hj : j = i
    · rw [hj, dg_st_self _ _ hlt]
      omega
    · rw [dg_st_ne _ hj, hne j hj]
  · have hp' : ¬x i % 2 = (p.1 : ℤ) := by omega
    rw [hself, ite_eq_right hp'] at hi hb
    have h1 : 1 ≤ dg (TorusWeak.proj L D x) i := by omega
    have h2 : dg (TorusWeak.proj L D x) i - 1 < L := by
      have := dg_lt (TorusWeak.proj L D x) i
      omega
    rw [ite_eq_right hp, ite_eq_left h1]
    refine dg_ext fun j => ?_
    by_cases hj : j = i
    · rw [hj, dg_st_self _ _ h2]
      omega
    · rw [dg_st_ne _ hj, hne j hj]

/-! ## Translates -/

/-- Even translations respect the layers. -/
private theorem partner_add (i : Fin D) (p : Fin 2) {s : Fin D → ℤ} (hs : s i % 2 = 0) (x : Fin D → ℤ) :
    brickPartner i p (x + s) = brickPartner i p x + s := by
  funext j
  by_cases hj : j = i
  · rw [hj]
    have e : ∀ y : Fin D → ℤ, brickPartner i p y i = if y i % 2 = (p.1 : ℤ) then y i + 1 else y i - 1 := fun y =>
      Function.update_self _ _ _
    rw [Pi.add_apply, e, e, Pi.add_apply]
    split_ifs <;> omega
  · have e : ∀ y : Fin D → ℤ, brickPartner i p y j = y j := fun y => Function.update_of_ne hj _ _
    rw [Pi.add_apply, e, e, Pi.add_apply]

private theorem mem_cube_add (s : Fin D → ℤ) {v x : Fin D → ℤ} {r : ℕ} (h : x ∈ cube v r) :
    x + s ∈ cube (v + s) r := mem_cube.2 fun i => by
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  exact mem_cube.1 h i

private theorem mem_cube_step {v x : Fin D → ℤ} {R t : ℕ} (h : x ∈ cube v (R + t)) (i : Fin D) (p : Fin 2) :
    x ∈ cube v (R + (t + 1)) ∧ brickPartner i p x ∈ cube v (R + (t + 1)) := by
  have h1 : ∀ j, |x j - v j| ≤ ((R + t : ℕ) : ℤ) := mem_cube.1 h
  refine ⟨mem_cube.2 fun j => (h1 j).trans (by omega), mem_cube.2 fun j => ?_⟩
  have h2 := abs_le.1 (h1 j)
  have h3 := abs_le.1 (TorusWeak.abs_brickPartner_le i p x j)
  exact abs_le.2 ⟨by omega, by omega⟩

private theorem reach_cube (l : List ℕ) (v : Fin D → ℤ) (R : ℕ) :
    Reach (l.map fun t => brickPartner (σ t).1 (σ t).2) fun t => (↑(cube v (R + t)) : Set (Fin D → ℤ)) := by
  intro t ht x hx
  obtain ⟨s, -, hs⟩ := List.mem_map.1 (List.getElem_mem ht)
  have h := mem_cube_step (mem_coe.1 hx) (σ s).1 (σ s).2
  rw [← hs]
  exact ⟨mem_coe.2 h.1, mem_coe.2 h.2⟩

/-- What the cubes of radius `R` around the points of `C` reach on the open grid, as long as they stay inside. -/
private theorem reach_grid [NeZero L] (T : ℕ) (C : Finset (Fin D → ℤ)) (R : ℕ)
    (hC : ∀ v ∈ C, ∀ x ∈ cube v (R + T), Inside L x) :
    Reach ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2)
      fun t => (↑((C.biUnion fun v => cube v (R + t)).image (TorusWeak.proj L D)) : Set (Fin (L ^ D))) := by
  intro t ht y hy
  obtain ⟨x, hx, hxy⟩ := mem_image.1 (mem_coe.1 hy)
  obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 hx
  obtain ⟨s, -, hs⟩ := List.mem_map.1 (List.getElem_mem ht)
  have htT : t + 1 ≤ T := by
    rw [List.length_map, List.length_range'] at ht
    exact ht
  have h := mem_cube_step hxv (σ s).1 (σ s).2
  have hin : ∀ z ∈ cube v (R + (t + 1)), Inside L z := fun z hz => hC v hv z
    (mem_cube.2 fun i => (mem_cube.1 hz i).trans (by omega))
  rw [← hs, ← hxy, gpartner_proj _ _ (hin x h.1) (hin _ h.2)]
  exact ⟨mem_coe.2 (mem_image.2 ⟨x, mem_biUnion.2 ⟨v, hv, h.1⟩, rfl⟩),
    mem_coe.2 (mem_image.2 ⟨brickPartner (σ s).1 (σ s).2 x, mem_biUnion.2 ⟨v, hv, h.2⟩, rfl⟩)⟩

/-- The weight of a translate that stays inside the grid is the weight of the set on the infinite grid. -/
private theorem run_shift [NeZero L] {R T : ℕ} {v s : Fin D → ℤ} (hs : ∀ i, s i % 2 = 0)
    {A : Finset (Fin D → ℤ)} (hA : A ⊆ cube v R) (hin : ∀ x ∈ cube (v + s) (R + T), Inside L x) (c : ℝ) :
    run c ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
        (A.image fun x => TorusWeak.proj L D (x + s)) =
      run c (dirs σ 0 T) (fun _ => 1) A := by
  have hlen : (dirs σ 0 T).length = T := TorusWeak.length_dirs _ _ _
  refine run_image (fun x => TorusWeak.proj L D (x + s)) (dirs σ 0 T)
    ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) ?_
    (fun t => (↑(cube v (R + t)) : Set (Fin D → ℤ))) (reach_cube (List.range' 0 T) v R) ?_ ?_ (fun _ => 1)
    (coe_subset.2 hA)
  · rw [hlen, List.length_map, List.length_range']
  · rw [hlen]
    intro x hx y hy h
    exact add_right_cancel (proj_inside_inj (hin _ (mem_cube_add s (mem_coe.1 hx)))
      (hin _ (mem_cube_add s (mem_coe.1 hy))) h)
  · intro t ht ht' x hx
    have htT : t < T := by rwa [hlen] at ht
    have h1 : (dirs σ 0 T)[t]'ht = brickPartner (σ t).1 (σ t).2 := by
      simp only [dirs, List.getElem_map, List.getElem_range', one_mul, Nat.zero_add]
    have h2 : ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2)[t]'ht' =
        gpartner (L := L) (σ t).1 (σ t).2 := by
      simp only [List.getElem_map, List.getElem_range', one_mul, Nat.zero_add]
    have h := mem_cube_step (mem_coe.1 hx) (σ t).1 (σ t).2
    have hin' : ∀ z ∈ cube v (R + (t + 1)), Inside L (z + s) := fun z hz => hin _
      (mem_cube_add s (mem_cube.2 fun i => (mem_cube.1 hz i).trans (by omega)))
    have h3 := partner_add (σ t).1 (σ t).2 (hs _) x
    have h4 := hin' _ h.2
    rw [← h3] at h4
    rw [h1, h2, gpartner_proj _ _ (hin' x h.1) h4, h3]

/-! ## The theorems -/

/-- Translates of a set into different cells of side `d` behave independently on the open grid. -/
theorem hasTranslates_slab (hL : 1 ≤ L) (T : ℕ) : HasTranslates q σ L T (slab L D σ 0 T) := by
  intro A R d M hA hne hd hdT hM
  have : NeZero L := ⟨by omega⟩
  obtain ⟨v, hv⟩ := hne
  have hA0 : A ⊆ cube v R := fun x hx => mem_cube.2 (hA x hx v hv)
  have hA1 : A ⊆ cube v (R + T) := fun x hx => mem_cube.2 fun i => (hA x hx v hv i).trans (by omega)
  -- the even shift that puts the cube around `v` into the cell `k`
  obtain ⟨s, hs⟩ : ∃ s : (Fin D → Fin M) → Fin D → ℤ, ∀ k i, s k i =
      ((d * (k i).1 : ℕ) : ℤ) + R + T - v i + (((d * (k i).1 : ℕ) : ℤ) + R + T - v i) % 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hs2 : ∀ k i, s k i % 2 = 0 := fun k i => by
    rw [hs]
    omega
  have hcell : ∀ (k : Fin D → Fin M), ∀ x ∈ cube (v + s k) (R + T), ∀ i,
      ((d * (k i).1 : ℕ) : ℤ) ≤ x i ∧ x i < ((d * (k i).1 + d : ℕ) : ℤ) := by
    intro k x hx i
    have h1 := abs_le.1 (mem_cube.1 hx i)
    rw [Pi.add_apply, hs] at h1
    obtain ⟨h1, h2⟩ := h1
    omega
  have hin : ∀ (k : Fin D → Fin M), ∀ x ∈ cube (v + s k) (R + T), Inside L x := by
    intro k x hx i
    have h1 := hcell k x hx i
    have h2 : d * (k i).1 + d ≤ L := by
      have h3 : d * ((k i).1 + 1) ≤ d * M := Nat.mul_le_mul (le_refl d) (k i).2
      rw [mul_add, mul_one, mul_comm d M] at h3
      exact h3.trans hM
    omega
  have hsep : ∀ (k k' : Fin D → Fin M) (x y : Fin D → ℤ), x ∈ cube (v + s k) (R + T) →
      y ∈ cube (v + s k') (R + T) → TorusWeak.proj L D x = TorusWeak.proj L D y → k = k' ∧ x = y :=
    fun k k' x y hx hy h => by
    have hxy := proj_inside_inj (hin k x hx) (hin k' y hy) h
    refine ⟨funext fun i => Fin.ext ?_, hxy⟩
    have h1 := hcell k x hx i
    have h2 := hcell k' y hy i
    rw [← hxy] at h2
    have key : ∀ m m' : ℕ, m < m' → d * m + d ≤ d * m' := fun m m' hm => by
      have h3 : d * (m + 1) ≤ d * m' := Nat.mul_le_mul (le_refl d) hm
      rwa [mul_add, mul_one] at h3
    rcases lt_trichotomy (k i).1 (k' i).1 with h3 | h3 | h3
    · have h4 := key _ _ h3
      omega
    · exact h3
    · have h4 := key _ _ h3
      omega
  obtain ⟨B, hB⟩ : ∃ B : (Fin D → Fin M) → Finset (Fin (L ^ D)),
      ∀ k, B k = A.image fun x => TorusWeak.proj L D (x + s k) :=
    ⟨fun k => A.image fun x => TorusWeak.proj L D (x + s k), fun _ => rfl⟩
  have hone : ∀ k, run (hop q) ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
      (B k) = run (hop q) (dirs σ 0 T) (fun _ => 1) A := fun k => by
    rw [hB]
    exact run_shift (σ := σ) (hs2 k) hA0 (hin k) (hop q)
  have hsub : ∀ (k : Fin D → Fin M) (C : Finset (Fin D → ℤ)), v + s k ∈ C →
      B k ⊆ (C.biUnion fun u => cube u (R + 0)).image (TorusWeak.proj L D) := by
    intro k C hC y hy
    rw [hB] at hy
    obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
    exact mem_image.2 ⟨x + s k, mem_biUnion.2 ⟨v + s k, hC, mem_cube_add _ (hA0 hx)⟩, hxy⟩
  refine ⟨B, fun k k' hkk => ?_, fun k => ?_, fun I => ?_⟩
  · refine Finset.disjoint_left.2 fun y hy hy' => hkk ?_
    rw [hB] at hy hy'
    obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
    obtain ⟨x', hx', hxy'⟩ := mem_image.1 hy'
    exact (hsep k k' _ _ (mem_cube_add _ (hA1 hx)) (mem_cube_add _ (hA1 hx')) (hxy.trans hxy'.symm)).1
  · rw [hB]
    exact card_image_of_injOn fun x hx y hy h => add_right_cancel
      (hsep k k _ _ (mem_cube_add _ (hA1 (mem_coe.1 hx))) (mem_cube_add _ (hA1 (mem_coe.1 hy))) h).2
  · rw [schedAct_slab]
    induction I using Finset.induction with
    | empty => rw [biUnion_empty, run_empty, card_empty, pow_zero]
    | insert k I hk ih =>
      have hlen : ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2).length = T := by
        rw [List.length_map, List.length_range']
      have h : run (hop q) ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
            (B k ∪ I.biUnion B) =
          run (hop q) ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1) (B k) *
            run (hop q) ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
              (I.biUnion B) := by
        refine run_union (f := fun _ => 1) (g := fun _ => 1) (h := fun _ => 1)
          ((List.range' 0 T).map fun t => gpartner (L := L) (σ t).1 (σ t).2) _ _
          (reach_grid (σ := σ) T {v + s k} R fun u hu => by
            rw [mem_singleton.1 hu]
            exact hin k)
          (reach_grid (σ := σ) T (I.image fun k' => v + s k') R fun u hu => by
            obtain ⟨k', -, rfl⟩ := mem_image.1 hu
            exact hin k') ?_
          (fun _ _ _ _ => (one_mul (1 : ℝ)).symm) (coe_subset.2 (hsub k _ (mem_singleton_self _)))
          (coe_subset.2 (biUnion_subset.2 fun k' hk' => hsub k' _ (mem_image.2 ⟨k', hk', rfl⟩)))
        rw [hlen]
        refine Set.disjoint_left.2 fun y hy hy' => hk ?_
        obtain ⟨x, hx, hxy⟩ := mem_image.1 (mem_coe.1 hy)
        obtain ⟨x', hx', hxy'⟩ := mem_image.1 (mem_coe.1 hy')
        obtain ⟨u, hu, hxu⟩ := mem_biUnion.1 hx
        obtain ⟨u', hu', hxu'⟩ := mem_biUnion.1 hx'
        obtain ⟨k', hk', hku'⟩ := mem_image.1 hu'
        rw [mem_singleton.1 hu] at hxu
        rw [← hku'] at hxu'
        rw [(hsep k k' x x' hxu hxu' (hxy.trans hxy'.symm)).1]
        exact hk'
      rw [biUnion_insert, h, hone k, ih, card_insert_of_notMem hk, pow_succ']

/-- The same on the periodic grid of even side. -/
theorem hasTranslates_tslab [NeZero L] (hL : Even L) (T : ℕ) : HasTranslates q σ L T (tslab L D σ 0 T) := by
  intro A R d M hA hne hd hdT hM
  rw [← TorusWeak.torusBrickwork_eq]
  exact TorusWeak.exists_translates hL hA hne hd hdT hM

end StrongDesign.GridAdditive

end
