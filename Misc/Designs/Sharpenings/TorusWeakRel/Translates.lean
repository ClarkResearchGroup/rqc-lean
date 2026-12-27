import Misc.Designs.Sharpenings.TorusWeakRel.TorusMap

/-!
# Translates of a set on the periodic grid

`exists_translates`: take a set `A` of diameter `R` in the infinite grid and an even distance `d ≥ 2 (R + T) + 2`. The
translates of `A` by the multiples of `d`, `(L/d) ^ D` in number, reduced modulo `L`, do not meet within `T` layers. So
the total weight of a union of `m` of them after `T` layers is the `m`-th power of the one of `A`.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (brickPartner torusBrickwork)
open StrongDesign.WeakRelativeLower (schedAct)

variable {q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## Translates -/

/-- The translate of a site by `d k`. -/
private def shift (d : ℕ) {M : ℕ} (k : Fin D → Fin M) (x : Fin D → ℤ) : Fin D → ℤ :=
  fun i => x i + ((d * (k i).1 : ℕ) : ℤ)

private theorem shift_mem_cube {d M r : ℕ} (k : Fin D → Fin M) {v x : Fin D → ℤ} (h : x ∈ cube v r) :
    shift d k x ∈ cube (shift d k v) r := mem_cube.2 fun i => by
  have h1 : shift d k x i - shift d k v i = x i - v i := add_sub_add_right_eq_sub (x i) (v i) _
  rw [h1]
  exact mem_cube.1 h i

/-- Even translations respect the layers. -/
private theorem shift_partner {d M : ℕ} (hd : Even d) (k : Fin D → Fin M) (i : Fin D) (p : Fin 2) (x : Fin D → ℤ) :
    shift d k (brickPartner i p x) = brickPartner i p (shift d k x) := by
  funext j
  by_cases hj : j = i
  · rw [hj]
    have e : ∀ y : Fin D → ℤ, brickPartner i p y i = if y i % 2 = (p.1 : ℤ) then y i + 1 else y i - 1 := fun y =>
      Function.update_self _ _ _
    obtain ⟨m, hm⟩ : ∃ m : ℕ, d * (k i).1 = 2 * m := by
      obtain ⟨r, hr⟩ := hd
      exact ⟨r * (k i).1, by rw [hr]; ring⟩
    have h1 : ∀ y : Fin D → ℤ, shift d k y i = y i + ((2 * m : ℕ) : ℤ) := fun y =>
      congrArg (fun z : ℕ => y i + (z : ℤ)) hm
    rw [h1, e, e, h1]
    split_ifs <;> omega
  · have e : ∀ y : Fin D → ℤ, brickPartner i p y j = y j := fun y => Function.update_of_ne hj _ _
    have h1 : shift d k (brickPartner i p x) j = shift d k x j :=
      congrArg (fun z : ℤ => z + ((d * (k j).1 : ℕ) : ℤ)) (e x)
    exact h1.trans (e (shift d k x)).symm

/-- One coordinate: intervals of radius `r` around the points `a + d k`, `k < M`, are disjoint modulo `L`. -/
private theorem translate_sep {d M r : ℕ} (hd : 2 * r + 2 ≤ d) (hM : M * d ≤ L) {a v w : ℤ} {k k' : ℕ} (hk : k < M)
    (hk' : k' < M) (hv : |v - (a + ((d * k : ℕ) : ℤ))| ≤ r) (hw : |w - (a + ((d * k' : ℕ) : ℤ))| ≤ r)
    (h : (L : ℤ) ∣ w - v) : k = k' ∧ v = w := by
  have h1 : ∀ m m', m < m' → d * m + d ≤ d * m' := fun m m' hm => by
    have h2 : d * (m + 1) ≤ d * m' := Nat.mul_le_mul (le_refl d) hm
    rwa [mul_add, mul_one] at h2
  have h2 : d * k + d ≤ L := (h1 k M hk).trans ((mul_comm d M).le.trans hM)
  have h3 : d * k' + d ≤ L := (h1 k' M hk').trans ((mul_comm d M).le.trans hM)
  have h4 := h1 k k'
  have h5 := h1 k' k
  clear h1
  obtain ⟨P, hP⟩ : ∃ P, P = d * k := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = d * k' := ⟨_, rfl⟩
  rw [← hP] at h2 hv h4 h5
  rw [← hP'] at h3 hw h4 h5
  clear hP hP' hM
  have hv' := abs_le.1 hv
  have hw' := abs_le.1 hw
  have h6 : |w - v| < (L : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  have h7 : w - v = 0 := Int.eq_zero_of_abs_lt_dvd h h6
  clear h h6 hv hw
  refine ⟨?_, by omega⟩
  rcases lt_trichotomy k k' with h8 | h8 | h8
  · have h9 := h4 h8
    omega
  · exact h8
  · have h9 := h5 h8
    omega

/-! ## Sites reached -/

private theorem mem_cube_step {v x : Fin D → ℤ} {R t : ℕ} (h : x ∈ cube v (R + t)) (i : Fin D) (p : Fin 2) :
    x ∈ cube v (R + (t + 1)) ∧ brickPartner i p x ∈ cube v (R + (t + 1)) := by
  have h1 : ∀ j, |x j - v j| ≤ ((R + t : ℕ) : ℤ) := mem_cube.1 h
  refine ⟨mem_cube.2 fun j => (h1 j).trans (by omega), mem_cube.2 fun j => ?_⟩
  have h2 := abs_le.1 (h1 j)
  have h3 := abs_le.1 (abs_brickPartner_le i p x j)
  exact abs_le.2 ⟨by omega, by omega⟩

private theorem reach_cube (l : List ℕ) (v : Fin D → ℤ) (R : ℕ) :
    Reach (l.map fun t => brickPartner (σ t).1 (σ t).2) fun t => (↑(cube v (R + t)) : Set (Fin D → ℤ)) := by
  intro t ht x hx
  obtain ⟨s, -, hs⟩ := List.mem_map.1 (List.getElem_mem ht)
  have h := mem_cube_step (mem_coe.1 hx) (σ s).1 (σ s).2
  rw [← hs]
  exact ⟨mem_coe.2 h.1, mem_coe.2 h.2⟩

/-- What the cubes of radius `R` around the points of `C` reach on the periodic grid. -/
private theorem reach_torus [NeZero L] (hL : Even L) (l : List ℕ) (C : Finset (Fin D → ℤ)) (R : ℕ) :
    Reach (l.map fun t => tpartner (L := L) (σ t).1 (σ t).2)
      fun t => (↑((C.biUnion fun v => cube v (R + t)).image (proj L D)) : Set (Fin (L ^ D))) := by
  intro t ht y hy
  obtain ⟨x, hx, hxy⟩ := mem_image.1 (mem_coe.1 hy)
  obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 hx
  obtain ⟨s, -, hs⟩ := List.mem_map.1 (List.getElem_mem ht)
  have h := mem_cube_step hxv (σ s).1 (σ s).2
  rw [← hs, ← hxy]
  exact ⟨mem_coe.2 (mem_image.2 ⟨x, mem_biUnion.2 ⟨v, hv, h.1⟩, rfl⟩),
    mem_coe.2 (mem_image.2 ⟨brickPartner (σ s).1 (σ s).2 x, mem_biUnion.2 ⟨v, hv, h.2⟩, proj_partner hL _ _ x⟩)⟩

/-- The weight of a translate on the periodic grid is the weight of the set on the infinite grid. -/
private theorem run_shift [NeZero L] (hL : Even L) {d M R : ℕ} (hd : Even d) {v : Fin D → ℤ}
    {A : Finset (Fin D → ℤ)} (hA : A ⊆ cube v R) (l : List ℕ) (k : Fin D → Fin M) (c : ℝ)
    (hinj : Set.InjOn (fun x => proj L D (shift d k x)) (↑(cube v (R + l.length)) : Set (Fin D → ℤ))) :
    run c (l.map fun t => tpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
        (A.image fun x => proj L D (shift d k x)) =
      run c (l.map fun t => brickPartner (σ t).1 (σ t).2) (fun _ => 1) A := by
  refine run_image (fun x => proj L D (shift d k x)) (l.map fun t => brickPartner (σ t).1 (σ t).2)
    (l.map fun t => tpartner (L := L) (σ t).1 (σ t).2) ?_ (fun t => (↑(cube v (R + t)) : Set (Fin D → ℤ)))
    (reach_cube l v R) ?_ ?_ (fun _ => 1) (coe_subset.2 hA)
  · rw [List.length_map, List.length_map]
  · rw [List.length_map]
    exact hinj
  · intro t ht ht' x _
    have hl : t < l.length := by rwa [List.length_map] at ht
    have h1 : (l.map fun t => brickPartner (σ t).1 (σ t).2)[t]'ht = brickPartner (σ (l[t]'hl)).1 (σ (l[t]'hl)).2 :=
      List.getElem_map _
    have h2 : (l.map fun t => tpartner (L := L) (σ t).1 (σ t).2)[t]'ht' =
        tpartner (L := L) (σ (l[t]'hl)).1 (σ (l[t]'hl)).2 := List.getElem_map _
    change proj L D (shift d k (((l.map fun t => brickPartner (σ t).1 (σ t).2)[t]'ht) x)) =
      ((l.map fun t => tpartner (L := L) (σ t).1 (σ t).2)[t]'ht') (proj L D (shift d k x))
    rw [h1, h2, shift_partner hd, proj_partner hL]

/-! ## The theorem -/

/-- Translates of a set by the multiples of `d` behave independently on the periodic grid. -/
theorem exists_translates [NeZero L] (hL : Even L) {A : Finset (Fin D → ℤ)} {R d T M : ℕ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ R) (hne : A.Nonempty) (hd : Even d) (hdT : 2 * (R + T) + 2 ≤ d)
    (hM : M * d ≤ L) : ∃ B : (Fin D → Fin M) → Finset (Fin (L ^ D)), (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (B i).card = A.card) ∧ ∀ I : Finset (Fin D → Fin M),
        schedAct (q : ℝ) (torusBrickwork L D T σ) (fun _ => 1) (I.biUnion B) =
          run (hop q) (dirs σ 0 T) (fun _ => 1) A ^ I.card := by
  obtain ⟨v, hv⟩ := hne
  have hA0 : A ⊆ cube v R := fun x hx => mem_cube.2 (hA x hx v hv)
  have hA1 : A ⊆ cube v (R + T) := fun x hx => mem_cube.2 fun i =>
    (hA x hx v hv i).trans (by omega)
  -- the cubes of radius `R + T` around the translates of `v` are disjoint modulo `L`
  have hsep : ∀ (k k' : Fin D → Fin M) (x y : Fin D → ℤ), x ∈ cube (shift d k v) (R + T) →
      y ∈ cube (shift d k' v) (R + T) → proj L D x = proj L D y → k = k' ∧ x = y := fun k k' x y hx hy h => by
    have key : ∀ i, (k i).1 = (k' i).1 ∧ x i = y i := fun i =>
      translate_sep (r := R + T) (a := v i) (v := x i) (w := y i) hdT hM (k i).2 (k' i).2 (mem_cube.1 hx i)
        (mem_cube.1 hy i) (proj_eq_iff.1 h i)
    exact ⟨funext fun i => Fin.ext (key i).1, funext fun i => (key i).2⟩
  have hinj : ∀ k : Fin D → Fin M,
      Set.InjOn (fun x => proj L D (shift d k x)) (↑(cube v (R + T)) : Set (Fin D → ℤ)) := by
    intro k x hx y hy h
    have h1 : shift d k x = shift d k y :=
      (hsep k k _ _ (shift_mem_cube k (mem_coe.1 hx)) (shift_mem_cube k (mem_coe.1 hy)) h).2
    funext i
    have h2 : x i + ((d * (k i).1 : ℕ) : ℤ) = y i + ((d * (k i).1 : ℕ) : ℤ) := congrFun h1 i
    exact add_right_cancel h2
  obtain ⟨B, hB⟩ : ∃ B : (Fin D → Fin M) → Finset (Fin (L ^ D)),
      ∀ k, B k = A.image fun x => proj L D (shift d k x) :=
    ⟨fun k => A.image fun x => proj L D (shift d k x), fun _ => rfl⟩
  have hone : ∀ k, run (hop q) ((List.range' 0 T).map fun t => tpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
      (B k) = run (hop q) (dirs σ 0 T) (fun _ => 1) A := fun k => by
    rw [hB]
    exact run_shift (σ := σ) hL hd hA0 (List.range' 0 T) k (hop q) (by rw [List.length_range']; exact hinj k)
  have hsub : ∀ (k : Fin D → Fin M) (C : Finset (Fin D → ℤ)), shift d k v ∈ C →
      B k ⊆ (C.biUnion fun u => cube u (R + 0)).image (proj L D) := by
    intro k C hC y hy
    rw [hB] at hy
    obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
    exact mem_image.2 ⟨shift d k x, mem_biUnion.2 ⟨shift d k v, hC, shift_mem_cube k (hA0 hx)⟩, hxy⟩
  refine ⟨B, fun k k' hkk => ?_, fun k => ?_, fun I => ?_⟩
  · refine Finset.disjoint_left.2 fun y hy hy' => hkk ?_
    rw [hB] at hy hy'
    obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
    obtain ⟨x', hx', hxy'⟩ := mem_image.1 hy'
    exact (hsep k k' _ _ (shift_mem_cube k (hA1 hx)) (shift_mem_cube k' (hA1 hx')) (hxy.trans hxy'.symm)).1
  · rw [hB]
    exact card_image_of_injOn fun x hx y hy h =>
      hinj k (mem_coe.2 (hA1 (mem_coe.1 hx))) (mem_coe.2 (hA1 (mem_coe.1 hy))) h
  · rw [torusBrickwork_eq, schedAct_tslab hL]
    induction I using Finset.induction with
    | empty => rw [biUnion_empty, run_empty, card_empty, pow_zero]
    | insert k I hk ih =>
      have hlen : ((List.range' 0 T).map fun t => tpartner (L := L) (σ t).1 (σ t).2).length = T := by
        rw [List.length_map, List.length_range']
      have h : run (hop q) ((List.range' 0 T).map fun t => tpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
            (B k ∪ I.biUnion B) =
          run (hop q) ((List.range' 0 T).map fun t => tpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1) (B k) *
            run (hop q) ((List.range' 0 T).map fun t => tpartner (L := L) (σ t).1 (σ t).2) (fun _ => 1)
              (I.biUnion B) := by
        refine run_union (f := fun _ => 1) (g := fun _ => 1) (h := fun _ => 1)
          ((List.range' 0 T).map fun t => tpartner (L := L) (σ t).1 (σ t).2) _ _
          (reach_torus (σ := σ) hL (List.range' 0 T) {shift d k v} R)
          (reach_torus (σ := σ) hL (List.range' 0 T) (I.image fun k' => shift d k' v) R) ?_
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

end StrongDesign.TorusWeak

end
