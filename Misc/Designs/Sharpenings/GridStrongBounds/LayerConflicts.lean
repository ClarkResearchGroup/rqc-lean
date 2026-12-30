import Misc.Designs.Sharpenings.GridWeak.Conflicts

/-!
# Conflicts of a set of sites with one layer of the grid brickwork

A conflict of the set `A` with a layer is a gate with exactly one end in `A` (`GridWeak.conf` counts them, and
`GridWeak.IsC a.1 a.2 A x` says that the gate with lower end `x` is one).

## Main definitions

* `Cyl i A`: `A` is a union of full lines in the direction `i`.
* `Twin a A i`: two conflicts of `A` with the layer `a` differ by one step in the direction `i`.

## Main results

* `card_add_one_le_of_steps`: a set of points with a pair at distance one in each direction of `Δ` has at least
  `|Δ| + 1` points.
* `twin_le_conf`, `cyl_le_conf`: the number of conflicts in the two situations.
* `cyl_of_closed`, `trivial_of_cyl`: sets without conflicts.
* `exists_twin_of_change`: if the pairs of a layer in the direction `i` agree before a layer of another direction and not
  afterwards, this layer has two conflicts that differ by one step in the direction `i`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridBounds

open StrongDesign (brickLayer)
open GridWeak (dg st conf Succ IsC)

variable {L D : ℕ}

/-- `A` is a union of full lines in the direction `i`. -/
def Cyl (i : Fin D) (A : Finset (Fin (L ^ D))) : Prop := ∀ x, ∀ b < L, (st x i b ∈ A ↔ x ∈ A)

/-- Two conflicts of `A` with the layer `a` differ by one step in the direction `i`. -/
def Twin (a : Fin D × Fin 2) (A : Finset (Fin (L ^ D))) (i : Fin D) : Prop :=
  ∃ x, dg x i + 1 < L ∧ IsC a.1 a.2 A x ∧ IsC a.1 a.2 A (st x i (dg x i + 1))

/-- A nonempty set of points that contains two points at distance one in each direction of `Δ` has more than `|Δ|`
points. -/
theorem card_add_one_le_of_steps {ι : Type*} [DecidableEq ι] (Δ : Finset ι) {P : Finset (ι → ℕ)} (hP : P.Nonempty)
    (h : ∀ i ∈ Δ, ∃ f ∈ P, Function.update f i (f i + 1) ∈ P) : Δ.card + 1 ≤ P.card := by
  classical
  induction Δ using Finset.induction_on generalizing P with
  | empty =>
    have h0 := hP.card_pos
    rw [Finset.card_empty]
    omega
  | insert i Δ hi ih =>
    -- project along the direction `i`
    have h1 : Δ.card + 1 ≤ (P.image fun f => Function.update f i 0).card := by
      refine ih (hP.image _) fun j hj => ?_
      obtain ⟨f, hf, hf'⟩ := h j (Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have e1 : Function.update (Function.update f i 0) j (Function.update f i 0 j + 1) =
          Function.update (Function.update f j (f j + 1)) i 0 := by
        rw [Function.update_of_ne hji, Function.update_comm hji.symm]
      refine ⟨Function.update f i 0, Finset.mem_image.2 ⟨f, hf, rfl⟩, ?_⟩
      rw [e1]
      exact Finset.mem_image.2 ⟨_, hf', rfl⟩
    have h2 : (P.image fun f => Function.update f i 0).card < P.card := by
      obtain ⟨f, hf, hf'⟩ := h i (Finset.mem_insert_self i Δ)
      refine lt_of_le_of_ne Finset.card_image_le fun he => ?_
      have hinj := Finset.injOn_of_card_image_eq he
      have h3 : f = Function.update f i (f i + 1) := by
        refine hinj (Finset.mem_coe.2 hf) (Finset.mem_coe.2 hf') ?_
        change Function.update f i 0 = Function.update (Function.update f i (f i + 1)) i 0
        rw [Function.update_idem]
      have h4 := congrFun h3 i
      rw [Function.update_self] at h4
      omega
    rw [Finset.card_insert_of_notMem hi]
    omega

/-- A layer with a conflict has a lower end of a gate in conflict. -/
theorem exists_isC_of_one_le {a : Fin D × Fin 2} {A : Finset (Fin (L ^ D))}
    (h1 : 1 ≤ conf (brickLayer L D a.1 a.2) A) : ∃ x, IsC a.1 a.2 A x := by
  by_contra hno
  have h0 : conf (brickLayer L D a.1 a.2) A = 0 := List.countP_eq_zero.2 fun e he => by
    have hc : e.1.1 ∈ A ↔ e.1.2 ∈ A := by
      by_contra hc
      exact hno ⟨e.1.1, GridWeak.isC_of_gate he hc⟩
    simpa using hc
  omega

/-- Pairs of conflicts in the directions of `Δ` need more than `|Δ|` conflicts. -/
theorem twin_le_conf {a : Fin D × Fin 2} {A : Finset (Fin (L ^ D))} {Δ : Finset (Fin D)}
    (h1 : 1 ≤ conf (brickLayer L D a.1 a.2) A) (h : ∀ i ∈ Δ, Twin a A i) :
    Δ.card + 1 ≤ conf (brickLayer L D a.1 a.2) A := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_isC_of_one_le h1
  let dig : Fin (L ^ D) → Fin D → ℕ := fun x i => dg x i
  have hinj : Function.Injective dig := fun x y hxy => GridWeak.dg_ext fun i => congrFun hxy i
  let C : Finset (Fin (L ^ D)) := Finset.univ.filter fun x => IsC a.1 a.2 A x
  have hmem : ∀ x, IsC a.1 a.2 A x → dig x ∈ C.image dig := fun x hx =>
    Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩, rfl⟩
  have hcard : (C.image dig).card = C.card := Finset.card_image_of_injective C hinj
  have hle : C.card ≤ conf (brickLayer L D a.1 a.2) A :=
    GridWeak.card_le_conf fun x hx => (Finset.mem_filter.1 hx).2
  have key : Δ.card + 1 ≤ (C.image dig).card := by
    refine card_add_one_le_of_steps Δ ⟨dig x₀, hmem x₀ hx₀⟩ fun i hi => ?_
    obtain ⟨x, hx, h2, h3⟩ := h i hi
    have he : Function.update (dig x) i (dig x i + 1) = dig (st x i (dg x i + 1)) := by
      funext j
      change Function.update (dig x) i (dg x i + 1) j = dg (st x i (dg x i + 1)) j
      by_cases hj : j = i
      · rw [hj, Function.update_self, GridWeak.dg_st_self x i hx]
      · exact (Function.update_of_ne hj _ _).trans (GridWeak.dg_st_ne x hj _).symm
    exact ⟨dig x, hmem x h2, by rw [he]; exact hmem _ h3⟩
  exact (key.trans hcard.le).trans hle

/-- The conflicts of a union of full lines come in full lines. -/
theorem cyl_le_conf {i : Fin D} {a : Fin D × Fin 2} {A : Finset (Fin (L ^ D))} (hA : Cyl i A)
    (h1 : 1 ≤ conf (brickLayer L D a.1 a.2) A) : L ≤ conf (brickLayer L D a.1 a.2) A := by
  classical
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_isC_of_one_le h1
  have hai : a.1 ≠ i := by
    intro h
    rw [h] at hx2 hx3
    exact hx3 (hA x (dg x i + 1) hx2).symm
  have hinj : Set.InjOn (fun b => st x i b) (Finset.range L : Set ℕ) := by
    intro b hb c hc hbc
    have hb' : b < L := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    have hc' : c < L := Finset.mem_range.1 (Finset.mem_coe.1 hc)
    have h2 : dg (st x i b) i = dg (st x i c) i := congrArg (fun y => dg y i) hbc
    rwa [GridWeak.dg_st_self x i hb', GridWeak.dg_st_self x i hc'] at h2
  have hcard : ((Finset.range L).image fun b => st x i b).card = L :=
    (Finset.card_image_of_injOn hinj).trans (Finset.card_range L)
  refine hcard.symm.le.trans (GridWeak.card_le_conf fun y hy => ?_)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  have hb' : b < L := Finset.mem_range.1 hb
  have hd : dg (st x i b) a.1 = dg x a.1 := GridWeak.dg_st_ne x hai b
  change IsC a.1 a.2 A (st x i b)
  refine ⟨by rw [hd]; exact hx1, by rw [hd]; exact hx2, ?_⟩
  rw [hd, GridWeak.st_comm x hai.symm hb' hx2, hA x b hb', hA (st x a.1 (dg x a.1 + 1)) b hb']
  exact hx3

/-- A set without conflicts with the two layers of the direction `i` is a union of full lines. -/
theorem cyl_of_closed {i : Fin D} {A : Finset (Fin (L ^ D))}
    (h : ∀ p : Fin 2, ∀ e ∈ brickLayer L D i p, (e.1.1 ∈ A ↔ e.1.2 ∈ A)) : Cyl i A := by
  intro x b hb
  have hstep : ∀ c, c + 1 < L → (st x i c ∈ A ↔ st x i (c + 1) ∈ A) := fun c hc =>
    GridWeak.closed_st (h ⟨c % 2, Nat.mod_lt c (by omega)⟩) x rfl hc
  have hall : ∀ c, c < L → (st x i c ∈ A ↔ st x i 0 ∈ A) := by
    intro c
    induction c with
    | zero => exact fun _ => Iff.rfl
    | succ c ih => exact fun hc => (hstep c hc).symm.trans (ih (by omega))
  have h1 := hall (dg x i) (GridWeak.dg_lt x i)
  rw [GridWeak.st_dg] at h1
  exact (hall b hb).trans h1.symm

/-- A union of full lines in every direction is trivial. -/
theorem trivial_of_cyl {A : Finset (Fin (L ^ D))} (h : ∀ i, Cyl i A) : A = ∅ ∨ A = univ := by
  -- two sites whose digits agree outside `J` are both in `A` or both not
  have key : ∀ (J : Finset (Fin D)) (x y : Fin (L ^ D)), (∀ i, i ∉ J → dg x i = dg y i) → (x ∈ A ↔ y ∈ A) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro x y hxy
      have hxy' : x = y := GridWeak.dg_ext fun i => hxy i (Finset.notMem_empty i)
      rw [hxy']
    | insert i J hi ih =>
      intro x y hxy
      refine (h i x (dg y i) (GridWeak.dg_lt y i)).symm.trans (ih _ y fun j hj => ?_)
      by_cases hji : j = i
      · rw [hji, GridWeak.dg_st_self x i (GridWeak.dg_lt y i)]
      · rw [GridWeak.dg_st_ne x hji]
        exact hxy j fun hj' => (Finset.mem_insert.1 hj').elim hji hj
  by_cases hne : A = ∅
  · exact Or.inl hne
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact Or.inr (Finset.eq_univ_of_forall fun y =>
      (key Finset.univ x y fun i hi => absurd (Finset.mem_univ i) hi).1 hx)

/-- If `A` looks the same on the lines with digits `c`, `c'` in the direction `i`, a conflict on the first line gives
one on the second. -/
theorem isC_parallel {i j : Fin D} (hij : i ≠ j) {p : Fin 2} {A : Finset (Fin (L ^ D))} {c c' : ℕ} (hc' : c' < L)
    (h : ∀ v, dg v i = c → (v ∈ A ↔ st v i c' ∈ A)) {w : Fin (L ^ D)} (hw : IsC j p A w) (hwc : dg w i = c) :
    IsC j p A (st w i c') := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hd : dg (st w i c') j = dg w j := GridWeak.dg_st_ne w hij.symm c'
  have hwc' : dg (st w j (dg w j + 1)) i = c := by rw [GridWeak.dg_st_ne w hij, hwc]
  refine ⟨by rw [hd, h1], by rw [hd]; exact h2, ?_⟩
  rw [hd, GridWeak.st_comm w hij hc' h2, ← h w hwc, ← h (st w j (dg w j + 1)) hwc']
  exact h3

/-- A layer of another direction that breaks the agreement of the pairs of the layer `(i, r)` has two conflicts that
differ by one step in the direction `i`. -/
theorem exists_twin_of_change {a : Fin D × Fin 2} {i : Fin D} (hi : a.1 ≠ i) {A A' : Finset (Fin (L ^ D))}
    (hS : Succ (brickLayer L D a.1 a.2) A A') {r : Fin 2}
    (h : ∀ e ∈ brickLayer L D i r, (e.1.1 ∈ A ↔ e.1.2 ∈ A))
    (h' : ¬ ∀ e ∈ brickLayer L D i r, (e.1.1 ∈ A' ↔ e.1.2 ∈ A')) : Twin a A i := by
  have hex : ∃ e ∈ brickLayer L D i r, ¬(e.1.1 ∈ A' ↔ e.1.2 ∈ A') := by
    by_contra hno
    refine h' fun e he => ?_
    by_contra hc
    exact hno ⟨e, he, hc⟩
  obtain ⟨e, he, hc'⟩ := hex
  obtain ⟨hr, hlt, he2⟩ := GridWeak.of_gate he
  have hcA := h e he
  -- one end of `e` changes
  have hchange : ∃ y, (dg y i = dg e.1.1 i ∨ dg y i = dg e.1.1 i + 1) ∧ ¬(y ∈ A' ↔ y ∈ A) := by
    by_cases h1 : e.1.1 ∈ A' ↔ e.1.1 ∈ A
    · refine ⟨e.1.2, Or.inr ?_, fun h2 => hc' (h1.trans (hcA.trans h2.symm))⟩
      rw [he2, GridWeak.dg_st_self _ _ hlt]
    · exact ⟨e.1.1, Or.inl rfl, h1⟩
  obtain ⟨y, hy, hyc⟩ := hchange
  obtain ⟨f, hf, hyf, hfc⟩ := hS.exists_conf hyc
  have hw : IsC a.1 a.2 A f.1.1 := GridWeak.isC_of_gate hf hfc
  have hwy : dg f.1.1 i = dg y i := by
    rcases hyf with h1 | h1
    · rw [h1]
    · rw [h1, (GridWeak.of_gate hf).2.2, GridWeak.dg_st_ne _ hi.symm]
  -- the layer `(i, r)` pairs the two lines site by site
  have hT : ∀ v, dg v i = dg e.1.1 i → (v ∈ A ↔ st v i (dg e.1.1 i + 1) ∈ A) := fun v hv => by
    have := GridWeak.closed_st h v hr hlt
    rwa [← hv, GridWeak.st_dg, hv] at this
  have hT' : ∀ v, dg v i = dg e.1.1 i + 1 → (v ∈ A ↔ st v i (dg e.1.1 i) ∈ A) := fun v hv => by
    have := GridWeak.closed_st h v hr hlt
    rw [this, ← hv, GridWeak.st_dg]
  rcases hy with hy | hy
  · have hwc : dg f.1.1 i = dg e.1.1 i := hwy.trans hy
    refine ⟨f.1.1, by rw [hwc]; exact hlt, hw, ?_⟩
    rw [hwc]
    exact isC_parallel hi.symm hlt hT hw hwc
  · have hwc : dg f.1.1 i = dg e.1.1 i + 1 := hwy.trans hy
    have hclt : dg e.1.1 i < L := by omega
    have hd : dg (st f.1.1 i (dg e.1.1 i)) i = dg e.1.1 i := GridWeak.dg_st_self _ i hclt
    refine ⟨st f.1.1 i (dg e.1.1 i), by rw [hd]; exact hlt, isC_parallel hi.symm hclt hT' hw hwc, ?_⟩
    rw [hd, GridWeak.st_st _ _ _ hlt, ← hwc, GridWeak.st_dg]
    exact hw

end StrongDesign.GridBounds

end
