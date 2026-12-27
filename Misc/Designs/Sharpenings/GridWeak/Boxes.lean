import Misc.Designs.Sharpenings.GridWeak.Defs

/-!
# Boxes of the grid, and what the shell argument uses of a graph

* `ShellGeom`: a circuit whose layers repeat, on a graph with boxes and connected shells. This is all that `Site.lean`
  and `isRelativeDesign_of_shells` use of the circuit.
* `gridGeom`: the brickwork on the open grid. `shell_connected`: the shells of the grid are connected.
* `cone_box`, `cone_compl_box`: a light cone grows by one step in each layer.
* `sum_sites_le`: the sum over the sites in the error of the open grid.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)

variable {n L D R N : ℕ}

theorem mem_box {z x : Fin (L ^ D)} {ρ : ℕ} : x ∈ box z ρ ↔ ∀ i, dg x i ≤ dg z i + ρ ∧ dg z i ≤ dg x i + ρ := by
  simp [box]

theorem dg_equiv (u : Fin D → Fin L) (i : Fin D) : dg (finFunctionFinEquiv u) i = (u i).1 := by
  rw [dg, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem dg_lt (z : Fin (L ^ D)) (i : Fin D) : dg z i < L := by
  rw [dg, ← finFunctionFinEquiv_symm_apply_val]
  exact Fin.isLt _

theorem box_mono (z : Fin (L ^ D)) {ρ ρ' : ℕ} (h : ρ ≤ ρ') : box z ρ ⊆ box z ρ' := fun x hx =>
  mem_box.2 fun i => by have := mem_box.1 hx i; omega

theorem mem_box_of_adj {z x y : Fin (L ^ D)} {ρ : ℕ} (h : gridDAdj L D x y) (hx : x ∈ box z ρ) :
    y ∈ box z (ρ + 1) := by
  obtain ⟨i, h1, h2⟩ := h
  refine mem_box.2 fun j => ?_
  have hj := mem_box.1 hx j
  by_cases hji : j = i
  · subst hji
    simp only [dg] at hj ⊢
    omega
  · have := h1 j hji
    simp only [dg] at hj ⊢
    omega

theorem card_box_le (z : Fin (L ^ D)) (ρ : ℕ) : (box z ρ).card ≤ (2 * ρ + 1) ^ D := by
  have h1 : (box z ρ).card ≤
      (Fintype.piFinset fun i => univ.filter fun t : Fin L => t.1 ≤ dg z i + ρ ∧ dg z i ≤ t.1 + ρ).card := by
    refine card_le_card_of_injOn finFunctionFinEquiv.symm (fun x hx => ?_) (Equiv.injective _).injOn
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    rw [mem_filter, finFunctionFinEquiv_symm_apply_val]
    exact ⟨mem_univ _, mem_box.1 hx i⟩
  refine h1.trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (2 * ρ + 1) fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  refine (card_le_card_of_injOn Fin.val (t := Icc (dg z i - ρ) (dg z i + ρ)) (fun t ht => ?_)
    Fin.val_injective.injOn).trans (by rw [Nat.card_Icc]; omega)
  have := (mem_filter.1 (mem_coe.1 ht)).2
  rw [mem_coe, mem_Icc]
  omega

/-! ## Graphs with boxes and shells -/

/-- What the shell argument uses of a circuit: `N` layers are a period, `R` is the size of the graph in each of the `D`
directions. -/
structure ShellGeom (n D R N : ℕ) where
  /-- the gates of the layer `t` -/
  lay : ℕ → List (Edge n)
  /-- the box of radius `ρ` around a site -/
  box : Fin n → ℕ → Finset (Fin n)
  /-- the edges of the graph -/
  adj : Fin n → Fin n → Prop
  adj_symm : ∀ {x y}, adj x y → adj y x
  lay_pairwise : ∀ t, (lay t).Pairwise GateDisjoint
  lay_adj : ∀ t, ∀ e ∈ lay t, adj e.1.1 e.1.2
  adj_gate : ∀ (k : ℕ) {x y}, adj x y → ∃ t, (N * k ≤ t ∧ t < N * k + N) ∧ ∃ e ∈ lay t, edgeSym e = s(x, y)
  self_mem : ∀ x, x ∈ box x 0
  mono : ∀ x {ρ ρ'}, ρ ≤ ρ' → box x ρ ⊆ box x ρ'
  step : ∀ {x y z ρ}, adj x y → x ∈ box z ρ → y ∈ box z (ρ + 1)
  card_le : ∀ x ρ, (box x ρ).card ≤ (2 * ρ + 1) ^ D
  pow_le : R ^ D ≤ n
  shell : ∀ x {a b}, a < b → 2 * b + 2 ≤ R → (box x b \ box x a).Nonempty ∧ ∀ f : Fin n → Fin n,
    (∀ u ∈ box x b \ box x a, ∀ v ∈ box x b \ box x a, adj u v → f u = f v) →
      ∀ u ∈ box x b \ box x a, ∀ v ∈ box x b \ box x a, f u = f v
  /-- a smaller neighbour of every site but `0` -/
  par : Fin n → Fin n
  par_lt : ∀ x : Fin n, x.1 ≠ 0 → (par x).1 < x.1
  par_adj : ∀ x : Fin n, x.1 ≠ 0 → adj x (par x)

/-- The ends of a gate on the pair `{x, y}`. -/
theorem ends_of_edgeSym {e : Edge n} {x y : Fin n} (h : edgeSym e = s(x, y)) :
    (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) := by
  unfold edgeSym at h
  exact Sym2.eq_iff.1 h

theorem ShellGeom.adj_ne (G : ShellGeom n D R N) {x y : Fin n} (h : G.adj x y) : x ≠ y := by
  intro hxy
  obtain ⟨_, -, e, -, hs⟩ := G.adj_gate 0 h
  have hne : e.1.1 ≠ e.1.2 := e.2
  rcases ends_of_edgeSym hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (h1.trans (hxy.trans h2.symm))
  · exact hne (h1.trans (hxy.symm.trans h2.symm))

/-- A small box is not everything. -/
theorem ShellGeom.exists_notMem (G : ShellGeom n D R N) (hD : 1 ≤ D) (x : Fin n) {ρ : ℕ} (h : 2 * ρ + 2 ≤ R) :
    ∃ y, y ∉ G.box x ρ := by
  by_contra hc
  push Not at hc
  have h1 : G.box x ρ = univ := Finset.eq_univ_iff_forall.2 hc
  have h2 := G.card_le x ρ
  rw [h1, card_univ, Fintype.card_fin] at h2
  have h3 : (2 * ρ + 1) ^ D < R ^ D := Nat.pow_lt_pow_left (by omega) (by omega)
  exact absurd (h2.trans_lt h3) (not_lt.2 G.pow_le)

/-- The gates of a period connect all sites. -/
theorem ShellGeom.isWindow_period (G : ShellGeom n D R N) (hn : 0 < n) (k : ℕ) :
    IsWindow ((List.range' (N * k) N).flatMap G.lay) := by
  have key : ∀ m : ℕ, ∀ y : Fin n, y.1 = m →
      (gateGraph ((List.range' (N * k) N).flatMap G.lay)).Reachable y ⟨0, hn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro y hy
      by_cases h0 : y.1 = 0
      · have h1 : y = ⟨0, hn⟩ := Fin.ext h0
        rw [h1]
      · have hadj := G.par_adj y h0
        have hlt : (G.par y).1 < m := by have := G.par_lt y h0; omega
        obtain ⟨t, ht, e, he, hs⟩ := G.adj_gate k hadj
        have h2 : (gateGraph ((List.range' (N * k) N).flatMap G.lay)).Adj y (G.par y) := by
          unfold gateGraph
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨?_, G.adj_ne hadj⟩
          exact ⟨e, List.mem_flatMap.2 ⟨t, List.mem_range'_1.2 ht, he⟩, hs.symm⟩
        exact h2.reachable.trans (ih _ hlt (G.par y) rfl)
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, hn⟩, fun x => (key _ x rfl).symm⟩

/-! ## Cones -/

/-- Disjoint gates add only the partners of the sites of `A`. -/
theorem mem_cone_layer {G : List (Edge n)} (hG : G.Pairwise GateDisjoint) {A : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ cone G A) :
    x ∈ A ∨ ∃ e ∈ G, (e.1.1 ∈ A ∧ x = e.1.2) ∨ (e.1.2 ∈ A ∧ x = e.1.1) := by
  induction G generalizing A with
  | nil => exact Or.inl hx
  | cons e G ih =>
    rw [List.pairwise_cons] at hG
    rw [cone_cons, StrongDesign.lcStep] at hx
    split at hx
    · next he =>
      have key : ∀ y, y ∈ insert e.1.1 (insert e.1.2 A) → y ≠ e.1.1 → y ≠ e.1.2 → y ∈ A := fun y hy h1 h2 =>
        mem_of_mem_insert_of_ne (mem_of_mem_insert_of_ne hy h1) h2
      rcases ih hG.2 hx with h | ⟨e', he', h⟩
      · by_cases h1 : x = e.1.1
        · exact he.imp (fun h => h1 ▸ h) fun h => ⟨e, List.mem_cons_self, Or.inr ⟨h, h1⟩⟩
        · by_cases h2 : x = e.1.2
          · exact he.symm.imp (fun h => h2 ▸ h) fun h => ⟨e, List.mem_cons_self, Or.inl ⟨h, h2⟩⟩
          · exact Or.inl (key x h h1 h2)
      · obtain ⟨d1, d2, d3, d4⟩ := hG.1 e' he'
        exact Or.inr ⟨e', List.mem_cons_of_mem _ he',
          h.imp (And.imp_left fun h => key _ h (Ne.symm d1) (Ne.symm d3))
            (And.imp_left fun h => key _ h (Ne.symm d2) (Ne.symm d4))⟩
    · exact (ih hG.2 hx).imp_right fun ⟨e', he', h⟩ => ⟨e', List.mem_cons_of_mem _ he', h⟩

/-- Sets that grow by at least the neighbours in each layer contain the cone. -/
theorem cone_slab_subset (G : ShellGeom n D R N) (B : ℕ → Finset (Fin n)) (a s : ℕ)
    (h0 : ∀ t < s, B t ⊆ B (t + 1)) (h1 : ∀ t < s, ∀ x ∈ B t, ∀ y, G.adj x y → y ∈ B (t + 1)) :
    cone ((List.range' a s).flatMap G.lay) (B 0) ⊆ B s := by
  induction s with
  | zero => exact subset_rfl
  | succ s ih =>
    have ih' := ih (fun t ht => h0 t (by omega)) fun t ht => h1 t (by omega)
    intro x hx
    rw [List.range'_1_concat, List.flatMap_append, cone_append, List.flatMap_singleton] at hx
    rcases mem_cone_layer (G.lay_pairwise _) hx with h | ⟨e, he, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact h0 s (by omega) (ih' h)
    · exact h1 s (by omega) _ (ih' h) _ (G.lay_adj _ e he)
    · exact h1 s (by omega) _ (ih' h) _ (G.adj_symm (G.lay_adj _ e he))

theorem cone_box (G : ShellGeom n D R N) (z : Fin n) (ρ a s : ℕ) :
    cone ((List.range' a s).flatMap G.lay) (G.box z ρ) ⊆ G.box z (ρ + s) :=
  cone_slab_subset G (fun t => G.box z (ρ + t)) a s (fun t _ => G.mono z (by omega))
    fun _ _ _ hx _ h => G.step h hx

theorem cone_compl_box (G : ShellGeom n D R N) (z : Fin n) (ρ a s : ℕ) :
    Disjoint (cone ((List.range' a s).flatMap G.lay) (univ \ G.box z (ρ + s))) (G.box z ρ) := by
  have h := cone_slab_subset G (fun t => univ \ G.box z (ρ + s - t)) a s
    (fun t _ => sdiff_subset_sdiff subset_rfl (G.mono z (by omega))) fun t ht x hx y hxy => by
      rw [mem_sdiff] at hx ⊢
      refine ⟨mem_univ _, fun hy => hx.2 ?_⟩
      have := G.step (G.adj_symm hxy) hy
      rwa [show ρ + s - (t + 1) + 1 = ρ + s - t by omega] at this
  simp only [Nat.sub_zero, Nat.add_sub_cancel] at h
  exact disjoint_of_subset_left h sdiff_disjoint

/-! ## Shells are connected -/

/-- Moving the coordinate `j` inside the box, while another coordinate is far from `z`, does not change `f`. -/
theorem move_coord {z : Fin (L ^ D)} {a b : ℕ} {α : Type} {f : Fin (L ^ D) → α}
    (hf : ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, gridDAdj L D x y → f x = f y)
    {u : Fin D → Fin L} (hu : ∀ i, (u i).1 ≤ dg z i + b ∧ dg z i ≤ (u i).1 + b) {i j : Fin D} (hij : i ≠ j)
    (hi : ¬((u i).1 ≤ dg z i + a ∧ dg z i ≤ (u i).1 + a)) (v : Fin L)
    (hv : v.1 ≤ dg z j + b ∧ dg z j ≤ v.1 + b) :
    f (finFunctionFinEquiv (Function.update u j v)) = f (finFunctionFinEquiv u) := by
  have hS : ∀ t : Fin L, t.1 ≤ dg z j + b ∧ dg z j ≤ t.1 + b →
      finFunctionFinEquiv (Function.update u j t) ∈ box z b \ box z a := fun t ht => by
    rw [mem_sdiff, mem_box, mem_box]
    refine ⟨fun k => ?_, fun h => hi ?_⟩
    · rw [dg_equiv]
      by_cases hk : k = j
      · subst hk; simpa using ht
      · simpa [hk] using hu k
    · simpa [dg_equiv, hij] using h i
  have main : ∀ m : ℕ, ∀ s t : Fin L, s.1 + m = t.1 → s.1 ≤ dg z j + b ∧ dg z j ≤ s.1 + b →
      t.1 ≤ dg z j + b ∧ dg z j ≤ t.1 + b →
      f (finFunctionFinEquiv (Function.update u j s)) = f (finFunctionFinEquiv (Function.update u j t)) := by
    intro m
    induction m with
    | zero => intro s t h _ _; rw [Fin.ext (a := s) (b := t) (by omega)]
    | succ m ih =>
      intro s t h hs ht
      have hs' : s.1 + 1 < L := by omega
      rw [← ih ⟨s.1 + 1, hs'⟩ t (by simp only; omega) (by simp only; omega) ht]
      refine hf _ (hS s hs) _ (hS _ (by simp only; omega)) ((GridD.gridDAdj_iff _ _).2 ⟨j, fun k hk => ?_, Or.inl ?_⟩)
      · simp [hk]
      · simp
  have huj : Function.update u j (u j) = u := Function.update_eq_self j u
  conv_rhs => rw [← huj]
  rcases le_total v.1 (u j).1 with h | h
  · exact main ((u j).1 - v.1) _ _ (by omega) hv (hu j)
  · exact (main (v.1 - (u j).1) _ _ (by omega) (hu j) hv).symm

theorem shell_connected (hD : 2 ≤ D) {z : Fin (L ^ D)} {a b : ℕ} (hab : a < b) (hb : 2 * b + 2 ≤ L)
    {α : Type} (f : Fin (L ^ D) → α)
    (hf : ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, gridDAdj L D x y → f x = f y) :
    (box z b \ box z a).Nonempty ∧ ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, f x = f y := by
  have hc : ∀ i, ∃ c : Fin L, c.1 = dg z i + b ∨ c.1 + b = dg z i := fun i => by
    have := dg_lt z i
    by_cases h : dg z i + b < L
    · exact ⟨⟨_, h⟩, Or.inl rfl⟩
    · exact ⟨⟨dg z i - b, by omega⟩, Or.inr (by simp only; omega)⟩
  choose c hc using hc
  have key : ∀ x ∈ box z b \ box z a, f x = f (finFunctionFinEquiv c) := fun x hx => by
    obtain ⟨u, rfl⟩ := finFunctionFinEquiv.surjective x
    rw [mem_sdiff, mem_box, mem_box] at hx
    simp only [dg_equiv] at hx
    obtain ⟨hu, hx⟩ := hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hi' : ¬((u i).1 ≤ dg z i + a ∧ dg z i ≤ (u i).1 + a) := fun h => by have := hi h.1; omega
    have hw : ∀ s : Finset (Fin D), ∀ k, ((if k ∈ s then c k else u k : Fin L) : ℕ) ≤ dg z k + b ∧
        dg z k ≤ ((if k ∈ s then c k else u k : Fin L) : ℕ) + b := fun s k => by
      have := hc k
      have := hu k
      split <;> omega
    have hs : ∀ s : Finset (Fin D), i ∉ s →
        f (finFunctionFinEquiv fun k => if k ∈ s then c k else u k) = f (finFunctionFinEquiv u) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        intro his
        rw [mem_insert, not_or] at his
        rw [← ih his.2, ← move_coord hf (hw s) his.1 (by rwa [ite_eq_right his.2]) (c j) (by have := hc j; omega)]
        congr 2
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
    have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
    obtain ⟨j, hji⟩ := exists_ne i
    rw [← hs (univ.erase i) (notMem_erase _ _), ← move_coord hf (hw (univ.erase i)) hji
      (by rw [ite_eq_left (mem_erase.2 ⟨hji, mem_univ _⟩)]; have := hc j; omega) (c i) (by have := hc i; omega)]
    congr 2
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  refine ⟨⟨finFunctionFinEquiv c, ?_⟩, fun x hx y hy => (key x hx).trans (key y hy).symm⟩
  rw [mem_sdiff, mem_box, mem_box]
  simp only [dg_equiv]
  refine ⟨fun i => by have := hc i; omega, fun h => ?_⟩
  have := hc ⟨0, by omega⟩
  have := h ⟨0, by omega⟩
  omega

/-! ## The open grid -/

/-- A site other than `0` has a smaller neighbour. -/
theorem exists_par (x : Fin (L ^ D)) (hx : x.1 ≠ 0) : ∃ y : Fin (L ^ D), y.1 < x.1 ∧ gridDAdj L D x y := by
  obtain ⟨i, hi⟩ : ∃ i, (finFunctionFinEquiv.symm x i).1 ≠ 0 := by
    by_contra h
    push Not at h
    refine hx ?_
    rw [← finFunctionFinEquiv.apply_symm_apply x, finFunctionFinEquiv_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]
  set f := finFunctionFinEquiv.symm x with hf
  have hfi := (f i).2
  set g := Function.update f i ⟨(f i).1 - 1, by omega⟩ with hg
  have hgi : (finFunctionFinEquiv g).1 / L ^ i.1 % L = (f i).1 - 1 := by
    rw [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply, hg, Function.update_self]
  have hlt : (finFunctionFinEquiv g).1 / L ^ i.1 % L + 1 < L := by omega
  have hxe : x = (brickGate L D i (finFunctionFinEquiv g) hlt).1.2 := by
    apply finFunctionFinEquiv.symm.injective
    rw [GridDBrick.symm_brickGate_snd, Equiv.symm_apply_apply, ← hf]
    funext j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact Fin.ext (by simp only [hgi]; omega)
    · rw [Function.update_of_ne hji, hg, Function.update_of_ne hji]
  refine ⟨finFunctionFinEquiv g, ?_, ?_⟩
  · have : x.1 = (finFunctionFinEquiv g).1 + L ^ i.1 := congrArg Fin.val hxe
    have : 0 < L ^ i.1 := pow_pos (by omega) _
    omega
  · have h := GridDBrick.gridDAdj_brickGate i (finFunctionFinEquiv g) hlt
    rw [← hxe] at h
    exact GridD.gridDAdj_symm h

private theorem exists_par' (x : Fin (L ^ D)) :
    ∃ y : Fin (L ^ D), x.1 ≠ 0 → y.1 < x.1 ∧ gridDAdj L D x y := by
  by_cases hx : x.1 ≠ 0
  · obtain ⟨y, hy⟩ := exists_par x hx
    exact ⟨y, fun _ => hy⟩
  · exact ⟨x, fun h => absurd h hx⟩

/-- The open grid. -/
def gridGeom (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) : ShellGeom (L ^ D) D L (2 * D) where
  lay := fun t => brickLayer L D (σ t).1 (σ t).2
  box := box
  adj := gridDAdj L D
  adj_symm := by
    intro x y h
    exact GridD.gridDAdj_symm h
  lay_pairwise := fun _ => GridDBrick.brickLayer_pairwise _ _
  lay_adj := fun _ _ he => GridDBrick.gridDAdj_of_mem_brickLayer he
  adj_gate := by
    intro k x y h
    obtain ⟨e, he, hs⟩ := (GridDBrick.isGridDWindow_period hσ k).2 x y h
    obtain ⟨t, ht, het⟩ := List.mem_flatMap.1 he
    exact ⟨t, List.mem_range'_1.1 ht, e, het, hs⟩
  self_mem := fun _ => mem_box.2 fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  mono := by
    intro x ρ ρ' h
    exact box_mono x h
  step := by
    intro x y z ρ h hx
    exact mem_box_of_adj h hx
  card_le := fun x ρ => card_box_le x ρ
  pow_le := le_rfl
  shell := by
    intro x a b hab hb
    exact ⟨(shell_connected hD (z := x) hab hb (fun _ => ()) fun _ _ _ _ _ => rfl).1,
      fun f hf => (shell_connected hD (z := x) hab hb f hf).2⟩
  par := fun x => (exists_par' x).choose
  par_lt := fun x hx => ((exists_par' x).choose_spec hx).1
  par_adj := fun x hx => ((exists_par' x).choose_spec hx).2

/-! ## The sum over the sites -/

theorem sum_sites_le {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) {ρ P : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (h1 : (L : ℝ) * r ^ (4 * P) ≤ δ) (h2 : r ^ (D * P) ≤ δ) (hB : 2 * (ρ : ℝ) + 3 ≤ B) :
    ∑ z : Fin (L ^ D), r ^ (if (cuts z ρ).card = D then D * P else 4 * (D - (cuts z ρ).card) * P) ≤ δ * B ^ D := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let g : Fin L → ℝ := fun t => if t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1 then 1 else 1 / L
  have hterm : ∀ z : Fin (L ^ D), r ^ (if (cuts z ρ).card = D then D * P else 4 * (D - (cuts z ρ).card) * P) ≤
      δ * ∏ i, g (finFunctionFinEquiv.symm z i) := fun z => by
    have hg : ∏ i, g (finFunctionFinEquiv.symm z i) = (1 / (L : ℝ)) ^ (D - (cuts z ρ).card) := by
      have : ∀ i, g (finFunctionFinEquiv.symm z i) = if i ∈ cuts z ρ then 1 else 1 / (L : ℝ) := fun i => by
        have hm : i ∈ cuts z ρ ↔ dg z i ≤ ρ ∨ L ≤ dg z i + ρ + 1 := by simp [cuts]
        simp only [g, finFunctionFinEquiv_symm_apply_val, hm, dg]
      rw [prod_congr rfl fun i _ => this i, prod_ite, prod_const_one, one_mul, prod_const]
      congr 1
      rw [show univ.filter (fun i => i ∉ cuts z ρ) = (cuts z ρ)ᶜ by ext; simp, card_compl, Fintype.card_fin]
    rw [hg]
    split
    · next h => rw [h, Nat.sub_self, pow_zero, mul_one]; exact h2
    · next h =>
      have hle : (cuts z ρ).card ≤ D := (card_le_univ _).trans_eq (Fintype.card_fin D)
      obtain ⟨m, hm⟩ : ∃ m, D - (cuts z ρ).card = m + 1 := ⟨D - (cuts z ρ).card - 1, by omega⟩
      rw [hm, show 4 * (m + 1) * P = 4 * P * (m + 1) by ring, pow_mul]
      have h3 : r ^ (4 * P) ≤ δ * (1 / L) := by rw [mul_one_div, le_div_iff₀ hL0]; linarith
      refine (pow_le_pow_left₀ (pow_nonneg hr0 _) h3 _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ0 hδ1 m.succ_ne_zero) (by positivity)
  have hsum : ∑ t, g t ≤ B := by
    have h3 : ∀ t : Fin L, g t ≤ (if t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1 then (1 : ℝ) else 0) + 1 / L := fun t => by
      have : (0 : ℝ) ≤ 1 / L := by positivity
      simp only [g]
      split <;> linarith
    have h4 : (univ.filter fun t : Fin L => t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1).card ≤ 2 * ρ + 2 := by
      refine (card_le_card_of_injOn Fin.val (t := range (ρ + 1) ∪ Ico (L - (ρ + 1)) L) (fun t ht => ?_)
        Fin.val_injective.injOn).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
      have := (mem_filter.1 (mem_coe.1 ht)).2
      rw [mem_coe, mem_union, mem_range, mem_Ico]
      omega
    refine (sum_le_sum fun t _ => h3 t).trans ?_
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hL0.ne']
    have h5 : ((univ.filter fun t : Fin L => t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1).card : ℝ) ≤ 2 * ρ + 2 := by exact_mod_cast h4
    linarith
  refine (sum_le_sum fun z _ => hterm z).trans ?_
  rw [← mul_sum, Equiv.sum_comp finFunctionFinEquiv.symm fun u : Fin D → Fin L => ∏ i, g (u i), ← Fintype.sum_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun t _ => ?_) hsum D) hδ0
  simp only [g]
  split <;> positivity

end StrongDesign.GridWeak

end
