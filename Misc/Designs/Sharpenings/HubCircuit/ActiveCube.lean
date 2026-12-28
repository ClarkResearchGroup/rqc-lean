import Misc.Designs.Sharpenings.HubCircuit.ActiveAlgebra

/-!
# The last layer of a sweep of the cube

Part of the proof of `LineDecay` (`Misc/Designs/Sharpenings/HubCircuit/Defs.lean`). A sweep of the cube `{0,1}^(T+1)` whose last
layer is in direction `j` consists of a sweep of each of the two halves `x j = 0`, `x j = 1`, followed by one gate for every pair
of points that differ in the coordinate `j`.

## Main definitions

* `ins j c w`: the point of the cube with coordinate `j` equal to `c` and the other coordinates `w`; `res j`: the other
  coordinates.
* `glue j z`: the function on the cube with the values `z.1` and `z.2` on the two halves.
* `half j c M`: the gates of `M` in the half `c`.

## Main results

* `sweep_half`: the gates of the first layers, in each half, are a sweep.
* `run_layer_prodG`: the last layer acts on the products of `g` by the matrix `Kp`.
* `lineCoef_split`: the coefficients at the end from those of the two halves.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Active

/-! ## Lists -/

theorem list_eq_singleton {α : Type*} {L : List α} {a : α} (hN : L.Nodup) (h : ∀ e, e ∈ L ↔ e = a) : L = [a] := by
  cases L with
  | nil => exact absurd ((h a).2 rfl) List.not_mem_nil
  | cons x L =>
    have hx : x = a := (h x).1 List.mem_cons_self
    have hx' : x ∉ L := (List.nodup_cons.1 hN).1
    have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons y L' =>
        have hy : y = a := (h y).1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hxy : x = y := hx.trans hy.symm
        have hm : x ∈ y :: L' := by
          rw [hxy]
          exact List.mem_cons_self
        exact absurd hm hx'
    rw [hx, hL]

theorem exists_eq_append_singleton {α : Type*} (L : List α) (h : L ≠ []) : ∃ (L' : List α) (a : α), L = L' ++ [a] := by
  induction L with
  | nil => exact absurd rfl h
  | cons x L ih =>
    by_cases hL : L = []
    · exact ⟨[], x, by rw [hL, List.nil_append]⟩
    · obtain ⟨L', a, h'⟩ := ih hL
      exact ⟨x :: L', a, by rw [h', List.cons_append]⟩

theorem exists_map_eq {α β : Type*} (f : α → β) (L : List β) (h : ∀ y ∈ L, ∃ x, f x = y) : ∃ L' : List α, L'.map f = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons y L ih =>
    obtain ⟨x, hx⟩ := h y List.mem_cons_self
    obtain ⟨L', hL'⟩ := ih fun y' hy' => h y' (List.mem_cons_of_mem _ hy')
    exact ⟨x :: L', by rw [List.map_cons, hx, hL']⟩

/-! ## Blocks with respect to a bijection -/

section Blocks

variable {B W V : Type} [DecidableEq B]

/-- The gates of `M` in the block `l`, where `τ` identifies the sites with pairs (block, position). -/
def blk (τ : B × W ≃ V) (l : B) (M : List (V × V)) : List (W × W) := blockOf l (M.map (Prod.map τ.symm τ.symm))

theorem blk_append (τ : B × W ≃ V) (l : B) (M M' : List (V × V)) : blk τ l (M ++ M') = blk τ l M ++ blk τ l M' := by
  unfold blk
  rw [List.map_append, blockOf_append]

theorem blk_cons_pos (τ : B × W ≃ V) (l : B) (e : V × V) (M : List (V × V)) (h : (τ.symm e.1).1 = l) :
    blk τ l (e :: M) = ((τ.symm e.1).2, (τ.symm e.2).2) :: blk τ l M := by
  unfold blk blockOf
  rw [List.map_cons]
  refine List.filterMap_cons_some ?_
  change (if (τ.symm e.1).1 = l then some ((τ.symm e.1).2, (τ.symm e.2).2) else none) = _
  exact ite_eq_left h

theorem blk_cons_neg (τ : B × W ≃ V) (l : B) (e : V × V) (M : List (V × V)) (h : ¬(τ.symm e.1).1 = l) :
    blk τ l (e :: M) = blk τ l M := by
  unfold blk blockOf
  rw [List.map_cons]
  refine List.filterMap_cons_none ?_
  change (if (τ.symm e.1).1 = l then some ((τ.symm e.1).2, (τ.symm e.2).2) else none) = none
  exact ite_eq_right h

theorem mem_blk (τ : B × W ≃ V) (l : B) (M : List (V × V)) (p : W × W) :
    p ∈ blk τ l M ↔ ∃ e ∈ M, (τ.symm e.1).1 = l ∧ ((τ.symm e.1).2, (τ.symm e.2).2) = p := by
  induction M with
  | nil =>
    constructor
    · intro h
      have h' : p ∈ ([] : List (W × W)) := h
      exact absurd h' List.not_mem_nil
    · rintro ⟨e, he, -⟩
      exact absurd he List.not_mem_nil
  | cons e M ih =>
    by_cases h : (τ.symm e.1).1 = l
    · rw [blk_cons_pos τ l e M h, List.mem_cons, ih]
      constructor
      · rintro (h1 | ⟨e', he', h1⟩)
        · exact ⟨e, List.mem_cons_self, h, h1.symm⟩
        · exact ⟨e', List.mem_cons_of_mem _ he', h1⟩
      · rintro ⟨e', he', h1, h2⟩
        rcases List.mem_cons.1 he' with h3 | h3
        · rw [h3] at h2
          exact Or.inl h2.symm
        · exact Or.inr ⟨e', h3, h1, h2⟩
    · rw [blk_cons_neg τ l e M h, ih]
      constructor
      · rintro ⟨e', he', h1⟩
        exact ⟨e', List.mem_cons_of_mem _ he', h1⟩
      · rintro ⟨e', he', h1, h2⟩
        rcases List.mem_cons.1 he' with h3 | h3
        · rw [h3] at h1
          exact absurd h1 h
        · exact ⟨e', h3, h1, h2⟩

/-- If the second site of every gate is a function of the first, a block has no repeated gates. -/
theorem nodup_blk (τ : B × W ≃ V) (l : B) (up : V → V) (M : List (V × V)) (hN : M.Nodup) (h : ∀ e ∈ M, e.2 = up e.1) :
    (blk τ l M).Nodup := by
  induction M with
  | nil =>
    change ([] : List (W × W)).Nodup
    exact List.nodup_nil
  | cons e M ih =>
    obtain ⟨hN1, hN2⟩ := List.nodup_cons.1 hN
    have ih' := ih hN2 fun e' he' => h e' (List.mem_cons_of_mem _ he')
    by_cases hl : (τ.symm e.1).1 = l
    · rw [blk_cons_pos τ l e M hl]
      refine List.nodup_cons.2 ⟨fun hm => hN1 ?_, ih'⟩
      obtain ⟨e', he', h1, h2⟩ := (mem_blk τ l M _).1 hm
      have h3 : (τ.symm e'.1).2 = (τ.symm e.1).2 := congrArg Prod.fst h2
      have h4 : τ.symm e'.1 = τ.symm e.1 := Prod.ext (h1.trans hl.symm) h3
      have h5 : e'.1 = e.1 := τ.symm.injective h4
      have h6 : e'.2 = e.2 := by
        rw [h e' (List.mem_cons_of_mem _ he'), h e List.mem_cons_self, h5]
      have h7 : e' = e := Prod.ext h5 h6
      rw [← h7]
      exact he'
    · rw [blk_cons_neg τ l e M hl]
      exact ih'

variable [DecidableEq W] [DecidableEq V] [Fintype B]

/-- Independence of the blocks. -/
theorem run_blk_prod (C : PairChain) (τ : B × W ≃ V) (M : List (V × V))
    (hM : ∀ e ∈ M, (τ.symm e.1).1 = (τ.symm e.2).1) (φ : B → (W → Bool) → ℝ) (x : V → Bool) :
    run C M (fun y => ∏ l, φ l fun w => y (τ (l, w))) x = ∏ l, run C (blk τ l M) (φ l) fun w => x (τ (l, w)) := by
  have hid : (Prod.map τ τ) ∘ (Prod.map τ.symm τ.symm) = (id : V × V → V × V) := by
    funext e
    exact Prod.ext (τ.apply_symm_apply _) (τ.apply_symm_apply _)
  have h1 : (M.map (Prod.map τ.symm τ.symm)).map (Prod.map τ τ) = M := by
    rw [List.map_map, hid, List.map_id]
  have h2 : ∀ e ∈ M.map (Prod.map τ.symm τ.symm), e.1.1 = e.2.1 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact hM e' he'
  have h3 : (fun y : B × W → Bool => ∏ l, φ l fun w => (y ∘ τ.symm) (τ (l, w))) =
      fun y => ∏ l, φ l fun w => y (l, w) := by
    funext y
    refine Finset.prod_congr rfl fun l _ => congrArg (φ l) (funext fun w => ?_)
    exact congrArg y (τ.symm_apply_apply (l, w))
  calc run C M (fun y => ∏ l, φ l fun w => y (τ (l, w))) x
      = run C ((M.map (Prod.map τ.symm τ.symm)).map (Prod.map τ τ)) (fun y => ∏ l, φ l fun w => y (τ (l, w))) x := by
        rw [h1]
    _ = run C (M.map (Prod.map τ.symm τ.symm)) (fun y => ∏ l, φ l fun w => (y ∘ τ.symm) (τ (l, w))) (x ∘ τ) :=
        run_equiv C τ _ _ _
    _ = run C (M.map (Prod.map τ.symm τ.symm)) (fun y => ∏ l, φ l fun w => y (l, w)) (x ∘ τ) := by rw [h3]
    _ = ∏ l, run C (blk τ l M) (φ l) fun w => x (τ (l, w)) := run_prod C _ h2 φ (x ∘ τ)

end Blocks

/-! ## One coordinate of the cube -/

variable {T : ℕ}

/-- The point with coordinate `j` equal to `c` and the other coordinates `w`. -/
def ins (j : Fin (T + 1)) (c : Bool) (w : Cube T) : Cube (T + 1) := Fin.insertNth (α := fun _ => Bool) j c w

/-- The coordinates other than `j`. -/
def res (j : Fin (T + 1)) (v : Cube (T + 1)) : Cube T := fun i => v (j.succAbove i)

theorem ins_same (j : Fin (T + 1)) (c : Bool) (w : Cube T) : ins j c w j = c :=
  Fin.insertNth_apply_same (α := fun _ => Bool) j c w

theorem ins_succAbove (j : Fin (T + 1)) (c : Bool) (w : Cube T) (i : Fin T) : ins j c w (j.succAbove i) = w i :=
  Fin.insertNth_apply_succAbove (α := fun _ => Bool) j c w i

theorem res_ins (j : Fin (T + 1)) (c : Bool) (w : Cube T) : res j (ins j c w) = w :=
  funext fun i => ins_succAbove j c w i

theorem cube_ext (j : Fin (T + 1)) {x y : Cube (T + 1)} (h0 : x j = y j) (h : res j x = res j y) : x = y := by
  funext k
  by_cases hk : k = j
  · rw [hk]
    exact h0
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk
    rw [← hi]
    exact congrFun h i

theorem ins_res (j : Fin (T + 1)) (v : Cube (T + 1)) : ins j (v j) (res j v) = v :=
  cube_ext j (ins_same j _ _) (res_ins j _ _)

theorem update_succAbove_same (j : Fin (T + 1)) (i : Fin T) (v : Cube (T + 1)) :
    Function.update v (j.succAbove i) true j = v j :=
  Function.update_of_ne (Fin.succAbove_ne j i).symm _ _

theorem res_update_succAbove (j : Fin (T + 1)) (i : Fin T) (v : Cube (T + 1)) :
    res j (Function.update v (j.succAbove i) true) = Function.update (res j v) i true := by
  funext k
  change Function.update v (j.succAbove i) true (j.succAbove k) = Function.update (res j v) i true k
  by_cases hk : k = i
  · rw [hk, Function.update_self, Function.update_self]
  · have h1 : Function.update v (j.succAbove i) true (j.succAbove k) = v (j.succAbove k) :=
      Function.update_of_ne (fun h => hk (Fin.succAbove_right_injective h)) _ _
    have h2 : Function.update (res j v) i true k = res j v k := Function.update_of_ne hk _ _
    exact h1.trans h2.symm

theorem res_update_same (j : Fin (T + 1)) (v : Cube (T + 1)) : res j (Function.update v j true) = res j v :=
  funext fun i => Function.update_of_ne (Fin.succAbove_ne j i) _ _

/-- The cube as two halves. -/
def halves (j : Fin (T + 1)) : Bool × Cube T ≃ Cube (T + 1) where
  toFun p := ins j p.1 p.2
  invFun v := (v j, res j v)
  left_inv p := Prod.ext (ins_same j p.1 p.2) (res_ins j p.1 p.2)
  right_inv v := ins_res j v

/-- The cube as the set of the pairs of points that differ in the coordinate `j`. -/
def fibres (j : Fin (T + 1)) : Cube T × Bool ≃ Cube (T + 1) where
  toFun p := ins j p.2 p.1
  invFun v := (res j v, v j)
  left_inv p := Prod.ext (res_ins j p.2 p.1) (ins_same j p.2 p.1)
  right_inv v := ins_res j v

/-! ## Functions on the cube -/

/-- The function with the values `z.1` and `z.2` on the two halves. -/
def glue {Ω : Type} (j : Fin (T + 1)) (z : (Cube T → Ω) × (Cube T → Ω)) (v : Cube (T + 1)) : Ω :=
  if v j = true then z.2 (res j v) else z.1 (res j v)

theorem glue_false {Ω : Type} (j : Fin (T + 1)) (z : (Cube T → Ω) × (Cube T → Ω)) (w : Cube T) :
    glue j z (ins j false w) = z.1 w := by
  have h : ¬ins j false w j = true := by
    rw [ins_same]
    exact false_ne
  unfold glue
  rw [res_ins, ite_eq_right h]

theorem glue_true {Ω : Type} (j : Fin (T + 1)) (z : (Cube T → Ω) × (Cube T → Ω)) (w : Cube T) :
    glue j z (ins j true w) = z.2 w := by
  unfold glue
  rw [res_ins, ite_eq_left (ins_same j true w)]

/-- Functions on the cube and pairs of functions on its halves. -/
def glueEquiv (Ω : Type) (j : Fin (T + 1)) : (Cube T → Ω) × (Cube T → Ω) ≃ (Cube (T + 1) → Ω) where
  toFun := glue j
  invFun o := (fun w => o (ins j false w), fun w => o (ins j true w))
  left_inv z := Prod.ext (funext fun w => glue_false j z w) (funext fun w => glue_true j z w)
  right_inv o := by
    funext v
    have h := ins_res j v
    by_cases hv : v j = true
    · rw [hv] at h
      change (if v j = true then o (ins j true (res j v)) else o (ins j false (res j v))) = o v
      rw [ite_eq_left hv, h]
    · have hv' : v j = false := by
        cases hc : v j
        · rfl
        · exact absurd hc hv
      rw [hv'] at h
      change (if v j = true then o (ins j true (res j v)) else o (ins j false (res j v))) = o v
      rw [ite_eq_right hv, h]

theorem prod_halves (j : Fin (T + 1)) (f : Cube (T + 1) → ℝ) :
    ∏ v, f v = (∏ w, f (ins j false w)) * ∏ w, f (ins j true w) := by
  calc ∏ v, f v = ∏ p : Bool × Cube T, f (halves j p) := (Equiv.prod_comp (halves j) f).symm
    _ = ∏ c : Bool, ∏ w : Cube T, f (ins j c w) := Fintype.prod_prod_type fun p : Bool × Cube T => f (halves j p)
    _ = (∏ w, f (ins j true w)) * ∏ w, f (ins j false w) := Fintype.prod_bool fun c => ∏ w : Cube T, f (ins j c w)
    _ = (∏ w, f (ins j false w)) * ∏ w, f (ins j true w) := mul_comm _ _

theorem sum_halves (j : Fin (T + 1)) (f : Cube (T + 1) → ℕ) :
    ∑ v, f v = (∑ w, f (ins j false w)) + ∑ w, f (ins j true w) := by
  calc ∑ v, f v = ∑ p : Bool × Cube T, f (halves j p) := (Equiv.sum_comp (halves j) f).symm
    _ = ∑ c : Bool, ∑ w : Cube T, f (ins j c w) := Fintype.sum_prod_type fun p : Bool × Cube T => f (halves j p)
    _ = (∑ w, f (ins j true w)) + ∑ w, f (ins j false w) := Fintype.sum_bool fun c => ∑ w : Cube T, f (ins j c w)
    _ = (∑ w, f (ins j false w)) + ∑ w, f (ins j true w) := add_comm _ _

theorem deg_glue (j : Fin (T + 1)) (z : (Cube T → Bool) × (Cube T → Bool)) : deg (glue j z) = deg z.1 + deg z.2 := by
  have h1 : (∑ w, if glue j z (ins j false w) = true then 1 else 0 : ℕ) = deg z.1 :=
    Finset.sum_congr rfl fun w _ => by rw [glue_false]
  have h2 : (∑ w, if glue j z (ins j true w) = true then 1 else 0 : ℕ) = deg z.2 :=
    Finset.sum_congr rfl fun w _ => by rw [glue_true]
  rw [← h1, ← h2]
  exact sum_halves j fun v => if glue j z v = true then 1 else 0

/-- A product of functions `g` on the cube, pair by pair. -/
theorem prodG_glue (C : PairChain) (j : Fin (T + 1)) (z : (Cube T → Bool) × (Cube T → Bool)) (y : Cube (T + 1) → Bool) :
    prodG C (glue j z) y = ∏ w, (g1 C (z.1 w) (y (ins j false w)) * g1 C (z.2 w) (y (ins j true w))) := by
  have h1 : prodG C (glue j z) y = (∏ w, g1 C (glue j z (ins j false w)) (y (ins j false w))) *
      ∏ w, g1 C (glue j z (ins j true w)) (y (ins j true w)) := prod_halves j fun v => g1 C (glue j z v) (y v)
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [glue_false, glue_true]

/-- A product of functions `g` on the cube, half by half. -/
theorem prodG_glue_halves (C : PairChain) (j : Fin (T + 1)) (z : (Cube T → Bool) × (Cube T → Bool))
    (y : Cube (T + 1) → Bool) :
    prodG C (glue j z) y = ∏ c : Bool, prodG C (if c = true then z.2 else z.1) fun w => y (halves j (c, w)) := by
  have h1 : ∏ c : Bool, prodG C (if c = true then z.2 else z.1) (fun w => y (halves j (c, w))) =
      prodG C z.2 (fun w => y (ins j true w)) * prodG C z.1 (fun w => y (ins j false w)) :=
    Fintype.prod_bool fun c : Bool => prodG C (if c = true then z.2 else z.1) fun w => y (halves j (c, w))
  have h2 : prodG C (glue j z) y =
      prodG C z.1 (fun w => y (ins j false w)) * prodG C z.2 (fun w => y (ins j true w)) :=
    (prodG_glue C j z y).trans Finset.prod_mul_distrib
  rw [h1, h2, mul_comm]

/-! ## The layers -/

/-- The gates of `M` in the half `c`. -/
def half (j : Fin (T + 1)) (c : Bool) (M : List (Cube (T + 1) × Cube (T + 1))) : List (Cube T × Cube T) :=
  blk (halves j) c M

/-- A layer in another direction than `j`, in one half. -/
theorem isLayer_half (j : Fin (T + 1)) (i : Fin T) (c : Bool) {L : List (Cube (T + 1) × Cube (T + 1))}
    (h : IsLayer (fun x : Cube (T + 1) => x (j.succAbove i) = false) (fun x => Function.update x (j.succAbove i) true) L) :
    IsLayer (fun x : Cube T => x i = false) (fun x => Function.update x i true) (half j c L) := by
  refine ⟨nodup_blk (halves j) c (fun x => Function.update x (j.succAbove i) true) L h.1
    fun e he => ((h.2 e).1 he).2, fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨e, he, -, h3⟩ := (mem_blk (halves j) c L p).1 hp
    obtain ⟨h1, h2⟩ := (h.2 e).1 he
    have h2' : e.2 = Function.update e.1 (j.succAbove i) true := h2
    have p1 : res j e.1 = p.1 := congrArg Prod.fst h3
    have p2 : res j e.2 = p.2 := congrArg Prod.snd h3
    constructor
    · change p.1 i = false
      rw [← p1]
      exact h1
    · change p.2 = Function.update p.1 i true
      rw [← p1, ← p2, h2', res_update_succAbove]
  · rintro ⟨h1, h2⟩
    have h1' : p.1 i = false := h1
    have h2' : p.2 = Function.update p.1 i true := h2
    refine (mem_blk (halves j) c L p).2 ⟨(ins j c p.1, ins j c p.2), (h.2 _).2 ⟨?_, ?_⟩, ins_same j c p.1,
      Prod.ext (res_ins j c p.1) (res_ins j c p.2)⟩
    · change ins j c p.1 (j.succAbove i) = false
      rw [ins_succAbove, h1']
    · change ins j c p.2 = Function.update (ins j c p.1) (j.succAbove i) true
      refine cube_ext j ?_ ?_
      · rw [update_succAbove_same, ins_same, ins_same]
      · rw [res_update_succAbove, res_ins, res_ins, h2']

/-- **The first layers.** They act inside the halves, and in each half they are a sweep. -/
theorem sweep_half (j : Fin (T + 1)) (ds : List (Fin T)) :
    ∀ M : List (Cube (T + 1) × Cube (T + 1)), CubeSweep (ds.map j.succAbove) M →
      (∀ e ∈ M, e.1 j = e.2 j) ∧ ∀ c, CubeSweep ds (half j c M) := by
  induction ds with
  | nil =>
    intro M h
    have hM : M = [] := h
    rw [hM]
    refine ⟨fun e he => absurd he List.not_mem_nil, fun c => ?_⟩
    change half j c [] = []
    rfl
  | cons i ds ih =>
    intro M h
    have h' : ∃ L M', IsLayer (fun x : Cube (T + 1) => x (j.succAbove i) = false)
        (fun x => Function.update x (j.succAbove i) true) L ∧ CubeSweep (ds.map j.succAbove) M' ∧ M = L ++ M' := h
    obtain ⟨L, M', hL, hM', hM⟩ := h'
    obtain ⟨a1, a2⟩ := ih M' hM'
    rw [hM]
    constructor
    · intro e he
      rcases List.mem_append.1 he with h1 | h1
      · have h2 : e.2 = Function.update e.1 (j.succAbove i) true := ((hL.2 e).1 h1).2
        rw [h2, update_succAbove_same]
      · exact a1 e h1
    · intro c
      change ∃ L₁ M₁, IsLayer (fun x : Cube T => x i = false) (fun x => Function.update x i true) L₁ ∧
        CubeSweep ds M₁ ∧ half j c (L ++ M') = L₁ ++ M₁
      exact ⟨half j c L, half j c M', isLayer_half j i c hL, a2 c, blk_append (halves j) c L M'⟩

/-- The last layer has one gate for each pair of points. -/
theorem blk_fibres (j : Fin (T + 1)) (w : Cube T) {L : List (Cube (T + 1) × Cube (T + 1))}
    (h : IsLayer (fun x : Cube (T + 1) => x j = false) (fun x => Function.update x j true) L) :
    blk (fibres j) w L = [(false, true)] := by
  refine list_eq_singleton (nodup_blk (fibres j) w (fun x => Function.update x j true) L h.1
    fun e he => ((h.2 e).1 he).2) fun p => ?_
  rw [mem_blk]
  constructor
  · rintro ⟨e, he, -, h3⟩
    have h1 : e.1 j = false := ((h.2 e).1 he).1
    have h2 : e.2 = Function.update e.1 j true := ((h.2 e).1 he).2
    rw [← h3]
    change (e.1 j, e.2 j) = (false, true)
    rw [h2, Function.update_self, h1]
  · intro hp
    rw [hp]
    refine ⟨(ins j false w, ins j true w), (h.2 _).2 ⟨ins_same j false w, ?_⟩, res_ins j false w,
      Prod.ext (ins_same j false w) (ins_same j true w)⟩
    change ins j true w = Function.update (ins j false w) j true
    refine cube_ext j ?_ ?_
    · rw [ins_same, Function.update_self]
    · rw [res_update_same, res_ins, res_ins]

/-- One gate on two sites. -/
theorem run_one_gate (C : PairChain) (a b : Bool) (v : Bool → Bool) :
    run C [(false, true)] (fun u : Bool → Bool => g1 C a (u false) * g1 C b (u true)) v =
      ∑ s, ∑ t, pm C a b s t * (g1 C s (v false) * g1 C t (v true)) := by
  refine Eq.trans ?_ (K_g1 C a b (v false) (v true))
  change ∑ a', ∑ b', C.K (v false) (v true) a' b' *
    (g1 C a (Function.update (Function.update v false a') true b' false) *
      g1 C b (Function.update (Function.update v false a') true b' true)) = _
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  have e1 : Function.update (Function.update v false a') true b' false = a' := by
    rw [Function.update_of_ne (by decide : (false : Bool) ≠ true), Function.update_self]
  have e2 : Function.update (Function.update v false a') true b' true = b' := Function.update_self _ _ _
  rw [e1, e2]

/-- **The last layer**, on products of functions `g`. -/
theorem run_layer_prodG (C : PairChain) (j : Fin (T + 1)) {L : List (Cube (T + 1) × Cube (T + 1))}
    (h : IsLayer (fun x : Cube (T + 1) => x j = false) (fun x => Function.update x j true) L)
    (z : (Cube T → Bool) × (Cube T → Bool)) (x : Cube (T + 1) → Bool) :
    run C L (prodG C (glue j z)) x =
      ∑ y : (Cube T → Bool) × (Cube T → Bool), Kp C z y * prodG C (glue j y) x := by
  have h1 : prodG C (glue j z) = fun y : Cube (T + 1) → Bool =>
      ∏ w, (fun (w : Cube T) (u : Bool → Bool) => g1 C (z.1 w) (u false) * g1 C (z.2 w) (u true)) w
        fun b => y (fibres j (w, b)) := funext fun y => prodG_glue C j z y
  have h2 : ∀ e ∈ L, ((fibres j).symm e.1).1 = ((fibres j).symm e.2).1 := by
    intro e he
    have h3 : e.2 = Function.update e.1 j true := ((h.2 e).1 he).2
    change res j e.1 = res j e.2
    rw [h3, res_update_same]
  calc run C L (prodG C (glue j z)) x
      = run C L (fun y : Cube (T + 1) → Bool =>
          ∏ w, (fun (w : Cube T) (u : Bool → Bool) => g1 C (z.1 w) (u false) * g1 C (z.2 w) (u true)) w
            fun b => y (fibres j (w, b))) x := congrArg (fun F => run C L F x) h1
    _ = ∏ w, run C (blk (fibres j) w L) (fun u : Bool → Bool => g1 C (z.1 w) (u false) * g1 C (z.2 w) (u true))
          fun b => x (fibres j (w, b)) := run_blk_prod C (fibres j) L h2
          (fun (w : Cube T) (u : Bool → Bool) => g1 C (z.1 w) (u false) * g1 C (z.2 w) (u true)) x
    _ = ∏ w, ∑ s, ∑ t, pm C (z.1 w) (z.2 w) s t * (g1 C s (x (ins j false w)) * g1 C t (x (ins j true w))) := by
        refine Finset.prod_congr rfl fun w _ => ?_
        rw [blk_fibres j w h]
        exact run_one_gate C (z.1 w) (z.2 w) fun b => x (fibres j (w, b))
    _ = ∑ y : (Cube T → Bool) × (Cube T → Bool), ∏ w, pm C (z.1 w) (z.2 w) (y.1 w) (y.2 w) *
          (g1 C (y.1 w) (x (ins j false w)) * g1 C (y.2 w) (x (ins j true w))) :=
        (sum_pair_prod fun w s t => pm C (z.1 w) (z.2 w) s t *
          (g1 C s (x (ins j false w)) * g1 C t (x (ins j true w)))).symm
    _ = ∑ y : (Cube T → Bool) × (Cube T → Bool), Kp C z y * prodG C (glue j y) x := by
        refine Finset.sum_congr rfl fun y _ => ?_
        exact Finset.prod_mul_distrib.trans (congrArg (fun r => Kp C z y * r) (prodG_glue C j y x).symm)

/-- The first layers, on products of functions `g`. -/
theorem run_sweep_prodG (C : PairChain) (j : Fin (T + 1)) {M : List (Cube (T + 1) × Cube (T + 1))}
    (h : ∀ e ∈ M, e.1 j = e.2 j) (y : (Cube T → Bool) × (Cube T → Bool)) (x : Cube (T + 1) → Bool) :
    run C M (prodG C (glue j y)) x =
      run C (half j false M) (prodG C y.1) (fun w => x (ins j false w)) *
        run C (half j true M) (prodG C y.2) fun w => x (ins j true w) := by
  have h1 : prodG C (glue j y) = fun x' : Cube (T + 1) → Bool =>
      ∏ c : Bool, (fun c : Bool => prodG C (if c = true then y.2 else y.1)) c fun w => x' (halves j (c, w)) :=
    funext fun x' => prodG_glue_halves C j y x'
  calc run C M (prodG C (glue j y)) x
      = run C M (fun x' : Cube (T + 1) → Bool =>
          ∏ c : Bool, (fun c : Bool => prodG C (if c = true then y.2 else y.1)) c fun w => x' (halves j (c, w))) x :=
        congrArg (fun F => run C M F x) h1
    _ = ∏ c : Bool, run C (blk (halves j) c M) (prodG C (if c = true then y.2 else y.1)) fun w => x (halves j (c, w)) :=
        run_blk_prod C (halves j) M h (fun c : Bool => prodG C (if c = true then y.2 else y.1)) x
    _ = run C (half j true M) (prodG C y.2) (fun w => x (ins j true w)) *
          run C (half j false M) (prodG C y.1) (fun w => x (ins j false w)) :=
        Fintype.prod_bool fun c : Bool =>
          run C (blk (halves j) c M) (prodG C (if c = true then y.2 else y.1)) fun w => x (halves j (c, w))
    _ = _ := mul_comm _ _

/-- The coefficients after the first layers are products over the two halves. -/
theorem lineCoef_sweep (C : PairChain) (j : Fin (T + 1)) {M : List (Cube (T + 1) × Cube (T + 1))}
    (h : ∀ e ∈ M, e.1 j = e.2 j) (β : Cube (T + 1) → Bool → ℝ) (y : (Cube T → Bool) × (Cube T → Bool)) :
    lineCoef C M β (glue j y) =
      lineCoef C (half j false M) (fun w => β (ins j false w)) y.1 *
        lineCoef C (half j true M) (fun w => β (ins j true w)) y.2 := by
  calc lineCoef C M β (glue j y)
      = ∑ u : (Cube T → Bool) × (Cube T → Bool),
          (∏ i, β i (glue j u i)) * run C M (prodG C (glue j y)) (glue j u) :=
        (Equiv.sum_comp (glueEquiv Bool j)
          fun x : Cube (T + 1) → Bool => (∏ i, β i (x i)) * run C M (prodG C (glue j y)) x).symm
    _ = ∑ u : (Cube T → Bool) × (Cube T → Bool),
          ((∏ w, β (ins j false w) (u.1 w)) * run C (half j false M) (prodG C y.1) u.1) *
            ((∏ w, β (ins j true w) (u.2 w)) * run C (half j true M) (prodG C y.2) u.2) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : (fun w => glue j u (ins j false w)) = u.1 := funext fun w => glue_false j u w
        have h2 : (fun w => glue j u (ins j true w)) = u.2 := funext fun w => glue_true j u w
        have h3 : ∏ w, β (ins j false w) (glue j u (ins j false w)) = ∏ w, β (ins j false w) (u.1 w) :=
          Finset.prod_congr rfl fun w _ => by rw [glue_false]
        have h4 : ∏ w, β (ins j true w) (glue j u (ins j true w)) = ∏ w, β (ins j true w) (u.2 w) :=
          Finset.prod_congr rfl fun w _ => by rw [glue_true]
        have h5 : ∏ i, β i (glue j u i) =
            (∏ w, β (ins j false w) (u.1 w)) * ∏ w, β (ins j true w) (u.2 w) := by
          rw [← h3, ← h4]
          exact prod_halves j fun i => β i (glue j u i)
        have h6 : run C M (prodG C (glue j y)) (glue j u) =
            run C (half j false M) (prodG C y.1) u.1 * run C (half j true M) (prodG C y.2) u.2 := by
          rw [run_sweep_prodG C j h y, h1, h2]
        rw [h5, h6]
        ring
    _ = _ := sum_pair_mul
        (fun a : Cube T → Bool => (∏ w, β (ins j false w) (a w)) * run C (half j false M) (prodG C y.1) a)
        fun a : Cube T → Bool => (∏ w, β (ins j true w) (a w)) * run C (half j true M) (prodG C y.2) a

/-- **The coefficients at the end** from those of the two halves. -/
theorem lineCoef_split (C : PairChain) (j : Fin (T + 1)) {M L : List (Cube (T + 1) × Cube (T + 1))}
    (hM : ∀ e ∈ M, e.1 j = e.2 j)
    (hL : IsLayer (fun x : Cube (T + 1) => x j = false) (fun x => Function.update x j true) L)
    (β : Cube (T + 1) → Bool → ℝ) (z : (Cube T → Bool) × (Cube T → Bool)) :
    lineCoef C (M ++ L) β (glue j z) = ∑ y : (Cube T → Bool) × (Cube T → Bool), Kp C z y *
      (lineCoef C (half j false M) (fun w => β (ins j false w)) y.1 *
        lineCoef C (half j true M) (fun w => β (ins j true w)) y.2) := by
  have h1 : run C L (prodG C (glue j z)) = fun x =>
      ∑ y : (Cube T → Bool) × (Cube T → Bool), Kp C z y * prodG C (glue j y) x :=
    funext fun x => run_layer_prodG C j hL z x
  have h2 : ∀ x, run C (M ++ L) (prodG C (glue j z)) x =
      ∑ y : (Cube T → Bool) × (Cube T → Bool), Kp C z y * run C M (prodG C (glue j y)) x := by
    intro x
    rw [run_append, h1]
    exact run_sum_mul C M (Kp C z) (fun y => prodG C (glue j y)) x
  calc lineCoef C (M ++ L) β (glue j z)
      = ∑ x : Cube (T + 1) → Bool, ∑ y : (Cube T → Bool) × (Cube T → Bool),
          Kp C z y * ((∏ i, β i (x i)) * run C M (prodG C (glue j y)) x) := by
        unfold lineCoef
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [h2 x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y : (Cube T → Bool) × (Cube T → Bool), ∑ x : Cube (T + 1) → Bool,
          Kp C z y * ((∏ i, β i (x i)) * run C M (prodG C (glue j y)) x) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        exact (Finset.mul_sum _ _ _).symm.trans
          (congrArg (fun r => Kp C z y * r) (lineCoef_sweep C j hM β y))

/-- The coefficient of the empty set is `1`. -/
theorem lineCoef_zf (C : PairChain) (M : List (Cube T × Cube T)) (β : Cube T → Bool → ℝ) (h : ∀ i, ∑ c, β i c = 1) :
    lineCoef C M β (zf (Cube T)) = 1 := by
  have h1 : prodG C (zf (Cube T)) = fun _ => (1 : ℝ) := by
    funext x
    exact Finset.prod_eq_one fun v _ => ite_eq_right false_ne
  unfold lineCoef
  rw [h1]
  calc ∑ x : Cube T → Bool, (∏ i, β i (x i)) * run C M (fun _ => (1 : ℝ)) x
      = ∑ x : Cube T → Bool, ∏ i, β i (x i) := Finset.sum_congr rfl fun x _ => by rw [run_const, mul_one]
    _ = ∏ i, ∑ c, β i c := sum_fn_prod β
    _ = 1 := Finset.prod_eq_one fun i _ => h i

end Active

end HubCircuit

end StrongDesign

end
