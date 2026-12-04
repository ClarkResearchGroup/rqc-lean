import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A listing of a connected graph with short, rarely shared jumps

For a connected finite graph `G` we list the vertices so that consecutive entries are joined by a path of `G`
with at most 4 vertices (the cube of a spanning tree is Hamiltonian, Sekanina), and every edge of `G` lies on at
most 2 of these paths.

Construction: a breadth-first spanning tree with parent map `par` and depth `dep` (`exists_rootedTree`); the
listing `treeDown` of the subtree of `x` is `x` followed by the reversed listings of the children of `x`. Each
subtree occupies a contiguous block of the listing (`isBlock_treeDown`). A path along tree edges crosses the tree
edge `{w, par w}` an odd number of times iff exactly one of its ends lies in the subtree of `w`
(`odd_count_listEdges_iff`); a path without repeated vertices crosses an edge at most once
(`count_listEdges_le_one`). Hence every tree edge is used by at most 2 of the jumps.

## Main definitions

* `listEdges l`: the unordered pairs of consecutive entries of a list;
* `RootedTree r par dep`, `IsDesc par w y`, `treeChildren`, `treeDown`: rooted trees given by parent maps;
* `TreeJump r par a b`: `a` and `b` are joined by a tree path of 2–4 vertices;
* `IsBlock P l`: the entries of `l` satisfying `P` form one contiguous block.

## Main results

* `count_listEdges_eq_card`: `(listEdges l).count z` as a count over positions;
* `count_listEdges_le_one`, `odd_count_listEdges_iff`;
* `card_filter_cross_le_two`: a contiguous block has at most 2 boundary crossings;
* `exists_rootedTree`: a breadth-first spanning tree of a connected graph;
* `exists_listing_cube`: the listing, its jump paths (2–4 vertices, without repetitions, along edges of `G`) and
  congestion at most 2.
-/

namespace Rqc

open Finset

variable {V : Type*}

/-! ## Edges of a list -/

/-- The unordered pairs of consecutive entries of a list. -/
def listEdges : List V → List (Sym2 V)
  | a :: b :: l => s(a, b) :: listEdges (b :: l)
  | _ => []

@[simp] theorem listEdges_nil : listEdges ([] : List V) = [] := rfl

@[simp] theorem listEdges_singleton (a : V) : listEdges [a] = [] := rfl

@[simp] theorem listEdges_cons_cons (a b : V) (l : List V) :
    listEdges (a :: b :: l) = s(a, b) :: listEdges (b :: l) := rfl

theorem length_listEdges : ∀ l : List V, (listEdges l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [listEdges_cons_cons, List.length_cons, length_listEdges (b :: l)]
    simp

theorem getElem_listEdges : ∀ (l : List V) (i : ℕ) (hi : i < (listEdges l).length),
    (listEdges l)[i] = s(l[i]'(by rw [length_listEdges] at hi; omega),
      l[i + 1]'(by rw [length_listEdges] at hi; omega))
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | a :: b :: l, 0, _ => rfl
  | a :: b :: l, i + 1, hi => by
    simp only [listEdges_cons_cons, List.getElem_cons_succ]
    exact getElem_listEdges (b :: l) i _

theorem listEdges_eq_ofFn (l : List V) :
    listEdges l = List.ofFn fun i : Fin (l.length - 1) =>
      s(l[i.1]'(by have := i.2; omega), l[i.1 + 1]'(by have := i.2; omega)) := by
  apply List.ext_getElem
  · rw [length_listEdges, List.length_ofFn]
  · intro i h1 h2
    rw [getElem_listEdges, List.getElem_ofFn]

theorem count_ofFn_eq_card [DecidableEq V] : ∀ {m : ℕ} (f : Fin m → V) (a : V),
    (List.ofFn f).count a = #{i | f i = a}
  | 0, f, a => by simp
  | m + 1, f, a => by
    rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ', count_ofFn_eq_card]
    by_cases h : f 0 = a <;> simp [h, add_comm]

theorem count_listEdges_eq_card [DecidableEq V] (l : List V) (z : Sym2 V) :
    (listEdges l).count z =
      #{i : Fin (l.length - 1) | s(l[i.1]'(by have := i.2; omega), l[i.1 + 1]'(by have := i.2; omega)) = z} := by
  rw [listEdges_eq_ofFn, count_ofFn_eq_card]

theorem mem_of_mem_listEdges : ∀ {l : List V} {z : Sym2 V}, z ∈ listEdges l → ∀ y ∈ z, y ∈ l
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: l, z, h => by
    intro y hy
    rw [listEdges_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rcases Sym2.mem_iff.1 hy with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (mem_of_mem_listEdges h y hy)

theorem exists_rel_of_mem_listEdges {R : V → V → Prop} :
    ∀ {l : List V} {z : Sym2 V}, l.IsChain R → z ∈ listEdges l → ∃ a b, R a b ∧ z = s(a, b)
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: l, z, hc, h => by
    rw [List.isChain_cons_cons] at hc
    rw [listEdges_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, hc.1, rfl⟩
    · exact exists_rel_of_mem_listEdges hc.2 h

theorem count_listEdges_le_one [DecidableEq V] : ∀ {l : List V}, l.Nodup → ∀ z : Sym2 V,
    (listEdges l).count z ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, hl, z => by
    rw [listEdges_cons_cons, List.count_cons]
    have ih := count_listEdges_le_one hl.of_cons z
    by_cases hz : s(a, b) = z
    · subst hz
      have h0 : (listEdges (b :: l)).count s(a, b) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        exact (List.nodup_cons.1 hl).1 (mem_of_mem_listEdges hm a (Sym2.mem_mk_left a b))
      simp [h0]
    · simp [hz, ih]

/-- Parity of the number of times a chain crosses `z`, when every step crosses the boundary of `P` exactly when
it is the pair `z`. -/
theorem odd_count_listEdges_iff [DecidableEq V] {R : V → V → Prop} {P : V → Prop} {z : Sym2 V}
    (hR : ∀ a b, R a b → ((P a ↔ P b) ↔ s(a, b) ≠ z)) :
    ∀ {l : List V} {a b : V}, l.IsChain R → l.head? = some a → l.getLast? = some b →
      (Odd ((listEdges l).count z) ↔ ¬(P a ↔ P b))
  | [], _, _, _, h, _ => by simp at h
  | [c], a, b, _, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at ha hb
    subst ha hb
    simp
  | c :: d :: l, a, b, hc, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at hc
    have hb' : (d :: l).getLast? = some b := by
      rw [← hb, List.getLast?_cons_cons]
    have ih := odd_count_listEdges_iff hR hc.2 rfl hb'
    have hstep := hR _ _ hc.1
    rw [listEdges_cons_cons, List.count_cons]
    by_cases hz : s(c, d) = z
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      rw [Nat.odd_add_one, ih]
      have : ¬(P c ↔ P d) := fun h => hstep.1 h hz
      tauto
    · simp only [beq_iff_eq, hz, ↓reduceIte, add_zero]
      rw [ih]
      have : (P c ↔ P d) := hstep.2 hz
      tauto

/-! ## Contiguous blocks -/

/-- The entries of `l` satisfying `P` form one contiguous block. -/
def IsBlock (P : V → Prop) (l : List V) : Prop :=
  ∃ l₁ l₂ l₃ : List V, l = l₁ ++ l₂ ++ l₃ ∧ (∀ y ∈ l₁, ¬P y) ∧ (∀ y ∈ l₂, P y) ∧ ∀ y ∈ l₃, ¬P y

theorem IsBlock.of_forall_not {P : V → Prop} {l : List V} (h : ∀ y ∈ l, ¬P y) : IsBlock P l :=
  ⟨l, [], [], by simp, h, by simp, by simp⟩

theorem IsBlock.of_forall {P : V → Prop} {l : List V} (h : ∀ y ∈ l, P y) : IsBlock P l :=
  ⟨[], l, [], by simp, by simp, h, by simp⟩

theorem IsBlock.reverse {P : V → Prop} {l : List V} (h : IsBlock P l) : IsBlock P l.reverse := by
  obtain ⟨l₁, l₂, l₃, rfl, h₁, h₂, h₃⟩ := h
  refine ⟨l₃.reverse, l₂.reverse, l₁.reverse, by simp, ?_, ?_, ?_⟩ <;> simpa

theorem IsBlock.append {P : V → Prop} {a m c : List V} (h : IsBlock P m) (ha : ∀ y ∈ a, ¬P y)
    (hc : ∀ y ∈ c, ¬P y) : IsBlock P (a ++ m ++ c) := by
  obtain ⟨l₁, l₂, l₃, rfl, h₁, h₂, h₃⟩ := h
  refine ⟨a ++ l₁, l₂, l₃ ++ c, by simp, ?_, h₂, ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    exacts [ha y hy, h₁ y hy]
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    exacts [h₃ y hy, hc y hy]

theorem IsBlock.mem_iff {P : V → Prop} {l l₁ l₂ l₃ : List V} (hl : l = l₁ ++ l₂ ++ l₃) (h₁ : ∀ y ∈ l₁, ¬P y)
    (h₂ : ∀ y ∈ l₂, P y) (h₃ : ∀ y ∈ l₃, ¬P y) (j : ℕ) (hj : j < l.length) :
    P l[j] ↔ l₁.length ≤ j ∧ j < l₁.length + l₂.length := by
  subst hl
  by_cases hj12 : j < (l₁ ++ l₂).length
  · rw [List.getElem_append_left hj12]
    rw [List.length_append] at hj12
    by_cases hj1 : j < l₁.length
    · rw [List.getElem_append_left hj1]
      exact iff_of_false (h₁ _ (List.getElem_mem _)) (by omega)
    · rw [List.getElem_append_right (by omega)]
      exact iff_of_true (h₂ _ (List.getElem_mem _)) (by omega)
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hj12
    exact iff_of_false (h₃ _ (List.getElem_mem _)) (by omega)

/-- A contiguous block has at most two boundary crossings. -/
theorem card_filter_cross_le_two {P : V → Prop} [DecidablePred P] {l : List V} (h : IsBlock P l) :
    #{j ∈ range (l.length - 1) | ∃ hj : j + 1 < l.length, ¬(P l[j] ↔ P l[j + 1])} ≤ 2 := by
  obtain ⟨l₁, l₂, l₃, hl, h₁, h₂, h₃⟩ := h
  calc _ ≤ #({l₁.length - 1, l₁.length + l₂.length - 1} : Finset ℕ) := by
        apply card_le_card
        intro j hj
        simp only [mem_filter, mem_range] at hj
        obtain ⟨-, hj, hc⟩ := hj
        rw [IsBlock.mem_iff hl h₁ h₂ h₃, IsBlock.mem_iff hl h₁ h₂ h₃] at hc
        simp only [mem_insert, mem_singleton]
        omega
    _ ≤ 2 := card_le_two

/-! ## Rooted trees given by parent maps -/

/-- A rooted tree on `V`: the parent map `par` fixes the root `r` and lowers the depth `dep` by one elsewhere. -/
structure RootedTree (r : V) (par : V → V) (dep : V → ℕ) : Prop where
  par_root : par r = r
  dep_par : ∀ x, x ≠ r → dep (par x) + 1 = dep x

/-- `y` lies in the subtree of `w`: some iterate of the parent map sends `y` to `w`. -/
def IsDesc (par : V → V) (w y : V) : Prop := ∃ i, par^[i] y = w

/-- A tree path step: one of `a`, `b` is the parent of the other. -/
def TreeAdj (r : V) (par : V → V) (a b : V) : Prop := (a ≠ r ∧ par a = b) ∨ (b ≠ r ∧ par b = a)

/-- `a` and `b` are joined by a tree path of 2–4 vertices without repetitions. -/
def TreeJump (r : V) (par : V → V) (a b : V) : Prop :=
  ∃ π : List V, π.head? = some a ∧ π.getLast? = some b ∧ π.Nodup ∧ 2 ≤ π.length ∧ π.length ≤ 4 ∧
    π.IsChain (TreeAdj r par)

section Tree

variable {r : V} {par : V → V} {dep : V → ℕ}

theorem TreeAdj.symm {a b : V} (h : TreeAdj r par a b) : TreeAdj r par b a := Or.symm h

theorem TreeJump.symm {a b : V} (h : TreeJump r par a b) : TreeJump r par b a := by
  obtain ⟨π, ha, hb, hnd, h2, h4, hc⟩ := h
  refine ⟨π.reverse, by simpa using hb, by simpa using ha, List.nodup_reverse.2 hnd, by simpa using h2,
    by simpa using h4, ?_⟩
  rw [List.isChain_reverse]
  exact hc.imp fun _ _ h => h.symm

theorem isDesc_refl (w : V) : IsDesc par w w := ⟨0, rfl⟩

theorem isDesc_iff {w u : V} : IsDesc par w u ↔ u = w ∨ IsDesc par w (par u) := by
  constructor
  · rintro ⟨_ | i, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, by rwa [Function.iterate_succ_apply] at h⟩
  · rintro (rfl | ⟨i, h⟩)
    · exact isDesc_refl u
    · exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩

theorem isDesc_par (u : V) : IsDesc par (par u) u := ⟨1, rfl⟩

theorem IsDesc.trans {w x y : V} (h₁ : IsDesc par w x) (h₂ : IsDesc par x y) : IsDesc par w y := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  exact ⟨i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

theorem IsDesc.total {w x y : V} (hx : IsDesc par x y) (hw : IsDesc par w y) :
    IsDesc par x w ∨ IsDesc par w x := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hw
  rcases le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    right
    exact ⟨k, by rw [← hj, add_comm, Function.iterate_add_apply, hi]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    left
    exact ⟨k, by rw [← hi, add_comm, Function.iterate_add_apply, hj]⟩

theorem RootedTree.dep_par_le (ht : RootedTree r par dep) (x : V) : dep (par x) ≤ dep x := by
  by_cases hx : x = r
  · subst hx; rw [ht.par_root]
  · have := ht.dep_par x hx; omega

theorem RootedTree.dep_le_of_isDesc (ht : RootedTree r par dep) {w y : V} (h : IsDesc par w y) :
    dep w ≤ dep y := by
  obtain ⟨i, rfl⟩ := h
  induction i generalizing y with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (y := par y)).trans (ht.dep_par_le y)

theorem RootedTree.isDesc_root_iff (ht : RootedTree r par dep) {w : V} : IsDesc par w r ↔ w = r := by
  constructor
  · rintro ⟨i, hi⟩
    rw [Function.iterate_fixed ht.par_root] at hi
    exact hi.symm
  · rintro rfl; exact isDesc_refl _

theorem RootedTree.dep_lt_of_isDesc (ht : RootedTree r par dep) {w y : V} (h : IsDesc par w y) (hne : y ≠ w) :
    dep w < dep y := by
  rcases isDesc_iff.1 h with h' | h'
  · exact absurd h' hne
  · have hy : y ≠ r := by
      rintro rfl
      rw [ht.par_root, ht.isDesc_root_iff] at h'
      exact hne h'.symm
    have := ht.dep_par y hy
    have := ht.dep_le_of_isDesc h'
    omega

theorem RootedTree.not_isDesc_par (ht : RootedTree r par dep) {w : V} (hw : w ≠ r) : ¬IsDesc par w (par w) := by
  intro h
  have := ht.dep_le_of_isDesc h
  have := ht.dep_par w hw
  omega

theorem RootedTree.isDesc_root (ht : RootedTree r par dep) (y : V) : IsDesc par r y := by
  induction hd : dep y using Nat.strong_induction_on generalizing y with
  | _ d ih =>
    by_cases hy : y = r
    · subst hy; exact isDesc_refl y
    · have := ht.dep_par y hy
      exact isDesc_iff.2 (Or.inr (ih _ (by omega) _ rfl))

/-- The step criterion: a tree step crosses the boundary of the subtree of `w` iff it is the edge `{w, par w}`. -/
theorem RootedTree.treeAdj_cross (ht : RootedTree r par dep) {w : V} (hw : w ≠ r) {a b : V}
    (h : TreeAdj r par a b) : ((IsDesc par w a ↔ IsDesc par w b) ↔ s(a, b) ≠ s(w, par w)) := by
  have key : ∀ a b, a ≠ r → par a = b →
      ((IsDesc par w a ↔ IsDesc par w b) ↔ s(a, b) ≠ s(w, par w)) := by
    intro a b ha hab
    subst hab
    by_cases haw : a = w
    · subst haw
      simp only [ne_eq, not_true_eq_false, iff_false]
      have := ht.not_isDesc_par ha
      have := isDesc_refl (par := par) a
      tauto
    · have h1 : IsDesc par w a ↔ IsDesc par w (par a) := by
        rw [isDesc_iff]; simp [haw]
      have h2 : s(a, par a) ≠ s(w, par w) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h, -⟩ | ⟨h, h'⟩)
        · exact haw h
        · rw [h] at h'
          have hpw : par w ≠ r := by
            intro hr
            rw [hr, ht.par_root] at h'
            exact hw h'.symm
          have := ht.dep_par w hw
          have := ht.dep_par (par w) hpw
          rw [h'] at this
          omega
      exact iff_of_true h1 h2
  rcases h with ⟨ha, hab⟩ | ⟨hb, hba⟩
  · exact key a b ha hab
  · have h' := key b a hb hba
    rw [Sym2.eq_swap] at h'
    tauto

/-! ## The listing -/

variable [Fintype V] [DecidableEq V]

/-- The children of `x`, in some order. -/
noncomputable def treeChildren (r : V) (par : V → V) (x : V) : List V :=
  ({c | c ≠ r ∧ par c = x} : Finset V).toList

theorem mem_treeChildren {x c : V} : c ∈ treeChildren r par x ↔ c ≠ r ∧ par c = x := by
  simp [treeChildren]

theorem nodup_treeChildren (x : V) : (treeChildren r par x).Nodup := Finset.nodup_toList _

/-- The listing of the subtree of `x` with fuel `f`: `x`, then the reversed listings of its children. -/
noncomputable def treeDown (r : V) (par : V → V) : ℕ → V → List V
  | 0, x => [x]
  | f + 1, x => x :: (treeChildren r par x).flatMap fun c => (treeDown r par f c).reverse

theorem RootedTree.dep_child (ht : RootedTree r par dep) {x c : V} (hc : c ∈ treeChildren r par x) :
    dep c = dep x + 1 := by
  rw [mem_treeChildren] at hc
  rw [← hc.2]
  exact (ht.dep_par c hc.1).symm

theorem RootedTree.isDesc_cases (ht : RootedTree r par dep) {x y : V} (h : IsDesc par x y) :
    y = x ∨ ∃ c ∈ treeChildren r par x, IsDesc par c y := by
  obtain ⟨i, hi⟩ := h
  induction i generalizing y with
  | zero => exact Or.inl hi
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hi
    rcases ih hi with h | ⟨c, hc, hcy⟩
    · by_cases hy : y = r
      · subst hy
        rw [ht.par_root] at h
        exact Or.inl h
      · exact Or.inr ⟨y, mem_treeChildren.2 ⟨hy, h⟩, isDesc_refl y⟩
    · exact Or.inr ⟨c, hc, isDesc_iff.2 (Or.inr hcy)⟩

theorem isDesc_of_child {x c y : V} (hc : c ∈ treeChildren r par x) (h : IsDesc par c y) : IsDesc par x y := by
  obtain ⟨-, rfl⟩ := mem_treeChildren.1 hc
  exact (isDesc_par c).trans h

theorem RootedTree.disjoint_children (ht : RootedTree r par dep) {x c c' y : V} (hc : c ∈ treeChildren r par x)
    (hc' : c' ∈ treeChildren r par x) (hne : c ≠ c') (h : IsDesc par c y) (h' : IsDesc par c' y) : False := by
  have e := (ht.dep_child hc).trans (ht.dep_child hc').symm
  rcases h.total h' with h'' | h''
  · exact hne (by_contra fun hn => by have := ht.dep_lt_of_isDesc h'' (Ne.symm hn); omega)
  · exact hne (by_contra fun hn => by have := ht.dep_lt_of_isDesc h'' hn; omega)

/-- Enough fuel at `x`: every depth is at most `dep x + f`. -/
def TreeFuel (dep : V → ℕ) (f : ℕ) (x : V) : Prop := ∀ y, dep y ≤ dep x + f

theorem RootedTree.fuel_child (ht : RootedTree r par dep) {f : ℕ} {x c : V} (hf : TreeFuel dep (f + 1) x)
    (hc : c ∈ treeChildren r par x) : TreeFuel dep f c := by
  intro y
  have := hf y
  have := ht.dep_child hc
  omega

theorem RootedTree.children_eq_nil (ht : RootedTree r par dep) {x : V} (hf : TreeFuel dep 0 x) :
    treeChildren r par x = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  have := hf c
  have := ht.dep_child hc
  omega

theorem RootedTree.mem_treeDown (ht : RootedTree r par dep) :
    ∀ (f : ℕ) (x : V), TreeFuel dep f x → ∀ y, y ∈ treeDown r par f x ↔ IsDesc par x y
  | 0, x, hf, y => by
    rw [treeDown, List.mem_singleton]
    constructor
    · rintro rfl; exact isDesc_refl y
    · intro h
      rcases ht.isDesc_cases h with h | ⟨c, hc, -⟩
      · exact h
      · rw [ht.children_eq_nil hf] at hc; simp at hc
  | f + 1, x, hf, y => by
    rw [treeDown, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨c, hc, hy⟩)
      · exact isDesc_refl y
      · rw [List.mem_reverse, ht.mem_treeDown f c (ht.fuel_child hf hc)] at hy
        exact isDesc_of_child hc hy
    · intro h
      rcases ht.isDesc_cases h with h | ⟨c, hc, hcy⟩
      · exact Or.inl h
      · refine Or.inr ⟨c, hc, ?_⟩
        rw [List.mem_reverse, ht.mem_treeDown f c (ht.fuel_child hf hc)]
        exact hcy

theorem RootedTree.nodup_treeDown (ht : RootedTree r par dep) :
    ∀ (f : ℕ) (x : V), TreeFuel dep f x → (treeDown r par f x).Nodup
  | 0, x, _ => List.nodup_singleton x
  | f + 1, x, hf => by
    rw [treeDown, List.nodup_cons]
    constructor
    · rw [List.mem_flatMap]
      rintro ⟨c, hc, hx⟩
      rw [List.mem_reverse, ht.mem_treeDown f c (ht.fuel_child hf hc)] at hx
      have := ht.dep_le_of_isDesc hx
      have := ht.dep_child hc
      omega
    · rw [List.nodup_flatMap]
      refine ⟨fun c hc => List.nodup_reverse.2 (ht.nodup_treeDown f c (ht.fuel_child hf hc)), ?_⟩
      refine (nodup_treeChildren x).imp_of_mem fun hc hc' hne => ?_
      intro y hy hy'
      rw [List.mem_reverse, ht.mem_treeDown f _ (ht.fuel_child hf hc)] at hy
      rw [List.mem_reverse, ht.mem_treeDown f _ (ht.fuel_child hf hc')] at hy'
      exact ht.disjoint_children hc hc' hne hy hy'

theorem head?_treeDown (f : ℕ) (x : V) : (treeDown r par f x).head? = some x := by
  cases f <;> rfl

theorem treeDown_ne_nil (f : ℕ) (x : V) : treeDown r par f x ≠ [] := by
  cases f <;> simp [treeDown]

theorem getLast?_treeDown :
    ∀ (f : ℕ) (x : V), ∀ y ∈ (treeDown r par f x).getLast?, y = x ∨ y ∈ treeChildren r par x
  | 0, x, y, hy => by
    simp only [treeDown, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hy
    exact Or.inl hy.symm
  | f + 1, x, y, hy => by
    rcases List.eq_nil_or_concat' (treeChildren r par x) with h | ⟨cs, c, h⟩
    · simp only [treeDown, h, List.flatMap_nil, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hy
      exact Or.inl hy.symm
    · right
      have hc : c ∈ treeChildren r par x := by rw [h]; simp
      have e : treeDown r par (f + 1) x =
          (x :: cs.flatMap fun c => (treeDown r par f c).reverse) ++ (treeDown r par f c).reverse := by
        rw [treeDown, h, List.flatMap_append]
        simp
      rw [e, List.getLast?_append, List.getLast?_reverse, head?_treeDown] at hy
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
      exact hy ▸ hc

theorem RootedTree.isChain_treeDown (ht : RootedTree r par dep) :
    ∀ (f : ℕ) (x : V), TreeFuel dep f x → (treeDown r par f x).IsChain (TreeJump r par)
  | 0, x, _ => List.isChain_singleton x
  | f + 1, x, hf => by
    -- the jump from `x` or from a child `c` into the reversed listing of a later child `c'`
    have hjump : ∀ a c' y, (a = x ∨ (a ∈ treeChildren r par x ∧ a ≠ c')) → c' ∈ treeChildren r par x →
        (y = c' ∨ y ∈ treeChildren r par c') → TreeJump r par a y := by
      intro a c' y ha hc' hy
      have hdc' := ht.dep_child hc'
      have hc'm := mem_treeChildren.1 hc'
      have hne : ∀ u v : V, dep u ≠ dep v → u ≠ v := fun u v h e => h (e ▸ rfl)
      rcases ha with rfl | ⟨ha, hac⟩
      · rcases hy with rfl | hy
        · refine ⟨[a, y], rfl, rfl, ?_, by simp, by simp, ?_⟩
          · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
              List.nodup_nil, and_true]
            exact hne _ _ (by omega)
          · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact Or.inr hc'm
        · have hdy := ht.dep_child hy
          have hym := mem_treeChildren.1 hy
          refine ⟨[a, c', y], rfl, rfl, ?_, by simp, by simp, ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or, not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨hne _ _ (by omega), hne _ _ (by omega)⟩, hne _ _ (by omega)⟩
          · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨Or.inr hc'm, Or.inr hym⟩
      · have hda := ht.dep_child ha
        have ham := mem_treeChildren.1 ha
        rcases hy with rfl | hy
        · refine ⟨[a, x, y], rfl, rfl, ?_, by simp, by simp, ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or, not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨hne _ _ (by omega), hac⟩, hne _ _ (by omega)⟩
          · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨Or.inl ham, Or.inr hc'm⟩
        · have hdy := ht.dep_child hy
          have hym := mem_treeChildren.1 hy
          refine ⟨[a, x, c', y], rfl, rfl, ?_, by simp, by simp, ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or, not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨hne _ _ (by omega), hac, hne _ _ (by omega)⟩, ⟨hne _ _ (by omega), hne _ _ (by omega)⟩,
              hne _ _ (by omega)⟩
          · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨Or.inl ham, Or.inr hc'm, Or.inr hym⟩
    have hhead : ∀ c, ∀ y ∈ ((treeDown r par f c).reverse).head?, y = c ∨ y ∈ treeChildren r par c := by
      intro c y hy
      rw [List.head?_reverse] at hy
      exact getLast?_treeDown f c y hy
    have hlast : ∀ c, ((treeDown r par f c).reverse).getLast? = some c := by
      intro c
      rw [List.getLast?_reverse, head?_treeDown]
    rw [treeDown, List.flatMap_def, List.isChain_cons]
    have hnil : [] ∉ (treeChildren r par x).map fun c => (treeDown r par f c).reverse := by
      simp only [List.mem_map, not_exists, not_and]
      intro c _ h
      exact treeDown_ne_nil f c (List.reverse_eq_nil_iff.1 h)
    constructor
    · intro y hy
      rcases List.eq_nil_or_concat' (treeChildren r par x) with h | ⟨cs, c, h⟩
      · rw [h] at hy; simp at hy
      · rcases hcs : treeChildren r par x with _ | ⟨c₁, cs'⟩
        · rw [hcs] at h; simp at h
        · have hc₁ : c₁ ∈ treeChildren r par x := by rw [hcs]; simp
          rw [hcs, List.map_cons, List.flatten_cons, List.head?_append] at hy
          rcases hh : ((treeDown r par f c₁).reverse).head? with _ | y'
          · rw [List.head?_reverse] at hh
            rcases hl : (treeDown r par f c₁).getLast? with _ | y''
            · rw [List.getLast?_eq_none_iff] at hl; exact absurd hl (treeDown_ne_nil f c₁)
            · rw [hl] at hh; simp at hh
          · rw [hh] at hy
            simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact hjump x c₁ _ (Or.inl rfl) hc₁ (hhead c₁ _ hh)
    · rw [List.isChain_flatten hnil]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_map]
        rintro l ⟨c, hc, rfl⟩
        rw [List.isChain_reverse]
        exact (ht.isChain_treeDown f c (ht.fuel_child hf hc)).imp fun _ _ h => h.symm
      · rw [List.isChain_map]
        refine List.Pairwise.isChain ((nodup_treeChildren x).imp_of_mem fun hc hc' hne => ?_)
        intro a ha y hy
        rw [hlast] at ha
        simp only [Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact hjump _ _ y (Or.inr ⟨hc, hne⟩) hc' (hhead _ y hy)

theorem RootedTree.isBlock_treeDown (ht : RootedTree r par dep) :
    ∀ (f : ℕ) (x : V), TreeFuel dep f x → ∀ w, IsBlock (IsDesc par w) (treeDown r par f x)
  | 0, x, _, w => by
    by_cases h : IsDesc par w x
    · exact IsBlock.of_forall (by simpa [treeDown] using h)
    · exact IsBlock.of_forall_not (by simpa [treeDown] using h)
  | f + 1, x, hf, w => by
    have hmem := ht.mem_treeDown (f + 1) x hf
    by_cases hxw : IsDesc par w x
    · exact IsBlock.of_forall fun y hy => hxw.trans ((hmem y).1 hy)
    by_cases hex : ∃ y ∈ treeDown r par (f + 1) x, IsDesc par w y
    · obtain ⟨y, hy, hwy⟩ := hex
      have hwx : IsDesc par x w := by
        rcases ((hmem y).1 hy).total hwy with h | h
        · exact h
        · exact absurd h hxw
      have hwne : w ≠ x := fun e => hxw (e ▸ isDesc_refl w)
      rcases ht.isDesc_cases hwx with e | ⟨c, hc, hcw⟩
      · exact absurd e hwne
      obtain ⟨cs₁, cs₂, hsplit⟩ := List.append_of_mem hc
      have e : treeDown r par (f + 1) x =
          (x :: cs₁.flatMap fun c => (treeDown r par f c).reverse) ++ (treeDown r par f c).reverse ++
            cs₂.flatMap fun c => (treeDown r par f c).reverse := by
        rw [treeDown, hsplit, List.flatMap_append, List.flatMap_cons]
        simp
      rw [e]
      have hnd := nodup_treeChildren (r := r) (par := par) x
      rw [hsplit, List.nodup_append, List.nodup_cons] at hnd
      have hout : ∀ c' ∈ cs₁ ++ cs₂, ∀ y ∈ (treeDown r par f c').reverse, ¬IsDesc par w y := by
        intro c' hc' y hy hwy'
        have hc'x : c' ∈ treeChildren r par x := by
          rw [hsplit]; rcases List.mem_append.1 hc' with h | h <;> simp [h]
        have hne : c ≠ c' := by
          rintro rfl
          rcases List.mem_append.1 hc' with h | h
          · exact hnd.2.2 c h c (List.mem_cons_self) rfl
          · exact hnd.2.1.1 h
        rw [List.mem_reverse, ht.mem_treeDown f c' (ht.fuel_child hf hc'x)] at hy
        exact ht.disjoint_children hc hc'x hne (hcw.trans hwy') hy
      refine (ht.isBlock_treeDown f c (ht.fuel_child hf hc) w).reverse.append ?_ ?_
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact fun h => hxw h
        · obtain ⟨c', hc', hy⟩ := List.mem_flatMap.1 hy
          exact hout c' (List.mem_append_left _ hc') y hy
      · intro y hy
        obtain ⟨c', hc', hy⟩ := List.mem_flatMap.1 hy
        exact hout c' (List.mem_append_right _ hc') y hy
    · exact IsBlock.of_forall_not fun y hy h => hex ⟨y, hy, h⟩

end Tree

/-! ## Breadth-first trees and the listing of a connected graph -/

/-- A breadth-first spanning tree of a connected graph, rooted at `r`. -/
theorem exists_rootedTree {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    ∃ (par : V → V) (dep : V → ℕ), RootedTree r par dep ∧ ∀ x, x ≠ r → G.Adj x (par x) := by
  classical
  have hex : ∀ x, x ≠ r → ∃ y, G.Adj x y ∧ G.dist y r + 1 = G.dist x r := by
    intro x hx
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x r
    cases p with
    | nil => exact absurd rfl hx
    | @cons _ y _ h p' =>
      refine ⟨_, h, le_antisymm ?_ ?_⟩
      · have := SimpleGraph.dist_le p'
        rw [SimpleGraph.Walk.length_cons] at hp
        omega
      · have h1 := hG.dist_triangle (u := x) (v := y) (w := r)
        rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h1
        omega
  choose g hg using hex
  refine ⟨fun x => if hx : x = r then r else g x hx, fun x => G.dist x r, ⟨by simp, ?_⟩, ?_⟩
  · intro x hx
    simp only [hx, dite_false]
    exact (hg x hx).2
  · intro x hx
    simp only [hx, dite_false]
    exact (hg x hx).1

/-- **Listing of a connected graph** (the cube of a spanning tree is Hamiltonian): a listing `L` of the vertices
and, for consecutive entries `L[j]`, `L[j+1]`, a path `π j` of `G` from `L[j]` to `L[j+1]` with 2–4 vertices and no
repetitions, such that every pair of vertices is a step of at most 2 of these paths. -/
theorem exists_listing_cube [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ (L : List V) (π : ℕ → List V), L.Nodup ∧ (∀ x, x ∈ L) ∧
      (∀ j (hj : j + 1 < L.length), (π j).head? = some (L[j]'(by omega)) ∧ (π j).getLast? = some L[j + 1] ∧
        (π j).Nodup ∧ 2 ≤ (π j).length ∧ (π j).length ≤ 4 ∧ (π j).IsChain G.Adj) ∧
      ∀ z : Sym2 V, ∑ j ∈ range (L.length - 1), (listEdges (π j)).count z ≤ 2 := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨par, dep, ht, hadj⟩ := exists_rootedTree hG r
  set F := (univ : Finset V).sup dep
  have hF : TreeFuel dep F r := fun y => (le_sup (mem_univ y)).trans (Nat.le_add_left _ _)
  set L := treeDown r par F r
  have hmem : ∀ y, y ∈ L := fun y => (ht.mem_treeDown F r hF y).2 (ht.isDesc_root y)
  have hJ : ∀ j (hj : j + 1 < L.length), TreeJump r par (L[j]'(by omega)) L[j + 1] :=
    List.isChain_iff_getElem.1 (ht.isChain_treeDown F r hF)
  let π : ℕ → List V := fun j => if hj : j + 1 < L.length then (hJ j hj).choose else []
  have hπ : ∀ j (hj : j + 1 < L.length), (π j).head? = some (L[j]'(by omega)) ∧
      (π j).getLast? = some L[j + 1] ∧ (π j).Nodup ∧ 2 ≤ (π j).length ∧ (π j).length ≤ 4 ∧
        (π j).IsChain (TreeAdj r par) := by
    intro j hj
    simp only [π, hj, dite_true]
    exact (hJ j hj).choose_spec
  refine ⟨L, π, ht.nodup_treeDown F r hF, hmem, fun j hj => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hπ j hj
    refine ⟨h1, h2, h3, h4, h5, h6.imp fun a b h => ?_⟩
    rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    exacts [hadj a ha, (hadj b hb).symm]
  by_cases hz : ∃ w, w ≠ r ∧ z = s(w, par w)
  · obtain ⟨w, hw, rfl⟩ := hz
    have hcross := card_filter_cross_le_two (P := IsDesc par w) (ht.isBlock_treeDown F r hF w)
    refine le_trans ?_ hcross
    rw [card_filter]
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have hj' : j + 1 < L.length := by omega
    obtain ⟨h1, h2, h3, -, -, h6⟩ := hπ j hj'
    have hle := count_listEdges_le_one h3 s(w, par w)
    have hodd := odd_count_listEdges_iff (P := IsDesc par w) (fun a b h => ht.treeAdj_cross hw h) h6 h1 h2
    split_ifs with hc'
    · exact hle
    · have hc : ¬¬(IsDesc par w L[j] ↔ IsDesc par w L[j + 1]) := fun h => hc' ⟨hj', h⟩
      have : ¬Odd ((listEdges (π j)).count s(w, par w)) := fun h => hc (hodd.1 h)
      rw [Nat.not_odd_iff_even] at this
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
      · exact h.le
      · rw [h] at this; exact absurd this (by decide)
  · refine (sum_eq_zero fun j hj => ?_).le.trans (Nat.zero_le _)
    rw [List.count_eq_zero]
    intro hm
    rw [mem_range] at hj
    obtain ⟨-, -, -, -, -, h6⟩ := hπ j (by omega)
    obtain ⟨a, b, hab, rfl⟩ := exists_rel_of_mem_listEdges h6 hm
    rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact hz ⟨a, ha, rfl⟩
    · exact hz ⟨b, hb, Sym2.eq_swap⟩

end Rqc
