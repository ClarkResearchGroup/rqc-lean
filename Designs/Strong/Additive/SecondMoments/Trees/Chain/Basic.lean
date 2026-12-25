import Designs.Graphs.CompleteTree
import Designs.TwoCopies.Criteria.RandomEdgePowers

/-!
# The chain on subtrees: deterministic (pathwise) facts

Pathwise layer of the pessimistic chain of `Notes/13_12_tree_upper_bound_proof.tex` (Sections 2 and 10). A gate is a
pair `(e, β) : Edge n × Bool`; no probability appears here.

## Main definitions (namespace `StrongDesign`)

* `runG γ D`: `Coins.step` applied along the gate list `γ` (first gate first).
* `stepIn S D e β = Coins.step D e β ∩ S` and `runIn S γ D`: the chain with every site outside `S` held inactive.
* `touches S e`: an endpoint of `e` lies in `S`.
* `IsTreeEdge root par e`: `e` joins some `x ≠ root` and `par x` (either orientation); `IsOwner root par e x`: `x`
  is that lower endpoint; `treeEdgesIn root par A`: the ordered tree edges whose owner lies in `A`.

## Main results

* Monotonicity: `stepIn_subset`, `stepIn_mono`, `stepIn_subset_step`, `stepIn_univ`; `runIn_subset`, `runIn_mono`,
  `runIn_subset_runG`, `runIn_univ`; `runG_append`, `runIn_append`.
* Locality (for `D ⊆ S`): `stepIn_of_not_touches` (a gate with no endpoint in `S` does nothing),
  `stepIn_eq_self_of_one` and `stepIn_eq_erase_of_one` (a gate with exactly one endpoint `x` in `S` does nothing, or
  removes `x` when `x ∈ D` and `β = false`); `runIn_eq_filter`, `runIn_eq_filter_touches`, `runIn_congr_filter`:
  `runIn S γ D` depends only on the sublist of gates touching `S`.
* Trees: `isTreeEdge_iff_exists_isOwner`, `isOwner_unique`, `treeW_ne_zero_iff` (`treeW e ≠ 0 ↔ IsTreeEdge e` for
  `2 ≤ n`), `touches_darySub_iff_of_isOwner` (a tree edge touches `sub z` iff its owner is in `sub z`),
  `touches_darySub_iff` (for a tree edge: `touches (sub z) e ↔ e ∈ treeEdgesIn (sub z)`).
* Classes at a site: `mem_darySub_cases` (`x ∈ sub z` is `z` or in `sub c` for a unique child `c`),
  `treeEdgesIn_darySub` (`treeEdgesIn (sub z) = treeEdgesIn {z} ∪ ⋃_c treeEdgesIn (sub c)`) with
  `disjoint_treeEdgesIn_self_children`, `pairwiseDisjoint_treeEdgesIn_children`, `treeEdgesIn_singleton_root`.
* Counting: `card_treeEdgesIn` (`#(treeEdgesIn A) = 2 #(A.erase root)`), `card_treeEdgesIn_darySub`
  (`2 #(sub z)` for `z ≠ root`), `card_treeEdgesIn_root` (`2 (n - 1)`), `sum_treeW_treeEdgesIn`
  (`∑_{e ∈ treeEdgesIn A} treeW e = #(A.erase root) / (n - 1)`).
* Domination along the tree: `runIn_darySub_child_subset` and `runIn_darySub_eq_filter`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-! ## Gate lists -/

/-- `Coins.step` applied along a gate list, first gate first. -/
def runG : List (Edge n × Bool) → Finset (Fin n) → Finset (Fin n)
  | [], D => D
  | g :: γ, D => runG γ (Coins.step D g.1 g.2)

/-- One gate with every site outside `S` held inactive. -/
def stepIn (S D : Finset (Fin n)) (e : Edge n) (β : Bool) : Finset (Fin n) :=
  Coins.step D e β ∩ S

/-- `stepIn S` applied along a gate list, first gate first. -/
def runIn (S : Finset (Fin n)) : List (Edge n × Bool) → Finset (Fin n) → Finset (Fin n)
  | [], D => D
  | g :: γ, D => runIn S γ (stepIn S D g.1 g.2)

/-- Some endpoint of `e` lies in `S`. -/
def touches (S : Finset (Fin n)) (e : Edge n) : Prop := e.1.1 ∈ S ∨ e.1.2 ∈ S

instance (S : Finset (Fin n)) (e : Edge n) : Decidable (touches S e) := by
  unfold touches; infer_instance

@[simp] theorem runG_nil (D : Finset (Fin n)) : runG [] D = D := rfl

@[simp] theorem runG_cons (g : Edge n × Bool) (γ : List (Edge n × Bool)) (D : Finset (Fin n)) :
    runG (g :: γ) D = runG γ (Coins.step D g.1 g.2) := rfl

@[simp] theorem runIn_nil (S D : Finset (Fin n)) : runIn S [] D = D := rfl

@[simp] theorem runIn_cons (S : Finset (Fin n)) (g : Edge n × Bool) (γ : List (Edge n × Bool))
    (D : Finset (Fin n)) : runIn S (g :: γ) D = runIn S γ (stepIn S D g.1 g.2) := rfl

theorem runG_append (γ γ' : List (Edge n × Bool)) (D : Finset (Fin n)) :
    runG (γ ++ γ') D = runG γ' (runG γ D) := by
  induction γ generalizing D with
  | nil => rfl
  | cons g γ ih => exact ih _

theorem runIn_append (S : Finset (Fin n)) (γ γ' : List (Edge n × Bool)) (D : Finset (Fin n)) :
    runIn S (γ ++ γ') D = runIn S γ' (runIn S γ D) := by
  induction γ generalizing D with
  | nil => rfl
  | cons g γ ih => exact ih _

/-! ## Monotonicity -/

theorem stepIn_subset (S D : Finset (Fin n)) (e : Edge n) (β : Bool) : stepIn S D e β ⊆ S :=
  inter_subset_right

theorem stepIn_mono {S S' D D' : Finset (Fin n)} (hS : S ⊆ S') (hD : D ⊆ D') (e : Edge n) (β : Bool) :
    stepIn S D e β ⊆ stepIn S' D' e β :=
  inter_subset_inter (Coins.step_mono hD e β) hS

theorem stepIn_subset_step {S D D' : Finset (Fin n)} (hD : D ⊆ D') (e : Edge n) (β : Bool) :
    stepIn S D e β ⊆ Coins.step D' e β :=
  inter_subset_left.trans (Coins.step_mono hD e β)

theorem stepIn_univ : stepIn (univ : Finset (Fin n)) = Coins.step := by
  funext D e β
  exact inter_univ _

theorem runIn_subset {S D : Finset (Fin n)} (hD : D ⊆ S) (γ : List (Edge n × Bool)) : runIn S γ D ⊆ S := by
  induction γ generalizing D with
  | nil => exact hD
  | cons g γ ih => exact ih (stepIn_subset _ _ _ _)

theorem runIn_mono {S S' : Finset (Fin n)} (hS : S ⊆ S') (γ : List (Edge n × Bool)) {D D' : Finset (Fin n)}
    (hD : D ⊆ D') : runIn S γ D ⊆ runIn S' γ D' := by
  induction γ generalizing D D' with
  | nil => exact hD
  | cons g γ ih => exact ih (stepIn_mono hS hD _ _)

theorem runIn_subset_runG (S : Finset (Fin n)) (γ : List (Edge n × Bool)) {D D' : Finset (Fin n)}
    (hD : D ⊆ D') : runIn S γ D ⊆ runG γ D' := by
  induction γ generalizing D D' with
  | nil => exact hD
  | cons g γ ih => exact ih (stepIn_subset_step hD _ _)

theorem runIn_univ : runIn (univ : Finset (Fin n)) = runG := by
  funext γ D
  induction γ generalizing D with
  | nil => rfl
  | cons g γ ih => rw [runIn_cons, runG_cons, stepIn_univ]; exact ih _

/-! ## Locality -/

/-- A gate with no endpoint in `S` does nothing to `D ⊆ S`. -/
theorem stepIn_of_not_touches {S D : Finset (Fin n)} (hD : D ⊆ S) {e : Edge n} (h : ¬ touches S e)
    (β : Bool) : stepIn S D e β = D := by
  have h1 : e.1.1 ∉ D := fun h' => h (Or.inl (hD h'))
  have h2 : e.1.2 ∉ D := fun h' => h (Or.inr (hD h'))
  have hc : ¬ IsConflict D e := by unfold IsConflict; tauto
  rw [stepIn, Coins.step_of_not_conflict hc, inter_eq_left.2 hD]

/-- A gate with exactly one endpoint `x` in `S` does nothing to `D ⊆ S` when `x ∉ D` or the coin is `true`. -/
theorem stepIn_eq_self_of_one {S D : Finset (Fin n)} (hD : D ⊆ S) {e : Edge n} {x : Fin n} {β : Bool}
    (he : (e.1.1 = x ∧ e.1.2 ∉ S) ∨ (e.1.2 = x ∧ e.1.1 ∉ S)) (h : x ∉ D ∨ β = true) :
    stepIn S D e β = D := by
  by_cases hc : IsConflict D e
  · have hxD : x ∈ D := by
      unfold IsConflict at hc
      rcases he with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · have : e.1.2 ∉ D := fun h' => hy (hD h')
        tauto
      · have : e.1.1 ∉ D := fun h' => hy (hD h')
        tauto
    obtain rfl : β = true := h.resolve_left (not_not.2 hxD)
    rw [stepIn, Coins.step_true hc]
    ext z
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hz | hz | hz, hzS⟩
      · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hz, h1]; exact hxD
        · exact absurd (hz ▸ hzS) h2
      · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hz ▸ hzS) h2
        · rw [hz, h1]; exact hxD
      · exact hz
    · intro hz
      exact ⟨Or.inr (Or.inr hz), hD hz⟩
  · rw [stepIn, Coins.step_of_not_conflict hc, inter_eq_left.2 hD]

/-- A gate with exactly one endpoint `x ∈ D` in `S` and coin `false` removes `x` from `D ⊆ S`. -/
theorem stepIn_eq_erase_of_one {S D : Finset (Fin n)} (hD : D ⊆ S) {e : Edge n} {x : Fin n}
    (he : (e.1.1 = x ∧ e.1.2 ∉ S) ∨ (e.1.2 = x ∧ e.1.1 ∉ S)) (hxD : x ∈ D) :
    stepIn S D e false = D.erase x := by
  have hc : IsConflict D e := by
    unfold IsConflict
    rcases he with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
    · exact Or.inl ⟨hxD, fun h' => hy (hD h')⟩
    · exact Or.inr ⟨fun h' => hy (hD h'), hxD⟩
  rw [stepIn, Coins.step_false hc]
  ext z
  simp only [mem_inter, mem_erase]
  rcases he with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
  · constructor
    · rintro ⟨⟨_, h1, hz⟩, _⟩
      exact ⟨h1, hz⟩
    · rintro ⟨h1, hz⟩
      exact ⟨⟨fun h => hy (h ▸ hD hz), h1, hz⟩, hD hz⟩
  · constructor
    · rintro ⟨⟨h2, _, hz⟩, _⟩
      exact ⟨h2, hz⟩
    · rintro ⟨h2, hz⟩
      exact ⟨⟨h2, fun h => hy (h ▸ hD hz), hz⟩, hD hz⟩

/-- For `D ⊆ S`, `runIn S γ D` only sees the gates selected by any filter `p` that agrees with `touches S` on
`γ`. -/
theorem runIn_eq_filter {S : Finset (Fin n)} (p : Edge n × Bool → Bool) (γ : List (Edge n × Bool))
    {D : Finset (Fin n)} (hp : ∀ g ∈ γ, p g = true ↔ touches S g.1) (hD : D ⊆ S) :
    runIn S γ D = runIn S (γ.filter p) D := by
  induction γ generalizing D with
  | nil => rfl
  | cons g γ ih =>
    have hp' : ∀ g' ∈ γ, p g' = true ↔ touches S g'.1 := fun g' hg' => hp g' (List.mem_cons_of_mem _ hg')
    by_cases hg : p g = true
    · rw [List.filter_cons_of_pos hg, runIn_cons, runIn_cons]
      exact ih hp' (stepIn_subset _ _ _ _)
    · rw [List.filter_cons_of_neg hg, runIn_cons,
        stepIn_of_not_touches hD (fun ht => hg ((hp g (by simp)).2 ht))]
      exact ih hp' hD

/-- For `D ⊆ S`, `runIn S γ D` depends only on the gates of `γ` that touch `S`. -/
theorem runIn_eq_filter_touches {S : Finset (Fin n)} (γ : List (Edge n × Bool)) {D : Finset (Fin n)}
    (hD : D ⊆ S) : runIn S γ D = runIn S (γ.filter fun g => touches S g.1) D :=
  runIn_eq_filter _ γ (fun _ _ => decide_eq_true_iff) hD

/-- Two gate lists with the same sublist of gates touching `S` give the same `runIn S` from `D ⊆ S`. -/
theorem runIn_congr_filter {S : Finset (Fin n)} {γ γ' : List (Edge n × Bool)} {D : Finset (Fin n)}
    (hD : D ⊆ S) (h : (γ.filter fun g => touches S g.1) = γ'.filter fun g => touches S g.1) :
    runIn S γ D = runIn S γ' D := by
  rw [runIn_eq_filter_touches γ hD, runIn_eq_filter_touches γ' hD, h]

/-! ## Tree edges and their owners -/

variable {d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- `e` is a tree edge: it joins some `x ≠ root` and `par x`, in either orientation (the support of `treeW`). -/
def IsTreeEdge (root : Fin n) (par : Fin n → Fin n) (e : Edge n) : Prop :=
  (e.1.1 ≠ root ∧ par e.1.1 = e.1.2) ∨ (e.1.2 ≠ root ∧ par e.1.2 = e.1.1)

/-- `x` owns `e`: `x ≠ root` and `e` joins `x` and `par x` (either orientation); `x` is the lower endpoint. -/
def IsOwner (root : Fin n) (par : Fin n → Fin n) (e : Edge n) (x : Fin n) : Prop :=
  x ≠ root ∧ ((e.1.1 = x ∧ e.1.2 = par x) ∨ (e.1.2 = x ∧ e.1.1 = par x))

instance (root : Fin n) (par : Fin n → Fin n) (e : Edge n) : Decidable (IsTreeEdge root par e) := by
  unfold IsTreeEdge; infer_instance

instance (root : Fin n) (par : Fin n → Fin n) (e : Edge n) (x : Fin n) : Decidable (IsOwner root par e x) := by
  unfold IsOwner; infer_instance

/-- The ordered tree edges whose owner lies in `A`. -/
def treeEdgesIn (root : Fin n) (par : Fin n → Fin n) (A : Finset (Fin n)) : Finset (Edge n) :=
  univ.filter fun e => ∃ x ∈ A, IsOwner root par e x

theorem mem_treeEdgesIn {A : Finset (Fin n)} {e : Edge n} :
    e ∈ treeEdgesIn root par A ↔ ∃ x ∈ A, IsOwner root par e x := by
  simp [treeEdgesIn]

theorem isTreeEdge_iff_exists_isOwner {e : Edge n} : IsTreeEdge root par e ↔ ∃ x, IsOwner root par e x := by
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨e.1.1, h0, Or.inl ⟨rfl, h1.symm⟩⟩
    · exact ⟨e.1.2, h0, Or.inr ⟨rfl, h1.symm⟩⟩
  · rintro ⟨x, hx0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · subst h1; exact Or.inl ⟨hx0, h2.symm⟩
    · subst h1; exact Or.inr ⟨hx0, h2.symm⟩

theorem isTreeEdge_of_mem_treeEdgesIn {A : Finset (Fin n)} {e : Edge n} (h : e ∈ treeEdgesIn root par A) :
    IsTreeEdge root par e := by
  obtain ⟨x, -, hx⟩ := mem_treeEdgesIn.1 h
  exact isTreeEdge_iff_exists_isOwner.2 ⟨x, hx⟩

theorem mem_treeEdgesIn_univ {e : Edge n} : e ∈ treeEdgesIn root par univ ↔ IsTreeEdge root par e := by
  rw [mem_treeEdgesIn, isTreeEdge_iff_exists_isOwner]
  simp

theorem treeW_of_isTreeEdge {e : Edge n} (h : IsTreeEdge root par e) :
    treeW root par e = 1 / (2 * ((n : ℝ) - 1)) := by
  unfold treeW
  exact ite_eq_left h

theorem treeW_of_not_isTreeEdge {e : Edge n} (h : ¬ IsTreeEdge root par e) : treeW root par e = 0 := by
  unfold treeW
  exact ite_eq_right h

/-- For `2 ≤ n` the support of `treeW` is exactly the set of tree edges. -/
theorem treeW_ne_zero_iff (hn : 2 ≤ n) {e : Edge n} : treeW root par e ≠ 0 ↔ IsTreeEdge root par e := by
  by_cases h : IsTreeEdge root par e
  · rw [treeW_of_isTreeEdge h]
    have h2 : (1 : ℝ) < n := by exact_mod_cast hn
    exact ⟨fun _ => h, fun _ => div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (sub_pos.2 h2).ne')⟩
  · rw [treeW_of_not_isTreeEdge h]
    exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩

/-- The edge owned by `x` touches `darySub par z` iff `x ∈ darySub par z`. -/
theorem touches_darySub_iff_of_isOwner {e : Edge n} {x z : Fin n} (h : IsOwner root par e x) :
    touches (darySub par z) e ↔ x ∈ darySub par z := by
  obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · unfold touches
    rw [h1, h2]
    exact ⟨fun h => h.elim id mem_darySub_of_par_mem, Or.inl⟩
  · unfold touches
    rw [h1, h2]
    exact ⟨fun h => h.elim mem_darySub_of_par_mem id, Or.inr⟩

/-- A tree edge touches `darySub par z` iff its owner lies in `darySub par z`. -/
theorem touches_darySub_iff {e : Edge n} (he : IsTreeEdge root par e) (z : Fin n) :
    touches (darySub par z) e ↔ e ∈ treeEdgesIn root par (darySub par z) := by
  obtain ⟨x, hx⟩ := isTreeEdge_iff_exists_isOwner.1 he
  rw [mem_treeEdgesIn]
  exact ⟨fun ht => ⟨x, (touches_darySub_iff_of_isOwner hx).1 ht, hx⟩,
    fun ⟨y, hy, hyo⟩ => (touches_darySub_iff_of_isOwner hyo).2 hy⟩

theorem treeEdgesIn_union (A B : Finset (Fin n)) :
    treeEdgesIn root par (A ∪ B) = treeEdgesIn root par A ∪ treeEdgesIn root par B := by
  ext e
  simp only [mem_treeEdgesIn, mem_union]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨x, Or.inr hx, h⟩

theorem treeEdgesIn_biUnion (s : Finset (Fin n)) (f : Fin n → Finset (Fin n)) :
    treeEdgesIn root par (s.biUnion f) = s.biUnion fun c => treeEdgesIn root par (f c) := by
  ext e
  simp only [mem_treeEdgesIn, mem_biUnion]
  constructor
  · rintro ⟨x, ⟨c, hc, hx⟩, h⟩
    exact ⟨c, hc, x, hx, h⟩
  · rintro ⟨c, hc, x, hx, h⟩
    exact ⟨x, ⟨c, hc, hx⟩, h⟩

theorem treeEdgesIn_singleton_root : treeEdgesIn root par {root} = ∅ := by
  ext e
  simp only [mem_treeEdgesIn, mem_singleton, exists_eq_left, IsOwner, ne_eq, not_true_eq_false, false_and,
    Finset.notMem_empty]

namespace IsDaryTree

/-- A tree edge has a unique owner. -/
theorem isOwner_unique (T : IsDaryTree d H root par ht) {e : Edge n} {x y : Fin n}
    (hx : IsOwner root par e x) (hy : IsOwner root par e y) : x = y := by
  obtain ⟨hx0, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ := hx <;> obtain ⟨hy0, ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩⟩ := hy <;>
    first
    | exact hx1.symm.trans hy1
    | (have a := T.ht_par x hx0
       have b := T.ht_par y hy0
       rw [← hx2, hy1] at a
       rw [← hy2, hx1] at b
       omega)

theorem disjoint_treeEdgesIn (T : IsDaryTree d H root par ht) {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (treeEdgesIn root par A) (treeEdgesIn root par B) := by
  rw [disjoint_left]
  intro e ha hb
  obtain ⟨x, hxA, hx⟩ := mem_treeEdgesIn.1 ha
  obtain ⟨y, hyB, hy⟩ := mem_treeEdgesIn.1 hb
  rw [T.isOwner_unique hx hy] at hxA
  exact disjoint_left.1 h hxA hyB

theorem root_not_mem_darySub (T : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) :
    root ∉ darySub par z := by
  intro h
  obtain ⟨k, hk⟩ := mem_darySub.1 h
  rw [T.iterate_root] at hk
  exact hz hk.symm

/-- `x ∈ sub z` is either `z` itself or lies in `sub c` for a unique child `c` of `z`. -/
theorem mem_darySub_cases (T : IsDaryTree d H root par ht) {x z : Fin n} (hx : x ∈ darySub par z) :
    x = z ∨ ∃! c, c ∈ daryChildren root par z ∧ x ∈ darySub par c := by
  rw [T.darySub_eq z, mem_insert, mem_biUnion] at hx
  rcases hx with h | ⟨c, hc, hxc⟩
  · exact Or.inl h
  · refine Or.inr ⟨c, ⟨hc, hxc⟩, fun c' ⟨hc', hxc'⟩ => ?_⟩
    by_contra hne
    exact disjoint_left.1 (T.darySub_disjoint hc' hc hne) hxc' hxc

/-- The tree edges owned in `sub z`: the edge(s) owned by `z` and those owned in the subtrees of the children. -/
theorem treeEdgesIn_darySub (T : IsDaryTree d H root par ht) (z : Fin n) :
    treeEdgesIn root par (darySub par z) =
      treeEdgesIn root par {z} ∪ (daryChildren root par z).biUnion fun c => treeEdgesIn root par (darySub par c) := by
  conv_lhs => rw [T.darySub_eq z]
  rw [insert_eq, treeEdgesIn_union, treeEdgesIn_biUnion]

theorem disjoint_treeEdgesIn_self_children (T : IsDaryTree d H root par ht) (z : Fin n) :
    Disjoint (treeEdgesIn root par {z})
      ((daryChildren root par z).biUnion fun c => treeEdgesIn root par (darySub par c)) := by
  rw [← treeEdgesIn_biUnion]
  refine T.disjoint_treeEdgesIn (disjoint_singleton_left.2 ?_)
  rw [mem_biUnion]
  rintro ⟨c, hc, hzc⟩
  exact T.not_mem_darySub_child hc hzc

theorem pairwiseDisjoint_treeEdgesIn_children (T : IsDaryTree d H root par ht) (z : Fin n) :
    ((daryChildren root par z : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      fun c => treeEdgesIn root par (darySub par c) :=
  fun _ hc _ hc' hne => T.disjoint_treeEdgesIn (T.darySub_disjoint hc hc' hne)

/-- Each `x ∈ A`, `x ≠ root`, owns exactly two ordered edges. -/
theorem card_treeEdgesIn (T : IsDaryTree d H root par ht) (A : Finset (Fin n)) :
    (treeEdgesIn root par A).card = 2 * (A.erase root).card := by
  have hsplit : treeEdgesIn root par A =
      univ.filter (fun e : Edge n => e.1.1 ∈ A ∧ e.1.1 ≠ root ∧ par e.1.1 = e.1.2) ∪
        univ.filter (fun e : Edge n => e.1.2 ∈ A ∧ e.1.2 ≠ root ∧ par e.1.2 = e.1.1) := by
    ext e
    simp only [mem_treeEdgesIn, mem_union, mem_filter, mem_univ, true_and, IsOwner]
    constructor
    · rintro ⟨x, hxA, hx0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · subst h1; exact Or.inl ⟨hxA, hx0, h2.symm⟩
      · subst h1; exact Or.inr ⟨hxA, hx0, h2.symm⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨_, h1, h2, Or.inl ⟨rfl, h3.symm⟩⟩
      · exact ⟨_, h1, h2, Or.inr ⟨rfl, h3.symm⟩⟩
  have hd : Disjoint (univ.filter (fun e : Edge n => e.1.1 ∈ A ∧ e.1.1 ≠ root ∧ par e.1.1 = e.1.2))
      (univ.filter (fun e : Edge n => e.1.2 ∈ A ∧ e.1.2 ≠ root ∧ par e.1.2 = e.1.1)) :=
    disjoint_filter.2 fun e _ h1 h2 => T.not_both e ⟨⟨h1.2.1, h1.2.2⟩, ⟨h2.2.1, h2.2.2⟩⟩
  have hup : (univ.filter (fun e : Edge n => e.1.1 ∈ A ∧ e.1.1 ≠ root ∧ par e.1.1 = e.1.2)).card =
      (A.erase root).card := by
    refine card_bij (fun e _ => e.1.1) ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      exact mem_erase.2 ⟨he.2.2.1, he.2.1⟩
    · intro e₁ he₁ e₂ he₂ h
      rw [mem_filter] at he₁ he₂
      exact Subtype.ext (Prod.ext h (by rw [← he₁.2.2.2, ← he₂.2.2.2]; exact congrArg par h))
    · intro x hx
      obtain ⟨hx0, hxA⟩ := mem_erase.1 hx
      exact ⟨⟨(x, par x), (T.par_ne_self hx0).symm⟩, mem_filter.2 ⟨mem_univ _, hxA, hx0, rfl⟩, rfl⟩
  have hdown : (univ.filter (fun e : Edge n => e.1.2 ∈ A ∧ e.1.2 ≠ root ∧ par e.1.2 = e.1.1)).card =
      (A.erase root).card := by
    refine card_bij (fun e _ => e.1.2) ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      exact mem_erase.2 ⟨he.2.2.1, he.2.1⟩
    · intro e₁ he₁ e₂ he₂ h
      rw [mem_filter] at he₁ he₂
      exact Subtype.ext (Prod.ext (by rw [← he₁.2.2.2, ← he₂.2.2.2]; exact congrArg par h) h)
    · intro x hx
      obtain ⟨hx0, hxA⟩ := mem_erase.1 hx
      exact ⟨⟨(par x, x), T.par_ne_self hx0⟩, mem_filter.2 ⟨mem_univ _, hxA, hx0, rfl⟩, rfl⟩
  rw [hsplit, card_union_of_disjoint hd, hup, hdown]
  omega

theorem card_treeEdgesIn_darySub (T : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) :
    (treeEdgesIn root par (darySub par z)).card = 2 * (darySub par z).card := by
  rw [T.card_treeEdgesIn, erase_eq_of_notMem (T.root_not_mem_darySub hz)]

theorem card_treeEdgesIn_root (T : IsDaryTree d H root par ht) :
    (treeEdgesIn root par (darySub par root)).card = 2 * (n - 1) := by
  rw [T.card_treeEdgesIn, T.darySub_root, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- The `treeW`-mass of the tree edges owned in `A`: `#(A.erase root) / (n - 1)`. -/
theorem sum_treeW_treeEdgesIn (T : IsDaryTree d H root par ht) (A : Finset (Fin n)) :
    ∑ e ∈ treeEdgesIn root par A, treeW root par e = ((A.erase root).card : ℝ) / ((n : ℝ) - 1) := by
  rw [sum_congr rfl fun e he => treeW_of_isTreeEdge (isTreeEdge_of_mem_treeEdgesIn he), sum_const,
    nsmul_eq_mul, T.card_treeEdgesIn]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_one_div, mul_div_mul_left _ _ two_ne_zero]

end IsDaryTree

/-! ## Domination along the tree -/

theorem darySub_subset_of_child {z c : Fin n} (hc : c ∈ daryChildren root par z) :
    darySub par c ⊆ darySub par z := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_darySub.1 hx
  exact mem_darySub.2 ⟨k + 1, by rw [Function.iterate_succ_apply', hk]; exact (mem_daryChildren.1 hc).2⟩

/-- The chain frozen outside the subtree of a child `c` of `z` is dominated by the chain frozen outside the subtree
of `z`. -/
theorem runIn_darySub_child_subset {z c : Fin n} (hc : c ∈ daryChildren root par z) (γ : List (Edge n × Bool))
    {D D' : Finset (Fin n)} (hD : D ⊆ D') : runIn (darySub par c) γ D ⊆ runIn (darySub par z) γ D' :=
  runIn_mono (darySub_subset_of_child hc) γ hD

/-- On tree edges, `runIn (sub z)` from `D ⊆ sub z` only sees the gates on edges owned in `sub z`. -/
theorem runIn_darySub_eq_filter (z : Fin n) {γ : List (Edge n × Bool)}
    (hγ : ∀ g ∈ γ, IsTreeEdge root par g.1) {D : Finset (Fin n)} (hD : D ⊆ darySub par z) :
    runIn (darySub par z) γ D =
      runIn (darySub par z) (γ.filter fun g => g.1 ∈ treeEdgesIn root par (darySub par z)) D :=
  runIn_eq_filter _ γ (fun g hg => decide_eq_true_iff.trans (touches_darySub_iff (hγ g hg) z).symm) hD

end StrongDesign
