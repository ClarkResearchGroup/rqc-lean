import Architectures.RandomEdges.TreeGraphStatement

/-!
# The complete `d`-ary tree: combinatorics and edge weights

For `T : IsDaryTree d H root par ht` (`Architectures/RandomEdges/TreeGraphStatement.lean`). All proofs use only the
structural axioms of `IsDaryTree`, never a vertex numbering.

## Main results

* Heights and the root: `IsDaryTree.exists_iterate_eq_root` (every vertex reaches the root), `ht_le`
  (`ht x ≤ H`), `ht_eq_iff` (`ht x = H ↔ x = root`), `par_ne_self`, `ht_iterate`
  (`ht (par^[k] x) = min (ht x + k) H`), `daryChildren_eq_empty` (height-`0` vertices have no children).
* Children and subtrees: `daryChildren root par z` and `darySub par z` (`z` and its descendants), with
  `mem_darySub_self`, `darySub_eq` (`sub z = insert z (⋃_{c child of z} sub c)`), `darySub_disjoint`,
  `not_mem_darySub_child`, `ht_le_of_mem_darySub`, `darySub_root`, `par_mem_darySub`,
  `mem_darySub_of_par_mem`, `par_not_mem_darySub`.
* Cardinalities: `card_darySub` (`#(sub z) = ∑_{i ≤ ht z} d ^ i`), `card_eq` (`n = ∑_{i ≤ H} d ^ i`).
* Weights: `treeW_nonneg`, `sum_treeW` (`∑ e, treeW root par e = 1` for `2 ≤ n`), `exists_cut_vertex` and
  `le_cutW_treeW` (`1 / (n - 1) ≤ cutW (treeW root par) A` for every non-absorbed `A`).
* Existence: `exists_isDaryTree` (for every `d`, `H` and `n = ∑_{i ≤ H} d ^ i` there is a complete `d`-ary tree of
  height `H` on `Fin n`).
-/

namespace StrongDesign

open Finset

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- The children of `z`: the `x ≠ root` with `par x = z`. -/
def daryChildren (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : Finset (Fin n) :=
  univ.filter fun x => x ≠ root ∧ par x = z

open Classical in
/-- The subtree of `z`: `z` and its descendants, the `x` with `par^[k] x = z` for some `k`. -/
noncomputable def darySub (par : Fin n → Fin n) (z : Fin n) : Finset (Fin n) :=
  univ.filter fun x => ∃ k, par^[k] x = z

theorem mem_daryChildren {z x : Fin n} : x ∈ daryChildren root par z ↔ x ≠ root ∧ par x = z := by
  simp [daryChildren]

theorem mem_darySub {z x : Fin n} : x ∈ darySub par z ↔ ∃ k, par^[k] x = z := by
  simp [darySub]

theorem mem_darySub_self (z : Fin n) : z ∈ darySub par z := mem_darySub.2 ⟨0, rfl⟩

/-- A vertex whose parent lies in `sub z` lies in `sub z`. -/
theorem mem_darySub_of_par_mem {x z : Fin n} (h : par x ∈ darySub par z) : x ∈ darySub par z := by
  obtain ⟨k, hk⟩ := mem_darySub.1 h
  exact mem_darySub.2 ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- If a predicate holds at `x` and fails at `par^[m] x`, it flips along some tree edge. -/
theorem exists_flip (Q : Fin n → Prop) (x : Fin n) (m : ℕ) (h1 : Q x) (h2 : ¬ Q (par^[m] x)) :
    ∃ y, Q y ∧ ¬ Q (par y) := by
  induction m with
  | zero => exact absurd h1 h2
  | succ m ih =>
    by_cases h : Q (par^[m] x)
    · exact ⟨par^[m] x, h, by rwa [Function.iterate_succ_apply'] at h2⟩
    · exact ih h

theorem treeW_nonneg (e : Edge n) : 0 ≤ treeW root par e := by
  unfold treeW
  split_ifs
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast e.1.1.pos
    exact div_nonneg zero_le_one (by linarith)
  · exact le_rfl

namespace IsDaryTree

/-! ## Heights and the root -/

theorem iterate_root (T : IsDaryTree d H root par ht) (k : ℕ) : par^[k] root = root :=
  Function.iterate_fixed T.par_root k

theorem ht_iterate_of_ne (T : IsDaryTree d H root par ht) (x : Fin n) (k : ℕ)
    (h : ∀ j < k, par^[j] x ≠ root) : ht (par^[k] x) = ht x + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', T.ht_par _ (h k (Nat.lt_succ_self k)),
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    omega

/-- Every vertex reaches the root by iterating `par`. -/
theorem exists_iterate_eq_root (T : IsDaryTree d H root par ht) (x : Fin n) : ∃ k, par^[k] x = root := by
  by_contra h
  simp only [not_exists] at h
  have hinj : Function.Injective (fun k : ℕ => par^[k] x) := by
    intro a b hab
    have h' := congrArg ht hab
    simp only at h'
    rw [T.ht_iterate_of_ne x a (fun j _ => h j), T.ht_iterate_of_ne x b (fun j _ => h j)] at h'
    omega
  exact not_injective_infinite_finite _ hinj

theorem exists_ht_add_eq (T : IsDaryTree d H root par ht) (x : Fin n) :
    ∃ k, ht x + k = H ∧ par^[k] x = root := by
  classical
  have h := T.exists_iterate_eq_root x
  have h' := T.ht_iterate_of_ne x (Nat.find h) (fun j hj => Nat.find_min h hj)
  rw [Nat.find_spec h, T.ht_root] at h'
  exact ⟨Nat.find h, h'.symm, Nat.find_spec h⟩

theorem ht_le (T : IsDaryTree d H root par ht) (x : Fin n) : ht x ≤ H := by
  obtain ⟨k, hk, -⟩ := T.exists_ht_add_eq x
  omega

theorem ht_eq_iff (T : IsDaryTree d H root par ht) (x : Fin n) : ht x = H ↔ x = root := by
  constructor
  · intro hx
    obtain ⟨k, hk, hroot⟩ := T.exists_ht_add_eq x
    have hk0 : k = 0 := by omega
    subst hk0
    exact hroot
  · rintro rfl
    exact T.ht_root

theorem ht_lt (T : IsDaryTree d H root par ht) {x : Fin n} (hx : x ≠ root) : ht x < H :=
  lt_of_le_of_ne (T.ht_le x) fun h => hx ((T.ht_eq_iff x).1 h)

theorem par_ne_self (T : IsDaryTree d H root par ht) {x : Fin n} (hx : x ≠ root) : par x ≠ x := by
  intro h
  have h' := T.ht_par x hx
  rw [h] at h'
  omega

/-- `ht (par^[k] x) = min (ht x + k) H`. -/
theorem ht_iterate (T : IsDaryTree d H root par ht) (x : Fin n) (k : ℕ) :
    ht (par^[k] x) = min (ht x + k) H := by
  induction k with
  | zero =>
    have := T.ht_le x
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hy : par^[k] x = root
    · rw [hy, T.par_root, T.ht_root]
      rw [hy, T.ht_root] at ih
      omega
    · have hlt := T.ht_lt hy
      rw [T.ht_par _ hy, ih]
      rw [ih] at hlt
      omega

/-- Two ancestors of `x` of the same height, one of them not the root, are equal. -/
theorem eq_of_iterate_of_ht_eq (T : IsDaryTree d H root par ht) {x z z' : Fin n} {k k' : ℕ}
    (hz : par^[k] x = z) (hz' : par^[k'] x = z') (hzr : z ≠ root) (h : ht z = ht z') : z = z' := by
  have h1 := T.ht_iterate x k
  have h2 := T.ht_iterate x k'
  rw [hz] at h1
  rw [hz'] at h2
  have hlt := T.ht_lt hzr
  have hkk : k = k' := by omega
  subst hkk
  rw [← hz, ← hz']

theorem ht_child (T : IsDaryTree d H root par ht) {z c : Fin n} (hc : c ∈ daryChildren root par z) :
    ht z = ht c + 1 := by
  rw [mem_daryChildren] at hc
  rw [← hc.2]
  exact T.ht_par c hc.1

/-- A vertex of height `0` has no children. -/
theorem daryChildren_eq_empty (T : IsDaryTree d H root par ht) {z : Fin n} (hz : ht z = 0) :
    daryChildren root par z = ∅ := by
  ext c
  constructor
  · intro hc
    have := T.ht_child hc
    omega
  · intro hc
    simp at hc

theorem card_daryChildren (T : IsDaryTree d H root par ht) {z : Fin n} (hz : 1 ≤ ht z) :
    (daryChildren root par z).card = d :=
  T.card_children z hz

/-! ## Subtrees -/

theorem ht_le_of_mem_darySub (T : IsDaryTree d H root par ht) {x z : Fin n} (hx : x ∈ darySub par z) :
    ht x ≤ ht z := by
  obtain ⟨k, rfl⟩ := mem_darySub.1 hx
  rw [T.ht_iterate]
  have := T.ht_le x
  omega

theorem darySub_root (T : IsDaryTree d H root par ht) : darySub par root = univ :=
  eq_univ_of_forall fun x => mem_darySub.2 (T.exists_iterate_eq_root x)

theorem par_mem_darySub {x z : Fin n} (hx : x ∈ darySub par z) (hxz : x ≠ z) : par x ∈ darySub par z := by
  obtain ⟨k, hk⟩ := mem_darySub.1 hx
  cases k with
  | zero => exact absurd hk hxz
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    exact mem_darySub.2 ⟨k, hk⟩

/-- The only tree edge leaving `sub z` is `{z, par z}`: `par z ∉ sub z` for `z ≠ root`. -/
theorem par_not_mem_darySub (T : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) :
    par z ∉ darySub par z := by
  intro h
  have h1 := T.ht_le_of_mem_darySub h
  rw [T.ht_par z hz] at h1
  omega

theorem darySub_eq (T : IsDaryTree d H root par ht) (z : Fin n) :
    darySub par z = insert z ((daryChildren root par z).biUnion (darySub par)) := by
  classical
  ext x
  simp only [mem_insert, mem_biUnion, mem_daryChildren]
  constructor
  · intro hx
    by_cases hxz : x = z
    · exact Or.inl hxz
    · right
      have h := mem_darySub.1 hx
      obtain ⟨k, hk, hmin⟩ : ∃ k, par^[k] x = z ∧ ∀ j < k, par^[j] x ≠ z :=
        ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
      cases k with
      | zero => exact absurd hk hxz
      | succ m =>
        have hc : par^[m] x ≠ z := hmin m (Nat.lt_succ_self m)
        refine ⟨par^[m] x, ⟨?_, ?_⟩, mem_darySub.2 ⟨m, rfl⟩⟩
        · intro hr
          apply hc
          rw [← hk, Function.iterate_succ_apply', hr, T.par_root]
        · exact (Function.iterate_succ_apply' par m x).symm.trans hk
  · rintro (rfl | ⟨c, ⟨-, hc⟩, hx⟩)
    · exact mem_darySub_self _
    · obtain ⟨k, hk⟩ := mem_darySub.1 hx
      exact mem_darySub.2 ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hc]⟩

theorem darySub_disjoint (T : IsDaryTree d H root par ht) {z c c' : Fin n}
    (hc : c ∈ daryChildren root par z) (hc' : c' ∈ daryChildren root par z) (hne : c ≠ c') :
    Disjoint (darySub par c) (darySub par c') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨k, hk⟩ := mem_darySub.1 hx
  obtain ⟨k', hk'⟩ := mem_darySub.1 hx'
  have h1 := T.ht_child hc
  have h2 := T.ht_child hc'
  exact hne (T.eq_of_iterate_of_ht_eq hk hk' (mem_daryChildren.1 hc).1 (by omega))

theorem not_mem_darySub_child (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) : z ∉ darySub par c := by
  intro h
  have h1 := T.ht_le_of_mem_darySub h
  have h2 := T.ht_child hc
  omega

/-! ## Cardinalities -/

theorem card_darySub (T : IsDaryTree d H root par ht) (z : Fin n) :
    (darySub par z).card = ∑ i ∈ range (ht z + 1), d ^ i := by
  classical
  suffices h : ∀ m (z : Fin n), ht z = m → (darySub par z).card = ∑ i ∈ range (m + 1), d ^ i from h _ z rfl
  intro m
  induction m with
  | zero =>
    intro z hz
    rw [T.darySub_eq z, T.daryChildren_eq_empty hz]
    simp
  | succ m ih =>
    intro z hz
    have hnot : z ∉ (daryChildren root par z).biUnion (darySub par) := by
      rw [mem_biUnion]
      rintro ⟨c, hc, hzc⟩
      exact T.not_mem_darySub_child hc hzc
    have hdisj : ((daryChildren root par z : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (darySub par) := by
      intro c hc c' hc' hne
      exact T.darySub_disjoint hc hc' hne
    rw [T.darySub_eq z, card_insert_of_notMem hnot, card_biUnion hdisj]
    have hch : ∀ c ∈ daryChildren root par z, (darySub par c).card = ∑ i ∈ range (m + 1), d ^ i := by
      intro c hc
      have := T.ht_child hc
      exact ih c (by omega)
    rw [sum_congr rfl hch, sum_const, T.card_daryChildren (z := z) (by omega), smul_eq_mul,
      sum_range_succ' _ (m + 1), mul_sum, pow_zero]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- `n = ∑_{i ≤ H} d ^ i`. -/
theorem card_eq (T : IsDaryTree d H root par ht) : n = ∑ i ∈ range (H + 1), d ^ i := by
  have h := T.card_darySub root
  rw [T.darySub_root, card_univ, Fintype.card_fin, T.ht_root] at h
  exact h

/-! ## Edge weights -/

theorem not_both (T : IsDaryTree d H root par ht) (e : Edge n) :
    ¬ ((e.1.1 ≠ root ∧ par e.1.1 = e.1.2) ∧ (e.1.2 ≠ root ∧ par e.1.2 = e.1.1)) := by
  rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
  have a := T.ht_par _ h1
  have b := T.ht_par _ h2
  rw [h1'] at a
  rw [h2'] at b
  omega

theorem card_up (T : IsDaryTree d H root par ht) :
    (univ.filter fun e : Edge n => e.1.1 ≠ root ∧ par e.1.1 = e.1.2).card = n - 1 := by
  rw [show n - 1 = (univ.erase root).card by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]]
  refine card_bij (fun e _ => e.1.1) ?_ ?_ ?_
  · intro e he
    rw [mem_filter] at he
    exact mem_erase.2 ⟨he.2.1, mem_univ _⟩
  · intro e₁ he₁ e₂ he₂ h
    rw [mem_filter] at he₁ he₂
    exact Subtype.ext (Prod.ext h (by rw [← he₁.2.2, ← he₂.2.2]; exact congrArg par h))
  · intro x hx
    have hx' := (mem_erase.1 hx).1
    exact ⟨⟨(x, par x), (T.par_ne_self hx').symm⟩, mem_filter.2 ⟨mem_univ _, hx', rfl⟩, rfl⟩

theorem card_down (T : IsDaryTree d H root par ht) :
    (univ.filter fun e : Edge n => e.1.2 ≠ root ∧ par e.1.2 = e.1.1).card = n - 1 := by
  rw [show n - 1 = (univ.erase root).card by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]]
  refine card_bij (fun e _ => e.1.2) ?_ ?_ ?_
  · intro e he
    rw [mem_filter] at he
    exact mem_erase.2 ⟨he.2.1, mem_univ _⟩
  · intro e₁ he₁ e₂ he₂ h
    rw [mem_filter] at he₁ he₂
    exact Subtype.ext (Prod.ext (by rw [← he₁.2.2, ← he₂.2.2]; exact congrArg par h) h)
  · intro x hx
    have hx' := (mem_erase.1 hx).1
    exact ⟨⟨(par x, x), T.par_ne_self hx'⟩, mem_filter.2 ⟨mem_univ _, hx', rfl⟩, rfl⟩

/-- `treeW` is a probability vector on the ordered edges. -/
theorem sum_treeW (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) : ∑ e, treeW root par e = 1 := by
  have hsplit : ∀ e : Edge n, treeW root par e =
      (if e.1.1 ≠ root ∧ par e.1.1 = e.1.2 then 1 / (2 * ((n : ℝ) - 1)) else 0) +
      (if e.1.2 ≠ root ∧ par e.1.2 = e.1.1 then 1 / (2 * ((n : ℝ) - 1)) else 0) := by
    intro e
    unfold treeW
    by_cases h1 : e.1.1 ≠ root ∧ par e.1.1 = e.1.2
    · have h2 : ¬ (e.1.2 ≠ root ∧ par e.1.2 = e.1.1) := fun h2 => T.not_both e ⟨h1, h2⟩
      rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : e.1.2 ≠ root ∧ par e.1.2 = e.1.1
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]
  have key : ∀ (p : Edge n → Prop) [DecidablePred p],
      ∑ e, (if p e then 1 / (2 * ((n : ℝ) - 1)) else 0) =
        ((univ.filter p).card : ℝ) * (1 / (2 * ((n : ℝ) - 1))) := by
    intro p _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl (fun e _ => hsplit e), sum_add_distrib, key, key, T.card_up, T.card_down,
    Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hhalf : ((n : ℝ) - 1) * (1 / (2 * ((n : ℝ) - 1))) = 1 / 2 := by
    rw [mul_one_div, mul_comm 2, ← div_div, div_self hne]
  rw [hhalf]
  norm_num

/-- Some tree edge `{y, par y}` has exactly one endpoint in a non-absorbed `A`. -/
theorem exists_cut_vertex (T : IsDaryTree d H root par ht) {A : Finset (Fin n)} (hA : ¬ Absorbed A) :
    ∃ y, y ≠ root ∧ ((y ∈ A ∧ par y ∉ A) ∨ (y ∉ A ∧ par y ∈ A)) := by
  have hA1 : A ≠ ∅ := fun h => hA (Or.inl h)
  have hA2 : A ≠ univ := fun h => hA (Or.inr h)
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hA1
  obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
    by_contra h
    exact hA2 (eq_univ_of_forall fun x => by
      by_contra hx
      exact h ⟨x, hx⟩)
  by_cases hr : root ∈ A
  · obtain ⟨m, hm⟩ := T.exists_iterate_eq_root b
    obtain ⟨y, hy1, hy2⟩ := exists_flip (par := par) (fun x => x ∉ A) b m hb (by rw [hm]; simpa using hr)
    refine ⟨y, ?_, Or.inr ⟨hy1, by simpa using hy2⟩⟩
    intro h
    rw [h] at hy1
    exact hy1 hr
  · obtain ⟨m, hm⟩ := T.exists_iterate_eq_root a
    obtain ⟨y, hy1, hy2⟩ := exists_flip (par := par) (fun x => x ∈ A) a m ha (by rw [hm]; exact hr)
    refine ⟨y, ?_, Or.inl ⟨hy1, hy2⟩⟩
    intro h
    rw [h] at hy1
    exact hr hy1

/-- The tree is connected: every non-absorbed `A` has cut weight at least `1 / (n - 1)`. -/
theorem le_cutW_treeW (T : IsDaryTree d H root par ht) {A : Finset (Fin n)} (hA : ¬ Absorbed A) :
    1 / ((n : ℝ) - 1) ≤ cutW (treeW root par) A := by
  classical
  obtain ⟨y, hy, hcut⟩ := T.exists_cut_vertex hA
  have hne : y ≠ par y := (T.par_ne_self hy).symm
  let e1 : Edge n := ⟨(y, par y), hne⟩
  let e2 : Edge n := ⟨(par y, y), hne.symm⟩
  have h12 : e1 ≠ e2 := fun h => hne (congrArg (fun e : Edge n => e.1.1) h)
  have hw1 : treeW root par e1 = 1 / (2 * ((n : ℝ) - 1)) := by
    unfold treeW
    exact ite_eq_left (Or.inl ⟨hy, rfl⟩)
  have hw2 : treeW root par e2 = 1 / (2 * ((n : ℝ) - 1)) := by
    unfold treeW
    exact ite_eq_left (Or.inr ⟨hy, rfl⟩)
  have hsub : ({e1, e2} : Finset (Edge n)) ⊆ univ.filter (fun e => IsConflict A e) := by
    intro e he
    rw [mem_insert, mem_singleton] at he
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases he with rfl | rfl
    · unfold IsConflict
      exact hcut
    · unfold IsConflict
      rcases hcut with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
  calc 1 / ((n : ℝ) - 1) = treeW root par e1 + treeW root par e2 := by
        rw [hw1, hw2, ← two_mul, mul_one_div, ← div_div, div_self two_ne_zero]
    _ = ∑ e ∈ {e1, e2}, treeW root par e := (sum_pair h12).symm
    _ ≤ cutW (treeW root par) A :=
      sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => treeW_nonneg e)

end IsDaryTree

/-! ## Existence -/

/-- Lists over `Fin d` of length at most `H`. -/
def listsLe (d : ℕ) : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | H + 1 => insert [] ((univ ×ˢ listsLe d H).image fun p => p.1 :: p.2)

theorem mem_listsLe (d : ℕ) : ∀ (H : ℕ) (l : List (Fin d)), l ∈ listsLe d H ↔ l.length ≤ H
  | 0, l => by cases l <;> simp [listsLe]
  | H + 1, [] => by simp [listsLe]
  | H + 1, a :: t => by simp [listsLe, mem_listsLe d H t]

/-- The words of length at most `H` over `Fin d`: the vertices of the model tree. -/
abbrev DaryWords (d H : ℕ) := {l : List (Fin d) // l ∈ listsLe d H}

/-- The root of the model tree, the empty word. -/
def dwRoot (d H : ℕ) : DaryWords d H := ⟨[], (mem_listsLe d H []).2 (Nat.zero_le _)⟩

/-- The parent in the model tree: drop the first letter. -/
def dwPar (d H : ℕ) (x : DaryWords d H) : DaryWords d H :=
  ⟨x.1.tail, (mem_listsLe d H _).2 (by
    have := (mem_listsLe d H x.1).1 x.2
    simp only [List.length_tail]
    omega)⟩

/-- The height in the model tree. -/
def dwHt (d H : ℕ) (x : DaryWords d H) : ℕ := H - x.1.length

/-- The complete `d`-ary tree of height `H` exists on `Fin n` for `n = ∑_{i ≤ H} d ^ i`. -/
theorem exists_isDaryTree (d H n : ℕ) (hn : n = ∑ i ∈ range (H + 1), d ^ i) :
    ∃ (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht := by
  classical
  let e := Fintype.equivFin (DaryWords d H)
  have T : IsDaryTree d H (e (dwRoot d H)) (fun x => e (dwPar d H (e.symm x)))
      (fun x => dwHt d H (e.symm x)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show e (dwPar d H (e.symm (e (dwRoot d H)))) = e (dwRoot d H)
      rw [Equiv.symm_apply_apply]
      exact congrArg e (Subtype.ext rfl)
    · show dwHt d H (e.symm (e (dwRoot d H))) = H
      rw [Equiv.symm_apply_apply]
      simp [dwHt, dwRoot]
    · intro x hx
      show dwHt d H (e.symm (e (dwPar d H (e.symm x)))) = dwHt d H (e.symm x) + 1
      have hy : (e.symm x).1 ≠ [] := by
        intro h
        apply hx
        rw [← e.apply_symm_apply x]
        exact congrArg e (Subtype.ext h)
      have hle := (mem_listsLe d H _).1 (e.symm x).2
      obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hy
      rw [Equiv.symm_apply_apply]
      simp only [dwHt, dwPar, hat, List.tail_cons, List.length_cons] at hle ⊢
      omega
    · intro z hz
      have hz' : 1 ≤ H - (e.symm z).1.length := hz
      have hlen : (e.symm z).1.length < H := by omega
      let f : Fin d → DaryWords d H := fun a =>
        ⟨a :: (e.symm z).1, (mem_listsLe d H _).2 (by simp only [List.length_cons]; omega)⟩
      symm
      refine Eq.trans (card_fin d).symm ?_
      refine card_bij (fun a _ => e (f a)) ?_ ?_ ?_
      · intro a _
        rw [mem_filter]
        refine ⟨mem_univ _, ?_, ?_⟩
        · intro h
          have := congrArg Subtype.val (e.injective h)
          simp [f, dwRoot] at this
        · show e (dwPar d H (e.symm (e (f a)))) = z
          rw [Equiv.symm_apply_apply]
          have : dwPar d H (f a) = e.symm z := Subtype.ext rfl
          rw [this, Equiv.apply_symm_apply]
      · intro a _ b _ h
        have := congrArg Subtype.val (e.injective h)
        simpa [f] using this
      · intro x hx
        rw [mem_filter] at hx
        obtain ⟨-, hx1, hx2⟩ := hx
        have hp : dwPar d H (e.symm x) = e.symm z := by
          rw [← hx2, Equiv.symm_apply_apply]
        have hy : (e.symm x).1 ≠ [] := by
          intro h
          apply hx1
          rw [← e.apply_symm_apply x]
          exact congrArg e (Subtype.ext h)
        obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hy
        have ht' : t = (e.symm z).1 := by
          have := congrArg Subtype.val hp
          simp only [dwPar, hat, List.tail_cons] at this
          exact this
        refine ⟨a, mem_univ _, ?_⟩
        show e (f a) = x
        rw [← e.apply_symm_apply x]
        congr 1
        apply Subtype.ext
        show a :: (e.symm z).1 = (e.symm x).1
        rw [hat, ht']
  have hN := T.card_eq
  subst hn
  rw [← hN]
  exact ⟨_, _, _, T⟩

end StrongDesign
