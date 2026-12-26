import Designs.Graphs.CompleteTree
import RqcLean.Graph.TreeListing

/-!
# The families of a rooted tree, and weights seen from a centre

A rooted tree on `Fin n` is given by its parent map `par` (`Rqc.RootedTree r par dep`). The family of a site `u` is `u`
together with its children. Every tree edge lies in exactly one family, and every site lies in at most two: its own and
the one of its parent. Two families whose top sites have depths of equal parity are disjoint.

Fix a centre `o`. `entry u o` is the member of the family of `u` that is closest to `o` in the tree. The weight
`famWt o x` is the product, over the families that the tree path from `o` to `x` crosses, of `1/(2 c)`, `c` the number
of children in the family. So all members of a family except the entry have the same weight, and together half of the
weight of the entry (`famWt_of_ne`, `sum_fam_le`).

## Main results

* `sum_le_two_mul`: a set `I` without `o` has at most twice the weight of those of its members that are reached from
  outside `I`, that is, through a family whose entry is not in `I`.
* `sum_famWt_le`: the total weight is at most `3`.
* `famWt_ge`: `famWt o x ≥ (2Δ)^{-(dep x + dep o)}` if every site has at most `Δ` children.
-/

open Finset
open Rqc (RootedTree IsDesc)

noncomputable section

namespace StrongKDesign.Families

open StrongDesign (daryChildren mem_daryChildren)

variable {n : ℕ} {r : Fin n} {par : Fin n → Fin n} {dep : Fin n → ℕ}

/-! ## Families -/

/-- The family of `u`: the site `u` and its children. -/
def fam (r : Fin n) (par : Fin n → Fin n) (u : Fin n) : Finset (Fin n) := insert u (daryChildren r par u)

theorem mem_fam {u x : Fin n} : x ∈ fam r par u ↔ x = u ∨ (x ≠ r ∧ par x = u) := by
  rw [fam, mem_insert, mem_daryChildren]

theorem card_fam (ht : RootedTree r par dep) (u : Fin n) :
    (fam r par u).card = (daryChildren r par u).card + 1 := by
  unfold fam
  refine card_insert_of_notMem fun h => ?_
  obtain ⟨h1, h2⟩ := mem_daryChildren.1 h
  have h3 := ht.dep_par u h1
  rw [h2] at h3
  omega

theorem fam_disjoint (ht : RootedTree r par dep) {u v : Fin n} (h : dep u % 2 = dep v % 2) (hne : u ≠ v) :
    Disjoint (fam r par u) (fam r par v) := by
  refine disjoint_left.2 fun x hu hv => ?_
  rcases mem_fam.1 hu with h1 | ⟨h1, h1'⟩ <;> rcases mem_fam.1 hv with h2 | ⟨h2, h2'⟩
  · exact hne (h1.symm.trans h2)
  · have h3 := ht.dep_par x h2
    rw [h2', h1] at h3
    omega
  · have h3 := ht.dep_par x h1
    rw [h1', h2] at h3
    omega
  · exact hne (h1'.symm.trans h2')

open Classical in
/-- The member of the family of `a` that is closest to `y`: the child of `a` above `y` if `y` is a proper descendant of
`a`, and `a` otherwise. -/
def entry (r : Fin n) (par : Fin n → Fin n) (a y : Fin n) : Fin n :=
  if h : ∃ c, c ≠ r ∧ par c = a ∧ IsDesc par c y then h.choose else a

theorem entry_of_not {a y : Fin n} (h : ∀ c, c ≠ r → par c = a → ¬ IsDesc par c y) : entry r par a y = a := by
  have hn : ¬ ∃ c, c ≠ r ∧ par c = a ∧ IsDesc par c y := fun ⟨c, h1, h2, h3⟩ => h c h1 h2 h3
  unfold entry
  rw [dite_eq_right hn]

theorem entry_spec {a y : Fin n} (h : entry r par a y ≠ a) :
    entry r par a y ≠ r ∧ par (entry r par a y) = a ∧ IsDesc par (entry r par a y) y := by
  by_cases hex : ∃ c, c ≠ r ∧ par c = a ∧ IsDesc par c y
  · have e : entry r par a y = hex.choose := by
      unfold entry
      rw [dite_eq_left hex]
    rw [e]
    exact hex.choose_spec
  · exact absurd (entry_of_not fun c h1 h2 h3 => hex ⟨c, h1, h2, h3⟩) h

theorem entry_mem (a y : Fin n) : entry r par a y ∈ fam r par a := by
  by_cases h : entry r par a y = a
  · exact mem_fam.2 (Or.inl h)
  · have h1 := entry_spec h
    exact mem_fam.2 (Or.inr ⟨h1.1, h1.2.1⟩)

theorem entry_of_child (ht : RootedTree r par dep) {a c y : Fin n} (hc : c ≠ r) (hp : par c = a)
    (h : IsDesc par c y) : entry r par a y = c := by
  have hd := ht.dep_par c hc
  rw [hp] at hd
  by_cases ha : entry r par a y = a
  · -- a child above `y` exists, so the entry is a child
    exfalso
    have hex : ∃ c, c ≠ r ∧ par c = a ∧ IsDesc par c y := ⟨c, hc, hp, h⟩
    have e : entry r par a y = hex.choose := by
      unfold entry
      rw [dite_eq_left hex]
    obtain ⟨h1, h2, -⟩ := hex.choose_spec
    have h3 := ht.dep_par _ h1
    rw [h2, ← e, ha] at h3
    omega
  · obtain ⟨h1, h2, h3⟩ := entry_spec ha
    have hd' := ht.dep_par _ h1
    rw [h2] at hd'
    by_contra hne
    rcases h3.total h with h4 | h4
    · have := ht.dep_lt_of_isDesc h4 (Ne.symm hne)
      omega
    · have := ht.dep_lt_of_isDesc h4 hne
      omega

/-- A member of a family is its own entry. -/
theorem entry_of_mem (ht : RootedTree r par dep) {a x : Fin n} (hx : x ∈ fam r par a) : entry r par a x = x := by
  rcases mem_fam.1 hx with h | ⟨h1, h2⟩
  · rw [h]
    refine entry_of_not fun c hc hp hd => ht.not_isDesc_par hc ?_
    rw [hp]
    exact hd
  · exact entry_of_child ht h1 h2 (Rqc.isDesc_refl x)

/-- All members of one family have the same entry in every other family. -/
theorem entry_fam (ht : RootedTree r par dep) {a u x : Fin n} (hx : x ∈ fam r par u) (ha : a ≠ u) :
    entry r par a x = entry r par a u := by
  rcases mem_fam.1 hx with h | ⟨-, h⟩
  · rw [h]
  by_cases hex : ∃ d, d ≠ r ∧ par d = a ∧ IsDesc par d u
  · obtain ⟨d, h1, h2, h3⟩ := hex
    have h4 : IsDesc par d x := Rqc.isDesc_iff.2 (Or.inr (by rw [h]; exact h3))
    exact (entry_of_child ht h1 h2 h4).trans (entry_of_child ht h1 h2 h3).symm
  · have h1 : ∀ d, d ≠ r → par d = a → ¬ IsDesc par d u := fun d h1 h2 h3 => hex ⟨d, h1, h2, h3⟩
    have h2 : ∀ d, d ≠ r → par d = a → ¬ IsDesc par d x := fun d h3 h4 h5 => by
      rcases Rqc.isDesc_iff.1 h5 with h6 | h6
      · rw [← h6, h] at h4
        exact ha h4.symm
      · rw [h] at h6
        exact h1 d h3 h4 h6
    exact (entry_of_not h2).trans (entry_of_not h1).symm

/-- A proper ancestor of `o` is not the entry of its own family. -/
theorem entry_ne (ht : RootedTree r par dep) {o x : Fin n} (hx : x ≠ o) (hd : IsDesc par x o) :
    entry r par x o ≠ x := by
  rcases ht.isDesc_cases hd with h | ⟨c, hc, hco⟩
  · exact absurd h.symm hx
  · obtain ⟨h1, h2⟩ := Rqc.mem_treeChildren.1 hc
    rw [entry_of_child ht h1 h2 hco]
    intro h
    have h3 := ht.dep_par c h1
    rw [h2, h] at h3
    omega

/-- No site other than `o` is the entry of both of its families. -/
theorem eq_of_entry_both (ht : RootedTree r par dep) {o x : Fin n} (hx : x ≠ r) (h1 : entry r par x o = x)
    (h2 : entry r par (par x) o = x) : x = o := by
  by_contra hne
  have h3 : entry r par (par x) o ≠ par x := by
    rw [h2]
    intro h
    have h4 := ht.dep_par x hx
    rw [← h] at h4
    omega
  have h5 := (entry_spec h3).2.2
  rw [h2] at h5
  exact entry_ne ht hne h5 h1

/-- Every site except `o` is a member of a family that it is not the entry of. -/
theorem exists_fam (ht : RootedTree r par dep) {o x : Fin n} (hx : x ≠ o) :
    ∃ u, x ∈ fam r par u ∧ x ≠ entry r par u o := by
  by_cases h : entry r par x o = x
  · have hr : x ≠ r := fun hr => entry_ne ht hx (by rw [hr]; exact ht.isDesc_root o) h
    exact ⟨par x, mem_fam.2 (Or.inr ⟨hr, rfl⟩), fun h2 => hx (eq_of_entry_both ht hr h h2.symm)⟩
  · exact ⟨x, mem_fam.2 (Or.inl rfl), Ne.symm h⟩

/-- A site other than `o` is the entry of at most one family. -/
theorem fam_unique (ht : RootedTree r par dep) {o u v x : Fin n} (hu : entry r par u o = x)
    (hv : entry r par v o = x) (hx : x ≠ o) : u = v := by
  have h1 := entry_mem (r := r) (par := par) u o
  have h2 := entry_mem (r := r) (par := par) v o
  rw [hu] at h1
  rw [hv] at h2
  rcases mem_fam.1 h1 with h1 | ⟨a1, b1⟩ <;> rcases mem_fam.1 h2 with h2 | ⟨a2, b2⟩
  · exact h1.symm.trans h2
  · rw [← h1] at hu
    rw [← b2] at hv
    exact absurd (eq_of_entry_both ht a2 hu hv) hx
  · rw [← h2] at hv
    rw [← b1] at hu
    exact absurd (eq_of_entry_both ht a1 hv hu) hx
  · exact b1.symm.trans b2

/-! ## Weights -/

/-- The weight of `x` seen from `o`: a factor `1/(2 c)` for every family, with `c` children, that separates `o` from
`x`. -/
def famWt (r : Fin n) (par : Fin n → Fin n) (o x : Fin n) : ℝ :=
  ∏ a, if entry r par a o = entry r par a x then 1 else 1 / (2 * ((daryChildren r par a).card : ℝ))

theorem famWt_self (o : Fin n) : famWt r par o o = 1 := by
  unfold famWt
  exact prod_eq_one fun a _ => ite_eq_left rfl

theorem famWt_nonneg (o x : Fin n) : 0 ≤ famWt r par o x := by
  unfold famWt
  exact prod_nonneg fun a _ => by split_ifs <;> positivity

/-- The factor of one family split off; the other factors are the same for all of its members. -/
theorem famWt_eq (ht : RootedTree r par dep) (o : Fin n) {u x : Fin n} (hx : x ∈ fam r par u) :
    famWt r par o x = (if entry r par u o = x then 1 else 1 / (2 * ((daryChildren r par u).card : ℝ))) *
      ∏ a ∈ univ.erase u,
        if entry r par a o = entry r par a u then (1 : ℝ) else 1 / (2 * ((daryChildren r par a).card : ℝ)) := by
  unfold famWt
  rw [← mul_prod_erase univ _ (mem_univ u), entry_of_mem ht hx]
  congr 1
  refine prod_congr rfl fun a ha => ?_
  rw [entry_fam ht hx (mem_erase.1 ha).1]

theorem famWt_of_ne (ht : RootedTree r par dep) (o : Fin n) {u x : Fin n} (hx : x ∈ fam r par u)
    (hne : x ≠ entry r par u o) :
    famWt r par o x = 1 / (2 * ((daryChildren r par u).card : ℝ)) * famWt r par o (entry r par u o) := by
  have h1 := famWt_eq ht o hx
  have h2 := famWt_eq ht o (entry_mem (r := r) (par := par) u o)
  rw [ite_eq_right (Ne.symm hne)] at h1
  rw [ite_eq_left (rfl : entry r par u o = entry r par u o), one_mul] at h2
  rw [h1, h2]

/-- The members of a family other than the entry have together at most half of the weight of the entry. -/
theorem sum_fam_le (ht : RootedTree r par dep) (o u : Fin n) :
    ∑ x ∈ (fam r par u).erase (entry r par u o), famWt r par o x ≤ famWt r par o (entry r par u o) / 2 := by
  have h0 := famWt_nonneg (r := r) (par := par) o (entry r par u o)
  have e : ∀ x ∈ (fam r par u).erase (entry r par u o), famWt r par o x =
      1 / (2 * ((daryChildren r par u).card : ℝ)) * famWt r par o (entry r par u o) := fun x hx =>
    famWt_of_ne ht o (mem_erase.1 hx).2 (mem_erase.1 hx).1
  rw [sum_congr rfl e, sum_const, card_erase_of_mem (entry_mem u o), card_fam ht, Nat.add_sub_cancel, nsmul_eq_mul]
  by_cases h : ((daryChildren r par u).card : ℝ) = 0
  · rw [h, zero_mul]
    linarith
  · have h1 : ((daryChildren r par u).card : ℝ) * (1 / (2 * ((daryChildren r par u).card : ℝ))) = 1 / 2 := by
      field_simp
    rw [← mul_assoc, h1]
    linarith

/-- **Weight of a set without the centre.** It is at most twice the weight of the members that are reached through a
family whose entry is not in the set. -/
theorem sum_le_two_mul (ht : RootedTree r par dep) (o : Fin n) {I : Finset (Fin n)} (hI : o ∉ I) :
    ∑ x ∈ I, famWt r par o x ≤ 2 * ∑ u ∈ univ.filter (fun u => entry r par u o ∉ I),
      ∑ x ∈ (fam r par u).erase (entry r par u o) ∩ I, famWt r par o x := by
  have h0 := fun x => famWt_nonneg (r := r) (par := par) o x
  have hex : ∀ x, x ≠ o → ∃ u, x ∈ fam r par u ∧ x ≠ entry r par u o := fun x hx => exists_fam ht hx
  have : Nonempty (Fin n) := ⟨o⟩
  choose! f hf using hex
  have h1 : ∑ x ∈ I, famWt r par o x ≤ ∑ u, ∑ x ∈ (fam r par u).erase (entry r par u o) ∩ I, famWt r par o x := by
    refine (sum_fiberwise I f (famWt r par o)).symm.le.trans (sum_le_sum fun u _ => ?_)
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h0 x
    obtain ⟨hxI, hxu⟩ := mem_filter.1 hx
    have h := hf x fun h => hI (h ▸ hxI)
    rw [hxu] at h
    exact mem_inter.2 ⟨mem_erase.2 ⟨h.2, h.1⟩, hxI⟩
  rw [← sum_filter_add_sum_filter_not univ (fun u => entry r par u o ∉ I)] at h1
  have h2 : ∑ u ∈ univ.filter (fun u => ¬ entry r par u o ∉ I),
      ∑ x ∈ (fam r par u).erase (entry r par u o) ∩ I, famWt r par o x ≤ (∑ x ∈ I, famWt r par o x) / 2 := by
    have h3 : ∑ x ∈ (univ.filter fun u => ¬ entry r par u o ∉ I).image (fun u => entry r par u o), famWt r par o x =
        ∑ u ∈ univ.filter (fun u => ¬ entry r par u o ∉ I), famWt r par o (entry r par u o) :=
      sum_image fun u hu v _ h => by
        have hu' := not_not.1 (mem_filter.1 (mem_coe.1 hu)).2
        have h' : entry r par u o = entry r par v o := h
        exact fam_unique ht h' rfl fun ho => hI (by rw [← ho, ← h']; exact hu')
    calc _ ≤ ∑ u ∈ univ.filter (fun u => ¬ entry r par u o ∉ I), famWt r par o (entry r par u o) / 2 :=
          sum_le_sum fun u _ =>
            (sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => h0 x).trans (sum_fam_le ht o u)
      _ = (∑ u ∈ univ.filter (fun u => ¬ entry r par u o ∉ I), famWt r par o (entry r par u o)) / 2 :=
          (sum_div _ _ _).symm
      _ ≤ (∑ x ∈ I, famWt r par o x) / 2 := by
          rw [← h3]
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h0 x
          obtain ⟨u, hu, hux⟩ := mem_image.1 hx
          rw [← hux]
          exact not_not.1 (mem_filter.1 hu).2
  linarith

/-- The total weight is at most `3`. -/
theorem sum_famWt_le (ht : RootedTree r par dep) (o : Fin n) : ∑ x, famWt r par o x ≤ 3 := by
  have h1 := sum_le_two_mul ht o (notMem_erase o univ)
  have hent : ∀ u ∈ univ.filter (fun u => entry r par u o ∉ univ.erase o), entry r par u o = o := fun u hu => by
    by_contra h
    exact (mem_filter.1 hu).2 (mem_erase.2 ⟨h, mem_univ _⟩)
  have h2 : ∀ u ∈ univ.filter (fun u => entry r par u o ∉ univ.erase o),
      ∑ x ∈ (fam r par u).erase (entry r par u o) ∩ univ.erase o, famWt r par o x ≤ 1 / 2 := fun u hu => by
    have h3 := sum_fam_le ht o u
    rw [hent u hu, famWt_self] at h3
    rw [hent u hu]
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => famWt_nonneg o x).trans h3
  have h4 : univ.filter (fun u => entry r par u o ∉ univ.erase o) ⊆ {o, par o} := fun u hu => by
    have h5 := entry_mem (r := r) (par := par) u o
    rw [hent u hu] at h5
    rw [mem_insert, mem_singleton]
    exact (mem_fam.1 h5).imp Eq.symm fun h => h.2.symm
  have h6 : ((univ.filter fun u => entry r par u o ∉ univ.erase o).card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card h4).trans card_le_two
  have h7 := sum_le_card_nsmul _ _ _ h2
  rw [nsmul_eq_mul] at h7
  have h8 := add_sum_erase univ (famWt r par o) (mem_univ o)
  rw [famWt_self] at h8
  linarith

/-- Two members of a family that has a child differ in weight by at most the factor `2Δ`. -/
theorem famWt_step (ht : RootedTree r par dep) (o : Fin n) {Δ : ℕ} (hdeg : ∀ u, (daryChildren r par u).card ≤ Δ)
    {z x y : Fin n} (hz : z ≠ r) (hx : x ∈ fam r par (par z)) (hy : y ∈ fam r par (par z)) :
    1 / (2 * (Δ : ℝ)) * famWt r par o y ≤ famWt r par o x := by
  have hc1 : (1 : ℝ) ≤ (daryChildren r par (par z)).card := by
    exact_mod_cast card_pos.2 ⟨z, mem_daryChildren.2 ⟨hz, rfl⟩⟩
  have hc2 : ((daryChildren r par (par z)).card : ℝ) ≤ Δ := by exact_mod_cast hdeg (par z)
  have h1 : 1 / (2 * (Δ : ℝ)) ≤ 1 / (2 * ((daryChildren r par (par z)).card : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (2 * ((daryChildren r par (par z)).card : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [famWt_eq ht o hx, famWt_eq ht o hy, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun a _ => by split_ifs <;> positivity)
  refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
  · split_ifs
    exacts [le_rfl, h2]
  · split_ifs
    exacts [h1.trans h2, h1]

theorem famWt_ge (ht : RootedTree r par dep) (o : Fin n) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ u, (daryChildren r par u).card ≤ Δ) (x : Fin n) :
    (1 / (2 * (Δ : ℝ))) ^ (dep x + dep o) ≤ famWt r par o x := by
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h0 : 0 ≤ 1 / (2 * (Δ : ℝ)) := by positivity
  have h1 : 1 / (2 * (Δ : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have key : ∀ (d : ℕ) (z : Fin n), dep z = d →
      (1 / (2 * (Δ : ℝ))) ^ d * famWt r par o r ≤ famWt r par o z ∧
        (1 / (2 * (Δ : ℝ))) ^ d * famWt r par o z ≤ famWt r par o r := by
    intro d
    induction d with
    | zero =>
      intro z hz
      have h : z = r := by
        by_contra h
        have := ht.dep_par z h
        omega
      rw [h, pow_zero, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      intro z hz
      by_cases h : z = r
      · rw [h]
        have h2 := mul_le_of_le_one_left (famWt_nonneg (r := r) (par := par) o r)
          (pow_le_one₀ h0 h1 : (1 / (2 * (Δ : ℝ))) ^ (d + 1) ≤ 1)
        exact ⟨h2, h2⟩
      · obtain ⟨a, b⟩ := ih (par z) (by have := ht.dep_par z h; omega)
        have hz1 : z ∈ fam r par (par z) := mem_fam.2 (Or.inr ⟨h, rfl⟩)
        have hz2 : par z ∈ fam r par (par z) := mem_fam.2 (Or.inl rfl)
        constructor
        · calc (1 / (2 * (Δ : ℝ))) ^ (d + 1) * famWt r par o r
              = 1 / (2 * (Δ : ℝ)) * ((1 / (2 * (Δ : ℝ))) ^ d * famWt r par o r) := by rw [pow_succ', mul_assoc]
            _ ≤ 1 / (2 * (Δ : ℝ)) * famWt r par o (par z) := mul_le_mul_of_nonneg_left a h0
            _ ≤ famWt r par o z := famWt_step ht o hdeg h hz1 hz2
        · calc (1 / (2 * (Δ : ℝ))) ^ (d + 1) * famWt r par o z
              = (1 / (2 * (Δ : ℝ))) ^ d * (1 / (2 * (Δ : ℝ)) * famWt r par o z) := by rw [pow_succ, mul_assoc]
            _ ≤ (1 / (2 * (Δ : ℝ))) ^ d * famWt r par o (par z) :=
                mul_le_mul_of_nonneg_left (famWt_step ht o hdeg h hz2 hz1) (pow_nonneg h0 d)
            _ ≤ famWt r par o r := b
  have h2 := (key _ o rfl).2
  rw [famWt_self, mul_one] at h2
  calc (1 / (2 * (Δ : ℝ))) ^ (dep x + dep o)
      = (1 / (2 * (Δ : ℝ))) ^ dep x * (1 / (2 * (Δ : ℝ))) ^ dep o := pow_add _ _ _
    _ ≤ (1 / (2 * (Δ : ℝ))) ^ dep x * famWt r par o r := mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 _)
    _ ≤ famWt r par o x := (key _ x rfl).1

end StrongKDesign.Families

end
