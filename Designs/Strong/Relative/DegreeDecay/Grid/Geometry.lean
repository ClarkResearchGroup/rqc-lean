import Designs.Strong.Relative.DegreeDecay.Grid.Regions

/-!
# Lines and flats of a grid

The sites are identified with the points of the grid `[L]^D` by an equivalence `E`. The line of a site in direction `m`
consists of the sites that differ from it only in coordinate `m`. The `m`-flat of a site consists of those that differ
from it only in the coordinates `0, …, m - 1`. So the `0`-flats are the sites, the `1`-flats are the lines in direction
`0`, and the only `D`-flat is the whole grid.

`linesP m` and `flatsP m` are the products of the projections `rowP` of all lines in direction `m` and of all `m`-flats.

## Main results

* **`norm_linesP_mul_flatsP_sub_le`**: `linesP m * flatsP m` is within `n · 5 L t² (9/10)^L` of `flatsP (m + 1)`, for
  `1 ≤ m < D`. In every `(m + 1)`-flat this is `norm_rowP_rows_columns_le`: the rows are its lines in direction `m`, the
  columns its `m`-flats;
* `flatsP_one`, `flatsP_top`: the products for `m = 1` and `m = D`;
* `line_edge`, `flat_edge`: an edge in direction `m` lies inside or outside each line in direction `m` and each
  `(m + 1)`-flat.
-/

open Matrix

noncomputable section

namespace StrongKDesign.GridDecay

open Rqc Rqc.Weingarten

variable {n D L : ℕ} (E : Fin n ≃ (Fin D → Fin L))

/-! ## Lines and flats -/

/-- The sites that differ from `x` at most in coordinate `m`. -/
def line (m : Fin D) (x : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => ∀ i, i ≠ m → E k i = E x i

/-- The sites that differ from `x` at most in the coordinates `0, …, m - 1`. -/
def flat (m : ℕ) (x : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => ∀ i : Fin D, m ≤ i.1 → E k i = E x i

variable {E}

theorem mem_line {m : Fin D} {x k : Fin n} : k ∈ line E m x ↔ ∀ i, i ≠ m → E k i = E x i := by
  rw [line, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ k)

theorem mem_flat {m : ℕ} {x k : Fin n} : k ∈ flat E m x ↔ ∀ i : Fin D, m ≤ i.1 → E k i = E x i := by
  rw [flat, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ k)

theorem line_eq_of_mem {m : Fin D} {x k : Fin n} (h : k ∈ line E m x) : line E m k = line E m x := by
  ext l
  rw [mem_line] at h
  rw [mem_line, mem_line]
  exact forall₂_congr fun i hi => by rw [h i hi]

theorem flat_eq_of_mem {m : ℕ} {x k : Fin n} (h : k ∈ flat E m x) : flat E m k = flat E m x := by
  ext l
  rw [mem_flat] at h
  rw [mem_flat, mem_flat]
  exact forall₂_congr fun i hi => by rw [h i hi]

variable (E)

/-- The list of all lines in direction `m`. -/
def linesOf (m : Fin D) : List (Finset (Fin n)) := (Finset.univ.image (line E m)).toList

/-- The list of all `m`-flats. -/
def flatsOf (m : ℕ) : List (Finset (Fin n)) := (Finset.univ.image (flat E m)).toList

variable {E}

theorem mem_linesOf {m : Fin D} {B : Finset (Fin n)} : B ∈ linesOf E m ↔ ∃ x, line E m x = B := by
  rw [linesOf, Finset.mem_toList, Finset.mem_image]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, Finset.mem_univ x, h⟩⟩

theorem mem_flatsOf {m : ℕ} {B : Finset (Fin n)} : B ∈ flatsOf E m ↔ ∃ x, flat E m x = B := by
  rw [flatsOf, Finset.mem_toList, Finset.mem_image]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, Finset.mem_univ x, h⟩⟩

theorem linesOf_eq_or_disjoint {m : Fin D} {B B' : Finset (Fin n)} (hB : B ∈ linesOf E m) (hB' : B' ∈ linesOf E m) :
    B = B' ∨ Disjoint B B' := by
  obtain ⟨x, rfl⟩ := mem_linesOf.1 hB
  obtain ⟨y, rfl⟩ := mem_linesOf.1 hB'
  by_cases h : ∃ k, k ∈ line E m x ∧ k ∈ line E m y
  · obtain ⟨k, h1, h2⟩ := h
    exact Or.inl ((line_eq_of_mem h1).symm.trans (line_eq_of_mem h2))
  · exact Or.inr (Finset.disjoint_left.2 fun k h1 h2 => h ⟨k, h1, h2⟩)

theorem flatsOf_eq_or_disjoint {m : ℕ} {B B' : Finset (Fin n)} (hB : B ∈ flatsOf E m) (hB' : B' ∈ flatsOf E m) :
    B = B' ∨ Disjoint B B' := by
  obtain ⟨x, rfl⟩ := mem_flatsOf.1 hB
  obtain ⟨y, rfl⟩ := mem_flatsOf.1 hB'
  by_cases h : ∃ k, k ∈ flat E m x ∧ k ∈ flat E m y
  · obtain ⟨k, h1, h2⟩ := h
    exact Or.inl ((flat_eq_of_mem h1).symm.trans (flat_eq_of_mem h2))
  · exact Or.inr (Finset.disjoint_left.2 fun k h1 h2 => h ⟨k, h1, h2⟩)

/-- Two sites that differ only in coordinate `m` are both in a line in direction `m`, or both outside it. -/
theorem line_edge {m : Fin D} {B : Finset (Fin n)} (hB : B ∈ linesOf E m) {k l : Fin n}
    (h : ∀ i, i ≠ m → E k i = E l i) : (k ∈ B ∧ l ∈ B) ∨ (k ∉ B ∧ l ∉ B) := by
  obtain ⟨x, rfl⟩ := mem_linesOf.1 hB
  have h1 : k ∈ line E m x ↔ l ∈ line E m x := by
    rw [mem_line, mem_line]
    exact forall₂_congr fun i hi => by rw [h i hi]
  by_cases hk : k ∈ line E m x
  · exact Or.inl ⟨hk, h1.1 hk⟩
  · exact Or.inr ⟨hk, fun hl => hk (h1.2 hl)⟩

/-- Two sites that differ only in coordinate `m` are both in an `(m + 1)`-flat, or both outside it. -/
theorem flat_edge {m : Fin D} {B : Finset (Fin n)} (hB : B ∈ flatsOf E (m.1 + 1)) {k l : Fin n}
    (h : ∀ i, i ≠ m → E k i = E l i) : (k ∈ B ∧ l ∈ B) ∨ (k ∉ B ∧ l ∉ B) := by
  obtain ⟨x, rfl⟩ := mem_flatsOf.1 hB
  have h1 : k ∈ flat E (m.1 + 1) x ↔ l ∈ flat E (m.1 + 1) x := by
    rw [mem_flat, mem_flat]
    refine forall₂_congr fun i hi => ?_
    rw [h i fun h' => by rw [h'] at hi; omega]
  by_cases hk : k ∈ flat E (m.1 + 1) x
  · exact Or.inl ⟨hk, h1.1 hk⟩
  · exact Or.inr ⟨hk, fun hl => hk (h1.2 hl)⟩

/-! ## Coordinates in a flat -/

variable (E)

/-- The site of the `(m + 1)`-flat of `x` whose first `m` coordinates are the digits of `a` and whose coordinate `m`
is `b`. -/
def pt (m : Fin D) (x : Fin n) (a : Fin (L ^ m.1)) (b : Fin L) : Fin n :=
  E.symm fun i => if h : i.1 < m.1 then finFunctionFinEquiv.symm a ⟨i.1, h⟩ else if i = m then b else E x i

/-- One site in each `(m + 1)`-flat: the one whose coordinates `0, …, m` vanish. -/
def reps (m : Fin D) : List (Fin n) :=
  (Finset.univ.filter fun x => ∀ i : Fin D, i.1 ≤ m.1 → (E x i).1 = 0).toList

variable {E} {m : Fin D} {x : Fin n} {a : Fin (L ^ m.1)} {b : Fin L}

theorem mem_reps : x ∈ reps E m ↔ ∀ i : Fin D, i.1 ≤ m.1 → (E x i).1 = 0 := by
  rw [reps, Finset.mem_toList, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

theorem pt_lt {i : Fin D} (h : i.1 < m.1) : E (pt E m x a b) i = finFunctionFinEquiv.symm a ⟨i.1, h⟩ := by
  rw [pt, Equiv.apply_symm_apply, dite_eq_left h]

theorem pt_self : E (pt E m x a b) m = b := by
  rw [pt, Equiv.apply_symm_apply, dite_eq_right (lt_irrefl _), ite_eq_left rfl]

theorem pt_gt {i : Fin D} (h : m.1 < i.1) : E (pt E m x a b) i = E x i := by
  rw [pt, Equiv.apply_symm_apply, dite_eq_right (by omega), ite_eq_right fun h' => by rw [h'] at h; omega]

theorem pt_inj {x' : Fin n} {a' : Fin (L ^ m.1)} {b' : Fin L} (hx : x ∈ reps E m) (hx' : x' ∈ reps E m)
    (h : pt E m x a b = pt E m x' a' b') : x = x' ∧ a = a' ∧ b = b' := by
  have hi : ∀ i, E (pt E m x a b) i = E (pt E m x' a' b') i := fun i => by rw [h]
  refine ⟨E.injective (funext fun i => ?_), finFunctionFinEquiv.symm.injective (funext fun i => ?_), ?_⟩
  · rcases Nat.lt_or_ge m.1 i.1 with h1 | h1
    · rw [← pt_gt (E := E) (x := x) (a := a) (b := b) h1, hi, pt_gt h1]
    · exact Fin.ext ((mem_reps.1 hx i h1).trans (mem_reps.1 hx' i h1).symm)
  · have h1 := hi ⟨i.1, i.2.trans m.2⟩
    rwa [pt_lt (i := ⟨i.1, i.2.trans m.2⟩) i.2, pt_lt (i := ⟨i.1, i.2.trans m.2⟩) i.2] at h1
  · have h1 := hi m
    rwa [pt_self, pt_self] at h1

theorem exists_pt (m : Fin D) (z : Fin n) : ∃ x ∈ reps E m, ∃ a b, pt E m x a b = z := by
  have hL : 0 < L := (E z m).pos
  let x := E.symm fun i => if i.1 ≤ m.1 then ⟨0, hL⟩ else E z i
  have hx : ∀ i : Fin D, E x i = if i.1 ≤ m.1 then ⟨0, hL⟩ else E z i := fun i => by rw [Equiv.apply_symm_apply]
  refine ⟨x, mem_reps.2 fun i hi => by rw [hx, ite_eq_left hi],
    finFunctionFinEquiv fun i : Fin m.1 => E z ⟨i.1, i.2.trans m.2⟩, E z m, E.injective (funext fun i => ?_)⟩
  rcases lt_trichotomy i.1 m.1 with h | h | h
  · rw [pt_lt h, Equiv.symm_apply_apply]
  · obtain rfl : i = m := Fin.ext h
    rw [pt_self]
  · rw [pt_gt h, hx, ite_eq_right (by omega)]

/-- The row of `pt E m x a b` is its line in direction `m`. -/
theorem row_eq (b : Fin L) : (Finset.univ.biUnion fun b' => {pt E m x a b'}) = line E m (pt E m x a b) := by
  have h : ∀ (b' : Fin L) (i : Fin D), i ≠ m → E (pt E m x a b') i = E (pt E m x a b) i := fun b' i hi => by
    rcases Nat.lt_or_ge i.1 m.1 with h1 | h1
    · rw [pt_lt h1, pt_lt h1]
    · have h2 : m.1 < i.1 := lt_of_le_of_ne h1 fun h3 => hi (Fin.ext h3.symm)
      rw [pt_gt h2, pt_gt h2]
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton, mem_line]
  constructor
  · rintro ⟨b', rfl⟩
    exact h b'
  · refine fun hk => ⟨E k m, E.injective (funext fun i => ?_)⟩
    by_cases hi : i = m
    · rw [hi, pt_self]
    · exact (hk i hi).trans (h _ i hi).symm

/-- The column of `pt E m x a b` is its `m`-flat. -/
theorem col_eq (a : Fin (L ^ m.1)) : (Finset.univ.biUnion fun a' => {pt E m x a' b}) = flat E m.1 (pt E m x a b) := by
  have h : ∀ (a' : Fin (L ^ m.1)) (i : Fin D), m.1 ≤ i.1 → E (pt E m x a' b) i = E (pt E m x a b) i := fun a' i hi => by
    rcases hi.eq_or_lt with h1 | h1
    · obtain rfl : i = m := Fin.ext h1.symm
      rw [pt_self, pt_self]
    · rw [pt_gt h1, pt_gt h1]
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton, mem_flat]
  constructor
  · rintro ⟨a', rfl⟩
    exact h a'
  · refine fun hk => ⟨finFunctionFinEquiv fun i : Fin m.1 => E k ⟨i.1, i.2.trans m.2⟩, E.injective (funext fun i => ?_)⟩
    rcases Nat.lt_or_ge i.1 m.1 with h1 | h1
    · rw [pt_lt h1, Equiv.symm_apply_apply]
    · exact (hk i h1).trans (h _ i h1).symm

/-- The rows together are the `(m + 1)`-flat of `pt E m x a b`. -/
theorem all_eq (a : Fin (L ^ m.1)) (b : Fin L) :
    (Finset.univ.biUnion fun a' => Finset.univ.biUnion fun b' => {pt E m x a' b'}) =
      flat E (m.1 + 1) (pt E m x a b) := by
  have h : ∀ (a' : Fin (L ^ m.1)) (b' : Fin L) (i : Fin D), m.1 + 1 ≤ i.1 →
      E (pt E m x a' b') i = E (pt E m x a b) i := fun a' b' i hi => by
    rw [pt_gt (by omega), pt_gt (by omega)]
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton, mem_flat]
  constructor
  · rintro ⟨a', b', rfl⟩
    exact h a' b'
  · refine fun hk => ⟨finFunctionFinEquiv fun i : Fin m.1 => E k ⟨i.1, i.2.trans m.2⟩, E k m,
      E.injective (funext fun i => ?_)⟩
    rcases lt_trichotomy i.1 m.1 with h1 | h1 | h1
    · rw [pt_lt h1, Equiv.symm_apply_apply]
    · obtain rfl : i = m := Fin.ext h1
      rw [pt_self]
    · exact (hk i h1).trans (h _ _ i h1).symm

/-! ## The products of the projections -/

section Products

variable (E) {t : ℕ} (q : ℕ) (r : Fin t)

/-- The product of the projections of all lines in direction `m`. -/
def linesP (m : Fin D) : HSOp (Fin t → Reg n q) := ((linesOf E m).map (rowP q r)).prod

/-- The product of the projections of all `m`-flats. -/
def flatsP (m : ℕ) : HSOp (Fin t → Reg n q) := ((flatsOf E m).map (rowP q r)).prod

theorem isIdempotentElem_rowP (B : Finset (Fin n)) : IsIdempotentElem (rowP q r B) :=
  (isHSProjection_rowProj (splitReg B q) r).isStarProjection_hsCLM.isIdempotentElem

theorem commute_rowP_of_eq_or_disjoint {B B' : Finset (Fin n)} (h : B = B' ∨ Disjoint B B') :
    Commute (rowP q r B) (rowP q r B') := by
  rcases h with rfl | h
  · exact Commute.refl _
  · exact commute_rowP q r h

theorem norm_prod_map_rowP_le (l : List (Finset (Fin n))) : ‖(l.map (rowP q r)).prod‖ ≤ 1 := by
  induction l with
  | nil => exact norm_one_hsOp_le
  | cons B l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (norm_rowP_le q r B) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- **Lines and flats.** For `1 ≤ m < D` the product of the projections of all lines in direction `m` and of all `m`-flats
is within `n · 5 L t² (9/10)^L` of the product of the projections of all `(m + 1)`-flats. -/
theorem norm_linesP_mul_flatsP_sub_le (hq : 2 ≤ q) (hL : 1 ≤ L) (ht : 5 * (t : ℝ) ≤ (6 / 5) ^ L)
    (hsmall : (L : ℝ) * (t * (9 / 10) ^ L) ≤ 1) {m : Fin D} (hm : 1 ≤ m.1) :
    ‖linesP E q r m * flatsP E q r m.1 - flatsP E q r (m.1 + 1)‖ ≤ n * (5 * (L * t ^ 2 * (9 / 10) ^ L)) := by
  let row : Fin n → Fin (L ^ m.1) → Finset (Fin n) := fun x a => Finset.univ.biUnion fun b => {pt E m x a b}
  let col : Fin n → Fin L → Finset (Fin n) := fun x b => Finset.univ.biUnion fun a => {pt E m x a b}
  let all : Fin n → Finset (Fin n) := fun x => Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => {pt E m x a b}
  have a₀ : Fin (L ^ m.1) := ⟨0, pow_pos hL _⟩
  have b₀ : Fin L := ⟨0, hL⟩
  have hmrow : ∀ {x a k}, k ∈ row x a → ∃ b, k = pt E m x a b := fun {x a k} hk => by
    simpa only [row, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] using hk
  have hmcol : ∀ {x b k}, k ∈ col x b → ∃ a, k = pt E m x a b := fun {x b k} hk => by
    simpa only [col, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] using hk
  -- the three products as products over the representatives
  have hof : ∀ {M : ℕ} (B : Fin M → Finset (Fin n)),
      finProd (fun i => rowP q r (B i)) = ((List.ofFn B).map (rowP q r)).prod := fun B => by
    rw [List.map_ofFn]
    rfl
  have h1 : linesP E q r m = ((reps E m).map fun x => finProd fun a => rowP q r (row x a)).prod := by
    simp only [hof]
    rw [← list_prod_map_flatMap (rowP q r) (fun x => List.ofFn (row x)), linesP]
    refine list_prod_eq_of_mem_iff (fun B _ => isIdempotentElem_rowP q r B)
      (fun B hB B' hB' => commute_rowP_of_eq_or_disjoint q r (linesOf_eq_or_disjoint hB hB')) fun B => ?_
    rw [mem_linesOf, List.mem_flatMap]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, a, b, rfl⟩ := exists_pt (E := E) m z
      exact ⟨x, hx, List.mem_ofFn.2 ⟨a, row_eq b⟩⟩
    · rintro ⟨x, -, hB⟩
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hB
      exact ⟨pt E m x a b₀, (row_eq b₀).symm⟩
  have h2 : flatsP E q r m.1 = ((reps E m).map fun x => finProd fun b => rowP q r (col x b)).prod := by
    simp only [hof]
    rw [← list_prod_map_flatMap (rowP q r) (fun x => List.ofFn (col x)), flatsP]
    refine list_prod_eq_of_mem_iff (fun B _ => isIdempotentElem_rowP q r B)
      (fun B hB B' hB' => commute_rowP_of_eq_or_disjoint q r (flatsOf_eq_or_disjoint hB hB')) fun B => ?_
    rw [mem_flatsOf, List.mem_flatMap]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, a, b, rfl⟩ := exists_pt (E := E) m z
      exact ⟨x, hx, List.mem_ofFn.2 ⟨b, col_eq a⟩⟩
    · rintro ⟨x, -, hB⟩
      obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hB
      exact ⟨pt E m x a₀ b, (col_eq a₀).symm⟩
  have h3 : flatsP E q r (m.1 + 1) = ((reps E m).map fun x => rowP q r (all x)).prod := by
    have e : (reps E m).map (fun x => rowP q r (all x)) = ((reps E m).map all).map (rowP q r) := by
      rw [List.map_map]
      rfl
    rw [e, flatsP]
    refine list_prod_eq_of_mem_iff (fun B _ => isIdempotentElem_rowP q r B)
      (fun B hB B' hB' => commute_rowP_of_eq_or_disjoint q r (flatsOf_eq_or_disjoint hB hB')) fun B => ?_
    rw [mem_flatsOf, List.mem_map]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, a, b, rfl⟩ := exists_pt (E := E) m z
      exact ⟨x, hx, all_eq a b⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨pt E m x a₀ b₀, (all_eq a₀ b₀).symm⟩
  rw [h1, h2, h3]
  have hnorm : ∀ {M : ℕ} (B : Fin M → Finset (Fin n)), ‖finProd fun i => rowP q r (B i)‖ ≤ 1 := fun B =>
    norm_finProd_le_one norm_one_hsOp_le fun i => norm_rowP_le q r (B i)
  refine (norm_list_prod_sub_le norm_one_hsOp_le (Finset.nodup_toList _) (fun x _ => hnorm (row x))
    (fun x _ => hnorm (col x)) (fun x _ => norm_rowP_le q r (all x)) (fun x hx x' hx' hne => ?_)
    (η := 5 * (L * t ^ 2 * (9 / 10) ^ L)) fun x hx => ?_).trans ?_
  · refine commute_finProd fun a => (commute_finProd fun b => commute_rowP q r ?_).symm
    refine Finset.disjoint_left.2 fun k hk hk' => ?_
    obtain ⟨b', rfl⟩ := hmrow hk
    obtain ⟨a', h⟩ := hmcol hk'
    exact hne (pt_inj hx' hx h).1.symm
  · exact norm_rowP_rows_columns_le q r hq (pt E m x) (fun a a' b b' h => (pt_inj hx hx h).2) hL
      (Nat.le_self_pow (by omega) L) ht hsmall
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : (reps E m).length ≤ n := by
      rw [reps, Finset.length_toList]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    exact_mod_cast h4

/-- The `1`-flats are the lines in direction `0`. -/
theorem flatsP_one (hD : 0 < D) : flatsP E q r 1 = linesP E q r ⟨0, hD⟩ := by
  have h : flat E 1 = line E ⟨0, hD⟩ := by
    funext x
    ext k
    rw [mem_flat, mem_line]
    refine forall_congr' fun i => imp_congr ⟨fun h1 h2 => ?_, fun h1 => ?_⟩ Iff.rfl
    · rw [h2] at h1
      exact absurd h1 (by simp)
    · exact Nat.one_le_iff_ne_zero.2 fun h2 => h1 (Fin.ext h2)
  rw [flatsP, linesP, flatsOf, linesOf, h]

/-- The product for the only `D`-flat vanishes on traceless operators. -/
theorem flatsP_top_of_isTraceless [Nonempty (Fin n)] {X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ}
    (hX : IsTraceless X) : flatsP E q r D (vecE X) = 0 := by
  have h : flat E D = fun _ => Finset.univ := by
    funext x
    ext k
    rw [mem_flat]
    exact ⟨fun _ => Finset.mem_univ k, fun _ i hi => absurd i.2 (by omega)⟩
  rw [flatsP, flatsOf, h, Finset.image_const Finset.univ_nonempty, Finset.toList_singleton, List.map_singleton,
    List.prod_singleton, rowP_vecE, rowProj_univ_eq_zero r hX, map_zero]

end Products

end StrongKDesign.GridDecay

end
