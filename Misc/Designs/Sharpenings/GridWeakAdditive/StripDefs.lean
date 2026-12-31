import Misc.Designs.Sharpenings.GridWeakAdditive.FaceDefs

/-!
# The set process on a strip of two columns: definitions

The strip has the sites `Bool × (Fin D → ℤ)`: two columns, and the positions along the strip.

* `across`: the layer whose gates join the two columns. `along i p`: the layer of direction `i` and parity `p`, in each
  column. `strip l`: for each entry `(i, p)` of `l` the two layers of direction `i`, then the layer `across`.
* `val c θ l A`: the total weight of the outcomes of `strip l` from `A`, where nonempty outcomes count `θ`. So `val c 1`
  is the total weight and `val c 0` the weight of the empty set. `gap c l A` is the difference, the weight of the
  nonempty sets (`gap_eq`).
* `hval c θ i p l A`: the same for the layer `along i p` followed by `strip l`.
* `outcome g A S`: the set after the layer `g`, if the gates at `S` keep both ends.
* `lineOf i x`: the line of `x` in direction `i`. `lines i A`: the lines that meet `A`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (run ne cf step_eq mem_cf)
open Side (lineStep lineStep_lineStep lineStep_ne)

variable {D : ℕ}

/-- The sites of the strip: the column and the position along the strip. -/
abbrev Site (D : ℕ) : Type := Bool × (Fin D → ℤ)

/-- The partner in the other column. -/
def across (x : Site D) : Site D := (!x.1, x.2)

/-- The partner in the layer of direction `i` and parity `p`. -/
def along (i : Fin D) (p : Fin 2) (x : Site D) : Site D := (x.1, Function.update x.2 i (lineStep p (x.2 i)))

/-- Two layers for each entry of `l`, then the layer across the strip. -/
def strip (l : List (Fin D × Fin 2)) : List (Site D → Site D) :=
  (l.flatMap fun a => [along a.1 a.2, along a.1 (a.2 + 1)]) ++ [across]

/-- `1` for the empty set and `θ` for all other sets. -/
def emptyOr (θ : ℝ) (A : Finset (Site D)) : ℝ := if A = ∅ then 1 else θ

/-- The total weight after `strip l`, where nonempty sets count `θ`. -/
def val (c θ : ℝ) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) : ℝ := run c (strip l) (emptyOr θ) A

/-- The same after the layer `along i p` and `strip l`. -/
def hval (c θ : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) : ℝ :=
  run c (along i p :: strip l) (emptyOr θ) A

/-- The weight of the nonempty sets after `strip l`. -/
def gap (c : ℝ) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) : ℝ := val c 1 l A - val c 0 l A

/-- `A` contains both ends of each gate of the layer `g` that meets it. -/
def Closed (g : Site D → Site D) (A : Finset (Site D)) : Prop := ∀ x ∈ A, g x ∈ A

/-- The set after the layer `g`, if the gates at `S` keep both ends and the other gates in conflict lose both. -/
def outcome (g : Site D → Site D) (A S : Finset (Site D)) : Finset (Site D) := (A \ cf g A) ∪ S ∪ S.image g

/-- No block of `l` has the direction `i`. -/
def Fresh (i : Fin D) (l : List (Fin D × Fin 2)) : Prop := ∀ a ∈ l, a.1 ≠ i

/-- The line of `x` in direction `i`: the column and the other coordinates. -/
def lineOf (i : Fin D) (x : Site D) : Site D := (x.1, Function.update x.2 i 0)

/-- The lines in direction `i` that meet `A`. -/
def lines (i : Fin D) (A : Finset (Site D)) : Finset (Site D) := A.image (lineOf i)

/-! ## The layers -/

theorem across_across (x : Site D) : across (across x) = x := Prod.ext (Bool.not_not x.1) rfl

theorem across_ne (x : Site D) : across x ≠ x := fun h => by
  have h1 : (!x.1) = x.1 := congrArg Prod.fst h
  exact absurd h1 (by cases x.1 <;> decide)

theorem along_self (i : Fin D) (p : Fin 2) (x : Site D) : (along i p x).2 i = lineStep p (x.2 i) :=
  Function.update_self _ _ _

theorem along_of_ne {i j : Fin D} (p : Fin 2) (x : Site D) (h : j ≠ i) : (along i p x).2 j = x.2 j :=
  Function.update_of_ne h _ _

theorem along_along (i : Fin D) (p : Fin 2) (x : Site D) : along i p (along i p x) = x := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j = i
  · subst h
    rw [along_self, along_self, lineStep_lineStep]
  · rw [along_of_ne p _ h, along_of_ne p _ h]

theorem along_ne (i : Fin D) (p : Fin 2) (x : Site D) : along i p x ≠ x := fun h =>
  lineStep_ne p (x.2 i) (by rw [← along_self, h])

theorem along_across (i : Fin D) (p : Fin 2) (x : Site D) : along i p (across x) = across (along i p x) := rfl

theorem along_comm {i j : Fin D} (h : i ≠ j) (p p' : Fin 2) (x : Site D) :
    along i p (along j p' x) = along j p' (along i p x) := by
  refine Prod.ext rfl (funext fun k => ?_)
  by_cases hi : k = i
  · subst hi
    rw [along_self, along_of_ne p' _ h, along_of_ne p' _ h, along_self]
  · by_cases hj : k = j
    · subst hj
      rw [along_of_ne p _ hi, along_self, along_self, along_of_ne p _ hi]
    · rw [along_of_ne p _ hi, along_of_ne p' _ hj, along_of_ne p' _ hj, along_of_ne p _ hi]

theorem lineOf_along (i : Fin D) (p : Fin 2) (x : Site D) : lineOf i (along i p x) = lineOf i x :=
  Prod.ext rfl (Function.update_idem _ _ _)

/-- Two sites on one line with the same coordinate are equal. -/
theorem eq_of_lineOf {i : Fin D} {x y : Site D} (h : lineOf i x = lineOf i y) (h' : x.2 i = y.2 i) : x = y := by
  have h0 : (lineOf i x).1 = (lineOf i y).1 := by rw [h]
  refine Prod.ext h0 (funext fun j => ?_)
  by_cases hj : j = i
  · rw [hj, h']
  · have h1 : (lineOf i x).2 j = (lineOf i y).2 j := by rw [h]
    have h2 : ∀ z : Site D, (lineOf i z).2 j = z.2 j := fun z => Function.update_of_ne hj _ _
    rwa [h2, h2] at h1

/-- If the directions of the blocks are different, the first one does not occur again. -/
theorem fresh_of_nodup {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)}
    (h : (((i, p) :: l).map Prod.fst).Nodup) : Fresh i l ∧ (l.map Prod.fst).Nodup := by
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
  refine ⟨fun a ha e => h1 ?_, h2⟩
  have h3 : a.1 ∈ l.map Prod.fst := List.mem_map_of_mem ha
  rwa [e] at h3

theorem strip_cons (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) :
    strip ((i, p) :: l) = along i p :: along i (p + 1) :: strip l := rfl

/-! ## The weights -/

variable {c θ : ℝ}

theorem val_empty (c θ : ℝ) (l : List (Fin D × Fin 2)) : val c θ l ∅ = 1 := by
  unfold val
  rw [TorusWeak.run_empty]
  exact ite_eq_left rfl

theorem hval_empty (c θ : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) : hval c θ i p l ∅ = 1 := by
  unfold hval
  rw [TorusWeak.run_empty]
  exact ite_eq_left rfl

private theorem emptyOr_one : (emptyOr 1 : Finset (Site D) → ℝ) = fun _ => 1 := by
  funext A
  unfold emptyOr
  split_ifs <;> rfl

private theorem emptyOr_nonneg (hθ : 0 ≤ θ) (A : Finset (Site D)) : 0 ≤ emptyOr θ A := by
  unfold emptyOr
  split_ifs
  exacts [zero_le_one, hθ]

private theorem emptyOr_zero_le (A : Finset (Site D)) : emptyOr 0 A ≤ emptyOr 1 A := by
  unfold emptyOr
  split_ifs
  exacts [le_refl 1, zero_le_one]

theorem val_nonneg (hc : 0 ≤ c) (hθ : 0 ≤ θ) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) : 0 ≤ val c θ l A :=
  TorusWeak.run_nonneg hc _ (emptyOr_nonneg hθ) A

theorem hval_nonneg (hc : 0 ≤ c) (hθ : 0 ≤ θ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2))
    (A : Finset (Site D)) : 0 ≤ hval c θ i p l A := TorusWeak.run_nonneg hc _ (emptyOr_nonneg hθ) A

theorem val_zero_le (hc : 0 ≤ c) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) : val c 0 l A ≤ val c 1 l A :=
  TorusWeak.run_mono hc _ emptyOr_zero_le A

theorem hval_zero_le (hc : 0 ≤ c) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) :
    hval c 0 i p l A ≤ hval c 1 i p l A := TorusWeak.run_mono hc _ emptyOr_zero_le A

theorem val_le_one (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) :
    val c 1 l A ≤ 1 := by
  unfold val
  rw [emptyOr_one]
  exact TorusWeak.run_one_le hc h2 _ A

theorem hval_le_one (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2))
    (A : Finset (Site D)) : hval c 1 i p l A ≤ 1 := by
  unfold hval
  rw [emptyOr_one]
  exact TorusWeak.run_one_le hc h2 _ A

/-- The weight of the nonempty sets. -/
theorem gap_eq (c : ℝ) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) : run c (strip l) ne A = gap c l A := by
  have h := TorusWeak.run_add c (strip l) ne (emptyOr 0) A
  have e : (fun B : Finset (Site D) => ne B + emptyOr 0 B) = emptyOr 1 := by
    funext B
    unfold emptyOr ne
    split_ifs <;> norm_num
  rw [e] at h
  unfold gap val
  rw [h]
  ring

/-! ## One layer -/

theorem hval_eq (c θ : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) :
    hval c θ i p l A = c ^ (cf (along i p) A).card *
      ∑ S ∈ (cf (along i p) A).powerset, val c θ l (outcome (along i p) A S) := rfl

theorem val_cons (c θ : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) (A : Finset (Site D)) :
    val c θ ((i, p) :: l) A = c ^ (cf (along i p) A).card *
      ∑ S ∈ (cf (along i p) A).powerset, hval c θ i (p + 1) l (outcome (along i p) A S) := rfl

theorem val_nil (c θ : ℝ) (A : Finset (Site D)) : val c θ [] A =
    c ^ (cf across A).card * ∑ S ∈ (cf across A).powerset, emptyOr θ (outcome across A S) := rfl

theorem mem_outcome {g : Site D → Site D} {A S : Finset (Site D)} {x : Site D} :
    x ∈ outcome g A S ↔ (x ∈ A ∧ g x ∈ A) ∨ x ∈ S ∨ x ∈ S.image g := by
  unfold outcome
  simp only [mem_union, mem_sdiff, mem_cf, or_assoc]
  tauto

/-- A layer leaves only sets that contain both ends of its gates. -/
theorem closed_outcome {g : Site D → Site D} (hg : ∀ x, g (g x) = x) (A S : Finset (Site D)) :
    Closed g (outcome g A S) := fun x hx => by
  rw [mem_outcome] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨h2, (hg x).symm ▸ h1⟩
  · exact Or.inr (Or.inr (mem_image_of_mem g h))
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    exact Or.inr (Or.inl ((hg y).symm ▸ hy))

theorem cf_of_closed {g : Site D → Site D} {A : Finset (Site D)} (h : Closed g A) : cf g A = ∅ :=
  filter_eq_empty_iff.2 fun x hx h' => h' (h x hx)

/-- The first layer of a block does nothing to a set that contains both ends of its gates. -/
theorem val_closed (c θ : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) {A : Finset (Site D)}
    (h : Closed (along i p) A) : val c θ ((i, p) :: l) A = hval c θ i (p + 1) l A := by
  have e : outcome (along i p) A ∅ = A := by
    unfold outcome
    rw [cf_of_closed h]
    simp
  rw [val_cons, cf_of_closed h, card_empty, pow_zero, one_mul, powerset_empty, sum_singleton, e]

end StrongDesign.GridAdditive.Strip

end
