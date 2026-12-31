import Misc.Designs.Sharpenings.GridWeakAdditive.StripNumbers
import Misc.Designs.Sharpenings.GridWeakAdditive.StripSplit

/-!
# Exact weights of the smallest sets on the strip

* `hval_one`, `hval_two`: one site, and the two ends of a gate across the strip, before the second layer of a block.
* `val_pair`, `val_twin_pair`: a gate of the first layer of a block, in one column and in both columns.
* `val_one_cons`, `val_two_cons`: one more block, from one site and from the two ends of a gate across the strip.
* **`val_one`**, **`val_two`**: one site and the two ends of a gate across the strip, after the blocks of `l`.
* `Level`: the bounds after the blocks of `l` that the induction over the number of blocks uses.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf)
open Side (lineStep lineStep_lineStep lineStep_ne)

variable {D : ℕ} {c θ : ℝ} {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)}

/-- If all sites of `A` are in conflict, only the gates that keep both ends leave sites. -/
private theorem outcome_all {g : Site D → Site D} {A : Finset (Site D)} (h : cf g A = A) (S : Finset (Site D)) :
    outcome g A S = S ∪ S.image g := by
  unfold outcome
  rw [h, sdiff_self]
  simp

private theorem cf_one (i : Fin D) (p : Fin 2) (x : Site D) : cf (along i p) {x} = {x} := by
  refine filter_eq_self.2 fun y hy => ?_
  rw [mem_singleton] at hy ⊢
  rw [hy]
  exact along_ne i p x

private theorem cf_two (i : Fin D) (p : Fin 2) (x : Site D) :
    cf (along i p) {x, across x} = {x, across x} := by
  have key : ∀ y z : Site D, y.1 = z.1 → y.2 i = z.2 i → along i p y ≠ z := fun y z _ h2 e =>
    lineStep_ne p (y.2 i) (by rw [← along_self, e, h2])
  have hne : ∀ y z : Site D, y.1 ≠ z.1 → along i p y ≠ z := fun y z h e => h (by rw [← e]; rfl)
  have h1 : x.1 ≠ (across x).1 := fun e => across_ne x (Prod.ext e.symm rfl)
  refine filter_eq_self.2 fun y hy => ?_
  rw [mem_insert, mem_singleton] at hy ⊢
  rw [not_or]
  rcases hy with rfl | rfl
  · exact ⟨key y y rfl rfl, hne y _ h1⟩
  · exact ⟨hne _ x h1.symm, key _ _ rfl rfl⟩

private theorem sum_powerset_one (f : Finset (Site D) → ℝ) (x : Site D) :
    ∑ S ∈ ({x} : Finset (Site D)).powerset, f S = f ∅ + f {x} := by
  rw [← insert_empty_eq, sum_powerset_insert (notMem_empty x), powerset_empty, sum_singleton, sum_singleton]

private theorem sum_powerset_two (f : Finset (Site D) → ℝ) (x : Site D) :
    ∑ S ∈ ({x, across x} : Finset (Site D)).powerset, f S =
      f ∅ + f {across x} + (f {x} + f {x, across x}) := by
  have h : x ∉ ({across x} : Finset (Site D)) := fun e => across_ne x (mem_singleton.1 e).symm
  rw [sum_powerset_insert h, sum_powerset_one, sum_powerset_one, insert_empty_eq]

private theorem closed_pair (i : Fin D) (p : Fin 2) (A : Finset (Site D)) :
    Closed (along i p) (A ∪ A.image (along i p)) := fun y hy => by
  rcases mem_union.1 hy with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    exact mem_union_left _ ((along_along i p z).symm ▸ hz)

/-- Two copies of a set at one value of the coordinate `i` are independent under the second layer of a block. -/
private theorem hval_copies (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) {Y : Finset (Site D)} (n : ℤ)
    (hY : ∀ y ∈ Y, y.2 i = n) :
    hval c θ i (p + 1) l (Y ∪ Y.image (along i p)) =
      hval c θ i (p + 1) l Y * hval c θ i (p + 1) l (Y.image (along i p)) := by
  have hp : ∀ (p : Fin 2) (m : ℤ), lineStep p m ≠ lineStep (p + 1) m := fun p m h => by
    fin_cases p <;> simp [lineStep] at h <;> split_ifs at h <;> omega
  refine hval_union hθ hi (fun m => m = n ∨ m = lineStep (p + 1) n) ?_ (fun y hy => Or.inl (hY y hy)) ?_
  · rintro m (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (lineStep_lineStep _ _)
  · rintro _ hz (h | h)
    all_goals
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      rw [along_self, hY y hy] at h
    · exact lineStep_ne p n h
    · exact hp p n h

theorem hval_one (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) (x : Site D) :
    hval c θ i p l {x} = oneStep c (val c θ l {x}) := by
  have h : ∀ y ∈ ({x} : Finset (Site D)), ∀ z ∈ ({x} : Finset (Site D)), z.2 i ≠ lineStep p (y.2 i) := by
    intro y hy z hz
    rw [mem_singleton.1 hy, mem_singleton.1 hz]
    exact (lineStep_ne p (x.2 i)).symm
  rw [hval_eq, cf_one, card_singleton, pow_one, sum_powerset_one, outcome_all (cf_one i p x),
    outcome_all (cf_one i p x), image_empty, empty_union, val_empty, val_double hθ hi p h]
  rfl

theorem hval_two (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) (x : Site D) :
    hval c θ i p l {x, across x} = twoStep c (val c θ l {x}) (val c θ l {x, across x}) := by
  have h : ∀ Y : Finset (Site D), (∀ y ∈ Y, y.2 i = x.2 i) →
      val c θ l (Y ∪ Y.image (along i p)) = val c θ l Y ^ 2 := fun Y hY =>
    val_double hθ hi p fun y hy z hz => by
      rw [hY y hy, hY z hz]
      exact (lineStep_ne p (x.2 i)).symm
  have h1 : val c θ l {across x} = val c θ l {x} := by
    rw [← image_singleton across, val_image_across]
  have e : ∀ S, outcome (along i p) {x, across x} S = S ∪ S.image (along i p) := outcome_all (cf_two i p x)
  rw [hval_eq, cf_two, card_pair (across_ne x).symm, sum_powerset_two]
  simp only [e]
  rw [image_empty, empty_union, val_empty, h {across x}, h {x}, h {x, across x}, h1]
  · unfold twoStep
    ring
  all_goals
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> rfl

/-- One gate of the first layer of a block. -/
theorem val_pair (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) (x : Site D) :
    val c θ ((i, p) :: l) {x, along i p x} = oneStep c (val c θ l {x}) ^ 2 := by
  have e : ({x, along i p x} : Finset (Site D)) = {x} ∪ ({x} : Finset (Site D)).image (along i p) := by
    rw [image_singleton, singleton_union]
  have h : ∀ y ∈ ({x} : Finset (Site D)), y.2 i = x.2 i := fun y hy => by rw [mem_singleton.1 hy]
  rw [e, val_closed _ _ _ _ _ (closed_pair i p _), hval_copies hθ hi p _ h, image_singleton, hval_one hθ hi,
    hval_one hθ hi, ← image_singleton (along i p), val_image_along hi, sq]

/-- One gate of the first layer of a block, in both columns. -/
theorem val_twin_pair (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) (x : Site D) :
    val c θ ((i, p) :: l) ({x, across x} ∪ ({x, across x} : Finset (Site D)).image (along i p)) =
      twoStep c (val c θ l {x}) (val c θ l {x, across x}) ^ 2 := by
  have h : ∀ y ∈ ({x, across x} : Finset (Site D)), y.2 i = x.2 i := fun y hy => by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> rfl
  have e : ({x, across x} : Finset (Site D)).image (along i p) = {along i p x, across (along i p x)} := by
    rw [image_insert, image_singleton, along_across]
  have h1 : val c θ l {along i p x} = val c θ l {x} := by
    rw [← image_singleton (along i p), val_image_along hi]
  have h2 : val c θ l {along i p x, across (along i p x)} = val c θ l {x, across x} := by
    rw [← e, val_image_along hi]
  rw [val_closed _ _ _ _ _ (closed_pair i p _), hval_copies hθ hi p _ h, e, hval_two hθ hi, hval_two hθ hi,
    h1, h2, sq]

/-- One more block, from one site. -/
theorem val_one_cons (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) (x : Site D) :
    val c θ ((i, p) :: l) {x} = oneStep c (oneStep c (val c θ l {x})) := by
  have e : ({x} : Finset (Site D)) ∪ ({x} : Finset (Site D)).image (along i p) = {x, along i p x} := by
    rw [image_singleton, singleton_union]
  have hc : Closed (along i p) {x, along i p x} := e ▸ closed_pair i p _
  rw [val_cons, cf_one, card_singleton, pow_one, sum_powerset_one, outcome_all (cf_one i p x),
    outcome_all (cf_one i p x), image_empty, empty_union, hval_empty, e, ← val_closed _ _ _ _ _ hc,
    val_pair hθ hi]
  rfl

/-- One more block, from the two ends of a gate across the strip. -/
theorem val_two_cons (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) (x : Site D) :
    val c θ ((i, p) :: l) {x, across x} =
      twoStep c (oneStep c (val c θ l {x})) (twoStep c (val c θ l {x}) (val c θ l {x, across x})) := by
  have h : ∀ Y : Finset (Site D), hval c θ i (p + 1) l (Y ∪ Y.image (along i p)) =
      val c θ ((i, p) :: l) (Y ∪ Y.image (along i p)) := fun Y =>
    (val_closed _ _ _ _ _ (closed_pair i p Y)).symm
  have h1 : ∀ y : Site D, val c θ ((i, p) :: l) ({y} ∪ ({y} : Finset (Site D)).image (along i p)) =
      oneStep c (val c θ l {y}) ^ 2 := fun y => by
    rw [image_singleton, singleton_union, val_pair hθ hi]
  have h2 : val c θ l {across x} = val c θ l {x} := by
    rw [← image_singleton across, val_image_across]
  have e : ∀ S, outcome (along i p) {x, across x} S = S ∪ S.image (along i p) := outcome_all (cf_two i p x)
  rw [val_cons, cf_two, card_pair (across_ne x).symm, sum_powerset_two]
  simp only [e]
  rw [image_empty, empty_union, hval_empty, h, h, h, h1, h1, h2, val_twin_pair hθ hi]
  unfold twoStep
  ring

/-- **One site.** -/
theorem val_one (hθ : θ * θ = θ) (hl : (l.map Prod.fst).Nodup) (x : Site D) :
    val c θ l {x} = siteSeq c (c * (1 + θ)) l.length := by
  induction l generalizing x with
  | nil =>
    have h : cf across ({x} : Finset (Site D)) = {x} := by
      refine filter_eq_self.2 fun y hy => ?_
      rw [mem_singleton] at hy ⊢
      rw [hy]
      exact across_ne x
    have h0 : emptyOr θ (∅ : Finset (Site D)) = 1 := ite_eq_left rfl
    have h1 : emptyOr θ ({x} ∪ ({x} : Finset (Site D)).image across) = θ :=
      ite_eq_right ((singleton_nonempty x).mono subset_union_left).ne_empty
    rw [val_nil, h, card_singleton, pow_one, sum_powerset_one, outcome_all h, outcome_all h,
      image_empty, empty_union, h0, h1]
    rfl
  | cons a l ih =>
    obtain ⟨i, p⟩ := a
    obtain ⟨hi, hl'⟩ := fresh_of_nodup hl
    rw [val_one_cons hθ hi, ih hl']
    rfl

/-- **The two ends of a gate across the strip.** -/
theorem val_two (hθ : θ * θ = θ) (hl : (l.map Prod.fst).Nodup) (x : Site D) :
    val c θ l {x, across x} = twinSeq c (c * (1 + θ)) θ l.length := by
  induction l with
  | nil =>
    have h : Closed across ({x, across x} : Finset (Site D)) := fun y hy => by
      simp only [mem_insert, mem_singleton] at hy ⊢
      rcases hy with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (across_across x)
    have e : outcome across {x, across x} ∅ = {x, across x} := by
      unfold outcome
      rw [cf_of_closed h]
      simp
    rw [val_nil, cf_of_closed h, card_empty, pow_zero, one_mul, powerset_empty, sum_singleton, e]
    exact ite_eq_right (insert_nonempty _ _).ne_empty
  | cons a l ih =>
    obtain ⟨i, p⟩ := a
    obtain ⟨hi, hl'⟩ := fresh_of_nodup hl
    rw [val_two_cons hθ hi, val_one hθ hl', ih hl']
    rfl

/-- The bounds after the blocks of `l`: the total weight of a nonempty set is at most `a`, and the square of the total
weight minus the square of the empty weight at most `δ`. For one site and for the two ends of a gate across the strip
the total weight and the empty weight are `a`, `z` and `A`, `B`. -/
structure Level (c a z A B δ : ℝ) (l : List (Fin D × Fin 2)) : Prop where
  tot : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ≤ a
  sq : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ^ 2 - val c 0 l Y ^ 2 ≤ δ
  one_tot : ∀ x : Site D, val c 1 l {x} = a
  one_emp : ∀ x : Site D, val c 0 l {x} = z
  two_tot : ∀ x : Site D, val c 1 l {x, across x} = A
  two_emp : ∀ x : Site D, val c 0 l {x, across x} = B

end StrongDesign.GridAdditive.Strip

end
