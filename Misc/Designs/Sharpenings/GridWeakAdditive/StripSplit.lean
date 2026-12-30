import Misc.Designs.Sharpenings.GridWeakAdditive.StripDefs

/-!
# Parts of a set on the strip that never meet

After the block of direction `i` no layer changes the coordinate `i`. So the parts of a set with different values of
this coordinate are independent, and a translation in direction `i` changes nothing.

* **`val_union`**, `hval_union`: the weights of two such parts multiply.
* `val_image_along`, `val_image_across`: the weight of a translate and of the mirror image.
* **`val_double`**: a set that consists of two copies, exchanged by a layer of direction `i`, has the square of the
  weight of one copy. `lower i p A` is such a copy of a set that is closed under `along i p`.
* **`val_of_closed`**: the weight of a set that is closed under `along i p`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)
open Side (lineStep lineStep_lineStep lineStep_ne)

variable {D : ℕ} {c θ : ℝ} {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)}

/-- The sites of `A` at the lower end of their gate of the layer `along i p`. -/
def lower (i : Fin D) (p : Fin 2) (A : Finset (Site D)) : Finset (Site D) :=
  A.filter fun x => x.2 i < lineStep p (x.2 i)

/-- The layers of a strip without blocks of direction `i` keep the coordinate `i`. -/
private theorem strip_keeps (hi : Fresh i l) {g : Site D → Site D} (hg : g ∈ strip l) (x : Site D) :
    (g x).2 i = x.2 i := by
  unfold strip at hg
  rcases List.mem_append.1 hg with h | h
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    have hne : i ≠ a.1 := (hi a ha).symm
    rcases List.mem_cons.1 h with rfl | h
    · exact along_of_ne _ x hne
    · rw [List.mem_singleton.1 h]
      exact along_of_ne _ x hne
  · rw [List.mem_singleton.1 h]
    rfl

/-- The layers of such a strip commute with a layer of direction `i`. -/
private theorem strip_comm_along (hi : Fresh i l) (p : Fin 2) {g : Site D → Site D} (hg : g ∈ strip l) (x : Site D) :
    along i p (g x) = g (along i p x) := by
  unfold strip at hg
  rcases List.mem_append.1 hg with h | h
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    have hne : i ≠ a.1 := (hi a ha).symm
    rcases List.mem_cons.1 h with rfl | h
    · exact along_comm hne _ _ x
    · rw [List.mem_singleton.1 h]
      exact along_comm hne _ _ x
  · rw [List.mem_singleton.1 h]
    exact along_across i p x

private theorem strip_comm_across (l : List (Fin D × Fin 2)) {g : Site D → Site D} (hg : g ∈ strip l) (x : Site D) :
    across (g x) = g (across x) := by
  unfold strip at hg
  rcases List.mem_append.1 hg with h | h
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_cons.1 h with rfl | h
    · exact (along_across _ _ x).symm
    · rw [List.mem_singleton.1 h]
      exact (along_across _ _ x).symm
  · rw [List.mem_singleton.1 h]

private theorem emptyOr_union (hθ : θ * θ = θ) (X Y : Finset (Site D)) :
    emptyOr θ (X ∪ Y) = emptyOr θ X * emptyOr θ Y := by
  unfold emptyOr
  by_cases hX : X = ∅
  · subst hX
    rw [empty_union]
    simp
  · by_cases hY : Y = ∅
    · subst hY
      rw [union_empty]
      simp
    · have h : X ∪ Y ≠ ∅ := fun e => hX (union_eq_empty.1 e).1
      rw [ite_eq_right h, ite_eq_right hX, ite_eq_right hY, hθ]

/-- Layers that keep the property `R` of the coordinate `i` treat the two parts independently. -/
private theorem run_split (hθ : θ * θ = θ) (R : ℤ → Prop) (ps : List (Site D → Site D))
    (hps : ∀ g ∈ ps, ∀ x : Site D, (R (x.2 i) → R ((g x).2 i)) ∧ (¬ R (x.2 i) → ¬ R ((g x).2 i)))
    {X Y : Finset (Site D)} (hX : ∀ x ∈ X, R (x.2 i)) (hY : ∀ y ∈ Y, ¬ R (y.2 i)) :
    TorusWeak.run c ps (emptyOr θ) (X ∪ Y) =
      TorusWeak.run c ps (emptyOr θ) X * TorusWeak.run c ps (emptyOr θ) Y := by
  refine TorusWeak.run_union ps (fun _ => {x : Site D | R (x.2 i)}) (fun _ => {x : Site D | ¬ R (x.2 i)})
    (fun t ht x hx => ⟨hx, (hps _ (List.getElem_mem ht) x).1 hx⟩)
    (fun t ht x hx => ⟨hx, (hps _ (List.getElem_mem ht) x).2 hx⟩)
    (Set.disjoint_left.2 fun x h h' => h' h) (fun X Y _ _ => emptyOr_union hθ X Y)
    (fun x hx => hX x (mem_coe.1 hx)) (fun y hy => hY y (mem_coe.1 hy))

private theorem emptyOr_image (φ : Site D → Site D) :
    (fun B : Finset (Site D) => emptyOr θ (B.image φ)) = emptyOr θ := by
  funext B
  unfold emptyOr
  simp only [image_eq_empty]

/-- A map that commutes with all layers of a strip does not change the weight. -/
private theorem val_image {φ : Site D → Site D} (hφ : Function.Injective φ)
    (h : ∀ g ∈ strip l, ∀ x, φ (g x) = g (φ x)) (X : Finset (Site D)) : val c θ l (X.image φ) = val c θ l X := by
  unfold val
  have h1 := TorusWeak.run_image (c := c) φ (strip l) (strip l) rfl (fun _ => Set.univ)
    (fun _ _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) hφ.injOn
    (fun t ht _ x _ => h _ (List.getElem_mem ht) x) (emptyOr θ) (A := X) (Set.subset_univ _)
  rwa [emptyOr_image] at h1

/-- **Parts with different values of the coordinate `i` are independent** under layers of other directions. -/
theorem val_union (hθ : θ * θ = θ) (hi : Fresh i l) (R : ℤ → Prop) {X Y : Finset (Site D)}
    (hX : ∀ x ∈ X, R (x.2 i)) (hY : ∀ y ∈ Y, ¬ R (y.2 i)) :
    val c θ l (X ∪ Y) = val c θ l X * val c θ l Y := by
  refine run_split hθ R (strip l) (fun g hg x => ?_) hX hY
  rw [strip_keeps hi hg]
  exact ⟨id, id⟩

/-- The same with one more layer of direction `i`, for a set `R` of values that this layer keeps. -/
theorem hval_union (hθ : θ * θ = θ) (hi : Fresh i l) (R : ℤ → Prop) (hR : ∀ n, R n → R (lineStep p n))
    {X Y : Finset (Site D)} (hX : ∀ x ∈ X, R (x.2 i)) (hY : ∀ y ∈ Y, ¬ R (y.2 i)) :
    hval c θ i p l (X ∪ Y) = hval c θ i p l X * hval c θ i p l Y := by
  refine run_split hθ R (along i p :: strip l) (fun g hg x => ?_) hX hY
  rcases List.mem_cons.1 hg with rfl | hg
  · rw [along_self]
    refine ⟨hR _, fun h h' => h ?_⟩
    have h1 := hR _ h'
    rwa [lineStep_lineStep] at h1
  · rw [strip_keeps hi hg]
    exact ⟨id, id⟩

/-- A layer of direction `i` moves a set without changing its weight under layers of other directions. -/
theorem val_image_along (hi : Fresh i l) (p : Fin 2) (X : Finset (Site D)) :
    val c θ l (X.image (along i p)) = val c θ l X := by
  exact val_image (Function.LeftInverse.injective (along_along i p)) (fun _ hg x => strip_comm_along hi p hg x) X

/-- The two columns are equivalent. -/
theorem val_image_across (l : List (Fin D × Fin 2)) (X : Finset (Site D)) :
    val c θ l (X.image across) = val c θ l X := by
  exact val_image (Function.LeftInverse.injective across_across) (fun _ hg x => strip_comm_across l hg x) X

/-- **Two copies have the square of the weight of one.** -/
theorem val_double (hθ : θ * θ = θ) (hi : Fresh i l) (p : Fin 2) {Y : Finset (Site D)}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, y.2 i ≠ lineStep p (x.2 i)) :
    val c θ l (Y ∪ Y.image (along i p)) = val c θ l Y ^ 2 := by
  rw [val_union hθ hi (fun n => ∃ y ∈ Y, y.2 i = n) (fun x hx => ⟨x, hx, rfl⟩), val_image_along hi, sq]
  rintro _ hz ⟨y, hy, e⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  exact hY x hx y hy (by rw [e, along_self])

theorem lower_subset (i : Fin D) (p : Fin 2) (A : Finset (Site D)) : lower i p A ⊆ A := filter_subset _ _

/-- A set that is closed under a layer consists of the lower ends and the upper ends. -/
theorem lower_union {A : Finset (Site D)} (hA : Closed (along i p) A) :
    lower i p A ∪ (lower i p A).image (along i p) = A := by
  ext x
  unfold lower
  rw [mem_union, mem_filter, mem_image]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    exacts [h.1, hA y (mem_filter.1 hy).1]
  · intro hx
    by_cases h : x.2 i < lineStep p (x.2 i)
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨along i p x, mem_filter.2 ⟨hA x hx, ?_⟩, along_along i p x⟩
      rw [along_self, lineStep_lineStep]
      have h1 := lineStep_ne p (x.2 i)
      omega

theorem lower_ne {A : Finset (Site D)} : ∀ x ∈ lower i p A, ∀ y ∈ lower i p A, y.2 i ≠ lineStep p (x.2 i) := by
  intro x hx y hy e
  have h1 := (mem_filter.1 hx).2
  have h2 := (mem_filter.1 hy).2
  rw [e, lineStep_lineStep] at h2
  omega

theorem lower_nonempty {A : Finset (Site D)} (hA : Closed (along i p) A) (h : A.Nonempty) :
    (lower i p A).Nonempty := by
  rw [← lower_union hA] at h
  rcases union_nonempty.1 h with h | h
  exacts [h, h.of_image]

/-- **The weight of a set that is closed under a layer of direction `i`.** -/
theorem val_of_closed (hθ : θ * θ = θ) (hi : Fresh i l) {A : Finset (Site D)} (hA : Closed (along i p) A) :
    val c θ l A = val c θ l (lower i p A) ^ 2 := by
  conv_lhs => rw [← lower_union hA]
  exact val_double hθ hi p lower_ne

end StrongDesign.GridAdditive.Strip

end
