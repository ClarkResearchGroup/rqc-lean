import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# Lines of a plane behave independently

* `run_rows`, `run_cols`: layers that act only on the first coordinate treat the rows of a set as independent, for
  functions that are products over the rows; the same for the columns.
* `run_le_of_closed`: to compare two functions after some layers, it is enough to compare them on the sets that are
  closed under the last layer and have a property that the layers keep.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run cf)

/-! ## Independence of lines, for a general line coordinate

`π` is the line of a site, `κ y x` is the site `x` of the line `y`, and `σ` is the position of a site on its line. -/

private def lineOf {V : Type} (π σ : V → ℤ) (A : Finset V) (y : ℤ) : Finset ℤ := (A.filter fun z => π z = y).image σ

private theorem run_lines {V : Type} [DecidableEq V] (c : ℝ) (π σ : V → ℤ) (κ : ℤ → ℤ → V)
    (hπ : ∀ y x, π (κ y x) = y) (hσ : ∀ y x, σ (κ y x) = x) (hκ : ∀ z, κ (π z) (σ z) = z)
    (L : (ℤ → ℤ) → V → V) (hLπ : ∀ g z, π (L g z) = π z) (hLκ : ∀ g y x, L g (κ y x) = κ y (g x))
    (ps : List (ℤ → ℤ)) (f : Finset ℤ → ℝ) (hf : f ∅ = 1) (A : Finset V) :
    run c (ps.map L) (fun B => ∏ y ∈ B.image π, f (lineOf π σ B y)) A =
      ∏ y ∈ A.image π, run c ps f (lineOf π σ A y) := by
  set G : Finset V → ℝ := fun B => ∏ y ∈ B.image π, f (lineOf π σ B y) with hG
  have key : ∀ (Y : Finset ℤ) (A : Finset V), A.image π = Y →
      run c (ps.map L) G A = ∏ y ∈ Y, run c ps f (lineOf π σ A y) := by
    intro Y
    induction Y using Finset.induction_on with
    | empty =>
      intro A hA
      rw [image_eq_empty] at hA
      subst hA
      rw [TorusWeak.run_empty, prod_empty, hG]
      simp
    | insert a Y ha ih =>
      intro A hA
      set A₁ := A.filter fun z => π z = a with hA₁
      set A₂ := A.filter fun z => ¬ π z = a with hA₂
      have hsplit : A₁ ∪ A₂ = A := filter_union_filter_not_eq _ A
      have hrest : A₂.image π = Y := by
        ext y
        constructor
        · intro hy
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
          obtain ⟨hzA, hza⟩ := mem_filter.1 hz
          have h : π z ∈ insert a Y := hA ▸ mem_image_of_mem π hzA
          exact (mem_insert.1 h).resolve_left hza
        · intro hy
          have h : y ∈ A.image π := hA ▸ mem_insert_of_mem hy
          obtain ⟨z, hz, rfl⟩ := mem_image.1 h
          exact mem_image_of_mem π (mem_filter.2 ⟨hz, fun h => ha (h ▸ hy)⟩)
      have hreach : ∀ S : Set V, (∀ g z, z ∈ S → L g z ∈ S) → TorusWeak.Reach (ps.map L) fun _ => S := by
        intro S hS t ht x hx
        refine ⟨hx, ?_⟩
        rw [List.getElem_map]
        exact hS _ _ hx
      have hU := hreach {z | π z = a} fun g z hz => (hLπ g z).trans hz
      have hZ := hreach {z | ¬ π z = a} fun g z hz h => hz ((hLπ g z).symm.trans h)
      have hdis : Disjoint {z : V | π z = a} {z | ¬ π z = a} := Set.disjoint_left.2 fun z h h' => h' h
      have hfac : ∀ X Z : Finset V, ↑X ⊆ {z : V | π z = a} → ↑Z ⊆ {z : V | ¬ π z = a} →
          G (X ∪ Z) = f (lineOf π σ X a) * G Z := by
        intro X Z hX hZ'
        have hX' : ∀ z ∈ X, π z = a := fun z hz => hX (mem_coe.2 hz)
        have hZ'' : ∀ z ∈ Z, ¬ π z = a := fun z hz => hZ' (mem_coe.2 hz)
        have haZ : a ∉ Z.image π := fun h => by
          obtain ⟨z, hz, e⟩ := mem_image.1 h
          exact hZ'' z hz e
        have hlineZ : ∀ y ∈ Z.image π, lineOf π σ (X ∪ Z) y = lineOf π σ Z y := by
          intro y hy
          have h : X.filter (fun z => π z = y) = ∅ :=
            filter_eq_empty_iff.2 fun z hz e => haZ (by rw [← hX' z hz, e]; exact hy)
          unfold lineOf
          rw [filter_union, h, empty_union]
        have hlineX : lineOf π σ (X ∪ Z) a = lineOf π σ X a := by
          have h : Z.filter (fun z => π z = a) = ∅ := filter_eq_empty_iff.2 hZ''
          unfold lineOf
          rw [filter_union, h, union_empty]
        rcases X.eq_empty_or_nonempty with rfl | hXne
        · have h : lineOf π σ (∅ : Finset V) a = ∅ := by simp [lineOf]
          rw [h, hf, one_mul, empty_union]
        · have himg : X.image π = {a} := by
            refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hXne.image π, fun y hy => ?_⟩
            obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
            exact hX' z hz
          simp only [hG]
          rw [image_union, himg, ← insert_eq, prod_insert haZ, hlineX]
          exact congrArg _ (prod_congr rfl fun y hy => by rw [hlineZ y hy])
      have hA₁U : ↑A₁ ⊆ {z : V | π z = a} := fun z hz => (mem_filter.1 (mem_coe.1 hz)).2
      have hA₂Z : ↑A₂ ⊆ {z : V | ¬ π z = a} := fun z hz => (mem_filter.1 (mem_coe.1 hz)).2
      have hun : run c (ps.map L) G (A₁ ∪ A₂) =
          run c (ps.map L) (fun X => f (lineOf π σ X a)) A₁ * run c (ps.map L) G A₂ :=
        TorusWeak.run_union (ps.map L) (fun _ => {z : V | π z = a}) (fun _ => {z : V | ¬ π z = a}) hU hZ hdis hfac
          hA₁U hA₂Z
      have himg : (lineOf π σ A a).image (κ a) = A₁ := by
        unfold lineOf
        rw [image_image, ← hA₁]
        refine (image_congr fun z hz => ?_).trans image_id
        have h : π z = a := hA₁U hz
        change κ a (σ z) = z
        rw [← h, hκ]
      have hback : ∀ B : Finset ℤ, lineOf π σ (B.image (κ a)) a = B := by
        intro B
        unfold lineOf
        rw [filter_true_of_mem, image_image]
        · exact (image_congr fun x _ => hσ a x).trans image_id
        · intro z hz
          obtain ⟨x, _, rfl⟩ := mem_image.1 hz
          exact hπ a x
      have hone : run c (ps.map L) (fun X => f (lineOf π σ X a)) A₁ = run c ps f (lineOf π σ A a) := by
        have h := TorusWeak.run_image (c := c) (κ a) ps (ps.map L) (List.length_map L).symm
          (fun _ => Set.univ) (fun t _ x _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
          (fun x _ y _ e => by
            have h := congrArg σ e
            rwa [hσ, hσ] at h)
          (fun t _ _ x _ => by rw [List.getElem_map, hLκ])
          (fun X => f (lineOf π σ X a)) (A := lineOf π σ A a) (Set.subset_univ _)
        rw [himg] at h
        simp only [hback] at h
        exact h
      have htwo : ∀ y ∈ Y, lineOf π σ A₂ y = lineOf π σ A y := by
        intro y hy
        unfold lineOf
        rw [hA₂, filter_filter]
        refine congrArg _ (filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨fun e => ha ?_, h⟩⟩)
        rw [← e, h]
        exact hy
      rw [← hsplit, hun, hone, ih A₂ hrest, prod_insert ha, hsplit]
      exact congrArg _ (prod_congr rfl fun y hy => by rw [htwo y hy])
  exact key _ A rfl

/-- **Rows are independent** under layers that act on the first coordinate. -/
theorem run_rows (c : ℝ) (ps : List (ℤ → ℤ)) (f : Finset ℤ → ℝ) (hf : f ∅ = 1) (A : Finset (ℤ × ℤ)) :
    run c (ps.map fun g (z : ℤ × ℤ) => (g z.1, z.2)) (fun B => ∏ y ∈ B.image Prod.snd, f (row B y)) A =
      ∏ y ∈ A.image Prod.snd, run c ps f (row A y) :=
  run_lines c Prod.snd Prod.fst (fun y x => (x, y)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun g z => (g z.1, z.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) ps f hf A

/-- **Columns are independent** under layers that act on the second coordinate. -/
theorem run_cols (c : ℝ) (ps : List (ℤ → ℤ)) (f : Finset ℤ → ℝ) (hf : f ∅ = 1) (A : Finset (ℤ × ℤ)) :
    run c (ps.map fun g (z : ℤ × ℤ) => (z.1, g z.2)) (fun B => ∏ x ∈ B.image Prod.fst, f (col B x)) A =
      ∏ x ∈ A.image Prod.fst, run c ps f (col A x) :=
  run_lines c Prod.fst Prod.snd (fun x y => (x, y)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun g z => (z.1, g z.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) ps f hf A

/-- The outcomes of a layer that pairs sites are closed under it. -/
private theorem outcome_closed {V : Type} [DecidableEq V] {p : V → V} (hp : ∀ x, p (p x) = x) {A S : Finset V} :
    ∀ x ∈ (A \ cf p A) ∪ S ∪ S.image p, p x ∈ (A \ cf p A) ∪ S ∪ S.image p := by
  intro x hx
  rcases mem_union.1 hx with h | h
  · rcases mem_union.1 h with h | h
    · obtain ⟨hxA, hxc⟩ := mem_sdiff.1 h
      have hpx : p x ∈ A := by
        by_contra hn
        exact hxc (mem_filter.2 ⟨hxA, hn⟩)
      refine mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hpx, fun hc => ?_⟩))
      have h' := (mem_filter.1 hc).2
      rw [hp] at h'
      exact h' hxA
    · exact mem_union_right _ (mem_image_of_mem p h)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    rw [hp]
    exact mem_union_left _ (mem_union_right _ hy)

/-- **Comparison on the sets that occur.** `I` is a property that every layer keeps. -/
theorem run_le_of_closed {V : Type} [DecidableEq V] {c : ℝ} (hc : 0 ≤ c) (ps : List (V → V)) (p : V → V)
    (hp : ∀ x, p (p x) = x) (I : Finset V → Prop)
    (hI : ∀ g ∈ ps ++ [p], ∀ A S : Finset V, I A → S ⊆ cf g A → I ((A \ cf g A) ∪ S ∪ S.image g)) {f g : Finset V → ℝ}
    (h : ∀ A, I A → (∀ x ∈ A, p x ∈ A) → f A ≤ g A) {A : Finset V} (hA : I A) :
    run c (ps ++ [p]) f A ≤ run c (ps ++ [p]) g A := by
  induction ps generalizing A with
  | nil =>
    change StrongKDesign.layerStep c p f A ≤ StrongKDesign.layerStep c p g A
    rw [TorusWeak.step_eq, TorusWeak.step_eq]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => ?_) (pow_nonneg hc _)
    exact h _ (hI p (by simp) A S hA (mem_powerset.1 hS)) (outcome_closed hp)
  | cons q ps ih =>
    change StrongKDesign.layerStep c q (run c (ps ++ [p]) f) A ≤ StrongKDesign.layerStep c q (run c (ps ++ [p]) g) A
    rw [TorusWeak.step_eq, TorusWeak.step_eq]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => ?_) (pow_nonneg hc _)
    exact ih (fun g' hg' => hI g' (List.mem_cons_of_mem _ hg'))
      (hI q (by simp) A S hA (mem_powerset.1 hS))

end StrongDesign.GridAdditive.Side

end
