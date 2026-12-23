import StrongKDesign.Tools.ScaleChain.ClassDefs

/-!
# Classes of sites at a cut level: the counting lemmas

The definitions are in
`StrongKDesign/Tools/ScaleChain/ClassDefs.lean`. A class need not induce a connected subgraph of `G`, and no lemma
here says that it does.

## Main results

* `linked_equivalence`, `linked_anti`: the relation `Linked G κ` is an equivalence relation, coarser for smaller `κ`.
* `cls_eq_univ`: at a cut level that is at most the minimum cut there is one class.
* `le_card_bd_of_ssubset`: a nonempty proper part of a class has at least `κ` boundary edges.
* `card_crossEdges_le`: there are at most `κ (r - 1)` edges between different classes, `r` the number of classes.
* `sum_card_bd_classes_le`: the boundaries of the classes have at most `2 |crossEdges G κ|` elements in total.
* `exists_linkEdges`: on a connected graph some `r - 1` crossing edges meet the boundary of every nonempty proper
  union of classes.
* `card_inactive_le`: at most `(mult + a²) κ r` blocks are not active.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## The equivalence relation -/

/-- A set and its complement have the same number of boundary edges. -/
theorem card_bd_compl (A : Finset V) : (bd G Aᶜ).card = (bd G A).card := by
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨a1, a2, a3⟩ := mem_bd.1 hp
    exact mem_bd.2 ⟨by simpa using a2, by simpa using a1, a3.symm⟩
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    obtain ⟨a1, a2, a3⟩ := mem_bd.1 hp
    exact ⟨(p.2, p.1), mem_bd.2 ⟨by simpa using a2, by simpa using a1, a3.symm⟩, rfl⟩

/-- `Linked G κ` is an equivalence relation. -/
theorem linked_equivalence (κ : ℕ) : Equivalence (Linked G κ) where
  refl _ _ hx hy := absurd hx hy
  symm {x y} h A hy hx := by
    rw [← card_bd_compl]
    exact h Aᶜ (mem_compl.2 hx) (by simpa using hy)
  trans {x y z} hxy hyz A hx hz := by
    by_cases hy : y ∈ A
    · exact hyz A hy hz
    · exact hxy A hx hy

variable {G}

/-- Sites linked at a cut level are linked at every smaller one. -/
theorem linked_anti {κ κ' : ℕ} (h : κ ≤ κ') {x y : V} (hxy : Linked G κ' x y) : Linked G κ x y :=
  fun A hx hy => h.trans (hxy A hx hy)

theorem mem_cls {κ : ℕ} {x y : V} : y ∈ cls G κ x ↔ Linked G κ x y := by
  simp [cls]

theorem self_mem_cls (κ : ℕ) (x : V) : x ∈ cls G κ x := mem_cls.2 ((linked_equivalence G κ).refl x)

theorem cls_eq_iff {κ : ℕ} {x y : V} : cls G κ x = cls G κ y ↔ Linked G κ x y := by
  have e := linked_equivalence G κ
  constructor
  · intro h
    exact mem_cls.1 (h ▸ self_mem_cls κ y)
  · intro h
    ext z
    rw [mem_cls, mem_cls]
    exact ⟨fun hz => e.trans (e.symm h) hz, fun hz => e.trans h hz⟩

theorem cls_eq_of_mem {κ : ℕ} {x y : V} (h : y ∈ cls G κ x) : cls G κ y = cls G κ x :=
  (cls_eq_iff.2 (mem_cls.1 h)).symm

theorem cls_mem_classes (κ : ℕ) (x : V) : cls G κ x ∈ classes G κ :=
  mem_image_of_mem _ (mem_univ x)

theorem mem_classes {κ : ℕ} {S : Finset V} : S ∈ classes G κ ↔ ∃ x, cls G κ x = S := by
  simp [classes]

theorem mem_crossEdges {κ : ℕ} {x y : V} :
    s(x, y) ∈ crossEdges G κ ↔ G.Adj x y ∧ ¬ Linked G κ x y := by
  simp only [crossEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨x, y, rfl, h⟩⟩
  rintro ⟨u, v, huv, h⟩
  rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact fun h' => h ((linked_equivalence G κ).symm h')

/-- At a cut level that is at most the minimum cut there is only one class. -/
theorem cls_eq_univ {c : ℕ} (hc : ∀ A : Finset V, A.Nonempty → A ≠ univ → c ≤ (bd G A).card) (x : V) :
    cls G c x = univ := by
  refine eq_univ_of_forall fun y => mem_cls.2 fun A hx hy => hc A ⟨x, hx⟩ ?_
  rintro rfl
  exact hy (mem_univ y)

/-- A nonempty proper part of a class has at least `κ` boundary edges. -/
theorem le_card_bd_of_ssubset {κ : ℕ} {x : V} {A : Finset V} (hA : A.Nonempty) (hAS : A ⊂ cls G κ x) :
    κ ≤ (bd G A).card := by
  obtain ⟨hsub, hnot⟩ := hAS
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv, hvA⟩ := not_subset.1 hnot
  have e := linked_equivalence G κ
  exact e.trans (e.symm (mem_cls.1 (hsub hu))) (mem_cls.1 hv) A hu hvA

/-- A set with fewer than `κ` boundary edges is a union of classes. -/
theorem cls_subset_of_card_bd_lt {κ : ℕ} {A : Finset V} (h : (bd G A).card < κ) {x : V} (hx : x ∈ A) :
    cls G κ x ⊆ A := by
  intro y hy
  by_contra hyA
  exact absurd (mem_cls.1 hy A hx hyA) (not_le.2 h)

/-! ## Counting the crossing edges -/

variable (G)

open Classical in
/-- The edges that join different classes of a set `X` of classes. -/
def crossIn (κ : ℕ) (X : Finset (Finset V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun z => ∃ x y, z = s(x, y) ∧ cls G κ x ∈ X ∧ cls G κ y ∈ X ∧ ¬ Linked G κ x y

variable {G}

/-- One separating set cuts the crossing edges of `X` into those of two parts and at most `|∂A|` more. -/
theorem crossIn_subset {κ : ℕ} {A : Finset V} (hA : (bd G A).card < κ) (X : Finset (Finset V)) :
    crossIn G κ X ⊆ (crossIn G κ (X.filter fun S => S ⊆ A) ∪ crossIn G κ (X.filter fun S => ¬ S ⊆ A)) ∪
      (bd G A).image fun p => s(p.1, p.2) := by
  classical
  intro z hz
  obtain ⟨hzE, x, y, rfl, hx, hy, hxy⟩ := mem_filter.1 hz
  have hadj : G.Adj x y := by simpa using hzE
  have hin : ∀ u, u ∈ A → cls G κ u ⊆ A := fun u hu => cls_subset_of_card_bd_lt hA hu
  have hout : ∀ u, u ∉ A → ¬ cls G κ u ⊆ A := fun u hu h => hu (h (self_mem_cls κ u))
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hzE, x, y, rfl, mem_filter.2 ⟨hx, hin x hxA⟩,
      mem_filter.2 ⟨hy, hin y hyA⟩, hxy⟩))
  · exact mem_union_right _ (mem_image.2 ⟨(x, y), mem_bd.2 ⟨hxA, hyA, hadj⟩, rfl⟩)
  · exact mem_union_right _ (mem_image.2 ⟨(y, x), mem_bd.2 ⟨hyA, hxA, hadj.symm⟩, Sym2.eq_swap⟩)
  · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hzE, x, y, rfl, mem_filter.2 ⟨hx, hout x hxA⟩,
      mem_filter.2 ⟨hy, hout y hyA⟩, hxy⟩))

/-- At most `κ (|X| - 1)` edges join different classes of a nonempty set `X` of classes. -/
theorem card_crossIn_add_le (κ : ℕ) : ∀ (m : ℕ) (X : Finset (Finset V)), X.card = m → X.Nonempty →
    X ⊆ classes G κ → (crossIn G κ X).card + κ ≤ κ * m := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X hXm hX hXc
    by_cases h1 : X.card = 1
    · obtain ⟨S, rfl⟩ := card_eq_one.1 h1
      have h0 : crossIn G κ {S} = ∅ := by
        refine filter_eq_empty_iff.2 ?_
        rintro z - ⟨x, y, -, hx, hy, hxy⟩
        exact hxy (cls_eq_iff.1 ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm))
      rw [h0, ← hXm, h1, card_empty, zero_add, mul_one]
    · have h2 : 1 < X.card := lt_of_le_of_ne hX.card_pos (Ne.symm h1)
      obtain ⟨S, hS, T, hT, hST⟩ := one_lt_card.1 h2
      obtain ⟨x, rfl⟩ := mem_classes.1 (hXc hS)
      obtain ⟨y, rfl⟩ := mem_classes.1 (hXc hT)
      have hxy : ¬ Linked G κ x y := fun h => hST (cls_eq_iff.2 h)
      obtain ⟨A, hxA, hyA, hA⟩ : ∃ A : Finset V, x ∈ A ∧ y ∉ A ∧ (bd G A).card < κ := by
        by_contra hcon
        push Not at hcon
        exact hxy hcon
      have hn1 : (X.filter fun S => S ⊆ A).Nonempty :=
        ⟨_, mem_filter.2 ⟨hS, cls_subset_of_card_bd_lt hA hxA⟩⟩
      have hn2 : (X.filter fun S => ¬ S ⊆ A).Nonempty :=
        ⟨_, mem_filter.2 ⟨hT, fun h => hyA (h (self_mem_cls κ y))⟩⟩
      have hsum := card_filter_add_card_filter_not (s := X) (fun S => S ⊆ A)
      have p1 := hn1.card_pos
      have p2 := hn2.card_pos
      have i1 := ih _ (by omega) _ rfl hn1 ((filter_subset _ _).trans hXc)
      have i2 := ih _ (by omega) _ rfl hn2 ((filter_subset _ _).trans hXc)
      have hc := (card_le_card (crossIn_subset hA X)).trans (card_union_le _ _)
      have hc1 := card_union_le (crossIn G κ (X.filter fun S => S ⊆ A)) (crossIn G κ (X.filter fun S => ¬ S ⊆ A))
      have hc2 : ((bd G A).image fun p => s(p.1, p.2)).card ≤ (bd G A).card := card_image_le
      have hm : κ * m = κ * (X.filter fun S => S ⊆ A).card + κ * (X.filter fun S => ¬ S ⊆ A).card := by
        rw [← mul_add, hsum, hXm]
      omega

variable (G)

/-- At most `κ (r - 1)` edges join different classes, `r` the number of classes. -/
theorem card_crossEdges_le [Nonempty V] (κ : ℕ) :
    (crossEdges G κ).card ≤ κ * ((classes G κ).card - 1) := by
  classical
  have hne : (classes G κ).Nonempty := ⟨_, cls_mem_classes κ (Classical.arbitrary V)⟩
  have h := card_crossIn_add_le (G := G) κ _ _ rfl hne Subset.rfl
  have hsub : crossEdges G κ ⊆ crossIn G κ (classes G κ) := by
    intro z hz
    obtain ⟨hzE, x, y, hz', hxy⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hzE, x, y, hz', cls_mem_classes κ x, cls_mem_classes κ y, hxy⟩
  have h2 := card_le_card hsub
  rw [Nat.mul_sub, mul_one]
  omega

/-- The boundaries of the classes contain each crossing edge at most twice. -/
theorem sum_card_bd_classes_le (κ : ℕ) :
    ∑ S ∈ classes G κ, (bd G S).card ≤ 2 * (crossEdges G κ).card := by
  have hdisj : ∀ S ∈ classes G κ, ∀ T ∈ classes G κ, S ≠ T → Disjoint (bd G S) (bd G T) := by
    intro S hS T hT hST
    obtain ⟨x, rfl⟩ := mem_classes.1 hS
    obtain ⟨y, rfl⟩ := mem_classes.1 hT
    refine disjoint_left.2 fun p hp hp' => hST ?_
    rw [← cls_eq_of_mem (mem_bd.1 hp).1, cls_eq_of_mem (mem_bd.1 hp').1]
  rw [← card_biUnion hdisj]
  refine card_le_mul_card_image_of_maps_to (f := fun p : V × V => s(p.1, p.2)) ?_ 2 ?_
  · rintro ⟨x, y⟩ hp
    obtain ⟨S, hS, hp⟩ := mem_biUnion.1 hp
    obtain ⟨u, rfl⟩ := mem_classes.1 hS
    obtain ⟨h1, h2, h3⟩ := mem_bd.1 hp
    refine mem_crossEdges.2 ⟨h3, fun h => h2 ?_⟩
    rw [← cls_eq_of_mem h1]
    exact mem_cls.2 h
  · intro z _
    induction z using Sym2.ind with
    | _ u v =>
      refine (card_le_card (t := {(u, v), (v, u)}) ?_).trans card_le_two
      rintro ⟨x, y⟩ hp
      have h := (mem_filter.1 hp).2
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
      · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 h2)))

/-! ## Edges that link the classes -/

/-- Induction for `exists_linkEdges`: `m` classes with `m - 1` crossing edges that meet the boundary of every union
of classes `W` that contains the first site `x₀` and misses one of the `m` classes. -/
theorem exists_linkEdges_aux (hconn : G.Connected) (κ : ℕ) (x₀ : V) (m : ℕ) (hm : m + 1 ≤ (classes G κ).card) :
    ∃ X ⊆ classes G κ, ∃ F ⊆ crossEdges G κ, X.card = m + 1 ∧ F.card ≤ m ∧ cls G κ x₀ ∈ X ∧
      ∀ W : Finset V, x₀ ∈ W → (∀ x ∈ W, cls G κ x ⊆ W) → ∀ u, u ∉ W → cls G κ u ∈ X →
        ∃ p ∈ bd G W, s(p.1, p.2) ∈ F := by
  classical
  induction m with
  | zero =>
    refine ⟨{cls G κ x₀}, by simpa using cls_mem_classes κ x₀, ∅, empty_subset _, by simp, by simp, by simp, ?_⟩
    intro W hx₀ hW u hu huX
    refine absurd (hW x₀ hx₀ ?_) hu
    rw [← mem_singleton.1 huX]
    exact self_mem_cls κ u
  | succ m ih =>
    obtain ⟨X, hX, F, hF, hXm, hFm, hx₀, hlink⟩ := ih (by omega)
    obtain ⟨T, hT, hTX⟩ := exists_mem_notMem_of_card_lt_card (show X.card < (classes G κ).card by omega)
    obtain ⟨v, rfl⟩ := mem_classes.1 hT
    obtain ⟨⟨a, b⟩, hp⟩ := bd_nonempty G hconn (A := univ.filter fun x => cls G κ x ∈ X)
      (by simpa using hx₀) (by simpa using hTX)
    obtain ⟨ha, hb, hab⟩ := mem_bd.1 hp
    replace ha : cls G κ a ∈ X := by simpa using ha
    replace hb : cls G κ b ∉ X := by simpa using hb
    refine ⟨insert (cls G κ b) X, insert_subset (cls_mem_classes κ b) hX, insert s(a, b) F,
      insert_subset (mem_crossEdges.2 ⟨hab, fun h => hb (cls_eq_iff.2 h ▸ ha)⟩) hF, ?_, ?_,
      mem_insert_of_mem hx₀, ?_⟩
    · rw [card_insert_of_notMem hb, hXm]
    · exact (card_insert_le _ _).trans (by omega)
    · intro W hxW hW u hu huX
      have old : ∀ w, w ∉ W → cls G κ w ∈ X → ∃ p ∈ bd G W, s(p.1, p.2) ∈ insert s(a, b) F := fun w hw hwX => by
        obtain ⟨p, h1, h2⟩ := hlink W hxW hW w hw hwX
        exact ⟨p, h1, mem_insert_of_mem h2⟩
      rcases mem_insert.1 huX with h | h
      · have hbW : b ∉ W := fun hbW => hu (hW b hbW (h ▸ self_mem_cls κ u))
        by_cases haW : a ∈ W
        · exact ⟨(a, b), mem_bd.2 ⟨haW, hbW, hab⟩, mem_insert_self _ _⟩
        · exact old a haW ha
      · exact old u hu h

/-- On a connected graph there are at most `r - 1` crossing edges, `r` the number of classes, such that
every nonempty proper union of classes has one of them in its boundary. -/
theorem exists_linkEdges (hconn : G.Connected) (κ : ℕ) :
    ∃ F ⊆ crossEdges G κ, F.card + 1 ≤ (classes G κ).card ∧
      ∀ W : Finset V, W.Nonempty → W ≠ univ → (∀ x ∈ W, cls G κ x ⊆ W) → ∃ p ∈ bd G W, s(p.1, p.2) ∈ F := by
  obtain ⟨x₀⟩ := hconn.nonempty
  have hpos : 0 < (classes G κ).card := card_pos.2 ⟨_, cls_mem_classes κ x₀⟩
  obtain ⟨X, hX, F, hF, hXm, hFm, -, hlink⟩ :=
    exists_linkEdges_aux G hconn κ x₀ ((classes G κ).card - 1) (by omega)
  have hXe : X = classes G κ := eq_of_subset_of_card_le hX (by omega)
  subst hXe
  refine ⟨F, hF, by omega, fun W hne huniv hW => ?_⟩
  by_cases hx : x₀ ∈ W
  · obtain ⟨u, hu⟩ : ∃ u, u ∉ W := by
      by_contra h
      push Not at h
      exact huniv (eq_univ_of_forall h)
    exact hlink W hx hW u hu (cls_mem_classes κ u)
  · obtain ⟨u, hu⟩ := hne
    have hWc : ∀ x ∈ Wᶜ, cls G κ x ⊆ Wᶜ := by
      intro x hx y hy
      refine mem_compl.2 fun hyW => mem_compl.1 hx (hW y hyW ?_)
      rw [cls_eq_of_mem hy]
      exact self_mem_cls κ x
    obtain ⟨p, hp, hpF⟩ := hlink Wᶜ (mem_compl.2 hx) hWc u (by simpa using hu) (cls_mem_classes κ u)
    obtain ⟨h1, h2, h3⟩ := mem_bd.1 hp
    exact ⟨(p.2, p.1), mem_bd.2 ⟨by simpa using h2, by simpa using h1, h3.symm⟩, by rwa [Sym2.eq_swap]⟩

/-! ## Inactive blocks -/

variable {G}

/-- A connected set of edges of `G` without crossing edges lies in one class. -/
theorem subset_cls_of_connOn {κ : ℕ} {Γ : Finset (Sym2 V)} {U : Finset V} (h : ConnOn Γ U)
    (hsub : (↑Γ : Set (Sym2 V)) ⊆ G.edgeSet) (hcross : ∀ e ∈ Γ, e ∉ crossEdges G κ) {x : V} (hx : x ∈ U) :
    U ⊆ cls G κ x := by
  have e := linked_equivalence G κ
  intro y hy
  obtain ⟨p⟩ := h.2.2 x hx y hy
  refine mem_cls.2 ?_
  clear hx hy
  induction p with
  | nil => exact e.refl _
  | cons hadj _ ih =>
    refine e.trans ?_ ih
    have hm := ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1
    by_contra hl
    exact hcross _ hm (mem_crossEdges.2 ⟨hsub hm, hl⟩)

/-- A block that is not active contains a crossing edge or is a class. -/
theorem crossing_or_class_of_not_act {a mult κ K : ℕ} (B : Blocks G a mult) (haK : a < K) {g : Sym2 V}
    (hg : g ∈ G.edgeFinset) (h : ¬ Act G κ K (B.A g)) :
    (∃ e ∈ crossEdges G κ, e ∈ B.Γ g) ∨ B.A g ∈ classes G κ := by
  by_cases hc : ∃ e ∈ crossEdges G κ, e ∈ B.Γ g
  · exact Or.inl hc
  · right
    push Not at hc
    have hconn := B.conn g hg
    obtain ⟨x, hx⟩ : (B.A g).Nonempty := by
      induction g using Sym2.ind with
      | _ u v => exact ⟨u, (hconn.2.1 u).2 ⟨_, B.self _ hg, Sym2.mem_mk_left u v⟩⟩
    have hsub := subset_cls_of_connOn hconn (B.sub g hg) (fun e he he' => hc e he' he) hx
    refine mem_classes.2 ⟨x, ?_⟩
    by_contra hne
    exact h ⟨⟨x, hx⟩, (B.card_le g hg).trans_lt haK, x, hsub.ssubset_of_ne (Ne.symm hne)⟩

open Classical in
/-- At most `(mult + a²) κ r` blocks are not active, `r` the number of classes. -/
theorem card_inactive_le [Nonempty V] {a mult κ K : ℕ} (B : Blocks G a mult) (hκ : 1 ≤ κ) (haK : a < K) :
    (G.edgeFinset.filter fun g => ¬ Act G κ K (B.A g)).card ≤ (mult + a ^ 2) * (κ * (classes G κ).card) := by
  have hsub : (G.edgeFinset.filter fun g => ¬ Act G κ K (B.A g)) ⊆
      ((crossEdges G κ).biUnion fun e => G.edgeFinset.filter fun g => e ∈ B.Γ g) ∪
        (classes G κ).biUnion fun S => G.edgeFinset.filter fun g => B.A g = S := by
    intro g hg
    obtain ⟨hgE, hgA⟩ := mem_filter.1 hg
    rcases crossing_or_class_of_not_act B haK hgE hgA with ⟨e, he, hge⟩ | h
    · exact mem_union_left _ (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨hgE, hge⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨_, h, mem_filter.2 ⟨hgE, rfl⟩⟩)
  have h1 : ((crossEdges G κ).biUnion fun e => G.edgeFinset.filter fun g => e ∈ B.Γ g).card ≤
      (crossEdges G κ).card * mult := card_biUnion_le_card_mul _ _ _ fun e _ => B.mult_le e
  have h2 : ((classes G κ).biUnion fun S => G.edgeFinset.filter fun g => B.A g = S).card ≤
      (classes G κ).card * a ^ 2 := by
    refine card_biUnion_le_card_mul _ _ _ fun S _ => ?_
    by_cases hS : S.card ≤ a
    · have hs : (G.edgeFinset.filter fun g => B.A g = S) ⊆ (S ×ˢ S).image fun p => s(p.1, p.2) := by
        intro g hg
        obtain ⟨hgE, hgS⟩ := mem_filter.1 hg
        have hc := (B.conn g hgE).2.1
        have hself := B.self g hgE
        induction g using Sym2.ind with
        | _ u v =>
          refine mem_image.2 ⟨(u, v), mem_product.2 ⟨?_, ?_⟩, rfl⟩
          · exact hgS ▸ (hc u).2 ⟨_, hself, Sym2.mem_mk_left u v⟩
          · exact hgS ▸ (hc v).2 ⟨_, hself, Sym2.mem_mk_right u v⟩
      refine (card_le_card hs).trans (card_image_le.trans ?_)
      rw [card_product, ← sq]
      exact Nat.pow_le_pow_left hS 2
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun g hg hgS => hS ?_)).le.trans (Nat.zero_le _)
      exact hgS ▸ B.card_le g hg
  have h3 : (crossEdges G κ).card ≤ κ * (classes G κ).card :=
    (card_crossEdges_le G κ).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h4 : (classes G κ).card ≤ κ * (classes G κ).card := Nat.le_mul_of_pos_left _ hκ
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (crossEdges G κ).card * mult + (classes G κ).card * a ^ 2 :=
        (card_union_le _ _).trans (Nat.add_le_add h1 h2)
    _ ≤ κ * (classes G κ).card * mult + κ * (classes G κ).card * a ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h4)
    _ = (mult + a ^ 2) * (κ * (classes G κ).card) := by ring

end StrongKDesign.ScaleChain

end
