import Designs.Weak.Relative.HigherMoments.Sweeps.Projections

/-!
# The exponential weight for a sweep on two copies of the graph

The matrices of the maps `X ↦ 𝔼 U^{⊗k} X (U^{⊗k})†` are studied on `N = n + n` sites, a left and a right copy of the graph.
`dblSweep B` consists of the sweep `B` on the left copy and the reversed sweep on the right copy. Along the depth-first
order of a spanning tree the sites of each copy form a chain, and consecutive sites are joined by a path of at most four
sites (`VPath`). The cones of these paths in a sweep of at most `χ` layers have bounded size, and every cone meets a bounded
number of other cones. So a bounded number of colours is enough in `conj_wBlk_le_one`.

## Main results

* `exists_greedy`: a finite graph with at most `M` neighbours of every vertex has a colouring with the colours `0, …, M`.
* `cone_subset_near`, `card_near_le`: size of cones for circuits with layers.
* `conj_weight_le_one`: **Lemma 13.1**, `S† W S ≤ 1`, with `S` the operator of `dblSweep B` and
  `W = wBlk (1 + α) (wBlk (1 + α) 1 bs₂) bs₁`, where `α = wα D χ γ > 0` depends only on the degree bound `D`, the number `χ` of
  layers and the gap `γ`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

/-! ## Greedy colouring -/

theorem exists_greedy {J : Type*} [DecidableEq J] (R : J → J → Prop) [∀ i, DecidablePred (R i)]
    (hR : ∀ i j, R i j → R j i) (M : ℕ) : ∀ S : Finset J, (∀ i ∈ S, (S.filter (R i)).card ≤ M) →
      ∃ c : J → ℕ, (∀ i ∈ S, c i ≤ M) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j → c i ≠ c j := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp, by simp⟩
  | insert a S ha ih =>
    intro h
    obtain ⟨c, hc1, hc2⟩ := ih fun i hi => (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert a S))).trans (h i (Finset.mem_insert_of_mem hi))
    have hlt : ((S.filter (R a)).image c).card < (Finset.range (M + 1)).card := by
      rw [Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a S))).trans
        (h a (Finset.mem_insert_self a S))
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update c a x, fun i hi => ?_, fun i hi j hj hij hr => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
        exact hc1 i hi
    · have key : ∀ j ∈ S, R a j → x ≠ c j := fun j hj hr e =>
        hx' (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hr⟩, e.symm⟩)
      rcases Finset.mem_insert.1 hi with rfl | hiS
      · have hj := Finset.mem_of_mem_insert_of_ne hj hij.symm
        rw [Function.update_self, Function.update_of_ne hij.symm]
        exact key j hj hr
      · have hia : i ≠ a := ne_of_mem_of_not_mem hiS ha
        rw [Function.update_of_ne hia]
        rcases Finset.mem_insert.1 hj with hja | hj
        · subst hja
          rw [Function.update_self]
          exact (key i hiS (hR _ _ hr)).symm
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]
          exact hc2 i hiS j hj hij hr

/-! ## Indexed links -/

section Indexed

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] {V : Type*} [DecidableEq V]
  {E : Finset V → 𝒜}

/-- `conj_wBlk_le_one` for links that are indexed by a finite type, with a bound `M` for the number of cones that meet a
given cone in place of the colouring. -/
theorem conj_wBlk_le_one_indexed (hE : TwirlFam E) {good : Finset V → Prop} (hglue : GlueHyp E good) {γ : ℝ}
    (hγ : 0 < γ) (hgap : GapHyp E γ) {K ζ α : ℝ} (hK0 : 0 ≤ K) (hK : ζ * K ≤ 1) (hα : 0 ≤ α) (l : List (Finset V))
    {J : Type*} [Fintype J] [DecidableEq J] (lkJ : J → V × V) (hinj : Function.Injective lkJ) (segJ : J → Finset V)
    (hseg : ∀ j, pr (lkJ j) ⊆ segJ j) {M : ℕ}
    (hM : ∀ i, (Finset.univ.filter fun j => ¬ Disjoint (cone (segJ i) l) (cone (segJ j) l)).card ≤ M)
    (hl : ∀ j, LinkLe E K l (segJ j) (lkJ j)) (hαζ : (1 + 32 * α / γ) ^ 2 ^ M ≤ 1 + ζ)
    (bs₁ bs₂ : List (List V)) (hb₁ : BlksOK good bs₁) (hb₂ : BlksOK good bs₂)
    (hs₂ : bs₂.flatten.Nodup) (hs₁ : SiteOK bs₂.flatten.toFinset bs₁.flatten)
    (hlinks : ∀ e ∈ links bs₁.flatten ++ links bs₂.flatten, ∃ j, lkJ j = e) :
    star (opL E l) * wBlk E (1 + α) (wBlk E (1 + α) 1 (bs₂.map List.toFinset)) (bs₁.map List.toFinset) * opL E l ≤
      1 := by
  classical
  obtain ⟨c, hc1, hc2⟩ := exists_greedy (fun i j => ¬ Disjoint (cone (segJ i) l) (cone (segJ j) l))
    (fun i j h h' => h h'.symm) M Finset.univ (fun i _ => hM i)
  let seg : V × V → Finset V := fun e => if h : ∃ j, lkJ j = e then segJ h.choose else pr e
  let col : V × V → ℕ := fun e => if h : ∃ j, lkJ j = e then c h.choose else 0
  have hseg1 : ∀ j, seg (lkJ j) = segJ j := fun j => by
    have h : ∃ j', lkJ j' = lkJ j := ⟨j, rfl⟩
    simp only [seg, h, dite_true]
    exact congrArg segJ (hinj h.choose_spec)
  have hcol1 : ∀ j, col (lkJ j) = c j := fun j => by
    have h : ∃ j', lkJ j' = lkJ j := ⟨j, rfl⟩
    simp only [col, h, dite_true]
    exact congrArg c (hinj h.choose_spec)
  refine conj_wBlk_le_one hE hglue hγ hgap hK0 hK hα seg (fun e => ?_) l M col hαζ bs₁ bs₂ hb₁ hb₂ hs₂ hs₁ ?_ ?_ ?_
  · by_cases h : ∃ j, lkJ j = e
    · obtain ⟨j, rfl⟩ := h
      rw [hseg1]
      exact hseg j
    · simp only [seg, h, dite_false]
      exact subset_rfl
  · intro e he
    obtain ⟨j, rfl⟩ := hlinks e he
    rw [hcol1]
    exact lt_of_le_of_lt (hc1 j (Finset.mem_univ j)) Nat.lt_two_pow_self
  · intro e he f hf hd hcc
    obtain ⟨i, rfl⟩ := hlinks e he
    obtain ⟨j, rfl⟩ := hlinks f hf
    rw [hcol1, hcol1] at hcc
    rw [hseg1, hseg1]
    have hij : i ≠ j := by
      rintro rfl
      rw [disjoint_self] at hd
      have : (lkJ i).1 ∈ pr (lkJ i) := by simp [pr]
      rw [hd] at this
      simp at this
    by_contra hn
    exact hc2 i (Finset.mem_univ i) j (Finset.mem_univ j) hij hn hcc
  · intro e he
    obtain ⟨j, rfl⟩ := hlinks e he
    rw [hseg1]
    exact hl j

end Indexed

/-! ## Cones in layered circuits -/

section Near

variable {V : Type*} [DecidableEq V]

theorem cone_append (A : Finset V) (l' : List (Finset V)) : ∀ l : List (Finset V),
    cone A (l ++ l') = cone (cone A l') l
  | [] => rfl
  | e :: l => by simp only [List.cons_append, cone, cone_append A l' l]

/-- `a = x`, or a gate of `l` contains both `a` and `x`. -/
def nbr (l : List (Finset V)) (a x : V) : Prop := a = x ∨ ∃ e ∈ l, a ∈ e ∧ x ∈ e

/-- `x` is reached from `a` in `m` steps of `nbr`. -/
def near (l : List (Finset V)) : ℕ → V → V → Prop
  | 0, a, x => a = x
  | m + 1, a, x => ∃ y, near l m a y ∧ nbr l y x

omit [DecidableEq V] in
theorem nbr_symm {l : List (Finset V)} {a x : V} (h : nbr l a x) : nbr l x a := by
  rcases h with h | ⟨e, he, h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨e, he, h2, h1⟩

omit [DecidableEq V] in
theorem near_add {l : List (Finset V)} {m : ℕ} : ∀ {m' : ℕ} {a x y : V}, near l m a x → near l m' x y →
    near l (m + m') a y
  | 0, _, _, _, h, h' => by
    have h' : _ = _ := h'
    exact h' ▸ h
  | _ + 1, _, _, _, h, ⟨z, hz, hz'⟩ => ⟨z, near_add h hz, hz'⟩

omit [DecidableEq V] in
theorem near_symm {l : List (Finset V)} : ∀ {m : ℕ} {a x : V}, near l m a x → near l m x a
  | 0, _, _, h => Eq.symm h
  | m + 1, a, x, ⟨y, h, h'⟩ => by
    have h1 : near l 1 x y := ⟨x, rfl, nbr_symm h'⟩
    have := near_add h1 (near_symm h)
    rwa [Nat.add_comm] at this

theorem cone_layer (A : Finset V) : ∀ L : List (Finset V), L.Pairwise Disjoint →
    ∀ x ∈ cone A L, x ∈ A ∨ ∃ e ∈ L, x ∈ e ∧ ∃ a ∈ A, a ∈ e
  | [], _, x, hx => Or.inl hx
  | e :: L, hp, x, hx => by
    rw [List.pairwise_cons] at hp
    have ih := cone_layer A L hp.2
    have up : (x ∈ A ∨ ∃ e ∈ L, x ∈ e ∧ ∃ a ∈ A, a ∈ e) → (x ∈ A ∨ ∃ e' ∈ e :: L, x ∈ e' ∧ ∃ a ∈ A, a ∈ e') := by
      rintro (h | ⟨e', h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ h1, h2⟩
    by_cases h : Disjoint e (cone A L)
    · simp only [cone, h, ite_true] at hx
      exact up (ih x hx)
    · simp only [cone, h, ite_false] at hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact up (ih x hx)
      · obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.1 h
        refine Or.inr ⟨e, List.mem_cons_self, hx, y, ?_, hy1⟩
        rcases ih y hy2 with h | ⟨e', h1, h2, _⟩
        · exact h
        · exact absurd h2 (Finset.disjoint_left.1 (hp.1 e' h1) hy1)

/-- **Cones in a circuit with `m` layers.** -/
theorem cone_subset_near (l : List (Finset V)) (A : Finset V) : ∀ Ls : List (List (Finset V)),
    (∀ L ∈ Ls, L.Pairwise Disjoint ∧ ∀ e ∈ L, e ∈ l) → ∀ x ∈ cone A Ls.flatten, ∃ a ∈ A, near l Ls.length a x
  | [], _, x, hx => ⟨x, hx, rfl⟩
  | L :: Ls, h, x, hx => by
    rw [List.flatten_cons, cone_append] at hx
    obtain ⟨h1, h2⟩ := h L List.mem_cons_self
    have ih := cone_subset_near l A Ls (fun L' hL' => h L' (List.mem_cons_of_mem _ hL'))
    rcases cone_layer _ L h1 x hx with hx | ⟨e, he, hxe, y, hy, hye⟩
    · obtain ⟨a, ha, h3⟩ := ih x hx
      exact ⟨a, ha, x, h3, Or.inl rfl⟩
    · obtain ⟨a, ha, h3⟩ := ih y hy
      exact ⟨a, ha, y, h3, Or.inr ⟨e, h2 e he, hye, hxe⟩⟩

open Classical in
theorem card_near_le [Fintype V] {l : List (Finset V)} {d : ℕ}
    (hd : ∀ a, (Finset.univ.filter fun x => nbr l a x).card ≤ d) : ∀ (m : ℕ) (a : V),
      (Finset.univ.filter fun x => near l m a x).card ≤ d ^ m
  | 0, a => by
    rw [pow_zero]
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    have hx : a = x := (Finset.mem_filter.1 hx).2
    have hy : a = y := (Finset.mem_filter.1 hy).2
    rw [← hx, ← hy]
  | m + 1, a => by
    have hsub : (Finset.univ.filter fun x => near l (m + 1) a x) ⊆
        (Finset.univ.filter fun y => near l m a y).biUnion fun y => Finset.univ.filter fun x => nbr l y x := by
      intro x hx
      obtain ⟨y, h1, h2⟩ := (Finset.mem_filter.1 hx).2
      exact Finset.mem_biUnion.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ d fun y _ => hd y).trans ?_)
    rw [pow_succ]
    exact Nat.mul_le_mul_right d (card_near_le hd m a)

end Near

/-! ## Gates -/

section Gates

variable {n N : ℕ}

theorem mem_es {e : Edge N} {x : Fin N} : x ∈ es e ↔ OnSite x e = true := by
  rw [es, Finset.mem_insert, Finset.mem_singleton, OnSite, decide_eq_true_eq, eq_comm (a := x), eq_comm (a := x)]

theorem es_disjoint {e f : Edge N} (h : GateDisjoint e f) : Disjoint (es e) (es f) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [es, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
  rintro x (rfl | rfl) (h | h)
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

open Classical in
/-- A site has at most `D` partners. -/
theorem card_nbr_le {D : ℕ} {l : List (Edge N)} (hl : SiteLe D l) (a : Fin N) :
    (Finset.univ.filter fun x => nbr (l.map es) a x).card ≤ D + 1 := by
  let g : Edge N → Fin N := fun e => if e.1.1 = a then e.1.2 else e.1.1
  have hsub : (Finset.univ.filter fun x => nbr (l.map es) a x) ⊆
      insert a (((l.filter (OnSite a)).toFinset).image g) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_insert]
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      rcases hx with hx | ⟨e, he, h1, h2⟩
      · exact absurd hx.symm hxa
      · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        rw [Finset.mem_image]
        refine ⟨e, List.mem_toFinset.2 (List.mem_filter.2 ⟨he', mem_es.1 h1⟩), ?_⟩
        simp only [es, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        by_cases h3 : e.1.1 = a
        · simp only [g, h3, ite_true]
          rcases h2 with h2 | h2
          · exact absurd (h2.trans h3) hxa
          · exact h2.symm
        · simp only [g, h3, ite_false]
          rcases h2 with h2 | h2
          · exact h2.symm
          · rcases h1 with h1 | h1
            · exact absurd h1.symm h3
            · exact absurd (h2.trans h1.symm) hxa
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ (Finset.card_image_le.trans ((List.toFinset_card_le _).trans ?_))
  rw [← List.countP_eq_length_filter]
  exact hl a

/-- A site lies on at most `2 D` of the paths of a virtual order. -/
theorem card_seg_le {D : ℕ} {B : List (Edge n)} (hB : SiteLe D B) (VP : VPath B) (x : Fin n) :
    (Finset.univ.filter fun j : Fin (n - 1) => x ∈ Finset.univ.map (VP.seg j)).card ≤ 2 * D := by
  classical
  let A : Finset (Fin B.length) := Finset.univ.filter fun m => OnSite x (B.get m) = true
  have hA : A.card ≤ D := (card_filter_get B (OnSite x)).trans_le (hB x)
  have hsub : (Finset.univ.filter fun j : Fin (n - 1) => x ∈ Finset.univ.map (VP.seg j)) ⊆
      A.biUnion fun m => (Finset.univ.filter fun y : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        VP.gate y.1 y.2 = m).image Sigma.fst := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map] at hj
    obtain ⟨c, hc⟩ := hj
    have h2 := VP.two_le_len j
    have hi : ∃ i : Fin (VP.len j - 1), x ∈ es (blockEdge (VP.seg j) i) := by
      by_cases h : c.1 = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have : x = (blockEdge (VP.seg j) ⟨0, by omega⟩).1.1 := by
          rw [← hc]
          exact congrArg (VP.seg j) (Fin.ext h)
        rw [this]
        simp [es]
      · refine ⟨⟨c.1 - 1, by have := c.2; omega⟩, ?_⟩
        have : x = (blockEdge (VP.seg j) ⟨c.1 - 1, by have := c.2; omega⟩).1.2 := by
          rw [← hc]
          exact congrArg (VP.seg j) (Fin.ext (by show c.1 = c.1 - 1 + 1; omega))
        rw [this]
        simp [es]
    obtain ⟨i, hi⟩ := hi
    rw [Finset.mem_biUnion]
    refine ⟨VP.gate j i, ?_, Finset.mem_image.2 ⟨⟨j, i⟩, by simp, rfl⟩⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mem_es, es_eq_of_edgeSym (VP.gate_sym j i)]
    exact hi
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ 2 fun m _ =>
    Finset.card_image_le.trans (VP.cong m)).trans ?_)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 hA

/-! ## Two copies -/

/-- The left copy of the sites. -/
def inL (n : ℕ) : Fin n ↪ Fin (n + n) := Fin.castAddEmb n

/-- The right copy of the sites. -/
def inR (n : ℕ) : Fin n ↪ Fin (n + n) := Fin.natAddEmb n

theorem inL_ne_inR (x y : Fin n) : inL n x ≠ inR n y := by
  intro h
  have := congrArg Fin.val h
  simp only [inL, inR, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
  have := x.2
  omega

/-- The sweep on the left copy and the reversed sweep on the right copy. -/
def dblSweep (B : List (Edge n)) : List (Edge (n + n)) := B.map (mapE (inL n)) ++ B.reverse.map (mapE (inR n))

theorem countP_map_eq_zero (f : Fin n ↪ Fin N) (l : List (Edge n)) {y : Fin N} (hy : ∀ x, f x ≠ y) :
    (l.map (mapE f)).countP (OnSite y) = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  intro h
  have h := of_decide_eq_true h
  exact h.elim (fun h => hy _ h) fun h => hy _ h

theorem siteLe_dblSweep {D : ℕ} {B : List (Edge n)} (hB : SiteLe D B) : SiteLe D (dblSweep B) := by
  intro y
  rw [dblSweep, List.countP_append]
  by_cases h : ∃ x, inL n x = y
  · obtain ⟨x, rfl⟩ := h
    rw [countP_map_eq_zero (inR n) _ fun x' => (inL_ne_inR x x').symm, Nat.add_zero]
    exact siteLe_map _ hB _
  · rw [countP_map_eq_zero (inL n) _ fun x hx => h ⟨x, hx⟩, Nat.zero_add]
    exact siteLe_map _ hB.reverse _

theorem gatesDisjoint_symm {e f : Edge n} (h : GateDisjoint e f) : GateDisjoint f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem gatesDisjoint_mapE (f : Fin n ↪ Fin N) {e e' : Edge n} (h : GateDisjoint e e') :
    GateDisjoint (mapE f e) (mapE f e') :=
  ⟨fun a => h.1 (f.injective a), fun a => h.2.1 (f.injective a), fun a => h.2.2.1 (f.injective a),
    fun a => h.2.2.2 (f.injective a)⟩

theorem dblSweep_layers {χ : ℕ} {B : List (Edge n)}
    (hB : ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ B = Ls.flatten ∧ ∀ L ∈ Ls, L.Pairwise GateDisjoint) :
    ∃ Ls : List (List (Finset (Fin (n + n)))), Ls.length ≤ 2 * χ ∧ (dblSweep B).map es = Ls.flatten ∧
      ∀ L ∈ Ls, L.Pairwise Disjoint ∧ ∀ e ∈ L, e ∈ (dblSweep B).map es := by
  obtain ⟨Ls, h1, rfl, h3⟩ := hB
  have key : ∀ (f : Fin n ↪ Fin (n + n)) (L : List (Edge n)), L.Pairwise GateDisjoint →
      ((L.map (mapE f)).map es).Pairwise Disjoint := fun f L hL => by
    rw [List.pairwise_map, List.pairwise_map]
    exact hL.imp fun h => es_disjoint (gatesDisjoint_mapE f h)
  refine ⟨Ls.map (fun L => (L.map (mapE (inL n))).map es) ++
    (Ls.map fun L => (L.reverse.map (mapE (inR n))).map es).reverse, ?_, ?_, fun L hL => ⟨?_, fun e he => ?_⟩⟩
  · simp only [List.length_append, List.length_map, List.length_reverse]
    omega
  · rw [dblSweep, List.map_append, List.flatten_append]
    congr 1
    · rw [List.map_flatten, List.map_flatten, List.map_map]
      rfl
    · rw [List.reverse_flatten, List.map_flatten, List.map_flatten, List.map_reverse, List.map_reverse, List.map_map,
        List.map_map]
      rfl
  · rcases List.mem_append.1 hL with hL | hL
    · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
      exact key _ _ (h3 L' hL')
    · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hL)
      refine key _ _ ?_
      rw [List.pairwise_reverse]
      exact (h3 L' hL').imp fun h => gatesDisjoint_symm h
  · rw [dblSweep, List.map_append]
    rcases List.mem_append.1 hL with hL | hL
    · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
      obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he1
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_flatten.2 ⟨L', hL', he2⟩)))
    · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hL)
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
      obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he1
      refine List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_reverse.2
        (List.mem_flatten.2 ⟨L', hL', List.mem_reverse.1 he2⟩))))

end Gates

/-! ## The weight on two copies -/

section Main

variable {n q : ℕ}

/-- The bound for the number of cones that meet a given cone. -/
def coneM (D χ : ℕ) : ℕ := 4 * ((D + 1) ^ (4 * χ) * (4 * D))

/-- The parameter `α` of the exponential weight. -/
def wα (D χ : ℕ) (γ : ℝ) : ℝ := γ * Real.log (1 + γ / (3 * (2 * D : ℕ) ^ 2)) / (32 * 2 ^ coneM D χ)

theorem wα_pos {D χ : ℕ} {γ : ℝ} (hD : 1 ≤ D) (hγ : 0 < γ) : 0 < wα D χ γ := by
  have h1 : (0 : ℝ) < (2 * D : ℕ) := by exact_mod_cast (show 0 < 2 * D by omega)
  have h2 : 0 < Real.log (1 + γ / (3 * (2 * D : ℕ) ^ 2)) := Real.log_pos (by
    have : 0 < γ / (3 * ((2 * D : ℕ) : ℝ) ^ 2) := by positivity
    linarith)
  unfold wα
  positivity

/-- The chain of the sites of one copy in the virtual order. -/
def chain (f : Fin n ↪ Fin (n + n)) (v : Fin n ≃ Fin n) : List (Fin (n + n)) := List.ofFn fun i => f (v i)

theorem links_ofFn {V : Type*} : ∀ {n : ℕ} (g : Fin n → V), ∀ e ∈ links (List.ofFn g),
    ∃ (j : ℕ) (h : j + 1 < n), e = (g ⟨j, by omega⟩, g ⟨j + 1, h⟩)
  | 0, g, e, he => by simp [links] at he
  | 1, g, e, he => by simp [links] at he
  | n + 2, g, e, he => by
    rw [List.ofFn_succ, List.ofFn_succ, links] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, by omega, rfl⟩
    · rw [← List.ofFn_succ (f := fun i : Fin (n + 1) => g i.succ)] at he
      obtain ⟨j, h, rfl⟩ := links_ofFn (fun i : Fin (n + 1) => g i.succ) e he
      exact ⟨j + 1, by omega, rfl⟩

variable (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Lemma 13.1.** `S† W S ≤ 1` for one sweep on two copies of the graph and the exponential weight
`W = wBlk (1 + α) (wBlk (1 + α) 1 bs₂) bs₁`, `α = wα D χ γ`. The lists `bs₁`, `bs₂` cut the two chains into blocks of at
least `log_q (24 k²)` sites. -/
theorem conj_weight_le_one (hq : 1 ≤ q) {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k) {D χ : ℕ}
    (hD : 1 ≤ D) {B : List (Edge n)} (hBD : SiteLe D B)
    (hBL : ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ B = Ls.flatten ∧ ∀ L ∈ Ls, L.Pairwise GateDisjoint)
    (VP : VPath B) (bs₁ bs₂ : List (List (Fin (n + n)))) (h₁ : bs₁.flatten = chain (inL n) VP.v)
    (h₂ : bs₂.flatten = chain (inR n) VP.v) (hb₁ : BlksOK (GoodBlk q k) bs₁) (hb₂ : BlksOK (GoodBlk q k) bs₂) :
    star (Op (chanList (q := q) k 0 α (dblSweep B))) *
        wBlk (twE k α q) (1 + wα D χ γ) (wBlk (twE k α q) (1 + wα D χ γ) 1 (bs₂.map List.toFinset))
          (bs₁.map List.toFinset) *
      Op (chanList (q := q) k 0 α (dblSweep B)) ≤ 1 := by
  classical
  rw [← opL_map_es]
  set l := (dblSweep B).map es with hl
  let f : Bool → (Fin n ↪ Fin (n + n)) := fun b => if b then inL n else inR n
  let lkJ : Bool × Fin (n - 1) → Fin (n + n) × Fin (n + n) := fun j =>
    (f j.1 (VP.v ⟨j.2, by omega⟩), f j.1 (VP.v ⟨j.2 + 1, by omega⟩))
  let segJ : Bool × Fin (n - 1) → Finset (Fin (n + n)) := fun j => Finset.univ.map ((VP.seg j.2).trans (f j.1))
  have h2D : (0 : ℝ) < (2 * D : ℕ) := by exact_mod_cast (show 0 < 2 * D by omega)
  have hinj : Function.Injective lkJ := by
    rintro ⟨b, i⟩ ⟨b', j⟩ h
    have h1 : f b (VP.v ⟨i, by omega⟩) = f b' (VP.v ⟨j, by omega⟩) := congrArg Prod.fst h
    have hb : b = b' := by
      cases b <;> cases b'
      · rfl
      · exact absurd h1.symm (inL_ne_inR _ _)
      · exact absurd h1 (inL_ne_inR _ _)
      · rfl
    subst hb
    have h2 := congrArg Fin.val (VP.v.injective ((f b).injective h1))
    exact Prod.ext rfl (Fin.ext h2)
  have hends : ∀ j : Bool × Fin (n - 1), (lkJ j).1 ∈ Set.range ((VP.seg j.2).trans (f j.1)) ∧
      (lkJ j).2 ∈ Set.range ((VP.seg j.2).trans (f j.1)) := by
    rintro ⟨b, j⟩
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := VP.ends_mem j
    exact ⟨⟨a, congrArg (f b) ha⟩, ⟨c, congrArg (f b) hc⟩⟩
  have hgates : ∀ (j : Bool × Fin (n - 1)) (i : Fin (VP.len j.2 - 1)),
      edgeSym (blockEdge ((VP.seg j.2).trans (f j.1)) i) ∈ (dblSweep B).map edgeSym := by
    rintro ⟨b, j⟩ i
    have h1 : edgeSym (mapE (f b) (B.get (VP.gate j i))) = edgeSym (blockEdge ((VP.seg j).trans (f b)) i) := by
      rw [edgeSym_mapE, VP.gate_sym j i]
      rfl
    rw [← h1]
    refine List.mem_map_of_mem ?_
    have hm : B.get (VP.gate j i) ∈ B := List.get_mem _ _
    cases b
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_reverse.2 hm))
    · exact List.mem_append_left _ (List.mem_map_of_mem hm)
  obtain ⟨Ls, hL1, hL2, hL3⟩ := dblSweep_layers hBL
  -- the number of cones that meet a given cone
  have hM : ∀ i, (Finset.univ.filter fun j => ¬ Disjoint (cone (segJ i) l) (cone (segJ j) l)).card ≤ coneM D χ := by
    intro i
    have hcone : ∀ j, ∀ x ∈ cone (segJ j) l, ∃ a ∈ segJ j, near l Ls.length a x := by
      intro j x hx
      rw [hl, hL2] at hx
      exact cone_subset_near l (segJ j) Ls hL3 x hx
    have hsub : (Finset.univ.filter fun j => ¬ Disjoint (cone (segJ i) l) (cone (segJ j) l)) ⊆
        (segJ i).biUnion fun a => (Finset.univ.filter fun a' => near l (Ls.length + Ls.length) a a').biUnion fun a' =>
          Finset.univ.filter fun j => a' ∈ segJ j := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 hj
      obtain ⟨a, ha, h1⟩ := hcone i x hx1
      obtain ⟨a', ha', h2⟩ := hcone j x hx2
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha, a', near_add h1 (near_symm h2), ha'⟩
    have hcount : ∀ a', (Finset.univ.filter fun j => a' ∈ segJ j).card ≤ 4 * D := by
      intro a'
      have hhalf : ∀ b : Bool, (Finset.univ.filter fun j : Fin (n - 1) => a' ∈ segJ (b, j)).card ≤ 2 * D := by
        intro b
        by_cases h : ∃ x, f b x = a'
        · obtain ⟨x, rfl⟩ := h
          refine le_trans (Finset.card_le_card fun j hj => ?_) (card_seg_le hBD VP x)
          simp only [segJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.trans_apply, (f b).injective.eq_iff] at hj ⊢
          exact hj
        · rw [Finset.card_eq_zero.2]
          · exact Nat.zero_le _
          · refine Finset.filter_eq_empty_iff.2 fun j _ hj => ?_
            simp only [segJ, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply] at hj
            obtain ⟨c, hc⟩ := hj
            exact h ⟨_, hc⟩
      have hsub2 : (Finset.univ.filter fun j => a' ∈ segJ j) ⊆
          (Finset.univ : Finset Bool).biUnion fun b =>
            (Finset.univ.filter fun j : Fin (n - 1) => a' ∈ segJ (b, j)).image (Prod.mk b) := by
        rintro ⟨b, j⟩ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_biUnion]
        exact ⟨b, Finset.mem_univ b, Finset.mem_image.2 ⟨j, by simpa using hj, rfl⟩⟩
      refine (Finset.card_le_card hsub2).trans ((Finset.card_biUnion_le_card_mul _ _ (2 * D) fun b _ =>
        Finset.card_image_le.trans (hhalf b)).trans ?_)
      rw [Finset.card_univ, Fintype.card_bool]
      omega
    have hseg4 : (segJ i).card ≤ 4 := by
      simp only [segJ, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact VP.len_le_four i.2
    have hnear : ∀ a, (Finset.univ.filter fun a' => near l (Ls.length + Ls.length) a a').card ≤ (D + 1) ^ (4 * χ) :=
      fun a => (card_near_le (card_nbr_le (siteLe_dblSweep hBD)) _ a).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ ((D + 1) ^ (4 * χ) * (4 * D))
      fun a _ => (Finset.card_biUnion_le_card_mul _ _ (4 * D) fun a' _ => hcount a').trans
        (Nat.mul_le_mul_right _ (hnear a))).trans ?_)
    exact Nat.mul_le_mul_right _ hseg4
  have hchain : ∀ f' : Fin n ↪ Fin (n + n), (chain f' VP.v).Nodup := fun f' =>
    List.nodup_ofFn.2 (f'.injective.comp VP.v.injective)
  have hζ : 0 < 1 + γ / (3 * ((2 * D : ℕ) : ℝ) ^ 2) := by positivity
  refine conj_wBlk_le_one_indexed (twirlFam_twE k α hq) (glueHyp_twE k α hq) hγ (gapHyp_twE k α hq hgap hk)
    (K := 3 * ((2 * D : ℕ) : ℝ) ^ 2 / γ) (ζ := γ / (3 * ((2 * D : ℕ) : ℝ) ^ 2)) (by positivity) ?_
    (wα_pos hD hγ).le l lkJ hinj segJ ?_ hM ?_ ?_ bs₁ bs₂ hb₁ hb₂ ?_ ?_ ?_
  · refine le_of_eq ?_
    field_simp
  · intro j x hx
    simp only [pr, Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := hends j
    rcases hx with rfl | rfl
    · exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩
    · exact Finset.mem_map.2 ⟨c, Finset.mem_univ c, hc⟩
  · intro j
    refine linkLe_twE k α hγ hgap hk (siteLe_dblSweep hBD) _ (VP.two_le_len j.2) (VP.len_le_four j.2) (hgates j) ?_
      (hends j).1 (hends j).2
    intro h
    have h1 := congrArg Fin.val (VP.v.injective ((f j.1).injective h))
    simp at h1
  · have e : 32 * wα D χ γ / γ = Real.log (1 + γ / (3 * ((2 * D : ℕ) : ℝ) ^ 2)) / 2 ^ coneM D χ := by
      unfold wα
      field_simp
    rw [e]
    set y := Real.log (1 + γ / (3 * ((2 * D : ℕ) : ℝ) ^ 2)) / 2 ^ coneM D χ with hy
    have hy0 : 0 ≤ y := by
      refine div_nonneg (Real.log_nonneg ?_) (by positivity)
      have : 0 ≤ γ / (3 * ((2 * D : ℕ) : ℝ) ^ 2) := by positivity
      linarith
    calc (1 + y) ^ 2 ^ coneM D χ ≤ Real.exp y ^ 2 ^ coneM D χ := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          rw [add_comm]
          exact Real.add_one_le_exp y
      _ = Real.exp (Real.log (1 + γ / (3 * ((2 * D : ℕ) : ℝ) ^ 2))) := by
          rw [← Real.exp_nat_mul, hy]
          congr 1
          push_cast
          field_simp
      _ = _ := Real.exp_log hζ
  · rw [h₂]
    exact hchain _
  · refine ⟨by rw [h₁]; exact hchain _, ?_⟩
    rw [h₁, h₂, Finset.disjoint_left]
    intro x hx hx'
    simp only [chain, List.mem_toFinset, List.mem_ofFn] at hx hx'
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hx'
    exact inL_ne_inR _ _ hj.symm
  · intro e he
    rw [h₁, h₂] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨j, hj, rfl⟩ := links_ofFn _ e he
      exact ⟨(true, ⟨j, by omega⟩), rfl⟩
    · obtain ⟨j, hj, rfl⟩ := links_ofFn _ e he
      exact ⟨(false, ⟨j, by omega⟩), rfl⟩

end Main

end IntervalProj

end StrongKDesign

end
