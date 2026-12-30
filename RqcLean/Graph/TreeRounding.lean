import Mathlib
import RqcLean.Graph.TreeListing

/-!
# Rounding a mean of spanning trees to one random spanning tree

`exists_rounded_law`: let `x` be a convex combination of the indicators of spanning trees of a finite set `V`. There is
a random spanning tree `T` such that for all `c, d ≥ 0`, functions of the edges,
`E ∏_e (c_e + d_e [e ∈ T]) ≤ ∏_e (c_e + d_e x_e)`. So `T` has the marginals `x` as an upper bound, and the number of its
edges in any set has the exponential moments of independent edges.

The proof is randomized swap rounding. Two different trees `T₁`, `T₂` with the weights `θ`, `1 - θ` admit an exchange
`T₁ - e + f`, `T₂ - f + e` (`exists_exchange`). Replace `T₁` with probability `1 - θ`, and otherwise `T₂`. This does not
change the mean of `θ [T₁] + (1 - θ) [T₂]`, it changes only the coordinates `e` and `f`, in opposite directions, and so
it does not raise the mean of a product of affine functions of different coordinates with nonnegative slopes. The number
of edges in which the two trees differ goes down (`exists_merged_law`). Trees are merged one at a time.

The exchange: removing `e = s(a, b)` from `T₁` leaves two parts, that of `a` and that of `b`. A smallest set of edges of
`T₂` that still joins `a` to `b` has an edge `f` from one part to the other, and without `f` its two ends are joined to
`a` and to `b` (`exists_crossing_edge`). So `f` closes `T₁ - e`, and `e` closes `T₂ - f` (`connected_insert`).
-/

open Finset

noncomputable section

namespace Rqc.TreeRounding

/-! ## Sites joined by a set of edges -/

section Reach

variable {V : Type}

/-- The graph with the edges `D`. -/
abbrev gr (D : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (D : Set (Sym2 V))

theorem gr_adj {D : Finset (Sym2 V)} {x y : V} : (gr D).Adj x y ↔ s(x, y) ∈ D ∧ x ≠ y := by
  unfold gr
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

theorem gr_mono {D D' : Finset (Sym2 V)} (h : D ⊆ D') {x y : V} (hr : (gr D).Reachable x y) :
    (gr D').Reachable x y :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 h)) hr

theorem reach_of_eq (D : Finset (Sym2 V)) {x y : V} (h : x = y) : (gr D).Reachable x y := by
  subst h
  exact SimpleGraph.Reachable.refl _

theorem reach_of_mem {D : Finset (Sym2 V)} {x y : V} (h : s(x, y) ∈ D) : (gr D).Reachable x y := by
  by_cases hxy : x = y
  · exact reach_of_eq D hxy
  · exact (gr_adj.2 ⟨h, hxy⟩).reachable

/-- Two sites joined by `D` are joined without the edge `s(a, b)`, or each of them is joined to an end of this edge. -/
theorem reach_erase_or [DecidableEq V] {D : Finset (Sym2 V)} (a b : V) {z x : V} (h : (gr D).Reachable z x) :
    (gr (D.erase s(a, b))).Reachable z x ∨
      ((gr (D.erase s(a, b))).Reachable z a ∨ (gr (D.erase s(a, b))).Reachable z b) ∧
        ((gr (D.erase s(a, b))).Reachable x a ∨ (gr (D.erase s(a, b))).Reachable x b) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @tail u v _ huv ih =>
    have hmem : s(u, v) ∈ D := (gr_adj.1 huv).1
    by_cases he : s(u, v) = s(a, b)
    · have huv' : ((gr (D.erase s(a, b))).Reachable u a ∨ (gr (D.erase s(a, b))).Reachable u b) ∧
          ((gr (D.erase s(a, b))).Reachable v a ∨ (gr (D.erase s(a, b))).Reachable v b) := by
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl (reach_of_eq _ h1), Or.inr (reach_of_eq _ h2)⟩
        · exact ⟨Or.inr (reach_of_eq _ h1), Or.inl (reach_of_eq _ h2)⟩
      refine Or.inr ⟨?_, huv'.2⟩
      rcases ih with h | h
      · rcases huv'.1 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (h.trans h')
      · exact h.1
    · have hs : (gr (D.erase s(a, b))).Reachable u v := reach_of_mem (Finset.mem_erase.2 ⟨he, hmem⟩)
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl (h.trans hs)
      · refine Or.inr ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (hs.symm.trans h2)
        · exact Or.inr (hs.symm.trans h2)

/-- A set of edges that joins a site with `P` to a site without `P` has an edge between two such sites. -/
theorem exists_crossing {D : Finset (Sym2 V)} {P : V → Prop} {x y : V} (h : (gr D).Reachable x y) (hx : P x) :
    ¬ P y → ∃ c d, s(c, d) ∈ D ∧ P c ∧ ¬ P d := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact fun hy => absurd hx hy
  | @tail u v _ huv ih =>
    intro hy
    by_cases hu : P u
    · exact ⟨u, v, (gr_adj.1 huv).1, hu, hy⟩
    · exact ih hu

/-- If `D` joins `a`, with `P`, to `b`, without `P`, then `D` has an edge `s(c, d)` with `P c` and not `P d` such that
without this edge its two ends are still joined to `a` and `b`, in one of the two orders. -/
theorem exists_crossing_edge [DecidableEq V] {P : V → Prop} {a b : V} (ha : P a) (hb : ¬ P b) :
    ∀ D : Finset (Sym2 V), (gr D).Reachable a b → ∃ c d, s(c, d) ∈ D ∧ P c ∧ ¬ P d ∧
      (((gr (D.erase s(c, d))).Reachable a c ∧ (gr (D.erase s(c, d))).Reachable b d) ∨
        ((gr (D.erase s(c, d))).Reachable a d ∧ (gr (D.erase s(c, d))).Reachable b c)) := by
  intro D
  induction D using Finset.strongInduction with
  | _ D ih =>
    intro h
    by_cases hex : ∃ e ∈ D, (gr (D.erase e)).Reachable a b
    · obtain ⟨e, he, hr⟩ := hex
      obtain ⟨c, d, hcd, hc, hd, hor⟩ := ih (D.erase e) (Finset.erase_ssubset he) hr
      have hsub : (D.erase e).erase s(c, d) ⊆ D.erase s(c, d) :=
        Finset.erase_subset_erase _ (Finset.erase_subset _ _)
      refine ⟨c, d, Finset.mem_of_mem_erase hcd, hc, hd, ?_⟩
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨gr_mono hsub h1, gr_mono hsub h2⟩
      · exact Or.inr ⟨gr_mono hsub h1, gr_mono hsub h2⟩
    · obtain ⟨c, d, hcd, hc, hd⟩ := exists_crossing h ha hb
      have hnot : ¬ (gr (D.erase s(c, d))).Reachable a b := fun hr => hex ⟨_, hcd, hr⟩
      refine ⟨c, d, hcd, hc, hd, ?_⟩
      rcases reach_erase_or c d h with h1 | ⟨h1, h2⟩
      · exact absurd h1 hnot
      · rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hnot
          · exact Or.inl ⟨h1, h2⟩
        · rcases h2 with h2 | h2
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) hnot

/-- In a connected set of edges, `s(a, b)` can be replaced by an edge whose two ends are joined to `a` and to `b`. -/
theorem connected_insert [DecidableEq V] {D : Finset (Sym2 V)} {a b c d : V} (hD : (gr D).Connected)
    (hc : (gr (D.erase s(a, b))).Reachable c a) (hd : (gr (D.erase s(a, b))).Reachable d b) :
    (gr (insert s(c, d) (D.erase s(a, b)))).Connected := by
  have hsub : D.erase s(a, b) ⊆ insert s(c, d) (D.erase s(a, b)) := Finset.subset_insert _ _
  have hcd : (gr (insert s(c, d) (D.erase s(a, b)))).Reachable c d := reach_of_mem (Finset.mem_insert_self _ _)
  have key : ∀ x, (gr (insert s(c, d) (D.erase s(a, b)))).Reachable c x := by
    intro x
    rcases reach_erase_or a b (hD.preconnected c x) with h | ⟨_, h | h⟩
    · exact gr_mono hsub h
    · exact gr_mono hsub (hc.trans h.symm)
    · exact hcd.trans (gr_mono hsub (hd.trans h.symm))
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨c, key⟩

end Reach

/-! ## Spanning trees -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `T` is the edge set of a spanning tree of `V`. -/
def IsSpanTree (T : Finset (Sym2 V)) : Prop :=
  (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Connected ∧ T.card + 1 = Fintype.card V

/-- The indicator of the edges of `T`. -/
def ind (T : Finset (Sym2 V)) (e : Sym2 V) : ℝ := if e ∈ T then 1 else 0

variable (V) in
/-- A probability distribution on spanning trees. -/
structure TreeLaw where
  /-- The probability of a set of edges. -/
  p : Finset (Sym2 V) → ℝ
  nonneg : ∀ T, 0 ≤ p T
  sum_eq_one : ∑ T, p T = 1
  isSpanTree : ∀ T, p T ≠ 0 → IsSpanTree T

/-- Every connected set of edges contains a spanning tree. -/
theorem exists_spanTree_subset {D : Finset (Sym2 V)}
    (hD : (SimpleGraph.fromEdgeSet (D : Set (Sym2 V))).Connected) : ∃ T ⊆ D, IsSpanTree T := by
  obtain ⟨r⟩ := hD.nonempty
  obtain ⟨par, dep, ht, hadj⟩ := Rqc.exists_rootedTree hD r
  have hmem : ∀ x, x ≠ r → s(x, par x) ∈ D := fun x hx => (gr_adj.1 (hadj x hx)).1
  have hinj : Set.InjOn (fun x => s(x, par x)) ((univ.erase r : Finset V) : Set V) := by
    intro x hx y hy hxy
    have hx' : x ≠ r := Finset.ne_of_mem_erase (Finset.mem_coe.1 hx)
    have hy' : y ≠ r := Finset.ne_of_mem_erase (Finset.mem_coe.1 hy)
    have hxy' : s(x, par x) = s(y, par y) := hxy
    rcases Sym2.eq_iff.1 hxy' with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · have e1 : dep (par x) + 1 = dep x := ht.dep_par x hx'
      have e2 : dep (par y) + 1 = dep y := ht.dep_par y hy'
      have e3 : dep (par x) = dep y := congrArg dep h2
      have e4 : dep x = dep (par y) := congrArg dep h1
      exfalso
      omega
  have key : ∀ (k : ℕ) (x : V), dep x = k →
      (gr ((univ.erase r).image fun x => s(x, par x))).Reachable x r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      by_cases hr : x = r
      · exact reach_of_eq _ hr
      · have e1 : dep (par x) + 1 = dep x := ht.dep_par x hr
        have h1 : s(x, par x) ∈ (univ.erase r).image fun x => s(x, par x) :=
          Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hr, Finset.mem_univ x⟩, rfl⟩
        exact (reach_of_mem h1).trans (ih (dep (par x)) (by omega) (par x) rfl)
  refine ⟨(univ.erase r).image fun x => s(x, par x), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hmem x (Finset.ne_of_mem_erase hx)
  · exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨r, fun x => (key _ x rfl).symm⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_add_one (Finset.mem_univ r), Finset.card_univ]

/-- A connected set of edges has at least `|V| - 1` elements. -/
theorem card_le_of_connected {D : Finset (Sym2 V)} (hD : (gr D).Connected) : Fintype.card V ≤ D.card + 1 := by
  obtain ⟨T, hT, -, hcard⟩ := exists_spanTree_subset hD
  have h := Finset.card_le_card hT
  omega

/-- Without its edge `s(a, b)`, a spanning tree does not join `a` to `b`. -/
theorem not_reach_erase {T : Finset (Sym2 V)} (hc : (gr T).Connected) (hn : T.card + 1 = Fintype.card V) {a b : V}
    (he : s(a, b) ∈ T) : ¬ (gr (T.erase s(a, b))).Reachable a b := by
  intro h
  have key : ∀ x, (gr (T.erase s(a, b))).Reachable a x := by
    intro x
    rcases reach_erase_or a b (hc.preconnected a x) with h1 | ⟨_, h1 | h1⟩
    · exact h1
    · exact h1.symm
    · exact h.trans h1.symm
  have h2 := card_le_of_connected (D := T.erase s(a, b)) ((SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨a, key⟩)
  have h3 := Finset.card_erase_add_one he
  omega

omit [Fintype V] in
theorem card_insert_erase {T : Finset (Sym2 V)} {e f : Sym2 V} (he : e ∈ T) (hf : f ∉ T) :
    (insert f (T.erase e)).card = T.card := by
  have h : f ∉ T.erase e := fun h => hf (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem h, Finset.card_erase_add_one he]

/-- **Symmetric exchange.** -/
theorem exists_exchange {T₁ T₂ : Finset (Sym2 V)} (h₁ : IsSpanTree T₁) (h₂ : IsSpanTree T₂) {e : Sym2 V} (he : e ∈ T₁)
    (he' : e ∉ T₂) :
    ∃ f ∈ T₂, f ∉ T₁ ∧ IsSpanTree (insert f (T₁.erase e)) ∧ IsSpanTree (insert e (T₂.erase f)) := by
  obtain ⟨hc₁, hn₁⟩ := h₁
  obtain ⟨hc₂, hn₂⟩ := h₂
  induction e using Sym2.ind with
  | _ a b =>
    have hab : ¬ (gr (T₁.erase s(a, b))).Reachable a b := not_reach_erase hc₁ hn₁ he
    obtain ⟨c, d, hcd, hc, hd, hor⟩ := exists_crossing_edge
      (P := fun x => (gr (T₁.erase s(a, b))).Reachable a x) (SimpleGraph.Reachable.refl a) hab T₂
      (hc₂.preconnected a b)
    have hf : s(c, d) ∉ T₁ := by
      intro hf
      have hne : s(c, d) ≠ s(a, b) := fun h => he' (by rw [← h]; exact hcd)
      exact hd (hc.trans (reach_of_mem (Finset.mem_erase.2 ⟨hne, hf⟩)))
    have hdb : (gr (T₁.erase s(a, b))).Reachable d b := by
      rcases reach_erase_or a b (hc₁.preconnected a d) with h | ⟨_, h | h⟩
      · exact absurd h hd
      · exact absurd h.symm hd
      · exact h
    refine ⟨s(c, d), hcd, hf, ⟨connected_insert hc₁ hc.symm hdb, ?_⟩, ?_, ?_⟩
    · rw [card_insert_erase he hf]
      exact hn₁
    · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact connected_insert hc₂ h1 h2
      · have h3 : s(a, b) = s(b, a) := Sym2.eq_swap
        rw [h3]
        exact connected_insert hc₂ h2 h1
    · rw [card_insert_erase hcd he']
      exact hn₂

/-! ## Laws on spanning trees -/

omit [Fintype V] in
theorem ind_of_mem {T : Finset (Sym2 V)} {e : Sym2 V} (h : e ∈ T) : ind T e = 1 := ite_eq_left h

omit [Fintype V] in
theorem ind_of_notMem {T : Finset (Sym2 V)} {e : Sym2 V} (h : e ∉ T) : ind T e = 0 := ite_eq_right h

omit [Fintype V] in
theorem ind_nonneg (T : Finset (Sym2 V)) (e : Sym2 V) : 0 ≤ ind T e := by
  by_cases h : e ∈ T
  · rw [ind_of_mem h]
    exact zero_le_one
  · exact (ind_of_notMem h).ge

omit [Fintype V] in
/-- An exchange does not change the indicator at the other edges. -/
theorem ind_insert_erase {T : Finset (Sym2 V)} {e f g : Sym2 V} (he : g ≠ e) (hf : g ≠ f) :
    ind (insert f (T.erase e)) g = ind T g := by
  by_cases h : g ∈ T
  · rw [ind_of_mem h, ind_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨he, h⟩))]
  · have hn : g ∉ insert f (T.erase e) := by
      intro h1
      rcases Finset.mem_insert.1 h1 with h2 | h2
      · exact hf h2
      · exact h (Finset.mem_of_mem_erase h2)
    rw [ind_of_notMem h, ind_of_notMem hn]

/-- The law of one fixed tree. -/
def pointLaw {T : Finset (Sym2 V)} (h : IsSpanTree T) : TreeLaw V where
  p := fun T' => if T' = T then 1 else 0
  nonneg := by
    intro T'
    show (0 : ℝ) ≤ if T' = T then 1 else 0
    split_ifs
    · exact zero_le_one
    · exact le_refl _
  sum_eq_one := by simp
  isSpanTree := by
    intro T' hT'
    by_cases e : T' = T
    · rw [e]
      exact h
    · have h0 : (if T' = T then (1 : ℝ) else 0) = 0 := ite_eq_right e
      exact absurd h0 hT'

theorem pointLaw_sum {T : Finset (Sym2 V)} (h : IsSpanTree T) (F : Finset (Sym2 V) → ℝ) :
    ∑ T', (pointLaw h).p T' * F T' = F T := by
  have h1 : ∀ T', T' ≠ T → (pointLaw h).p T' * F T' = 0 := by
    intro T' hT'
    have h0 : (pointLaw h).p T' = 0 := ite_eq_right hT'
    rw [h0, zero_mul]
  have h2 : (pointLaw h).p T = 1 := ite_eq_left rfl
  rw [Finset.sum_eq_single T (fun T' _ hT' => h1 T' hT') (fun hT' => absurd (Finset.mem_univ T) hT'), h2, one_mul]

/-- A mixture of laws. -/
def mixLaw {α : Type} [Fintype α] (w : α → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (L : α → TreeLaw V) :
    TreeLaw V where
  p := fun T => ∑ i, w i * (L i).p T
  nonneg := fun T => Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((L i).nonneg T)
  sum_eq_one := by
    calc ∑ T, ∑ i, w i * (L i).p T = ∑ i, ∑ T, w i * (L i).p T := Finset.sum_comm
      _ = ∑ i, w i := Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, (L i).sum_eq_one, mul_one]
      _ = 1 := hw1
  isSpanTree := by
    intro T hT
    have hT' : ∑ i, w i * (L i).p T ≠ 0 := hT
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT'
    exact (L i).isSpanTree T (right_ne_zero_of_mul hi)

omit [DecidableEq V] in
theorem mixLaw_sum {α : Type} [Fintype α] (w : α → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (L : α → TreeLaw V) (F : Finset (Sym2 V) → ℝ) :
    ∑ T, (mixLaw w hw0 hw1 L).p T * F T = ∑ i, w i * ∑ T, (L i).p T * F T := by
  have h1 : ∀ T, (mixLaw w hw0 hw1 L).p T * F T = ∑ i, w i * ((L i).p T * F T) := by
    intro T
    have h0 : (mixLaw w hw0 hw1 L).p T = ∑ i, w i * (L i).p T := rfl
    rw [h0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  calc ∑ T, (mixLaw w hw0 hw1 L).p T * F T = ∑ T, ∑ i, w i * ((L i).p T * F T) :=
        Finset.sum_congr rfl fun T _ => h1 T
    _ = ∑ i, ∑ T, w i * ((L i).p T * F T) := Finset.sum_comm
    _ = ∑ i, w i * ∑ T, (L i).p T * F T := Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

omit [DecidableEq V] in
/-- The mixture of two laws. -/
theorem exists_mix_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (𝒜 ℬ : TreeLaw V) :
    ∃ 𝒯 : TreeLaw V, ∀ F : Finset (Sym2 V) → ℝ,
      ∑ T, 𝒯.p T * F T = (1 - θ) * ∑ T, 𝒜.p T * F T + θ * ∑ T, ℬ.p T * F T := by
  have hw0 : ∀ b : Bool, 0 ≤ cond b (1 - θ) θ := by
    intro b
    cases b
    · exact hθ0
    · exact sub_nonneg.2 hθ1
  have hw1 : ∑ b : Bool, cond b (1 - θ) θ = 1 :=
    (Fintype.sum_bool fun b : Bool => cond b (1 - θ) θ).trans (sub_add_cancel 1 θ)
  refine ⟨mixLaw (fun b : Bool => cond b (1 - θ) θ) hw0 hw1 (fun b => cond b 𝒜 ℬ), fun F => ?_⟩
  have h1 := mixLaw_sum (fun b : Bool => cond b (1 - θ) θ) hw0 hw1 (fun b => cond b 𝒜 ℬ) F
  have h2 : ∑ b : Bool, cond b (1 - θ) θ * ∑ T, (cond b 𝒜 ℬ).p T * F T =
      (1 - θ) * ∑ T, 𝒜.p T * F T + θ * ∑ T, ℬ.p T * F T :=
    Fintype.sum_bool fun b : Bool => cond b (1 - θ) θ * ∑ T, (cond b 𝒜 ℬ).p T * F T
  exact h1.trans h2

/-! ## One exchange -/

/-- The mean of a product over the two outcomes of one exchange. `P` is the product over the other edges. -/
theorem exchange_product_le {θ c d c' d' P y y' : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hP : 0 ≤ P) :
    (1 - θ) * ((c + d * (y - θ)) * (c' + d' * (y' + θ)) * P) +
        θ * ((c + d * (y + (1 - θ))) * (c' + d' * (y' - (1 - θ))) * P) ≤
      (c + d * y) * (c' + d' * y') * P := by
  have h : (c + d * y) * (c' + d' * y') * P - ((1 - θ) * ((c + d * (y - θ)) * (c' + d' * (y' + θ)) * P) +
      θ * ((c + d * (y + (1 - θ))) * (c' + d' * (y' - (1 - θ))) * P)) = θ * (1 - θ) * (d * d') * P := by ring
  have h2 : 0 ≤ θ * (1 - θ) * (d * d') * P :=
    mul_nonneg (mul_nonneg (mul_nonneg hθ0 (sub_nonneg.2 hθ1)) (mul_nonneg hd hd')) hP
  linarith only [h, h2]

/-- `exchange_product_le` for the values that occur: the two outcomes have the coordinates `0, 1` and `1, 0`. -/
theorem exchange_zero_one_le {θ c d c' d' P : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hP : 0 ≤ P) :
    (1 - θ) * ((c + d * 0) * ((c' + d' * 1) * P)) + θ * ((c + d * 1) * ((c' + d' * 0) * P)) ≤
      (c + d * θ) * ((c' + d' * (1 - θ)) * P) := by
  have h := exchange_product_le (c := c) (c' := c') (y := θ) (y' := 1 - θ) hθ0 hθ1 hd hd' hP
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · ring
  · ring

theorem prod_split {e f : Sym2 V} (hfe : f ≠ e) (c d y : Sym2 V → ℝ) :
    ∏ g, (c g + d g * y g) = (c e + d e * y e) *
      ((c f + d f * y f) * ∏ g ∈ (univ.erase e).erase f, (c g + d g * y g)) := by
  have h1 : (c f + d f * y f) * ∏ g ∈ (univ.erase e).erase f, (c g + d g * y g) =
      ∏ g ∈ univ.erase e, (c g + d g * y g) :=
    Finset.mul_prod_erase (univ.erase e) (fun g => c g + d g * y g) (Finset.mem_erase.2 ⟨hfe, Finset.mem_univ f⟩)
  have h2 : (c e + d e * y e) * ∏ g ∈ univ.erase e, (c g + d g * y g) = ∏ g, (c g + d g * y g) :=
    Finset.mul_prod_erase univ (fun g => c g + d g * y g) (Finset.mem_univ e)
  rw [h1, h2]

/-- One exchange does not raise the mean of the product. -/
theorem exchange_prod_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {e f : Sym2 V} (hfe : f ≠ e) {c d : Sym2 V → ℝ}
    (hc : ∀ g, 0 ≤ c g) (hd : ∀ g, 0 ≤ d g) {y y₁ y₂ : Sym2 V → ℝ} (hy : ∀ g, 0 ≤ y g) (hye : y e = θ)
    (hyf : y f = 1 - θ) (h1e : y₁ e = 0) (h1f : y₁ f = 1) (h2e : y₂ e = 1) (h2f : y₂ f = 0)
    (h1 : ∀ g, g ≠ e → g ≠ f → y₁ g = y g) (h2 : ∀ g, g ≠ e → g ≠ f → y₂ g = y g) :
    (1 - θ) * ∏ g, (c g + d g * y₁ g) + θ * ∏ g, (c g + d g * y₂ g) ≤ ∏ g, (c g + d g * y g) := by
  have hP1 : ∏ g ∈ (univ.erase e).erase f, (c g + d g * y₁ g) =
      ∏ g ∈ (univ.erase e).erase f, (c g + d g * y g) :=
    Finset.prod_congr rfl fun g hg => by
      rw [h1 g (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)) (Finset.ne_of_mem_erase hg)]
  have hP2 : ∏ g ∈ (univ.erase e).erase f, (c g + d g * y₂ g) =
      ∏ g ∈ (univ.erase e).erase f, (c g + d g * y g) :=
    Finset.prod_congr rfl fun g hg => by
      rw [h2 g (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)) (Finset.ne_of_mem_erase hg)]
  have hP : 0 ≤ ∏ g ∈ (univ.erase e).erase f, (c g + d g * y g) :=
    Finset.prod_nonneg fun g _ => add_nonneg (hc g) (mul_nonneg (hd g) (hy g))
  rw [prod_split hfe c d y₁, prod_split hfe c d y₂, prod_split hfe c d y, hP1, hP2, h1e, h1f, h2e, h2f, hye, hyf]
  exact exchange_zero_one_le hθ0 hθ1 (hd e) (hd f) hP

omit [Fintype V] in
theorem insert_erase_sdiff {T₁ T₂ : Finset (Sym2 V)} {e f : Sym2 V} (hf : f ∈ T₂) :
    insert f (T₁.erase e) \ T₂ = (T₁ \ T₂).erase e := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨h | ⟨h1, h2⟩, h3⟩
    · exact (h3 (by rw [h]; exact hf)).elim
    · exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Or.inr ⟨h1, h2⟩, h3⟩

omit [Fintype V] in
theorem sdiff_insert_erase {T₁ T₂ : Finset (Sym2 V)} {e f : Sym2 V} (hf : f ∉ T₁) :
    T₁ \ insert e (T₂.erase f) = (T₁ \ T₂).erase e := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h2 (Or.inl h), h1, fun h => h2 (Or.inr ⟨fun hz => hf (by rw [← hz]; exact h1), h⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, fun h => h.elim h1 fun h4 => h3 h4.2⟩

/-- `exists_merged_law`, by induction on the number of edges of `T₁` that are not in `T₂`. -/
theorem exists_merged_law_aux {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ (n : ℕ) (T₁ T₂ : Finset (Sym2 V)), IsSpanTree T₁ → IsSpanTree T₂ → (T₁ \ T₂).card = n →
      ∃ 𝒯 : TreeLaw V, ∀ c d : Sym2 V → ℝ, (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ d e) →
        ∑ T, 𝒯.p T * ∏ e, (c e + d e * ind T e) ≤ ∏ e, (c e + d e * (θ * ind T₁ e + (1 - θ) * ind T₂ e)) := by
  intro n
  induction n with
  | zero =>
    intro T₁ T₂ h₁ h₂ hn
    have hsub : T₁ ⊆ T₂ := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    have a1 : T₁.card + 1 = Fintype.card V := h₁.2
    have a2 : T₂.card + 1 = Fintype.card V := h₂.2
    have hT : T₁ = T₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨pointLaw h₁, fun c d _ _ => ?_⟩
    have h : ∑ T, (pointLaw h₁).p T * ∏ e, (c e + d e * ind T e) = ∏ e, (c e + d e * ind T₁ e) :=
      pointLaw_sum h₁ fun T => ∏ e, (c e + d e * ind T e)
    rw [h, ← hT]
    refine le_of_eq (Finset.prod_congr rfl fun e _ => ?_)
    ring
  | succ n ih =>
    intro T₁ T₂ h₁ h₂ hn
    have hne : (T₁ \ T₂).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, he⟩ := hne
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨f, hf2, hf1, hA, hB⟩ := exists_exchange h₁ h₂ he1 he2
    have hfe : f ≠ e := fun h => hf1 (by rw [h]; exact he1)
    have hcard := Finset.card_erase_add_one he
    have hcA : (insert f (T₁.erase e) \ T₂).card = n := by
      rw [insert_erase_sdiff hf2]
      omega
    have hcB : (T₁ \ insert e (T₂.erase f)).card = n := by
      rw [sdiff_insert_erase hf1]
      omega
    obtain ⟨𝒜, h𝒜⟩ := ih _ _ hA h₂ hcA
    obtain ⟨ℬ, hℬ⟩ := ih _ _ h₁ hB hcB
    obtain ⟨𝒯, h𝒯⟩ := exists_mix_two hθ0 hθ1 𝒜 ℬ
    refine ⟨𝒯, fun c d hc hd => ?_⟩
    have hmix : ∑ T, 𝒯.p T * ∏ g, (c g + d g * ind T g) =
        (1 - θ) * ∑ T, 𝒜.p T * ∏ g, (c g + d g * ind T g) + θ * ∑ T, ℬ.p T * ∏ g, (c g + d g * ind T g) :=
      h𝒯 fun T => ∏ g, (c g + d g * ind T g)
    have eA : e ∉ insert f (T₁.erase e) := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hfe h.symm
      · exact Finset.notMem_erase e T₁ h
    have fB : f ∉ insert e (T₂.erase f) := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hfe h
      · exact Finset.notMem_erase f T₂ h
    have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
    have hy : ∀ g, 0 ≤ θ * ind T₁ g + (1 - θ) * ind T₂ g := fun g =>
      add_nonneg (mul_nonneg hθ0 (ind_nonneg T₁ g)) (mul_nonneg hθ' (ind_nonneg T₂ g))
    have hye : θ * ind T₁ e + (1 - θ) * ind T₂ e = θ := by
      rw [ind_of_mem he1, ind_of_notMem he2]
      ring
    have hyf : θ * ind T₁ f + (1 - θ) * ind T₂ f = 1 - θ := by
      rw [ind_of_notMem hf1, ind_of_mem hf2]
      ring
    have h1e : θ * ind (insert f (T₁.erase e)) e + (1 - θ) * ind T₂ e = 0 := by
      rw [ind_of_notMem eA, ind_of_notMem he2]
      ring
    have h1f : θ * ind (insert f (T₁.erase e)) f + (1 - θ) * ind T₂ f = 1 := by
      rw [ind_of_mem (Finset.mem_insert_self f _), ind_of_mem hf2]
      ring
    have h2e : θ * ind T₁ e + (1 - θ) * ind (insert e (T₂.erase f)) e = 1 := by
      rw [ind_of_mem he1, ind_of_mem (Finset.mem_insert_self e _)]
      ring
    have h2f : θ * ind T₁ f + (1 - θ) * ind (insert e (T₂.erase f)) f = 0 := by
      rw [ind_of_notMem hf1, ind_of_notMem fB]
      ring
    have h1 : ∀ g, g ≠ e → g ≠ f →
        θ * ind (insert f (T₁.erase e)) g + (1 - θ) * ind T₂ g = θ * ind T₁ g + (1 - θ) * ind T₂ g :=
      fun g hge hgf => by rw [ind_insert_erase hge hgf]
    have h2 : ∀ g, g ≠ e → g ≠ f →
        θ * ind T₁ g + (1 - θ) * ind (insert e (T₂.erase f)) g = θ * ind T₁ g + (1 - θ) * ind T₂ g :=
      fun g hge hgf => by rw [ind_insert_erase hgf hge]
    have hfin := exchange_prod_le hθ0 hθ1 hfe hc hd
      (y := fun g => θ * ind T₁ g + (1 - θ) * ind T₂ g)
      (y₁ := fun g => θ * ind (insert f (T₁.erase e)) g + (1 - θ) * ind T₂ g)
      (y₂ := fun g => θ * ind T₁ g + (1 - θ) * ind (insert e (T₂.erase f)) g)
      hy hye hyf h1e h1f h2e h2f h1 h2
    rw [hmix]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h𝒜 c d hc hd) hθ')
      (mul_le_mul_of_nonneg_left (hℬ c d hc hd) hθ0)).trans hfin

/-- **Two trees.** -/
theorem exists_merged_law {T₁ T₂ : Finset (Sym2 V)} (h₁ : IsSpanTree T₁) (h₂ : IsSpanTree T₂) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    ∃ 𝒯 : TreeLaw V, ∀ c d : Sym2 V → ℝ, (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ d e) →
      ∑ T, 𝒯.p T * ∏ e, (c e + d e * ind T e) ≤ ∏ e, (c e + d e * (θ * ind T₁ e + (1 - θ) * ind T₂ e)) := by
  exact exists_merged_law_aux hθ0 hθ1 _ T₁ T₂ h₁ h₂ rfl

/-! ## Many trees -/

/-- `exists_rounded_law` for a finite set of trees, by induction on the set. -/
theorem exists_rounded_law_aux {ι : Type} {T : ι → Finset (Sym2 V)} (hT : ∀ i, IsSpanTree (T i)) (s : Finset ι) :
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      ∃ 𝒯 : TreeLaw V, ∀ c d : Sym2 V → ℝ, (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ d e) →
        ∑ T', 𝒯.p T' * ∏ e, (c e + d e * ind T' e) ≤ ∏ e, (c e + d e * ∑ i ∈ s, w i * ind (T i) e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro w _ h
    rw [Finset.sum_empty] at h
    exact absurd h zero_ne_one
  | insert i s hi ih =>
    intro w hw0 hw1
    rw [Finset.sum_insert hi] at hw1
    by_cases h1 : w i = 1
    · have h0 : ∑ j ∈ s, w j = 0 := by linarith only [hw1, h1]
      have h00 : ∀ j ∈ s, w j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw0 j).1 h0
      refine ⟨pointLaw (hT i), fun c d _ _ => ?_⟩
      have h : ∑ T', (pointLaw (hT i)).p T' * ∏ e, (c e + d e * ind T' e) = ∏ e, (c e + d e * ind (T i) e) :=
        pointLaw_sum (hT i) fun T' => ∏ e, (c e + d e * ind T' e)
      rw [h]
      refine le_of_eq (Finset.prod_congr rfl fun e _ => ?_)
      have h2 : ∑ j ∈ s, w j * ind (T j) e = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [h00 j hj, zero_mul]
      rw [Finset.sum_insert hi, h2, h1, one_mul, add_zero]
    · have hs0 : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg fun j _ => hw0 j
      have hle : w i ≤ 1 := by linarith only [hw1, hs0]
      have hpos : 0 < 1 - w i := sub_pos.2 (lt_of_le_of_ne hle h1)
      have hne : 1 - w i ≠ 0 := hpos.ne'
      have hs1 : ∑ j ∈ s, w j = 1 - w i := by linarith only [hw1]
      have hsum : ∑ j ∈ s, w j / (1 - w i) = 1 := by rw [← Finset.sum_div, hs1, div_self hne]
      obtain ⟨𝒮, h𝒮⟩ := ih (fun j => w j / (1 - w i)) (fun j => div_nonneg (hw0 j) hpos.le) hsum
      have hm : ∀ T' : Finset (Sym2 V), ∃ ℳ : TreeLaw V, 𝒮.p T' ≠ 0 →
          ∀ c d : Sym2 V → ℝ, (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ d e) →
            ∑ T'', ℳ.p T'' * ∏ e, (c e + d e * ind T'' e) ≤
              ∏ e, (c e + d e * (w i * ind (T i) e + (1 - w i) * ind T' e)) := by
        intro T'
        by_cases h : 𝒮.p T' = 0
        · exact ⟨pointLaw (hT i), fun h' => absurd h h'⟩
        · obtain ⟨ℳ, hℳ⟩ := exists_merged_law (hT i) (𝒮.isSpanTree T' h) (hw0 i) hle
          exact ⟨ℳ, fun _ => hℳ⟩
      choose ℳ hℳ using hm
      refine ⟨mixLaw 𝒮.p 𝒮.nonneg 𝒮.sum_eq_one ℳ, fun c d hc hd => ?_⟩
      have h2 : ∑ T'', (mixLaw 𝒮.p 𝒮.nonneg 𝒮.sum_eq_one ℳ).p T'' * ∏ e, (c e + d e * ind T'' e) =
          ∑ T', 𝒮.p T' * ∑ T'', (ℳ T').p T'' * ∏ e, (c e + d e * ind T'' e) :=
        mixLaw_sum 𝒮.p 𝒮.nonneg 𝒮.sum_eq_one ℳ fun T'' => ∏ e, (c e + d e * ind T'' e)
      have h3 : ∑ T', 𝒮.p T' * ∏ e, (c e + d e * (w i * ind (T i) e) + d e * (1 - w i) * ind T' e) ≤
          ∏ e, (c e + d e * (w i * ind (T i) e) + d e * (1 - w i) * ∑ j ∈ s, w j / (1 - w i) * ind (T j) e) :=
        h𝒮 (fun e => c e + d e * (w i * ind (T i) e)) (fun e => d e * (1 - w i))
          (fun e => add_nonneg (hc e) (mul_nonneg (hd e) (mul_nonneg (hw0 i) (ind_nonneg _ _))))
          (fun e => mul_nonneg (hd e) hpos.le)
      have h4 : ∀ e, (1 - w i) * ∑ j ∈ s, w j / (1 - w i) * ind (T j) e = ∑ j ∈ s, w j * ind (T j) e := by
        intro e
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h5 : (1 - w i) * (w j / (1 - w i)) = w j := by
          rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
        rw [← mul_assoc, h5]
      rw [h2]
      calc ∑ T', 𝒮.p T' * ∑ T'', (ℳ T').p T'' * ∏ e, (c e + d e * ind T'' e)
          ≤ ∑ T', 𝒮.p T' * ∏ e, (c e + d e * (w i * ind (T i) e) + d e * (1 - w i) * ind T' e) := by
            refine Finset.sum_le_sum fun T' _ => ?_
            by_cases h : 𝒮.p T' = 0
            · exact le_of_eq (by rw [h, zero_mul, zero_mul])
            · have h6 : ∏ e, (c e + d e * (w i * ind (T i) e + (1 - w i) * ind T' e)) =
                  ∏ e, (c e + d e * (w i * ind (T i) e) + d e * (1 - w i) * ind T' e) :=
                Finset.prod_congr rfl fun e _ => by ring
              exact mul_le_mul_of_nonneg_left ((hℳ T' h c d hc hd).trans_eq h6) (𝒮.nonneg T')
        _ ≤ ∏ e, (c e + d e * (w i * ind (T i) e) + d e * (1 - w i) * ∑ j ∈ s, w j / (1 - w i) * ind (T j) e) := h3
        _ = ∏ e, (c e + d e * ∑ j ∈ insert i s, w j * ind (T j) e) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [Finset.sum_insert hi, ← h4 e]
            ring

/-- **Any convex combination of trees.** -/
theorem exists_rounded_law {ι : Type} [Fintype ι] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {T : ι → Finset (Sym2 V)} (hT : ∀ i, IsSpanTree (T i)) :
    ∃ 𝒯 : TreeLaw V, ∀ c d : Sym2 V → ℝ, (∀ e, 0 ≤ c e) → (∀ e, 0 ≤ d e) →
      ∑ T', 𝒯.p T' * ∏ e, (c e + d e * ind T' e) ≤ ∏ e, (c e + d e * ∑ i, w i * ind (T i) e) := by
  exact exists_rounded_law_aux hT univ w hw0 hw1

/-- The number of edges of `T'` in `S`, as a sum over all edges. -/
theorem sum_ite_mul_ind (T' S : Finset (Sym2 V)) (r : ℝ) :
    ∑ e, (if e ∈ S then r else 0) * ind T' e = r * ((T' ∩ S).card : ℝ) := by
  have h : ∀ e, (if e ∈ S then r else 0) * ind T' e = if e ∈ T' ∩ S then r else 0 := by
    intro e
    by_cases h1 : e ∈ S
    · by_cases h2 : e ∈ T'
      · rw [ite_eq_left h1, ind_of_mem h2, ite_eq_left (Finset.mem_inter.2 ⟨h2, h1⟩), mul_one]
      · have h3 : e ∉ T' ∩ S := fun h3 => h2 (Finset.mem_inter.1 h3).1
        rw [ind_of_notMem h2, ite_eq_right h3, mul_zero]
    · have h3 : e ∉ T' ∩ S := fun h3 => h1 (Finset.mem_inter.1 h3).2
      rw [ite_eq_right h1, ite_eq_right h3, zero_mul]
  calc ∑ e, (if e ∈ S then r else 0) * ind T' e = ∑ e : Sym2 V, if e ∈ T' ∩ S then r else 0 :=
        Finset.sum_congr rfl fun e _ => h e
    _ = r * ((T' ∩ S).card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `R` to the number of edges of `T'` in `S`, as a product over all edges. -/
theorem prod_ite_mul_ind (T' S : Finset (Sym2 V)) (R : ℝ) :
    ∏ e, (1 + (if e ∈ S then R - 1 else 0) * ind T' e) = R ^ (T' ∩ S).card := by
  have h : ∀ e, 1 + (if e ∈ S then R - 1 else 0) * ind T' e = if e ∈ T' ∩ S then R else 1 := by
    intro e
    by_cases h1 : e ∈ S
    · by_cases h2 : e ∈ T'
      · rw [ite_eq_left h1, ind_of_mem h2, ite_eq_left (Finset.mem_inter.2 ⟨h2, h1⟩)]
        ring
      · have h3 : e ∉ T' ∩ S := fun h3 => h2 (Finset.mem_inter.1 h3).1
        rw [ind_of_notMem h2, ite_eq_right h3, mul_zero, add_zero]
    · have h3 : e ∉ T' ∩ S := fun h3 => h1 (Finset.mem_inter.1 h3).2
      rw [ite_eq_right h1, ite_eq_right h3, zero_mul, add_zero]
  calc ∏ e, (1 + (if e ∈ S then R - 1 else 0) * ind T' e) = ∏ e : Sym2 V, if e ∈ T' ∩ S then R else 1 :=
        Finset.prod_congr rfl fun e _ => h e
    _ = R ^ (T' ∩ S).card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **Exponential moments of the number of edges in a set `S`**, for connected sets `D i` of edges in place of trees. -/
theorem exists_law_exp_le {ι : Type} [Fintype ι] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {D : ι → Finset (Sym2 V)} (hD : ∀ i, (SimpleGraph.fromEdgeSet (D i : Set (Sym2 V))).Connected) :
    ∃ 𝒯 : TreeLaw V, ∀ (S : Finset (Sym2 V)) (R : ℝ), 1 ≤ R →
      ∑ T, 𝒯.p T * R ^ (T ∩ S).card ≤ Real.exp ((R - 1) * ∑ i, w i * ((D i ∩ S).card : ℝ)) := by
  have hsub := fun i => exists_spanTree_subset (hD i)
  choose T hTD hT using hsub
  obtain ⟨𝒯, h𝒯⟩ := exists_rounded_law hw0 hw1 hT
  refine ⟨𝒯, fun S R hR => ?_⟩
  have hR0 : 0 ≤ R - 1 := sub_nonneg.2 hR
  have hd : ∀ e : Sym2 V, 0 ≤ if e ∈ S then R - 1 else 0 := by
    intro e
    split_ifs
    · exact hR0
    · exact le_refl _
  have hx : ∀ e, 0 ≤ ∑ i, w i * ind (T i) e := fun e =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (ind_nonneg _ _)
  have h1 : ∑ T', 𝒯.p T' * ∏ e, (1 + (if e ∈ S then R - 1 else 0) * ind T' e) ≤
      ∏ e, (1 + (if e ∈ S then R - 1 else 0) * ∑ i, w i * ind (T i) e) :=
    h𝒯 (fun _ => 1) (fun e => if e ∈ S then R - 1 else 0) (fun _ => zero_le_one) hd
  have h2 : ∏ e, (1 + (if e ∈ S then R - 1 else 0) * ∑ i, w i * ind (T i) e) ≤
      Real.exp (∑ e, (if e ∈ S then R - 1 else 0) * ∑ i, w i * ind (T i) e) :=
    Real.prod_one_add_le_exp_sum _ fun e => mul_nonneg (hd e) (hx e)
  have h3 : ∑ e, (if e ∈ S then R - 1 else 0) * ∑ i, w i * ind (T i) e =
      (R - 1) * ∑ i, w i * ((T i ∩ S).card : ℝ) := by
    calc ∑ e, (if e ∈ S then R - 1 else 0) * ∑ i, w i * ind (T i) e
        = ∑ e, ∑ i, w i * ((if e ∈ S then R - 1 else 0) * ind (T i) e) :=
          Finset.sum_congr rfl fun e _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = ∑ i, ∑ e, w i * ((if e ∈ S then R - 1 else 0) * ind (T i) e) := Finset.sum_comm
      _ = ∑ i, (R - 1) * (w i * ((T i ∩ S).card : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by
            rw [← Finset.mul_sum, sum_ite_mul_ind, mul_left_comm]
      _ = (R - 1) * ∑ i, w i * ((T i ∩ S).card : ℝ) := by rw [Finset.mul_sum]
  have h4 : ∑ i, w i * ((T i ∩ S).card : ℝ) ≤ ∑ i, w i * ((D i ∩ S).card : ℝ) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
    exact Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter (hTD i) (Finset.Subset.refl S)))
  calc ∑ T', 𝒯.p T' * R ^ (T' ∩ S).card
      = ∑ T', 𝒯.p T' * ∏ e, (1 + (if e ∈ S then R - 1 else 0) * ind T' e) :=
        Finset.sum_congr rfl fun T' _ => by rw [prod_ite_mul_ind]
    _ ≤ Real.exp (∑ e, (if e ∈ S then R - 1 else 0) * ∑ i, w i * ind (T i) e) := h1.trans h2
    _ ≤ Real.exp ((R - 1) * ∑ i, w i * ((D i ∩ S).card : ℝ)) := by
        rw [h3]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 hR0)

end Rqc.TreeRounding

end
