import Misc.Designs.Architectures.Expander.WinStatement
import Misc.Designs.Architectures.Expander.ExpanderLogStatement
import Misc.Designs.Architectures.Expander.TileDefs
import Misc.Designs.StrongKDesign.Graph.Expander.Sweep

/-!
# The quotient graph of a tiling and its component counts

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, Lemma 2.1 of the expander note. The tiles `V i` of a partition of the
sites are the vertices of the quotient graph; two tiles are adjacent when an edge of `G` joins them.

## Main results

* `quotGraph G V`: the quotient graph.
* `quotGraph_connected`: the quotient of a connected graph by a partition into nonempty tiles is connected.
* `quotGraph_compCount`: if `G` has degree at most `D` and edge expansion `h`, and the tiles have sizes between `ℓ`
  and `(D + 1) ℓ`, then deleting `S` from the quotient leaves at most `(expR D h - 2) |S| + 2` components
  (the hypothesis of Win's criterion `WinSpanningTree`).
-/

namespace StrongKDesign

variable {n : ℕ}

/-- Quotient graph of tiles. -/
def quotGraph (G : SimpleGraph (Fin n)) {t : ℕ} (V : Fin t → Finset (Fin n)) : SimpleGraph (Fin t) where
  Adj i j := i ≠ j ∧ ∃ x ∈ V i, ∃ y ∈ V j, G.Adj x y
  symm := by
    constructor
    intro i j h
    obtain ⟨hij, x, hx, y, hy, hxy⟩ := h
    exact ⟨hij.symm, y, hy, x, hx, hxy.symm⟩
  loopless := by constructor; intro i h; exact h.1 rfl

theorem quotTile_unique {t : ℕ} {V : Fin t → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j)) {x : Fin n} {i j : Fin t} (hi : x ∈ V i) (hj : x ∈ V j) :
    i = j := by
  by_contra hne
  exact Finset.disjoint_left.1 (hdisj i j hne) hi hj

/-- The quotient of a connected graph by a partition into nonempty tiles is connected. -/
theorem quotGraph_connected {G : SimpleGraph (Fin n)} (hconn : G.Connected) {t : ℕ} {V : Fin t → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hne : ∀ i, (V i).Nonempty)
    (hcov : ∀ x, ∃ i, x ∈ V i) : (quotGraph G V).Connected := by
  classical
  choose f hf using hcov
  have key : ∀ x y, G.Reachable x y → (quotGraph G V).Reachable (f x) (f y) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v _ hadj _ ih =>
      by_cases e : f u = f v
      · rw [e]; exact ih
      · have hadjH : (quotGraph G V).Adj (f u) (f v) := ⟨e, u, hf u, v, hf v, hadj⟩
        exact hadjH.reachable.trans ih
  have : Nonempty (Fin t) := ⟨f hconn.nonempty.some⟩
  refine ⟨fun i j => ?_⟩
  obtain ⟨x, hx⟩ := hne i
  obtain ⟨y, hy⟩ := hne j
  have := key x y (hconn.preconnected x y)
  rwa [quotTile_unique hdisj (hf x) hx, quotTile_unique hdisj (hf y) hy] at this

/-- Counting lemma: disjoint sets `X c` of size at least `ℓ` whose edge boundaries lie in a set `U` of size at most
`s (D + 1) ℓ` are at most `⌈D (D + 1) / h⌉ s + 1` in number. -/
theorem card_le_of_expanding {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D) {h : ℝ}
    (hh : 0 < h) (hexp : EdgeExpansion G h) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) {K : Type*} [Fintype K]
    (X : K → Finset (Fin n)) (hdisj : ∀ c c', c ≠ c' → Disjoint (X c) (X c')) (hlo : ∀ c, ℓ ≤ (X c).card)
    (U : Finset (Fin n)) (hbd : ∀ c, ∀ p ∈ edgeBoundary G (X c), p.2 ∈ U) (s : ℕ)
    (hU : U.card ≤ s * ((D + 1) * ℓ)) :
    Fintype.card K ≤ ⌈(D : ℝ) * (D + 1) / h⌉₊ * s + 1 := by
  classical
  set small : Finset K := Finset.univ.filter (fun c => 2 * (X c).card ≤ n) with hsmall
  set large : Finset K := Finset.univ.filter (fun c => ¬ 2 * (X c).card ≤ n) with hlarge
  have hsplit : Fintype.card K = small.card + large.card := by
    rw [hsmall, hlarge, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hlarge1 : large.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro c hc c' hc'
    by_contra hne
    simp only [hlarge, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    have hdj := hdisj c c' hne
    have h1 : (X c ∪ X c').card ≤ n := by simpa using Finset.card_le_univ (X c ∪ X c')
    rw [Finset.card_union_of_disjoint hdj] at h1
    omega
  set Bd : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ U ∧ G.Adj p.1 p.2) with hBdef
  have hBd : Bd.card ≤ D * U.card := by
    have hsub : Bd ⊆ U.biUnion
        (fun b => ((Finset.univ.filter fun a => G.Adj a b).image fun a => (a, b))) := by
      intro p hp
      simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p.2, hp.1, p.1, hp.2, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ b ∈ U, ((Finset.univ.filter fun a => G.Adj a b).image fun a => (a, b)).card
        ≤ ∑ _b ∈ U, D := by
          refine Finset.sum_le_sum (fun b _ => Finset.card_image_le.trans ?_)
          rw [Finset.filter_congr (fun a _ => G.adj_comm a b)]
          exact hD b
      _ = D * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbdU : (small.biUnion fun c => edgeBoundary G (X c)) ⊆ Bd := by
    intro p hp
    obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.1 hp
    have h3 := (Finset.mem_filter.1 hpc).2
    simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hbd c p hpc, h3.2.2⟩
  have hdis : ∀ c ∈ small, ∀ c' ∈ small, c ≠ c' → Disjoint (edgeBoundary G (X c)) (edgeBoundary G (X c')) := by
    intro c _ c' _ hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 := (Finset.mem_filter.1 hp).2.1
    have h2 := (Finset.mem_filter.1 hp').2.1
    exact Finset.disjoint_left.1 (hdisj c c' hne) h1 h2
  have hsum : (small.card : ℝ) * (h * ℓ) ≤ ((small.biUnion fun c => edgeBoundary G (X c)).card : ℝ) := by
    rw [Finset.card_biUnion hdis]
    push_cast
    calc (small.card : ℝ) * (h * ℓ) = ∑ _c ∈ small, (h * ℓ) := by simp [Finset.sum_const]
      _ ≤ ∑ c ∈ small, ((edgeBoundary G (X c)).card : ℝ) := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          have hc2 : 2 * (X c).card ≤ n := (Finset.mem_filter.1 hc).2
          have hpos : 0 < (X c).card := lt_of_lt_of_le hℓ1 (hlo c)
          have h1 := hexp (X c) hpos hc2
          have h2 : h * (ℓ : ℝ) ≤ h * ((X c).card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hlo c) hh.le
          linarith
  have hreal : (small.card : ℝ) * h ≤ (D : ℝ) * (D + 1) * s := by
    have h1 : ((Bd.card : ℕ) : ℝ) ≤ D * U.card := by exact_mod_cast hBd
    have h2 : (U.card : ℝ) ≤ s * ((D + 1) * ℓ) := by exact_mod_cast hU
    have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
    have h3 : ((small.biUnion fun c => edgeBoundary G (X c)).card : ℝ) ≤ Bd.card := by
      exact_mod_cast Finset.card_le_card hbdU
    have h4 : (D : ℝ) * U.card ≤ D * (s * ((D + 1) * ℓ)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have h5 : ((small.card : ℝ) * h) * ℓ ≤ ((D : ℝ) * (D + 1) * s) * ℓ := by nlinarith
    exact le_of_mul_le_mul_right h5 hℓ
  have hc : (D : ℝ) * (D + 1) / h ≤ ⌈(D : ℝ) * (D + 1) / h⌉₊ := Nat.le_ceil _
  have hsm : (small.card : ℝ) ≤ ((⌈(D : ℝ) * (D + 1) / h⌉₊ * s : ℕ) : ℝ) := by
    have h1 : (small.card : ℝ) ≤ (D : ℝ) * (D + 1) * s / h := (le_div_iff₀ hh).2 hreal
    have h2 : (D : ℝ) * (D + 1) * s / h = (D : ℝ) * (D + 1) / h * s := by ring
    rw [h2] at h1
    push_cast
    exact h1.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg s))
  have hsm' : small.card ≤ ⌈(D : ℝ) * (D + 1) / h⌉₊ * s := by exact_mod_cast hsm
  omega

/-- Deleting `S` from the quotient graph of a tiling of a bounded-degree expander leaves at most
`(expR D h - 2) |S| + 2` components. -/
theorem quotGraph_compCount {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D) {h : ℝ}
    (hh : 0 < h) (hexp : EdgeExpansion G h) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) {t : ℕ} {V : Fin t → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hcov : ∀ x, ∃ i, x ∈ V i)
    (hlo : ∀ i, ℓ ≤ (V i).card) (hhi : ∀ i, (V i).card ≤ (D + 1) * ℓ) (S : Finset (Fin t)) :
    compCountDel (quotGraph G V) S ≤ (expR D h - 2) * S.card + 2 := by
  classical
  choose tileOf htile using hcov
  have huniq : ∀ {x i}, x ∈ V i → tileOf x = i := fun {x i} hx => quotTile_unique hdisj (htile x) hx
  unfold compCountDel
  have : Fintype (((quotGraph G V).induce ((↑S : Set (Fin t))ᶜ)).ConnectedComponent) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let X : ((quotGraph G V).induce ((↑S : Set (Fin t))ᶜ)).ConnectedComponent → Finset (Fin n) := fun c =>
    Finset.univ.filter fun a => ∃ hS : tileOf a ∈ ((↑S : Set (Fin t))ᶜ),
      ((quotGraph G V).induce ((↑S : Set (Fin t))ᶜ)).connectedComponentMk ⟨tileOf a, hS⟩ = c
  have mem_X : ∀ {c a}, a ∈ X c ↔ ∃ hS : tileOf a ∈ ((↑S : Set (Fin t))ᶜ),
      ((quotGraph G V).induce ((↑S : Set (Fin t))ᶜ)).connectedComponentMk ⟨tileOf a, hS⟩ = c := by
    intro c a
    simp [X]
  have hXdisj : ∀ c c', c ≠ c' → Disjoint (X c) (X c') := by
    intro c c' hne
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨hS, rfl⟩ := mem_X.1 ha
    obtain ⟨hS', h'⟩ := mem_X.1 ha'
    exact hne h'
  have hXlo : ∀ c, ℓ ≤ (X c).card := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    obtain ⟨i, hi⟩ := v
    refine (hlo i).trans (Finset.card_le_card ?_)
    intro a ha
    have e := huniq ha
    subst e
    exact mem_X.2 ⟨hi, rfl⟩
  let U : Finset (Fin n) := Finset.univ.filter fun b => tileOf b ∈ S
  have hXbd : ∀ c, ∀ p ∈ edgeBoundary G (X c), p.2 ∈ U := by
    intro c p hp
    obtain ⟨ha, hb, hadj⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨hS, hc⟩ := mem_X.1 ha
    by_contra hU'
    have hjC : tileOf p.2 ∈ ((↑S : Set (Fin t))ᶜ) := by simpa [U] using hU'
    apply hb
    refine mem_X.2 ⟨hjC, ?_⟩
    rw [← hc]
    by_cases e : tileOf p.2 = tileOf p.1
    · have : (⟨tileOf p.2, hjC⟩ : ((↑S : Set (Fin t))ᶜ : Set (Fin t))) = ⟨tileOf p.1, hS⟩ := Subtype.ext e
      rw [this]
    · have hadjH : (quotGraph G V).Adj (tileOf p.2) (tileOf p.1) :=
        ⟨e, p.2, htile p.2, p.1, htile p.1, hadj.symm⟩
      exact SimpleGraph.ConnectedComponent.eq.2
        (SimpleGraph.Adj.reachable
          (by exact hadjH : ((quotGraph G V).induce ((↑S : Set (Fin t))ᶜ)).Adj ⟨_, hjC⟩ ⟨_, hS⟩))
  have hUcard : U.card ≤ S.card * ((D + 1) * ℓ) := by
    calc U.card ≤ (S.biUnion V).card :=
          Finset.card_le_card (fun b hb =>
            Finset.mem_biUnion.2 ⟨tileOf b, (by simpa [U] using hb), htile b⟩)
      _ ≤ ∑ i ∈ S, (V i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, (D + 1) * ℓ := Finset.sum_le_sum (fun i _ => hhi i)
      _ = S.card * ((D + 1) * ℓ) := by rw [Finset.sum_const, smul_eq_mul]
  have hmain := card_le_of_expanding hD hh hexp hℓ1 X hXdisj hXlo U hXbd S.card hUcard
  have hR : expR D h - 2 = ⌈(D : ℝ) * (D + 1) / h⌉₊ := by unfold expR; omega
  rw [hR]
  omega

end StrongKDesign
