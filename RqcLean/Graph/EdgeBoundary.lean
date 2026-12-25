import Mathlib

/-!
# The edge boundary of a set of vertices: crossing edges, neighbourhoods, adjacency sums

For a finite simple graph `G` and a set of vertices `A`,
`bd G A` is the set of crossing edges: ordered pairs `(x, y)` with `x ∈ A`, `y ∉ A`, `x ∼ y`.

## Main results

* `bd`, `nbr`, `deg`: crossing edges, neighbourhood and degree.
* `card_bd_le`: `|∂A| ≤ E`; `bd_nonempty`: on a connected graph a nonempty proper set has a crossing edge;
  `one_le_deg`: on a connected graph with at least two vertices every degree is at least `1`.
* `deg_le_card_add_bd`: `deg x ≤ |A| + |∂A|` for `x ∈ A`.
* `sum_sum_nbr`: `∑ₓ ∑_{y ∼ x} f y = ∑_y deg y · f y`.
* `sum_nbr_sub_eq_bd`: `∑_{x ∈ A} ∑_{y ∼ x} (r y − r x) = ∑_{(x, y) ∈ ∂A} (r y − r x)` (the pairs inside `A`
  cancel).
* `Qe`: the averaged step `A ↦ A − x` or `A ↦ A + y` along a random crossing edge `(x, y)`, on functions of sets;
  `ind L`: the indicator of `1 ≤ |A| < L`.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Crossing edges of `A`: ordered pairs `(x, y)` with `x ∈ A`, `y ∉ A` and `x ∼ y`. -/
def bd (A : Finset V) : Finset (V × V) := (A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2

/-- The neighbours of a site. -/
def nbr (x : V) : Finset V := univ.filter (G.Adj x)

/-- The degree of a site. -/
def deg (x : V) : ℕ := (nbr G x).card

variable {G}

theorem mem_bd {A : Finset V} {p : V × V} : p ∈ bd G A ↔ p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 := by
  simp [bd, mem_filter, mem_product, and_assoc]

omit [DecidableEq V] in
theorem mem_nbr {x y : V} : y ∈ nbr G x ↔ G.Adj x y := by
  simp [nbr]

omit [Fintype V] [DecidableEq V] in
theorem ite_adj_comm {β : Type*} (x y : V) (a b : β) :
    (if G.Adj x y then a else b) = (if G.Adj y x then a else b) :=
  if_congr (G.adj_comm x y) rfl rfl

variable (G)

/-- `|∂A| ≤ E`: a crossing edge is determined by its underlying edge. -/
theorem card_bd_le (A : Finset V) : (bd G A).card ≤ G.edgeFinset.card := by
  refine card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro p hp
    have hp' := mem_bd.mp (mem_coe.mp hp)
    simpa [SimpleGraph.mem_edgeFinset] using hp'.2.2
  · intro p hp q hq hpq
    have hp' := mem_bd.mp (mem_coe.mp hp)
    have hq' := mem_bd.mp (mem_coe.mp hq)
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp'.1) hq'.2.1

/-- On a connected graph a nonempty proper set has a crossing edge. -/
theorem bd_nonempty (hconn : G.Connected) {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    (bd G A).Nonempty := by
  obtain ⟨w⟩ := hconn.preconnected x y
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (A : Set V) (by simpa using hx) (by simpa using hy)
  exact ⟨(d.fst, d.snd), mem_bd.mpr ⟨by simpa using hd1, by simpa using hd2, d.adj⟩⟩

theorem one_le_card_bd (hconn : G.Connected) {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    1 ≤ (bd G A).card :=
  card_pos.mpr (bd_nonempty G hconn hx hy)

/-- On a connected graph with at least two sites every degree is at least `1`. -/
theorem one_le_deg (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (x : V) : 1 ≤ deg G x := by
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  obtain ⟨p, hp⟩ := bd_nonempty G hconn (mem_singleton_self x) (by simpa using hy)
  have hp' := mem_bd.mp hp
  have hpx : p.1 = x := mem_singleton.mp hp'.1
  refine card_pos.mpr ⟨p.2, mem_nbr.mpr ?_⟩
  rw [← hpx]
  exact hp'.2.2

/-- A site of `A` has at most `|A| + |∂A|` neighbours. -/
theorem deg_le_card_add_bd {A : Finset V} {x : V} (hx : x ∈ A) :
    deg G x ≤ A.card + (bd G A).card := by
  have hsub : nbr G x ⊆ A ∪ (bd G A).image Prod.snd := by
    intro y hy
    by_cases hyA : y ∈ A
    · exact mem_union_left _ hyA
    · refine mem_union_right _ (mem_image.mpr ⟨(x, y), mem_bd.mpr ⟨hx, hyA, mem_nbr.mp hy⟩, rfl⟩)
  calc deg G x ≤ (A ∪ (bd G A).image Prod.snd).card := card_le_card hsub
    _ ≤ A.card + ((bd G A).image Prod.snd).card := card_union_le _ _
    _ ≤ A.card + (bd G A).card := Nat.add_le_add_left card_image_le _

omit [DecidableEq V] in
/-- Double counting: `∑ₓ ∑_{y ∼ x} f y = ∑_y deg y · f y`. -/
theorem sum_sum_nbr (f : V → ℝ) : ∑ x, ∑ y ∈ nbr G x, f y = ∑ y, (deg G y : ℝ) * f y := by
  simp only [nbr, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun x _ => ite_adj_comm (G := G) x y (f y) 0, ← sum_filter, sum_const,
    nsmul_eq_mul]
  rfl

/-- A sum over crossing edges as a double sum. -/
theorem sum_bd (A : Finset V) (F : V → V → ℝ) :
    ∑ p ∈ bd G A, F p.1 p.2 = ∑ x ∈ A, ∑ y ∈ Aᶜ, if G.Adj x y then F x y else 0 := by
  rw [bd, sum_filter, sum_product]

omit [Fintype V] [DecidableEq V] in
/-- Sums over pairs inside `A` of an antisymmetric function vanish. -/
theorem sum_in_antisymm (A : Finset V) (r : V → ℝ) :
    ∑ x ∈ A, ∑ y ∈ A, (if G.Adj x y then r y - r x else 0) = 0 := by
  have h : ∑ x ∈ A, ∑ y ∈ A, (if G.Adj x y then r y - r x else 0) =
      ∑ x ∈ A, ∑ y ∈ A, -(if G.Adj x y then r y - r x else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [ite_adj_comm (G := G) y x]
    split_ifs <;> ring
  simp only [sum_neg_distrib] at h
  linarith

/-- The pairs inside `A` cancel: `∑_{x ∈ A} ∑_{y ∼ x} (r y − r x) = ∑_{(x, y) ∈ ∂A} (r y − r x)`. -/
theorem sum_nbr_sub_eq_bd (A : Finset V) (r : V → ℝ) :
    ∑ x ∈ A, ∑ y ∈ nbr G x, (r y - r x) = ∑ p ∈ bd G A, (r p.2 - r p.1) := by
  rw [sum_bd G A (fun x y => r y - r x)]
  have h : ∀ x ∈ A, ∑ y ∈ nbr G x, (r y - r x) =
      ∑ y ∈ A, (if G.Adj x y then r y - r x else 0) +
        ∑ y ∈ Aᶜ, (if G.Adj x y then r y - r x else 0) := by
    intro x _
    rw [sum_add_sum_compl, nbr, sum_filter]
  rw [sum_congr rfl h, sum_add_distrib, sum_in_antisymm, zero_add]

/-! ## Functions of sets -/

/-- The averaged one-step operator on functions of sets. -/
def Qe (lam E : ℝ) (g : Finset V → ℝ) (A : Finset V) : ℝ :=
  (1 - (bd G A).card / E) * g A + lam / (2 * E) * ∑ p ∈ bd G A, (g (A.erase p.1) + g (insert p.2 A))

omit [Fintype V] [DecidableEq V] in
/-- `𝟙[1 ≤ |A| < L]`. -/
def ind (L : ℕ) (A : Finset V) : ℝ := if 1 ≤ A.card ∧ A.card < L then 1 else 0

end StrongKDesign.SetChain
