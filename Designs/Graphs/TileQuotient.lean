import Designs.Graphs.ConnectedTilesDefs
import Mathlib

/-!
# The quotient graph of a tiling and its component counts

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, Lemma 2.1 of the expander note. The tiles `V i` of a partition of the
sites are the vertices of the quotient graph; two tiles are adjacent when an edge of `G` joins them.

## Main results

* `quotGraph G V`: the quotient graph.
* `quotGraph_connected`: the quotient of a connected graph by a partition into nonempty tiles is connected.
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

end StrongKDesign
