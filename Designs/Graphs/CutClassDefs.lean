import RqcLean.Graph.EdgeBoundary
import Designs.Graphs.ConnectedEdgeSets

/-!
# Classes of sites at a cut level, and blocks of edges: definitions

Definitions for the engine behind `RandomEdgeMatchedLogLog`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Statement.lean`). The file contains no theorems. `G` is a
finite graph and `SetChain.bd G A` is the set of ordered pairs `(x, y)` of adjacent sites with `x ∈ A`, `y ∉ A`.

## Main definitions

* `Linked G κ x y`: every set of sites that contains `x` and not `y` has at least `κ` boundary edges.
* `cls G κ x`, `classes G κ`: the class of `x` for this relation, and the set of all classes. A class need not induce
  a connected subgraph of `G`: in `K_{2,m}` with `2 < κ ≤ m` the two sites of degree `m` form a class.
* `crossEdges G κ`: the edges of `G` whose endpoints lie in different classes.
* `Blocks G a mult`: for each edge `g` of `G` a connected set `Γ g ∋ g` of edges of `G` with set of endpoints `A g`,
  `|A g| ≤ a`, such that each pair of sites lies in `Γ g` for at most `mult` edges `g`.
* `Act G κ K A`: `A` is a nonempty proper subset of a class and has fewer than `K` sites.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No cut with fewer than `κ` edges separates `x` from `y`. -/
def Linked (κ : ℕ) (x y : V) : Prop := ∀ A : Finset V, x ∈ A → y ∉ A → κ ≤ (bd G A).card

open Classical in
/-- The class of `x` at cut level `κ`. It need not induce a connected subgraph. -/
def cls (κ : ℕ) (x : V) : Finset V := univ.filter (Linked G κ x)

open Classical in
/-- The set of classes at cut level `κ`. -/
def classes (κ : ℕ) : Finset (Finset V) := univ.image (cls G κ)

open Classical in
/-- The edges between different classes. -/
def crossEdges (κ : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun z => ∃ x y, z = s(x, y) ∧ ¬ Linked G κ x y

/-- One block of sites and edges for each edge of `G`. The values at pairs that are not edges of `G` are not used. -/
structure Blocks (a mult : ℕ) where
  /-- The sites of the block of an edge. -/
  A : Sym2 V → Finset V
  /-- The edges of the block of an edge. -/
  Γ : Sym2 V → Finset (Sym2 V)
  /-- `Γ g` is connected and `A g` is its set of endpoints. -/
  conn : ∀ g ∈ G.edgeFinset, ConnOn (Γ g) (A g)
  /-- Blocks consist of edges of `G`. -/
  sub : ∀ g ∈ G.edgeFinset, (↑(Γ g) : Set (Sym2 V)) ⊆ G.edgeSet
  /-- An edge lies in its own block. -/
  self : ∀ g ∈ G.edgeFinset, g ∈ Γ g
  /-- Blocks have at most `a` sites. -/
  card_le : ∀ g ∈ G.edgeFinset, (A g).card ≤ a
  /-- Each pair lies in at most `mult` blocks. -/
  mult_le : ∀ e : Sym2 V, (G.edgeFinset.filter fun g => e ∈ Γ g).card ≤ mult

/-- `A` is a nonempty proper part of a class and has fewer than `K` sites. -/
def Act (κ K : ℕ) (A : Finset V) : Prop := A.Nonempty ∧ A.card < K ∧ ∃ x, A ⊂ cls G κ x

end StrongKDesign.ScaleChain

end
