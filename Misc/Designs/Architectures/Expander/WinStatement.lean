import Mathlib

/-!
# Win's bounded-degree spanning tree criterion: statement

This file imports only Mathlib and is part of the audit surface of the expander headline
(`Misc/Designs/Architectures/Expander/ExpanderLogStatement.lean`). It states, as a proposition, the theorem of S. Win
(Graphs Combin. 5
(1989) 201–205; new proof by Ellingham and Zha, J. Graph Theory 33 (2000)): a connected graph `H` such that deleting
any vertex set `S` leaves at most `(R − 2)|S| + 2` components has a spanning tree of maximum degree at most `R`.
It is used, as a hypothesis, to cut a bounded-degree expander into a tree of tiles of bounded degree (Lemma 2.1 of
the expander note). It is not proved in Lean.

## Main definitions

* `compCountDel H S`: the number of connected components of `H − S`.
* `WinSpanningTree`: Win's criterion, for graphs on `Fin N`.
-/

namespace StrongKDesign

/-- The number of connected components of `H − S` (the subgraph induced on the complement of `S`). -/
noncomputable def compCountDel {N : ℕ} (H : SimpleGraph (Fin N)) (S : Finset (Fin N)) : ℕ :=
  Nat.card (H.induce ((↑S : Set (Fin N))ᶜ)).ConnectedComponent

open Classical in
/-- **Win's criterion.** For every `R ≥ 2`, a connected graph `H` on `Fin N` with `c(H − S) ≤ (R − 2)|S| + 2` for
every vertex set `S` has a spanning tree `T ≤ H` in which every vertex has degree at most `R`. -/
def WinSpanningTree : Prop :=
  ∀ (N R : ℕ) (H : SimpleGraph (Fin N)), 2 ≤ R → H.Connected →
    (∀ S : Finset (Fin N), compCountDel H S ≤ (R - 2) * S.card + 2) →
    ∃ T : SimpleGraph (Fin N), T ≤ H ∧ T.IsTree ∧
      ∀ v, (Finset.univ.filter fun w => T.Adj v w).card ≤ R

end StrongKDesign
