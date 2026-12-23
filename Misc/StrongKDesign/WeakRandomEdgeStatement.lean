import StrongKDesign.RandomEdge.WeakStatement

/-!
# Weak designs from random-edge circuits, spanning-tree form: statement

Split from `StrongKDesign/WeakRandomEdgeStatement.lean`, which keeps the definitions (`iidLawW`, `randTreeC`) and the
cut form `WeakRandomEdgeCutGap`. This file imports only Mathlib (through
`StrongKDesign/WeakRandomEdgeStatement.lean` and the Statement files it imports). The proof is in
`Misc/StrongKDesign/RandomEdge/Assembly.lean` (`weakRandomEdgeTreeGap`). Every cut crosses an edge of a connected
`B`, so the cut weight is at least `b`, and the cut form needs at most twice as many gates as this one; on
well-connected `w` (uniform all-to-all: `b ~ 1/n²`, cut weight `~ 1/n`) it needs far fewer.

## Main statements

* `WeakRandomEdgeTreeGap`: if `w ≥ b > 0` on a duplicate-free connected gate list `B` (for example a spanning tree;
  cycles are allowed), then `T ≥ (randTreeC q k (pathGap q k) / b) log(n k log q / ε²)` gates have weak `k`-error
  at most `ε`. It assumes `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`), which holds for
  `q ≥ 2`, `k ≥ 1` by `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Weak `k`-designs from i.i.d. random edges, spanning-tree form.** Let `w` be a probability vector on the
ordered pairs and `B` a duplicate-free connected gate list (for example a spanning tree) with `w e ≥ b > 0` for
every `e ∈ B`. If `0 < pathGap q k`, then `T ≥ (randTreeC q k (pathGap q k) / b) log(n k log q / ε²)` i.i.d. gates
on edges drawn from `w` have weak `k`-error at most `ε`. -/
def WeakRandomEdgeTreeGap : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ) (B : List (Edge n)) (b : ℝ) (T : ℕ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    IsWindow B → B.Nodup → 0 < b → (∀ e ∈ B, b ≤ w e) → 0 < pathGap q k →
    randTreeC q k (pathGap q k) / b * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T →
    WeakErrLe (iidLawW n q w T) k ε

end StrongKDesign
