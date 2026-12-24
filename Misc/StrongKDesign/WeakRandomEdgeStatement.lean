import StrongKDesign.RandomEdge.WeakStatement

/-!
# Weak designs from random-edge circuits, cut and spanning-tree forms: statements

The definitions (`iidLawW`, `IsCutBoundE`, `randTreeC`) are in `StrongKDesign/RandomEdge/WeakStatement.lean`. This file
imports only Mathlib (through that file and the Statement files it imports). The proofs are in
`Misc/StrongKDesign/RandomEdge/Assembly.lean` (`weakRandomEdgeTreeGap`) and `Misc/StrongKDesign/RandomEdge/WeakCut.lean`
(`weakRandomEdgeCutGap`). `RelRandomEdge` (`StrongKDesign/RelDesignRandomStatement.lean`) has the same order in `n`, `ε`
and `c` for the relative error, with an existential constant; the constants here are explicit.

Every cut crosses an edge of a connected `B`, so the cut weight is at least `b`, and the cut form needs at most twice as
many gates as the tree form; on well-connected `w` (uniform all-to-all: `b ~ 1/n²`, cut weight `~ 1/n`) it needs far fewer.

## Main statements

* `WeakRandomEdgeCutGap`: if every cut has weight at least `c > 0` (`IsCutBoundE w c`), then
  `T ≥ (randEdgeC q k (pathGap q k) / c) log(n k log q / ε²)` gates have weak `k`-error at most `ε`, with
  `randEdgeC q k Δ = 6 arbK4 q k Δ · randEdgeCpath q k Δ`.
* `WeakRandomEdgeTreeGap`: if `w ≥ b > 0` on a duplicate-free connected gate list `B` (for example a spanning tree;
  cycles are allowed), then `T ≥ (randTreeC q k (pathGap q k) / b) log(n k log q / ε²)` gates have weak `k`-error
  at most `ε`. It assumes `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`), which holds for
  `q ≥ 2`, `k ≥ 1` by `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The constant of the cut statement: `6 arbK4 q k Δ · C_path`. -/
def randEdgeC (q k : ℕ) (Δ : ℝ) : ℝ := 6 * arbK4 q k Δ * randEdgeCpath q k Δ

/-- **Weak `k`-designs from i.i.d. random edges, cut form.** Let `w` be a probability vector on the ordered pairs
whose cuts all have weight at least `c > 0` (`IsCutBoundE w c`). If `0 < pathGap q k`, then
`T ≥ (randEdgeC q k (pathGap q k) / c) log(n k log q / ε²)` i.i.d. gates on edges drawn from `w` have weak
`k`-error at most `ε`. -/
def WeakRandomEdgeCutGap : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → 0 < c → IsCutBoundE w c → 0 < pathGap q k →
    randEdgeC q k (pathGap q k) / c * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T →
    WeakErrLe (iidLawW n q w T) k ε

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
