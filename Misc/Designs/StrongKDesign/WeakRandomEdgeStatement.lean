import Designs.Model.RandomEdgeStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Weak designs from random-edge circuits, cut and spanning-tree forms: statements

The definitions `iidLawW` and `IsCutBoundE` are in `Designs/Model/RandomEdgeStatement.lean`, and `randTreeC` is in
`Results/ConstantsInternal.lean`. This file imports only Mathlib (through these files and the Statement files they
import). The proofs are in
`Misc/Designs/StrongKDesign/RandomEdge/Assembly.lean` (`weakRandomEdgeTreeGap`) and `Misc/Designs/StrongKDesign/RandomEdge/WeakCut.lean`
(`weakRandomEdgeCutGap`). `RelRandomEdge` (`Results/Weak/Relative/HigherMoments.lean`) has the
same order in `n`, `ε` and `c` for the relative error, with an existential constant; the constants here are explicit.

Every cut crosses an edge of a connected `B`, so the cut weight is at least `b`, and the cut form needs at most twice as
many gates as the tree form; on well-connected `w` (uniform all-to-all: `b ~ 1/n²`, cut weight `~ 1/n`) it needs far fewer.

## Main statements

* `WeakRandomEdgeCutGap`: if every cut has weight at least `c > 0` (`IsCutBoundE w c`), then
  `T ≥ (randEdgeC q k (pathGap q k) / c) log(n k log q / ε²)` gates have weak `k`-error at most `ε`, with
  `randEdgeC q k Δ = 6 arbK4 q k Δ · randEdgeCpath q k Δ`.
* `WeakRandomEdgeTreeGap`: if `w ≥ b > 0` on a duplicate-free connected gate list `B` (for example a spanning tree;
  cycles are allowed), then `T ≥ (randTreeC q k (pathGap q k) / b) log(n k log q / ε²)` gates have weak `k`-error
  at most `ε`.

Neither has a hypothesis on the path gap, which is positive for `q ≥ 2`, `k ≥ 1` (`pathGap_pos`,
`Misc/Designs/StrongKDesign/Middle/PathGapPos.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The constant of the cut statement: `6 arbK4 q k Δ · C_path`. -/
def randEdgeC (q k : ℕ) (Δ : ℝ) : ℝ := 6 * arbK4 q k Δ * randEdgeCpath q k Δ

/-- **Weak `k`-designs from i.i.d. random edges, cut form.** Let `w` be a probability vector on the ordered pairs
whose cuts all have weight at least `c > 0` (`IsCutBoundE w c`). Then
`T ≥ (randEdgeC q k (pathGap q k) / c) log(n k log q / ε²)` i.i.d. gates on edges drawn from `w` have weak
`k`-error at most `ε`. -/
def WeakRandomEdgeCutGap : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → 0 < c → IsCutBoundE w c →
    randEdgeC q k (pathGap q k) / c * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T →
    WeakErrLe (iidLawW n q w T) k ε

/-- **Weak `k`-designs from i.i.d. random edges, spanning-tree form.** Let `w` be a probability vector on the
ordered pairs and `B` a duplicate-free connected gate list (for example a spanning tree) with `w e ≥ b > 0` for
every `e ∈ B`. Then `T ≥ (randTreeC q k (pathGap q k) / b) log(n k log q / ε²)` i.i.d. gates
on edges drawn from `w` have weak `k`-error at most `ε`. -/
def WeakRandomEdgeTreeGap : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ) (B : List (Edge n)) (b : ℝ) (T : ℕ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    IsWindow B → B.Nodup → 0 < b → (∀ e ∈ B, b ≤ w e) →
    randTreeC q k (pathGap q k) / b * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T →
    WeakErrLe (iidLawW n q w T) k ε

end StrongKDesign
