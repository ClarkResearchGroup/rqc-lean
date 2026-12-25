import ApproxDesign.LawStatement
import StrongKDesign.Defs
import StrongKDesign.RandomEdge.WeakStatement
import StrongKDesign.RandomEdge.ExpanderStatement

/-!
# Nested-cuts lower bound for random edges: statements

`T` i.i.d. Haar two-site gates, each on an ordered pair of sites drawn from `w` (the law `iidLawW n q w T`). Let
`f : Fin n → ℕ` (the level of a site) change by at most `1` across every pair of positive weight. The sets
`{f ≤ i}` are then nested, and only pairs between the levels `i` and `i + 1` leave the set `{f ≤ i}`. If the error of
the `(1, 1)` sector (`ParErrLe _ 1 1 ε`, half norm) is at most `ε ≤ 1/4`, then `T` is at least a constant times the
sum over the levels `i` between two sites `x` and `y` of `1 / b_i`, where `b_i` bounds the total weight of the pairs
between the levels `i` and `i + 1`. This covers graphs whose bottlenecks are small cuts, such as a chain of cliques
joined by single edges.

This file has definitions and statements only; the proofs are in `LowerBounds/NestedCuts/Proof.lean`.

## Main definitions

* `IsStepFn w f`: `f` changes by at most `1` across every ordered pair of nonzero weight.
* `JoinsLevels f i e`: one site of `e` has level `i` and the other has level `i + 1`.
* `levelW w f i`: the total weight of the ordered pairs that join the levels `i` and `i + 1`.
* `levelE G f i`: the number of edges of `G` that join the levels `i` and `i + 1`.

## Main statements

* `NestedCutsUniform`: `levelW ≤ b` at every level between `x` and `y` implies `T ≥ (f y - f x) / (4 b)`.
* `NestedCutsSum`: `levelW i ≤ b i` implies `T ≥ (1/10) ∑_i 1 / b_i`.
* `NestedCutsGraphUniform`: uniformly random edges of a graph with `E` edges and `levelE ≤ B` imply
  `T ≥ (E / (4 B)) (f y - f x)`.
* `NestedCutsGraphSum`: the same with `levelE i ≤ B i`: `T ≥ (E / 10) ∑_i 1 / B_i`.
* `NestedCutsDesign`: hence the same bound for strong `ε`-approximate `k`-designs (`ApproxDesign.IsStrongDesign`), `k ≥ 2`,
  `ε ≤ 1/4`.

All sums and differences run over the levels `f x ≤ i < f y`; if `f y ≤ f x` the bounds say nothing.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

variable {n : ℕ}

/-- `f` changes by at most `1` across every ordered pair of nonzero weight. -/
def IsStepFn (w : Edge n → ℝ) (f : Fin n → ℕ) : Prop :=
  ∀ e, w e ≠ 0 → f e.1.1 ≤ f e.1.2 + 1 ∧ f e.1.2 ≤ f e.1.1 + 1

/-- One site of the pair `e` has level `i` and the other has level `i + 1`. -/
def JoinsLevels (f : Fin n → ℕ) (i : ℕ) (e : Edge n) : Prop :=
  (f e.1.1 = i ∧ f e.1.2 = i + 1) ∨ (f e.1.1 = i + 1 ∧ f e.1.2 = i)

instance (f : Fin n → ℕ) (i : ℕ) (e : Edge n) : Decidable (JoinsLevels f i e) := by
  unfold JoinsLevels; infer_instance

/-- The total weight of the ordered pairs that join the levels `i` and `i + 1` (both orientations). -/
def levelW (w : Edge n → ℝ) (f : Fin n → ℕ) (i : ℕ) : ℝ := ∑ e, if JoinsLevels f i e then w e else 0

/-- The number of edges of `G` that join the levels `i` and `i + 1`. -/
def levelE (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → ℕ) (i : ℕ) : ℕ :=
  ((reEdges G).filter fun e => JoinsLevels f i e).card

/-- **Nested cuts, one bound for all levels**: if at every level between `x` and `y` a gate joins that level to the
next with probability at most `b`, a `(1, 1)` error at most `1/4` needs `T ≥ (f y - f x) / (4 b)` gates. -/
def NestedCutsUniform : Prop :=
  ∀ (n q T : ℕ) (w : Edge n → ℝ) (f : Fin n → ℕ) (b ε : ℝ) (x y : Fin n),
    2 ≤ q → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → IsStepFn w f → 0 < b →
    (∀ i ∈ Finset.Ico (f x) (f y), levelW w f i ≤ b) → ε ≤ 1 / 4 → ParErrLe (iidLawW n q w T) 1 1 ε →
    ((f y - f x : ℕ) : ℝ) / (4 * b) ≤ T

/-- **Nested cuts, sum form**: if a gate joins the levels `i` and `i + 1` with probability at most `b i`, a `(1, 1)`
error at most `1/4` needs `T ≥ (1/10) ∑_{f x ≤ i < f y} 1 / b i` gates. -/
def NestedCutsSum : Prop :=
  ∀ (n q T : ℕ) (w : Edge n → ℝ) (f : Fin n → ℕ) (b : ℕ → ℝ) (ε : ℝ) (x y : Fin n),
    2 ≤ q → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → IsStepFn w f → (∀ i ∈ Finset.Ico (f x) (f y), 0 < b i) →
    (∀ i ∈ Finset.Ico (f x) (f y), levelW w f i ≤ b i) → ε ≤ 1 / 4 → ParErrLe (iidLawW n q w T) 1 1 ε →
    1 / 10 * ∑ i ∈ Finset.Ico (f x) (f y), 1 / b i ≤ T

/-- **Nested cuts for uniformly random edges**: with `E` edges and at most `B` edges between consecutive levels,
`T ≥ (E / (4 B)) (f y - f x)`. -/
def NestedCutsGraphUniform : Prop :=
  ∀ (n q T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → ℕ) (B : ℕ) (ε : ℝ) (x y : Fin n),
    2 ≤ q → 0 < B → (∀ u v, G.Adj u v → f u ≤ f v + 1) →
    (∀ i ∈ Finset.Ico (f x) (f y), levelE G f i ≤ B) → ε ≤ 1 / 4 → ParErrLe (iidLawW n q (reW G) T) 1 1 ε →
    (reE G : ℝ) / (4 * B) * ((f y - f x : ℕ) : ℝ) ≤ T

/-- **Nested cuts for uniformly random edges, sum form**: with `E` edges and at most `B i` edges between the levels
`i` and `i + 1`, `T ≥ (E / 10) ∑_{f x ≤ i < f y} 1 / B i`. -/
def NestedCutsGraphSum : Prop :=
  ∀ (n q T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → ℕ) (B : ℕ → ℝ) (ε : ℝ) (x y : Fin n),
    2 ≤ q → (∀ u v, G.Adj u v → f u ≤ f v + 1) → (∀ i ∈ Finset.Ico (f x) (f y), 0 < B i) →
    (∀ i ∈ Finset.Ico (f x) (f y), (levelE G f i : ℝ) ≤ B i) → ε ≤ 1 / 4 →
    ParErrLe (iidLawW n q (reW G) T) 1 1 ε →
    (reE G : ℝ) / 10 * ∑ i ∈ Finset.Ico (f x) (f y), 1 / B i ≤ T

/-- **Nested cuts for strong designs.** If `T` uniformly random edges of `G` form a strong `ε`-approximate `k`-design,
`ε ≤ 1/4`, `k ≥ 2`, then `T ≥ (E / 10) ∑_{f x ≤ i < f y} 1 / B i`, with `f` and `B` as in `NestedCutsGraphSum`. -/
def NestedCutsDesign : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → ℕ) (B : ℕ → ℝ) (ε : ℝ) (x y : Fin n),
    2 ≤ q → 2 ≤ k → (∀ u v, G.Adj u v → f u ≤ f v + 1) → (∀ i ∈ Finset.Ico (f x) (f y), 0 < B i) →
    (∀ i ∈ Finset.Ico (f x) (f y), (levelE G f i : ℝ) ≤ B i) → ε ≤ 1 / 4 →
    IsStrongDesign (randomEdgeLaw q (reW G) T) k ε →
    (reE G : ℝ) / 10 * ∑ i ∈ Finset.Ico (f x) (f y), 1 / B i ≤ T

end StrongKDesign

end
