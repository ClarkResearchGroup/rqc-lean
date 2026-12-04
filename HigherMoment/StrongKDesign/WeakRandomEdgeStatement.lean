import StrongKDesign.AllToAllStatement
import StrongKDesign.WeakStatement

/-!
# Weak designs from random-edge circuits: definitions

This file imports only Mathlib (through `StrongKDesign/AllToAllStatement.lean`, `StrongKDesign/WeakStatement.lean`
and the Statement files they import) and is part of the audit surface. The proofs are in
`StrongKDesign/RandomEdge/Assembly.lean` (`weakRandomEdgeTreeGap`) and `StrongKDesign/RandomEdge/Headline.lean`
(`weakRandomEdgeCutGap`, through the fractional packing theorem of `RandomEdge/TreePacking.lean`).

## Main definitions

* `iidLawW n q w T`: the law of the circuit of `T` gates on i.i.d. random ordered pairs of distinct sites drawn from
  the probability vector `w : Edge n → ℝ`, with i.i.d. Haar gates on `U(q²)`: the mixture
  `∑_S w(S) ν_S` over all schedules `S : Fin T → Edge n` (`schedWeight w S = ∏_t w (S t)`). For `w = unifW n` it is
  `iidLaw n q T` (`AllToAllStatement.lean`).
* `IsCutBoundE w c`: `w` is a probability vector on ordered pairs and every nonempty proper subset `A` of the sites
  has cut weight at least `c`, where the cut weight is the total weight of the ordered pairs with exactly one
  endpoint in `A` (both orientations counted). This is the normalization of the k = 2 `IsCutBound`
  (`SecondMoment/BlockEquilibration/RandomEdgeStatement.lean`), stated on `Edge n` instead of `Gate n`.
* `randEdgeCpath q k Δ`, `randTreeC q k Δ = 3 arbK4 q k Δ · randEdgeCpath q k Δ`,
  `randEdgeC q k Δ = 6 arbK4 q k Δ · randEdgeCpath q k Δ`: the closed-form constants of the two statements.

## Main statements

* `WeakRandomEdgeTreeGap`: if `w ≥ b > 0` on a duplicate-free connected gate list `B` (for example a spanning tree;
  cycles are allowed), then `T ≥ (randTreeC q k (pathGap q k) / b) log(n k log q / ε²)` gates have weak `k`-error
  at most `ε`.
* `WeakRandomEdgeCutGap`: if every cut has weight at least `c > 0` (`IsCutBoundE w c`), then
  `T ≥ (randEdgeC q k (pathGap q k) / c) log(n k log q / ε²)` gates have weak `k`-error at most `ε`.

Both assume `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`), which is not proved in Lean.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The law of the circuit of `T` gates on i.i.d. ordered pairs drawn from `w`, with i.i.d. Haar gates on `U(q²)`:
the mixture of the fixed-schedule laws `lawAvg S` with weights `schedWeight w S`. -/
def iidLawW (n q : ℕ) (w : Edge n → ℝ) (T : ℕ) : Avg n q :=
  fun f => ∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) S f

/-- `w` is a probability vector on ordered pairs of distinct sites whose cut weight is at least `c` on every
nonempty proper subset `A` of the sites (the cut weight of `A` is the total weight of the pairs with exactly one
endpoint in `A`). -/
def IsCutBoundE {n : ℕ} (w : Edge n → ℝ) (c : ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ 0 ≤ c ∧
    ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
      c ≤ ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e

/-- The path-factorization constant `C_path = K_leaf · e^{33/32}`, with `w₀ = max 5 ⌈log_q (896 k²)⌉` and
`K_leaf = (32 k (8 w₀) log q + 8) / Δ + 4`. -/
def randEdgeCpath (q k : ℕ) (Δ : ℝ) : ℝ :=
  ((32 * (k : ℝ) * ((8 * max 5 (Nat.clog q (896 * k ^ 2)) : ℕ) : ℝ) * Real.log q + 8) / Δ + 4) *
    Real.exp (33 / 32)

/-- The constant of the spanning-tree statement: `3 arbK4 q k Δ · C_path`. -/
def randTreeC (q k : ℕ) (Δ : ℝ) : ℝ := 3 * arbK4 q k Δ * randEdgeCpath q k Δ

/-- The constant of the cut statement: `6 arbK4 q k Δ · C_path`. -/
def randEdgeC (q k : ℕ) (Δ : ℝ) : ℝ := 6 * arbK4 q k Δ * randEdgeCpath q k Δ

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

/-- **Weak `k`-designs from i.i.d. random edges, cut form.** Let `w` be a probability vector on the ordered pairs
whose cuts all have weight at least `c > 0` (`IsCutBoundE w c`). If `0 < pathGap q k`, then
`T ≥ (randEdgeC q k (pathGap q k) / c) log(n k log q / ε²)` i.i.d. gates on edges drawn from `w` have weak
`k`-error at most `ε`. -/
def WeakRandomEdgeCutGap : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → 0 < c → IsCutBoundE w c → 0 < pathGap q k →
    randEdgeC q k (pathGap q k) / c * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T →
    WeakErrLe (iidLawW n q w T) k ε

end StrongKDesign
