import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Matched strong additive reduction on two cliques joined by few edges: statements

This file imports only Mathlib (through the Statement files it imports). The proofs are in
`Architectures/RandomEdges/WindowArith.lean` and `Architectures/RandomEdges/WindowFree.lean`; the plan is
`Notes/wip/matched/LEAN_PLAN_WINDOW.md`.

## The model

`G` is a graph on `2m` sites. `A` is a set of `m` sites, any two distinct sites of `A` are adjacent, any two distinct
sites of `Aᶜ` are adjacent, and there are `β ≥ 1` edges between `A` and `Aᶜ`, at arbitrary positions. Each of `T`
gates is an independent Haar gate on `U(q²)` acting on an ordered pair of adjacent sites drawn uniformly
(`iidLawW (2 * m) q (reW G) T`). Errors are strong additive errors in the half norm (`SErrLe`). The only
non-arithmetic assumption is `0 < pathGap q k`.

## Main statements

* `WindowMatchedEx`: if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, then every
  `T ≥ C exp (C β log m / m) · T₂` has strong `k`-error at most the same `θ`. The constant `C` is chosen after `q` and
  `k` and before `m`, `G`, `A`, `β`, `θ`, `T₂`, `T`. The statement gives no value for `C`.
* `WindowMatchedSparseEx`: if in addition `β log m ≤ a m`, the factor is `C exp (C a)`, which does not depend on the
  size of the system or on the accuracy.

Both hold for every `m ≥ 1`. For `β` of order `m` or larger the factor in `WindowMatchedEx` is at least a power of `m`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Matched strong additive reduction, two cliques of `m` sites joined by `β ≥ 1` edges, every accuracy
`θ ≤ 1/4`.** If `T₂` uniformly random edges of `G` give strong 2-error at most `θ`, then every
`T ≥ C exp (C β log m / m) · T₂` gives strong `k`-error at most `θ`, with `C` depending on `q` and `k` only. -/
def WindowMatchedEx : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 3 ≤ k → 0 < pathGap q k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] (A : Finset (Fin (2 * m))) (β : ℕ) (θ : ℝ)
      (T₂ T : ℕ),
      1 ≤ m → A.card = m → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) → (∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) →
      ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β → 1 ≤ β → 0 < θ → θ ≤ 1 / 4 →
      SErrLe (iidLawW (2 * m) q (reW G) T₂) 2 θ →
      C * Real.exp (C * (β * Real.log m / m)) * T₂ ≤ T → SErrLe (iidLawW (2 * m) q (reW G) T) k θ

/-- **Sparse case**: if `β log m ≤ a m`, the factor of the reduction is `C exp (C a)`, with `C` depending on `q` and
`k` only. -/
def WindowMatchedSparseEx : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 3 ≤ k → 0 < pathGap q k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (a : ℝ) (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] (A : Finset (Fin (2 * m))) (β : ℕ)
      (θ : ℝ) (T₂ T : ℕ),
      1 ≤ m → A.card = m → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) → (∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) →
      ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β → 1 ≤ β → β * Real.log m ≤ a * m → 0 < θ → θ ≤ 1 / 4 →
      SErrLe (iidLawW (2 * m) q (reW G) T₂) 2 θ →
      C * Real.exp (C * a) * T₂ ≤ T → SErrLe (iidLawW (2 * m) q (reW G) T) k θ

end StrongKDesign

end
