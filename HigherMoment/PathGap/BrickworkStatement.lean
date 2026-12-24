import PathGap.Statement

/-!
# The brickwork layer operator: statements

This file imports only Mathlib (through `PathGap/Statement.lean`) and is part of the audit surface. The proofs are in
`PathGap/Brickwork.lean`.

One period of the brickwork circuit on `n` sites applies independent Haar gates to the edges `(i, i + 1)` with `i` odd
and then to those with `i` even. `layerTwirl q t n p` is the composition of the edge twirls over the edges with
`i % 2 = p`; these twirls commute, since the edges are disjoint. `BrickworkBound q t n c` says that
`‖E_even E_odd − G‖ ≤ c` in the operator norm for the Hilbert–Schmidt inner product, with `G` the global twirl.

* `BrickworkChainTheorem`: for `q ≥ 2` the three-site bound at order `t` gives `BrickworkBound` with
  `c = 2 overlap(q) cos (π / n)`, for every `n ≥ 2`. The three-site bound is a hypothesis here.
* `BrickworkTheorem`: for `q ≥ 3`, `t ≥ 2`, `n ≥ 2` the norm is equal to `2 overlap(q) cos (π / n)`. No hypothesis is
  left.
-/

open Matrix

noncomputable section

namespace PathGap

/-- The composition of the edge twirls over the edges `(i, i + 1)` with `i % 2 = p`. -/
def layerTwirl (q t n p : ℕ) (X : Op n q t) : Op n q t :=
  ((List.finRange (n - 1)).filter fun i => i.1 % 2 = p).foldr (fun i Y => edgeTwirl q t i Y) X

/-- `‖(E_even E_odd − G) X‖ ≤ c ‖X‖` in Hilbert–Schmidt norm, for every operator `X`. -/
def BrickworkBound (q t n : ℕ) (c : ℝ) : Prop :=
  ∀ X : Op n q t,
    ((layerTwirl q t n 0 (layerTwirl q t n 1 X) - globalTwirl q t n X)ᴴ *
      (layerTwirl q t n 0 (layerTwirl q t n 1 X) - globalTwirl q t n X)).trace.re ≤ c ^ 2 * (Xᴴ * X).trace.re

/-- The three-site bound at order `t` bounds the brickwork layer operator at order `t` and every length. -/
def BrickworkChainTheorem : Prop :=
  ∀ q t : ℕ, 2 ≤ q → ThreeSiteBound q t → ∀ n, 2 ≤ n → BrickworkBound q t n (2 * overlap q * Real.cos (Real.pi / n))

/-- For `q ≥ 3`, `t ≥ 2`, `n ≥ 2` the smallest `c ≥ 0` with `BrickworkBound q t n c` is `2 overlap(q) cos (π / n)`. -/
def BrickworkTheorem : Prop :=
  ∀ q t n : ℕ, 3 ≤ q → 2 ≤ t → 2 ≤ n →
    IsLeast {c : ℝ | 0 ≤ c ∧ BrickworkBound q t n c} (2 * overlap q * Real.cos (Real.pi / n))

end PathGap

end
