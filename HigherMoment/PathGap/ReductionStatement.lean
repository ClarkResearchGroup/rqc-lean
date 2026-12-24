import PathGap.Statement

/-!
# Reduction of the three-site bound to finitely many orders: statement

This file imports only Mathlib (through `PathGap/Statement.lean`) and is part of the audit surface. The proof is in
`PathGap/Reduction.lean`.

The matrix unit `e_ab` of the three-site space `ℂ^{q³}` acts on operators on `t` copies by the commutator with
`∑_c 1 ⊗ ⋯ ⊗ e_ab ⊗ ⋯ ⊗ 1`; entrywise this is `genAct a b`. The Casimir operator `casimir = ∑_{a, b} e_ab e_ba` commutes
with all twirls.

* `CasimirSectorBound q t L₀`: on the eigenspaces of the Casimir operator with eigenvalue at least `L₀`, the operator
  `E₀ E₁ E₀` has no eigenvalue strictly between `overlap(q)²` and `1`.
* `ReductionTheorem`: if `1 ≤ t₀` and `2 t₀ ≤ q³`, then the three-site bound at the single order `t₀ − 1`, together with
  `CasimirSectorBound q t L₀` for all `t ≥ t₀`, where `L₀ = 2 t₀ q³ − 2 t₀ (t₀ − 1)`, implies the three-site bound at
  every order.

**Both assumptions are hypotheses of `ReductionTheorem`.** For `q ≥ 3` they are proved, with `t₀ = 4` for `q ≥ 4`
(`L₀ = 8 q³ − 24`) and `t₀ = 6` for `q = 3` (`L₀ = 264`): `CasimirSectorBound` in `PathGap/Sector/SectorBound.lean`, and
the three-site bound at order `t₀ − 1` in `PathGap/SmallOrder/`. `threeSiteTheorem` in `PathGap/Main.lean` combines
them. For `q = 2` the conclusion fails numerically at `t = 4` (see `PathGap/Statement.lean`), so there the two
assumptions cannot both hold.
-/

open Matrix

noncomputable section

namespace PathGap

/-- The action of the matrix unit `e_ab` of the `n`-site register on operators on `t` copies:
`(e_ab X)(I, J) = ∑_{r : I_r = a} X(I[r ↦ b], J) − ∑_{s : J_s = b} X(I, J[s ↦ a])`. -/
def genAct {n q t : ℕ} (a b : Reg n q) (X : Op n q t) : Op n q t :=
  Matrix.of fun I J => (∑ r, if I r = a then X (Function.update I r b) J else 0) -
    ∑ s, if J s = b then X I (Function.update J s a) else 0

/-- The Casimir operator `X ↦ ∑_{a, b} e_ab (e_ba X)`. -/
def casimir {n q t : ℕ} (X : Op n q t) : Op n q t := ∑ a : Reg n q, ∑ b : Reg n q, genAct a b (genAct b a X)

/-- On Casimir eigenvectors with eigenvalue `L ≥ L₀`, every eigenvalue `x < 1` of `E₀ E₁ E₀` is at most `overlap(q)²`;
here `E₀, E₁` are the twirls on the edges `(0, 1)`, `(1, 2)` of three sites. A hypothesis of `ReductionTheorem`; proved
in `PathGap/Sector/SectorBound.lean` for `q ≥ 4`, `L₀ = 8 q³ − 24` and for `q = 3`, `L₀ = 264`. -/
def CasimirSectorBound (q t : ℕ) (L₀ : ℝ) : Prop :=
  ∀ (L x : ℝ) (X : Op 3 q t), L₀ ≤ L → X ≠ 0 → casimir X = (L : ℂ) • X →
    edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X)) = (x : ℂ) • X →
    x < 1 → x ≤ overlap q ^ 2

/-- **Reduction to finitely many orders.** -/
def ReductionTheorem : Prop :=
  ∀ q t₀ : ℕ, 2 ≤ q → 1 ≤ t₀ → 2 * t₀ ≤ q ^ 3 → ThreeSiteBound q (t₀ - 1) →
    (∀ t, t₀ ≤ t → CasimirSectorBound q t (2 * t₀ * (q : ℝ) ^ 3 - 2 * t₀ * ((t₀ : ℝ) - 1))) →
    ∀ t, ThreeSiteBound q t

end PathGap

end
