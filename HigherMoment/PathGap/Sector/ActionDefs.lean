import Mathlib

/-!
# Unitary actions of a matrix Lie algebra and the parts of the Casimir operator: definitions

`LieRep ι W` is a representation `ρ` of the Lie algebra of all matrices on `ℂ^ι` on an inner product space `W`, with
`ρ(X)† = ρ(Xᴴ)` and `ρ(1) = 0`. For a tensor product `ℂ^α ⊗ ℂ^β` the sums over an orthonormal basis of traceless
matrices are written with the traceless parts `ê_{ij} = e_{ij} − δ_{ij} / |α|` of the matrix units, as
`∑_{ij} ê_{ij} ⊗ ê_{ji}`.

* `LieRep.casimir`: the Casimir operator `∑_{ij} ρ(e_{ij}) ρ(e_{ji})`;
* `LieRep.XAM`, `LieRep.XMC`, `LieRep.XAC`, `LieRep.XAMC`: its parts on two or three of the legs `α, μ, γ`;
* `LieRep.Theta v Z`: the second moment `∑ Z_{(j,l),(k,m)} ∑_{ab} ρ(ê_{ab} ⊗ e_{jk}) ρ(ê_{ba} ⊗ e_{lm}) v`;
* `tracelessPart ε`, `ε = ± 1`: the projection of a matrix on `ℂ^β ⊗ ℂ^β` onto the matrices `Z` with `F Z = Z F = ε Z`
  and vanishing partial trace, where `F` is the swap;
* `LieRep.weightS`, `LieRep.weightA`: the sums of `‖Θ(Π Z)‖²` over the matrix units `Z`, for these two projections `Π`.
-/

open Matrix Kronecker

noncomputable section

namespace PathGap

variable {ι α β μ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A representation of the Lie algebra of all matrices on `ℂ^ι` with `ρ(X)† = ρ(Xᴴ)` and `ρ(1) = 0`. -/
structure LieRep (ι W : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  /-- the action -/
  ρ : Matrix ι ι ℂ →ₗ[ℂ] W →ₗ[ℂ] W
  lie : ∀ X Y w, ρ (X * Y - Y * X) w = ρ X (ρ Y w) - ρ Y (ρ X w)
  adj : ∀ X w w', inner ℂ (ρ X w) w' = inner ℂ w (ρ Xᴴ w')
  one : ρ 1 = 0

/-- The traceless part `e_{ij} − δ_{ij} / |ι|` of a matrix unit. -/
def tl (i j : ι) : Matrix ι ι ℂ := Matrix.single i j 1 - (if i = j then (Fintype.card ι : ℂ)⁻¹ else 0) • 1

namespace LieRep

/-- The Casimir operator `∑_{ij} ρ(e_{ij}) ρ(e_{ji})`. -/
def casimir (R : LieRep ι W) : W →ₗ[ℂ] W :=
  ∑ i, ∑ j, R.ρ (Matrix.single i j 1) ∘ₗ R.ρ (Matrix.single j i 1)

/-- The part of the Casimir operator on the legs `α`, `μ`. -/
def XAM (R : LieRep (α × μ × γ) W) : W →ₗ[ℂ] W :=
  (Fintype.card γ : ℂ)⁻¹ • ∑ i : α, ∑ i' : α, ∑ k : μ, ∑ k' : μ,
    R.ρ (tl i i' ⊗ₖ (tl k k' ⊗ₖ (1 : Matrix γ γ ℂ))) ∘ₗ R.ρ (tl i' i ⊗ₖ (tl k' k ⊗ₖ (1 : Matrix γ γ ℂ)))

/-- The part of the Casimir operator on the legs `μ`, `γ`. -/
def XMC (R : LieRep (α × μ × γ) W) : W →ₗ[ℂ] W :=
  (Fintype.card α : ℂ)⁻¹ • ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
    R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (tl k k' ⊗ₖ tl l l')) ∘ₗ R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (tl k' k ⊗ₖ tl l' l))

/-- The part of the Casimir operator on the legs `α`, `γ`. -/
def XAC (R : LieRep (α × μ × γ) W) : W →ₗ[ℂ] W :=
  (Fintype.card μ : ℂ)⁻¹ • ∑ i : α, ∑ i' : α, ∑ l : γ, ∑ l' : γ,
    R.ρ (tl i i' ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ tl l l')) ∘ₗ R.ρ (tl i' i ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ tl l' l))

/-- The part of the Casimir operator on all three legs. -/
def XAMC (R : LieRep (α × μ × γ) W) : W →ₗ[ℂ] W :=
  ∑ i : α, ∑ i' : α, ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
    R.ρ (tl i i' ⊗ₖ (tl k k' ⊗ₖ tl l l')) ∘ₗ R.ρ (tl i' i ⊗ₖ (tl k' k ⊗ₖ tl l' l))

/-- The second moment `∑ Z_{(j,l),(k,m)} ∑_{ab} ρ(ê_{ab} ⊗ e_{jk}) ρ(ê_{ba} ⊗ e_{lm}) v`. -/
def Theta (R : LieRep (α × β) W) (v : W) (Z : Matrix (β × β) (β × β) ℂ) : W :=
  ∑ x : β × β, ∑ y : β × β, Z x y • ∑ a : α, ∑ b : α,
    R.ρ (tl a b ⊗ₖ Matrix.single x.1 y.1 1) (R.ρ (tl b a ⊗ₖ Matrix.single x.2 y.2 1) v)

end LieRep

/-- The swap of the two factors of `ℂ^β ⊗ ℂ^β`; equal to `Rqc.swapOp` by definition (`swapM_eq`). -/
def swapM (β : Type*) [DecidableEq β] : Matrix (β × β) (β × β) ℂ :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- The partial trace over the second factor; equal to `Rqc.ptraceRight` by definition. -/
def trTwo (Z : Matrix (β × β) (β × β) ℂ) : Matrix β β ℂ := Matrix.of fun i j => ∑ k, Z (i, k) (j, k)

/-- For `ε = ± 1`: with `P = (1 + ε F) / 2`, `R = tr₂ (P Z P)`, `n = |β|` and
`X = (2 R − tr R / (n + ε)) / (n + 2 ε)`, the matrix `P Z P − P (X ⊗ 1 + 1 ⊗ X) P`. It is the orthogonal
projection of `Z` onto the matrices with `F Z = Z F = ε Z` and `tr₂ Z = 0`. -/
def tracelessPart (ε : ℂ) (Z : Matrix (β × β) (β × β) ℂ) : Matrix (β × β) (β × β) ℂ :=
  let P : Matrix (β × β) (β × β) ℂ := (1 / 2 : ℂ) • (1 + ε • swapM β)
  let R := trTwo (P * Z * P)
  let X : Matrix β β ℂ := ((Fintype.card β : ℂ) + 2 * ε)⁻¹ •
    ((2 : ℂ) • R - (((Fintype.card β : ℂ) + ε)⁻¹ * R.trace) • 1)
  P * Z * P - P * (X ⊗ₖ 1 + 1 ⊗ₖ X) * P

/-- The sum of `‖Θ(Π Z)‖²` over the matrix units `Z`, `Π = tracelessPart 1`. -/
def LieRep.weightS (R : LieRep (α × β) W) (v : W) : ℝ :=
  ∑ x : β × β, ∑ y : β × β, ‖R.Theta v (tracelessPart 1 (Matrix.single x y 1))‖ ^ 2

/-- The sum of `‖Θ(Π Z)‖²` over the matrix units `Z`, `Π = tracelessPart (-1)`. -/
def LieRep.weightA (R : LieRep (α × β) W) (v : W) : ℝ :=
  ∑ x : β × β, ∑ y : β × β, ‖R.Theta v (tracelessPart (-1) (Matrix.single x y 1))‖ ^ 2

end PathGap

end
