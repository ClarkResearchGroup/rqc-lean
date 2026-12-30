import Results.Definitions.Equivalence

/-!
# Additive error of an ensemble, and its round trip

The usual *additive error* of an ensemble `ν` is the diamond norm of `Φ_ν - Φ_Haar`, where `Φ_ν` is the channel that
applies `U^{⊗t}` for a random `U` from `ν`. It covers experiments that make `t` queries to `U` in parallel. Here, as in
the definition of a strong design, each copy may be any of `U, Uᵀ, U†, Ū`.

* `DiamondLe ν w δ`: the diamond norm of `Φ_ν - Φ_Haar` is at most `δ`, when `w k` is the type of the `k`-th copy. With
  `w = fun _ => .fwd` this is the usual additive error.
* `AdditiveLe ν t δ`: `DiamondLe ν w δ` for every choice `w` of the types.
* `ProductInvariant ν`: the law of `U` does not change when `U` is multiplied by a product of single-site unitaries.
* `roundTrip ν`: the law of `V⁻¹ U` for independent `U` and `V` from `ν`.

`IsWeakDesign` (`Results/Definitions/DesignVariants.lean`) also allows adaptive experiments, so a bound on the diamond
norm does not give a weak design. The normalizations differ by a factor 2: the `ε` of `IsWeakDesign` and `IsStrongDesign`
is a total variation distance, `δ` is a trace norm.

This file has definitions only. The statements are in `Results/Definitions/AdditiveEquivalence.lean` and
`Results/Weak/AdditiveFromRelative.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Query Reg)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-! ## Additive error -/

/-- The trace norm `‖A‖₁`: the sum of the singular values, which are the square roots of the eigenvalues of `A†A`. -/
def traceNorm {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- `t` parallel queries: the tensor product over `k` of `U, Uᵀ, U†` or `Ū`, according to the type `w k`. -/
def queryPow (w : Fin t → Query) (U : Matrix ι ι ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun a b => ∏ k, (w k).apply U (a k) (b k)

/-- The channel of `t` parallel queries, with a reference system `R`: `X ↦ E_ν (W ⊗ 1) X (W ⊗ 1)†` for
`W = queryPow w U`. If every type is `.fwd`, this is the `t`-copy channel `moment` of `Equivalence.lean`
(`queryMoment_fwd` in `Designs/ApproxDesign/Additive.lean`). -/
def queryMoment (ν : Measure (UG ι)) (w : Fin t → Query) {R : Type} [Fintype R] [DecidableEq R]
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ :=
  Matrix.of fun a b => ∫ U : UG ι, ((queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) * X *
    (queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ) a b ∂ν

/-- `‖Φ_ν - Φ_Haar‖_⋄ ≤ δ` for parallel queries of the types `w`: for every reference system `R` and every state `X`,
the outputs differ by at most `δ` in trace norm. States suffice, because `Φ_ν - Φ_Haar` is a difference of channels. -/
def DiamondLe (ν : Measure (UG ι)) (w : Fin t → Query) (δ : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ),
    X.PosSemidef → X.trace = 1 → traceNorm (queryMoment ν w X - queryMoment (haar ι) w X) ≤ δ

/-- The additive error of `ν` is at most `δ`: `‖Φ_ν - Φ_Haar‖_⋄ ≤ δ` for `t` parallel queries of any types. -/
def AdditiveLe (ν : Measure (UG ι)) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ w : Fin t → Query, DiamondLe ν w δ

/-- `ν` does not change when `U` is multiplied by a product `⨂ᵢ vᵢ` of single-site unitaries, on the left or on the
right. -/
def ProductInvariant {n q : ℕ} (ν : Measure (UG (Reg n q))) : Prop :=
  ∀ (v : Fin n → UG (Fin q)) (V : UG (Reg n q)),
    (V : Matrix (Reg n q) (Reg n q) ℂ) = Matrix.of (fun x y => ∏ i, (v i : Matrix (Fin q) (Fin q) ℂ) (x i) (y i)) →
    ν.map (V * ·) = ν ∧ ν.map (· * V) = ν

/-- The law of `V⁻¹ U` for independent `U` and `V` from `ν`: first `U` acts, then the inverse of an independent copy. -/
def roundTrip (ν : Measure (UG ι)) : Measure (UG ι) := (ν.prod ν).map fun p => p.1⁻¹ * p.2

end ApproxDesign
