import ApproxDesign.LawStatement

/-!
# Strong designs and additive error: statements

The usual *additive error* of an ensemble `ν` is the diamond norm of `Φ_ν - Φ_Haar`, where `Φ_ν` is the channel that
applies `U^{⊗t}` for a random `U` from `ν`. It covers experiments that make `t` queries to `U` in parallel. Here, as in
the definition of a strong design, each copy may be any of `U, Uᵀ, U†, Ū`: `w k` is the type of the `k`-th copy, and the
additive error is the largest diamond norm over all choices of `w` (`AdditiveLe`).

* `AdditiveOfStrong`: a strong `ε`-design has additive error at most `2ε`, for every number of queries. This includes
  the usual additive error, where every copy is `U`.
* `StrongIffAdditive`: the converse for two queries, if `ν` is invariant under single-site unitaries. Then adaptive
  queries gain nothing over parallel ones.
* `StrongIffAdditiveCircuit`: the same for every circuit of Haar-random gates in which every site is touched.

The factor 2 is the ratio of trace norm to total variation distance.

The converse needs all four types. The parallel experiment that replaces an adaptive one may use other types: `U` then
`U†` is replaced by `Uᵀ` and `U†` in parallel. Copies of `U` and `Ū` alone, as in the additive error of strong designs
in arXiv:2509.26310, do not suffice (not proved in Lean). For the gates `(1,2), (3,4), (2,3)` on four qubits, half the
largest diamond norm is `64/85` with `U` and `Ū` and `16/17` with all four types.

The proofs are in `Additive.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Query Reg Edge EveryTouched)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-! ## Additive error -/

/-- The trace norm `‖A‖₁`: the sum of the singular values, which are the square roots of the eigenvalues of `A†A`. -/
def traceNorm {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- `t` parallel queries: the tensor product over `k` of `U, Uᵀ, U†` or `Ū`, according to the type `w k`. -/
def queryPow (w : Fin t → Query) (U : Matrix ι ι ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun a b => ∏ k, (w k).apply U (a k) (b k)

/-- The channel of `t` parallel queries, with a reference system `R`: `X ↦ E_ν (W ⊗ 1) X (W ⊗ 1)†` for
`W = queryPow w U`. If every type is `.fwd`, this is the `t`-copy channel `moment` of `EquivalenceStatement.lean`
(`queryMoment_fwd` in `Additive.lean`). -/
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

/-! ## Statements -/

/-- A strong `ε`-design has additive error at most `2ε`. -/
def AdditiveOfStrong : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ),
    IsStrongDesign ν t ε → AdditiveLe ν t (2 * ε)

/-- `ν` does not change when `U` is multiplied by a product `⨂ᵢ vᵢ` of single-site unitaries, on the left or on the
right. -/
def LocallyInvariant {n q : ℕ} (ν : Measure (UG (Reg n q))) : Prop :=
  ∀ (v : Fin n → UG (Fin q)) (V : UG (Reg n q)),
    (V : Matrix (Reg n q) (Reg n q) ℂ) = Matrix.of (fun x y => ∏ i, (v i : Matrix (Fin q) (Fin q) ℂ) (x i) (y i)) →
    ν.map (V * ·) = ν ∧ ν.map (· * V) = ν

/-- For two queries and a locally invariant ensemble, `ν` is a strong `ε`-design iff its additive error is at most
`2ε`. So the best adaptive experiment is no better than the best parallel one. -/
def StrongIffAdditive : Prop :=
  ∀ (n q : ℕ) (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] (ε : ℝ), 1 ≤ q → LocallyInvariant ν →
    (IsStrongDesign ν 2 ε ↔ AdditiveLe ν 2 (2 * ε))

/-- A circuit of Haar-random gates in which every site is touched is a strong `ε`-approximate 2-design iff its additive
error is at most `2ε`. -/
def StrongIffAdditiveCircuit : Prop :=
  ∀ (n q L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 1 ≤ q → EveryTouched S →
    (IsStrongDesign (circuitLaw q S) 2 ε ↔ AdditiveLe (circuitLaw q S) 2 (2 * ε))

end ApproxDesign
