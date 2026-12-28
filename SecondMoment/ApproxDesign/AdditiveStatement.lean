import ApproxDesign.LawStatement

/-!
# Additive error, strong designs and relative error: statements

The usual *additive error* of an ensemble `ν` is the diamond norm of `Φ_ν - Φ_Haar`, where `Φ_ν` is the channel that
applies `U^{⊗t}` for a random `U` from `ν`. It covers experiments that make `t` queries to `U` in parallel. Here, as in
the definition of a strong design, each copy may be any of `U, Uᵀ, U†, Ū`: `w k` is the type of the `k`-th copy, and the
additive error is the largest diamond norm over all choices of `w` (`AdditiveLe`).

* `AdditiveOfStrong`: a strong `ε`-design has additive error at most `2ε`, for every number of queries. This includes
  the usual additive error, where every copy is `U`.
* `StrongIffAdditive`: the converse for two queries, if `ν` is invariant under single-site unitaries. Then adaptive
  queries gain nothing over parallel ones.
* `StrongIffAdditiveCircuit`: the same for every circuit of Haar-random gates in which every site is touched.
* `AdditiveOfRelativeRoundTrip`: relative error `ε²` of the *round trip*, which applies `U` and then the inverse of an
  independent copy, gives additive error `ε` of `ν` for queries to `U`.
* `AdditiveOfRelativeCircuit`: the same for a circuit. Its round trip is the circuit followed by independent gates on the
  same pairs of sites in reverse order.
* `AdditiveOfRelativeDepth`: for gates on independent random pairs of sites, relative error `ε²` after at most `2T`
  gates gives additive error `ε` for queries to `U` after `T` gates. So this additive error takes at most half as many
  gates as relative error `ε²`, rounded up.

In the first three statements the factor 2 is the ratio of trace norm to total variation distance.

The converse needs all four types. The parallel experiment that replaces an adaptive one may use other types: `U` then
`U†` is replaced by `Uᵀ` and `U†` in parallel. Copies of `U` and `Ū` alone, as in the additive error of strong designs
in arXiv:2509.26310, do not suffice (not proved in Lean). For the gates `(1,2), (3,4), (2,3)` on four qubits, half the
largest diamond norm is `64/85` with `U` and `Ū` and `16/17` with all four types.

The proofs are in `Additive.lean` and `RoundTrip.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Query Reg Edge EveryTouched rev)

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

/-! ## Additive error and relative error at twice the depth -/

/-- The law of `V⁻¹ U` for independent `U` and `V` from `ν`: first `U` acts, then the inverse of an independent copy. -/
def roundTrip (ν : Measure (UG ι)) : Measure (UG ι) := (ν.prod ν).map fun p => p.1⁻¹ * p.2

/-- If the round trip has relative error `ε²`, then the usual additive error of `ν`, the diamond norm of
`Φ_ν - Φ_Haar` for parallel queries to `U`, is at most `ε`. -/
def AdditiveOfRelativeRoundTrip : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ),
    0 ≤ ε → IsRelativeDesign (roundTrip ν) t (ε ^ 2) → DiamondLe ν (fun _ : Fin t => .fwd) ε

/-- If the circuit with schedule `S` followed by the reversed schedule, all gates being independent, has relative error
`ε²`, then the circuit `S` has additive error at most `ε` for queries to `U`. -/
def AdditiveOfRelativeCircuit : Prop :=
  ∀ (n q L : ℕ) (S : Fin L → Edge n) (t : ℕ) (ε : ℝ), 1 ≤ q → 0 ≤ ε →
    IsRelativeDesign (circuitLaw q (Fin.append S (rev S))) t (ε ^ 2) →
    DiamondLe (circuitLaw q S) (fun _ : Fin t => .fwd) ε

/-- For gates on independent random pairs of sites: if `T'` gates give relative error `ε²`, then every `T ≥ T'/2` gates
give additive error at most `ε` for queries to `U`. -/
def AdditiveOfRelativeDepth : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (T T' t : ℕ) (ε : ℝ), 1 ≤ q → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 ≤ ε →
    T' ≤ 2 * T → IsRelativeDesign (randomEdgeLaw q w T') t (ε ^ 2) →
    DiamondLe (randomEdgeLaw q w T) (fun _ : Fin t => .fwd) ε

end ApproxDesign
