import Results.Definitions.Designs

/-!
# The operational definitions agree with the usual ones: statements

All statements are for every ensemble and every number `t` of queries. The proofs are in the folder
`ApproxDesign/` of `Designs/`: `RelativeIffMomentOrder` in `MomentOrder.lean`, the others in `Equivalence.lean`. Also
proved there: Haar measure satisfies both definitions with `ε = 0`, and both are monotone in `ε` (`Equivalence.lean`); a
design for `t` queries is one for fewer queries with the same `ε` (`StrongMono.lean`).

## Usual definitions

* `AdaptiveTVLe ν t ε`: for every adaptive experiment with `t` queries, the distributions of the outcome under `ν` and
  under Haar have total variation distance at most `ε`. This is half the *measurable error* of arXiv:2507.06216 and
  arXiv:2509.26310, which is the largest trace norm between Bob's final states.
* `MomentOrder ν t a b`: `a Φ_Haar ≼ Φ_ν ≼ b Φ_Haar` in the completely positive order, where
  `Φ_ν(X) = E_ν (U^{⊗t} ⊗ 1) X (U^{⊗t} ⊗ 1)†` is the `t`-copy channel (`moment`) with a reference system.

The *additive error*, the diamond norm of `Φ_ν - Φ_Haar`, is a third and weaker notion, not treated here: it covers only
experiments that make all queries in parallel.

## Main statements

* `StrongIffTV`: `IsStrongDesign ν t ε` iff `AdaptiveTVLe ν t ε`.
* `RelativeIffMomentOrder`: `IsRelativeDesign ν t ε` iff `MomentOrder ν t (1 - ε) (1 + ε)`.
* `RelativeIffPosterior`: `IsRelativeDesign ν t ε` iff Bob's posterior probability of "`ν`", after any outcome
  that can occur, lies between `(1 - ε)/(2 - ε)` and `(1 + ε)/(2 + ε)`, for `0 ≤ ε < 2`.
* `RelativeSuccess`: a relative-error `ε` design lets Bob, querying only `U`, be right with probability at most
  `1/2 + ε/4`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar tv)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Usual definitions -/

/-- For every adaptive `t`-query experiment, the distributions of the outcome under `ν` and under Haar have total
variation distance `½ ∑ₒ |P_ν(o) - P_Haar(o)|` at most `ε`. -/
def AdaptiveTVLe (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Experiment ι t, tv (x.prob ν) (x.prob (haar ι)) ≤ ε

/-- `U^{⊗t}`. -/
def tensorPow (t : ℕ) (U : Matrix ι ι ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun a b => ∏ k, U (a k) (b k)

/-- The `t`-copy channel with a reference system `R`: `X ↦ E_ν (U^{⊗t} ⊗ 1) X (U^{⊗t} ⊗ 1)†`. -/
def moment (ν : Measure (UG ι)) (t : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ :=
  Matrix.of fun a b => ∫ U : UG ι, ((tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) * X *
    (tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ) a b ∂ν

/-- `a Φ_Haar ≼ Φ_ν ≼ b Φ_Haar` in the completely positive order: for every reference system `R` and every positive
semidefinite `X`, both differences of the outputs are positive semidefinite. -/
def MomentOrder (ν : Measure (UG ι)) (t : ℕ) (a b : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ), X.PosSemidef →
    (moment ν t X - (a : ℂ) • moment (haar ι) t X).PosSemidef ∧
      ((b : ℂ) • moment (haar ι) t X - moment ν t X).PosSemidef

/-- Bob's posterior probability that the black box came from `ν`, after he has seen `o`. -/
def Experiment.posterior {t : ℕ} (x : Experiment ι t) (ν : Measure (UG ι)) (o : x.Outcome) : ℝ :=
  x.prob ν o / (x.prob ν o + x.prob (haar ι) o)

/-! ## Statements -/

/-- `ν` is a strong `ε`-design iff no adaptive `t`-query experiment has outcome distributions under `ν` and under Haar
more than `ε` apart in total variation distance. -/
def StrongIffTV : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ),
    IsStrongDesign ν t ε ↔ AdaptiveTVLe ν t ε

/-- `ν` is a relative-error `ε` design iff `(1 - ε) Φ_Haar ≼ Φ_ν ≼ (1 + ε) Φ_Haar`. The experiments on the left are
adaptive, the channels on the right apply `U^{⊗t}` once, so for relative error adaptive queries gain nothing. -/
def RelativeIffMomentOrder : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ)
    (ε : ℝ), IsRelativeDesign ν t ε ↔ MomentOrder ν t (1 - ε) (1 + ε)

/-- A relative-error design is a bound on Bob's posterior, for every outcome that can occur. -/
def RelativeIffPosterior : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ),
    0 ≤ ε → ε < 2 →
    (IsRelativeDesign ν t ε ↔ ∀ x : Experiment ι t, x.QueriesOnlyU → ∀ o, 0 < x.prob ν o + x.prob (haar ι) o →
      (1 - ε) / (2 - ε) ≤ x.posterior ν o ∧ x.posterior ν o ≤ (1 + ε) / (2 + ε))

/-- Relative error `ε` bounds Bob's success probability by `1/2 + ε/4` if he queries only `U`. -/
def RelativeSuccess : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ), IsRelativeDesign ν t ε →
    ∀ x : Experiment ι t, x.QueriesOnlyU → ∀ guess, x.successProb ν guess ≤ 1 / 2 + ε / 4

end ApproxDesign
