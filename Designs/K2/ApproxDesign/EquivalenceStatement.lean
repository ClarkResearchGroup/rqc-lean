import ApproxDesign.Statement

/-!
# The operational definitions agree with the usual ones: statements

All statements are for every ensemble and every number `t` of queries. The proofs are in `Equivalence.lean`.

## Usual definitions

* `AdaptiveTVLe ν t ε`: for every adaptive experiment with `t` queries, the distributions of the outcome under `ν` and
  under Haar have total variation distance at most `ε`.
* `MomentOrder ν t a b`: `a Φ_Haar ≼ Φ_ν ≼ b Φ_Haar` in the completely positive order, where
  `Φ_ν(X) = E_ν (U^{⊗t} ⊗ 1) X (U^{⊗t} ⊗ 1)†` is the `t`-copy channel (`moment`) with a reference system.

## Main statements

* `StrongIffTV`: `IsStrongDesign ν t ε` iff `AdaptiveTVLe ν t ε`.
* `RelativeIffMomentOrder`: `IsRelativeDesign ν t ε` iff `MomentOrder ν t (1 - ε) (1 + ε)`.
* `RelativeIffPosterior`: `IsRelativeDesign ν t ε` iff Bob's posterior probability of "`ν`" always lies between
  `(1 - ε)/(2 - ε)` and `(1 + ε)/(2 + ε)`.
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

/-- The outcome distributions of every adaptive `t`-query experiment are within total variation distance `ε`. -/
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

/-- `a Φ_Haar ≼ Φ_ν ≼ b Φ_Haar` in the completely positive order. -/
def MomentOrder (ν : Measure (UG ι)) (t : ℕ) (a b : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ), X.PosSemidef →
    (moment ν t X - (a : ℂ) • moment (haar ι) t X).PosSemidef ∧
      ((b : ℂ) • moment (haar ι) t X - moment ν t X).PosSemidef

/-- Bob's posterior probability that the black box came from `ν`, after he has seen `o`. -/
def Experiment.posterior {t : ℕ} (x : Experiment ι t) (ν : Measure (UG ι)) (o : x.Outcome) : ℝ :=
  x.prob ν o / (x.prob ν o + x.prob (haar ι) o)

/-! ## Statements -/

/-- A strong design is a bound on total variation distance. -/
def StrongIffTV : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ),
    IsStrongDesign ν t ε ↔ AdaptiveTVLe ν t ε

/-- A relative-error design is a bound in the completely positive order. -/
def RelativeIffMomentOrder : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ)
    (ε : ℝ), IsRelativeDesign ν t ε ↔ MomentOrder ν t (1 - ε) (1 + ε)

/-- A relative-error design is a bound on Bob's posterior, for every outcome that can occur. -/
def RelativeIffPosterior : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ),
    0 ≤ ε → ε < 2 →
    (IsRelativeDesign ν t ε ↔ ∀ x : Experiment ι t, x.Forward → ∀ o, 0 < x.prob ν o + x.prob (haar ι) o →
      (1 - ε) / (2 - ε) ≤ x.posterior ν o ∧ x.posterior ν o ≤ (1 + ε) / (2 + ε))

/-- Relative error `ε` bounds Bob's success probability by `1/2 + ε/4` if he queries only `U`. -/
def RelativeSuccess : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ), IsRelativeDesign ν t ε →
    ∀ x : Experiment ι t, x.Forward → ∀ guess, x.successProb ν guess ≤ 1 / 2 + ε / 4

end ApproxDesign
