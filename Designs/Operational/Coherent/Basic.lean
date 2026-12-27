import Designs.Operational.Strong
import Results.Definitions.CoherentDesigns

/-!
# Coherent queries: basic facts

* `ctl f G`: the block-diagonal matrix with the block `G (f a)` in the memory state `a`; `oracle` is a special case.
* `CoherentExperiment.sum_prob`, `CoherentExperiment.integrable_prob`: the outcome probabilities form a distribution.
* `isCoherentDesign_iff_tv`: a coherent design is a bound on the total variation distance of the outcome distributions.
* `isCoherentDesign_of_gain_le`: it is enough to bound the gain of every set of outcomes.
* `IsCoherentDesign.isStrongDesign`: a coherent design is a strong design with the same error.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} {ν : Measure (UG ι)} {ε : ℝ}

/-! ## Block-diagonal matrices -/

section Ctl

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The matrix that acts as `G (f a)` on the system when the memory is in the state `a`. -/
def ctl (f : N → Option Query) (G : Option Query → Matrix ι ι ℂ) : Matrix (ι × N) (ι × N) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then G (f a.2) a.1 b.1 else 0

/-- The matrix that a query of type `o` applies. -/
def optApply (o : Option Query) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := o.elim 1 fun Q => Q.apply U

theorem oracle_eq_ctl (f : N → Option Query) (U : Matrix ι ι ℂ) : oracle f U = ctl f fun o => optApply o U := rfl

theorem ctl_mul (f : N → Option Query) (G H : Option Query → Matrix ι ι ℂ) :
    ctl f G * ctl f H = ctl f fun o => G o * H o := by
  sorry

theorem ctl_one (f : N → Option Query) : ctl f (fun _ => (1 : Matrix ι ι ℂ)) = 1 := by
  sorry

theorem ctl_conjTranspose (f : N → Option Query) (G : Option Query → Matrix ι ι ℂ) :
    (ctl f G)ᴴ = ctl f fun o => (G o)ᴴ := by
  sorry

theorem ctl_isometry (f : N → Option Query) {G : Option Query → Matrix ι ι ℂ} (hG : ∀ o, (G o)ᴴ * G o = 1) :
    (ctl f G)ᴴ * ctl f G = 1 := by
  sorry

theorem ctl_const (f : N → Option Query) (A : Matrix ι ι ℂ) : ctl f (fun _ => A) = A ⊗ₖ (1 : Matrix N N ℂ) := by
  sorry

/-- A fixed query type is an uncontrolled query. -/
theorem oracle_some (Q : Query) (U : Matrix ι ι ℂ) :
    oracle (fun _ : N => some Q) U = Q.apply U ⊗ₖ (1 : Matrix N N ℂ) := by
  sorry

theorem oracle_isometry (f : N → Option Query) (U : UG ι) :
    (oracle f (U : Matrix ι ι ℂ))ᴴ * oracle f (U : Matrix ι ι ℂ) = 1 := by
  sorry

theorem continuous_oracle (f : N → Option Query) : Continuous fun U : Matrix ι ι ℂ => oracle f U := by
  sorry

end Ctl

/-! ## The outcome distribution -/

namespace CoherentExperiment

theorem run_posSemidef (x : CoherentExperiment ι t) (U : Matrix ι ι ℂ) : (x.run U).PosSemidef := by
  sorry

theorem run_trace (x : CoherentExperiment ι t) (U : UG ι) : (x.run (U : Matrix ι ι ℂ)).trace = 1 := by
  sorry

theorem continuous_run (x : CoherentExperiment ι t) : Continuous fun U : Matrix ι ι ℂ => x.run U := by
  sorry

/-- The probability of `o` for a fixed black box depends continuously on the black box. -/
theorem continuous_outcome (x : CoherentExperiment ι t) (o : x.Outcome) :
    Continuous fun U : Matrix ι ι ℂ => (x.M o * x.run U).trace.re := by
  sorry

theorem integrable_prob (x : CoherentExperiment ι t) (ν : Measure (UG ι)) [IsFiniteMeasure ν] (o : x.Outcome) :
    Integrable (fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re) ν := by
  sorry

theorem sum_prob (x : CoherentExperiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] :
    ∑ o, x.prob ν o = 1 := by
  sorry

/-- Bob is right with probability `1/2` plus half of what the outcomes on which he says "`ν`" gain under `ν`. -/
theorem successProb_eq (x : CoherentExperiment ι t) (ν : Measure (UG ι)) (guess : x.Outcome → Bool) :
    x.successProb ν guess =
      1 / 2 + 1 / 2 * ∑ o, if guess o then x.prob ν o - x.prob (haar ι) o else 0 := by
  sorry

end CoherentExperiment

/-! ## Coherent designs -/

theorem isCoherentDesign_iff_tv (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ) :
    IsCoherentDesign ν t ε ↔ ∀ x : CoherentExperiment ι t, tv (x.prob ν) (x.prob (haar ι)) ≤ ε := by
  sorry

theorem isCoherentDesign_of_gain_le [IsProbabilityMeasure ν]
    (h : ∀ (x : CoherentExperiment ι t) (guess : x.Outcome → Bool),
      ∑ o, (if guess o then x.prob ν o - x.prob (haar ι) o else 0) ≤ ε) : IsCoherentDesign ν t ε := by
  sorry

/-- An experiment with prescribed query types, as a coherent one. -/
def Experiment.toCoherent (x : ApproxDesign.Experiment ι t) : CoherentExperiment ι t where
  Memory := x.Memory
  Kraus := x.Kraus
  Outcome := x.Outcome
  query k _ := some (x.query k)
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  K := x.K
  K_sum := x.K_sum
  M := x.M
  M_psd := x.M_psd
  M_sum := x.M_sum

theorem Experiment.toCoherent_run (x : ApproxDesign.Experiment ι t) (U : Matrix ι ι ℂ) :
    x.toCoherent.run U = x.run U := by
  sorry

/-- **A coherent design is a strong design**, with the same error and the same number of queries. -/
theorem IsCoherentDesign.isStrongDesign (h : IsCoherentDesign ν t ε) : IsStrongDesign ν t ε := by
  sorry

end ApproxDesign
