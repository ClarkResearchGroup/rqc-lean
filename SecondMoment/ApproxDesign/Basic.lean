import ApproxDesign.EquivalenceStatement
import StrongDesign.SameTypes

/-!
# Operational designs: basic facts about experiments

* `Experiment.run_posSemidef`, `Experiment.run_trace`, `Experiment.continuous_run`: the final state is a state and depends
  continuously on the black box.
* `Experiment.prob_nonneg`, `Experiment.sum_prob`: the outcome probabilities form a distribution.
* `Experiment.integrable_prob`: the integrand of `prob` is integrable for a finite measure.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

namespace Experiment

theorem run_posSemidef (x : Experiment ι t) (U : Matrix ι ι ℂ) : (x.run U).PosSemidef := by
  sorry

theorem run_trace (x : Experiment ι t) (U : UG ι) : (x.run (U : Matrix ι ι ℂ)).trace = 1 := by
  sorry

theorem continuous_run (x : Experiment ι t) : Continuous fun U : UG ι => x.run (U : Matrix ι ι ℂ) := by
  sorry

theorem integrable_prob (x : Experiment ι t) (ν : Measure (UG ι)) [IsFiniteMeasure ν] (o : x.Outcome) :
    Integrable (fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re) ν := by
  sorry

theorem prob_nonneg (x : Experiment ι t) (ν : Measure (UG ι)) (o : x.Outcome) : 0 ≤ x.prob ν o := by
  sorry

theorem sum_prob (x : Experiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] : ∑ o, x.prob ν o = 1 := by
  sorry

end Experiment

end ApproxDesign
