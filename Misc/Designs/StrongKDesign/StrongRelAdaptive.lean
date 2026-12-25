import Designs.Operational.AdaptiveExperiments
import Designs.Strong.Relative.Contraction
import Misc.Designs.StrongKDesign.StrongRelStatement

/-!
# Strong relative error controls adaptive experiments: the form with expectation functionals

* `strongRelProbLe_of_strongRelLe`: `StrongRelLe` implies `StrongRelProbLe`, with the same `k` and `ε`, for the image of a
  probability measure under a continuous map into matrices.
* `strongRelProbLe_of_circuitAvgC`: the case of a fixed circuit.

Superseded: `isStrongRelativeDesign_iff_strongRelLe` (`Designs/Operational/Relative.lean`) is the equivalence with
the operational definition `ApproxDesign.IsStrongRelativeDesign`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

section Adaptive

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]

/-- **Strong relative error controls adaptive experiments.** If the Choi matrices of the ensemble `Ψ_* μ` satisfy
`(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in every sector `p + p' ≤ k`, then every outcome of every adaptive experiment with at most
`k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar value. -/
theorem strongRelProbLe_of_strongRelLe (μ : Measure G) [IsProbabilityMeasure μ]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) {k : ℕ} {ε : ℝ}
    (h : StrongRelLe (n := n) (q := q) (fun f => ∫ g, f (Ψ g) ∂μ) k ε) :
    StrongRelProbLe (n := n) (q := q) (fun f => ∫ g, f (Ψ g) ∂μ) k ε := by
  intro r hr w α κ Ω _ _ _ _ _ c o
  exact abs_integral_kProb_sub_le μ hΨ h hr w c o

end Adaptive

/-- **Adaptive experiments.** If the circuit with gate list `l` has strong relative error `ε` at order `k`, then every
outcome of every adaptive experiment with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε`
of its Haar value. -/
theorem strongRelProbLe_of_circuitAvgC {n q k : ℕ} {ε : ℝ} {l : List (Edge n)}
    (h : StrongRelLe (lawAvg (q := q) l.get) k ε) : StrongRelProbLe (lawAvg (q := q) l.get) k ε :=
  strongRelProbLe_of_strongRelLe (gateMeasure q l.length) (Ψ := circuit l.get) (continuous_circuit l.get) h

end StrongKDesign

end
