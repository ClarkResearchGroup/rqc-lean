import Designs.Operational.Coherent.SecondMoment

/-!
# The gain of a coherent superposition of two-query words of the same charge

Consider vectors `amp U = ∑_{X,Y} W_{XY} v(·, X, Y)`, linear in the entries of `W = twoCopy c U`. In an experiment with two
queries the component of the final state that belongs to all words of a given kind, in superposition, has this form, and the
output index of the last query is one of the four indices of `W` (`EndsWithQuery`). This is the only fact about the experiment
that is used: it makes the norm of the projection of `v` onto `P_σ ⊗ P_σ'` depend on one of the two labels only.

* `gain_le`: for an effect `0 ≤ M ≤ 1` the expectation of `⟨amp, M amp⟩` under a strong design exceeds that under Haar by at
  most `ε E_Haar ‖amp‖²`. The first query, and all interference between words, play no role.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q : ℕ}

/-- The output index `x` of the last query is one of the four indices of `W_{XY}`, and the rest does not depend on it. -/
def EndsWithQuery (v : Reg n q → RegPair n q → RegPair n q → ℂ) : Prop :=
  ∃ u : RegPair n q → Reg n q → ℂ,
    (∀ x X Y, v x X Y = if x = Y.2 then u X Y.1 else 0) ∨ (∀ x X Y, v x X Y = if x = Y.1 then u X Y.2 else 0) ∨
      (∀ x X Y, v x X Y = if x = X.2 then u Y X.1 else 0) ∨ (∀ x X Y, v x X Y = if x = X.1 then u Y X.2 else 0)

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The vector `∑_{X,Y} W_{XY} v(·, X, Y)`. -/
def ampl (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    Reg n q × Z → ℂ := fun z => ∑ X, ∑ Y, twoCopy c U X Y * v z X Y

/-- The norm of the projection of `v` onto `P_σ ⊗ P_σ'`, weighted with `M`. -/
def sectorForm (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ)
    (σ σ' : Fin n → Bool) : ℝ :=
  (∑ X, ∑ X', ∑ Y, ∑ Y', ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) *
    (star (fun z => v z X' Y') ⬝ᵥ (M *ᵥ fun z => v z X Y))).re

theorem sectorForm_nonneg (hq : 2 ≤ q) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef) (σ σ' : Fin n → Bool) :
    0 ≤ sectorForm c v M σ σ' := by
  sorry

theorem sectorForm_le_one (hq : 2 ≤ q) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : (1 - M).PosSemidef) (σ σ' : Fin n → Bool) :
    sectorForm c v M σ σ' ≤ sectorForm c v 1 σ σ' := by
  sorry

/-- Without the measurement, each part `z` of the workspace contributes a function of one label times the rank of the other. -/
theorem sectorForm_one_eq (hq : 2 ≤ q) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (hv : ∀ z, EndsWithQuery fun x => v (x, z)) :
    ∃ g g' : (Fin n → Bool) → ℝ, (∀ σ, 0 ≤ g σ) ∧ (∀ σ, 0 ≤ g' σ) ∧
      ∀ σ σ', sectorForm c v 1 σ σ' = g σ * pairDim q c σ' + g' σ' * pairDim q c σ := by
  sorry

/-- The expectation of `⟨amp, M amp⟩`. -/
theorem integral_ampl_eq {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν)
    (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ}
    (hM : M.IsHermitian) :
    ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν =
      ∑ σ, ∑ σ', transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') * sectorForm c v M σ σ' := by
  sorry

/-- **The gain of a superposition of words of the same charge.** -/
theorem gain_le {ν : Measure (UG (Reg n q))} (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ}
    (h : IsStrongDesign ν 2 ε) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (hv : ∀ z, EndsWithQuery fun x => v (x, z)) {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) :
    ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν -
        ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re
          ∂haar (Reg n q) ≤
      ε * ∫ U, vecNormSq (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
  sorry

end ApproxDesign
