import Designs.KCopies.TwoHalves.Hybrid
import Designs.Operational.Coherent.Basic

/-!
# Coherent queries: the purified experiment

The coherent version of the section "Pure dynamics" of `Designs/KCopies/TwoHalves/Hybrid.lean`. The input is purified (`vin`)
and each channel is replaced by its Stinespring isometry (`dil`), so that the state after `j` queries is the vector
`cpsi x v₀ U j`.

* `CoherentExperiment.outcome_eq_vecNormSq`: the probability of an outcome is `‖(Sₒ ⊗ 1) cpsi‖²` when `Mₒ = Sₒᴴ Sₒ`.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q t : ℕ}

/-- The state after `j` queries of the purified experiment, when the black box is `U`. -/
def cpsi (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus] (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) : (j : ℕ) → Sp n q x.Memory x.Kraus j → ℂ
  | 0 => v₀
  | j + 1 => if h : j < t then
      (oracle (x.query ⟨j, h⟩) U ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus (j + 1)) (Env n q x.Memory x.Kraus (j + 1)) ℂ)) *ᵥ
        (dil (x.K ⟨j, h⟩) j *ᵥ cpsi x v₀ U j) else 0

theorem cpsi_succ (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus] (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ)
    {j : ℕ} (hj : j < t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    cpsi x v₀ U (j + 1) =
      (oracle (x.query ⟨j, hj⟩) U ⊗ₖ
        (1 : Matrix (Env n q x.Memory x.Kraus (j + 1)) (Env n q x.Memory x.Kraus (j + 1)) ℂ)) *ᵥ
          (dil (x.K ⟨j, hj⟩) j *ᵥ cpsi x v₀ U j) := by
  sorry

/-- The states of the purified experiment are unit vectors. -/
theorem vecNormSq_cpsi (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]
    {v₀ : Sp n q x.Memory x.Kraus 0 → ℂ} (hv₀ : vecNormSq v₀ = 1) (U : UG (Reg n q)) :
    ∀ j ≤ t, vecNormSq (cpsi x v₀ (U : Matrix (Reg n q) (Reg n q) ℂ) j) = 1 := by
  sorry

/-- **The outcome probabilities as norms.** -/
theorem CoherentExperiment.outcome_eq_vecNormSq (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]
    {B : Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ} (hB : B * Bᴴ = x.ρ)
    {S : x.Outcome → Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ} (hS : ∀ o, (S o)ᴴ * S o = x.M o)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (o : x.Outcome) :
    (x.M o * x.run U).trace.re =
      vecNormSq ((S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)) *ᵥ
        cpsi x (vin B) U t) := by
  sorry

theorem CoherentExperiment.vecNormSq_vin (x : CoherentExperiment (Reg n q) t)
    {B : Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ} (hB : B * Bᴴ = x.ρ) :
    vecNormSq (vin (κ := x.Kraus) B) = 1 := by
  sorry

end ApproxDesign
