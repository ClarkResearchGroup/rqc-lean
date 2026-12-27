import Designs.Operational.Coherent.Basic

/-!
# Ensembles that are invariant under one-site unitaries

* `LocallyInvariant ν`: the law of `U` does not change when a unitary on one site acts before or after `U`.
* `locallyInvariant_scheduleLaw`: every random circuit in which each site is touched by a gate has this property. The first
  (last) gate that touches the site absorbs the unitary.
* `LocallyInvariant.integral_smul`: it implies invariance under a global phase.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q : ℕ}

theorem siteOp_mem_unitary (k : Fin n) (a : UG (Fin q)) :
    siteOp k (a : Matrix (Fin q) (Fin q) ℂ) ∈ unitaryGroup (Reg n q) ℂ := by
  sorry

/-- The unitary `a` on the site `k`. -/
def siteU (k : Fin n) (a : UG (Fin q)) : UG (Reg n q) := ⟨siteOp k a, siteOp_mem_unitary k a⟩

/-- The law of `U` is that of `(siteU k a) U` and of `U (siteU k a)`, for every site `k` and every unitary `a`. -/
def LocallyInvariant (ν : Measure (UG (Reg n q))) : Prop :=
  ∀ (k : Fin n) (a : UG (Fin q)), ν.map (fun U => siteU k a * U) = ν ∧ ν.map (fun U => U * siteU k a) = ν

theorem LocallyInvariant.integral_mul_left {ν : Measure (UG (Reg n q))} (h : LocallyInvariant ν) (k : Fin n)
    (a : UG (Fin q)) (f : UG (Reg n q) → ℂ) : ∫ U, f (siteU k a * U) ∂ν = ∫ U, f U ∂ν := by
  sorry

theorem LocallyInvariant.integral_mul_right {ν : Measure (UG (Reg n q))} (h : LocallyInvariant ν) (k : Fin n)
    (a : UG (Fin q)) (f : UG (Reg n q) → ℂ) : ∫ U, f (U * siteU k a) ∂ν = ∫ U, f U ∂ν := by
  sorry

theorem locallyInvariant_haar : LocallyInvariant (haar (Reg n q)) := by
  sorry

/-- A global phase, as a unitary. -/
def phaseU (ι : Type) [Fintype ι] [DecidableEq ι] (ζ : ℂ) (hζ : star ζ * ζ = 1) : UG ι :=
  ⟨ζ • (1 : Matrix ι ι ℂ), by
    rw [mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, hζ, one_mul, one_smul]⟩

theorem LocallyInvariant.integral_phase {ν : Measure (UG (Reg n q))} (h : LocallyInvariant ν) (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : star ζ * ζ = 1) (f : UG (Reg n q) → ℂ) : ∫ U, f (phaseU (Reg n q) ζ hζ * U) ∂ν = ∫ U, f U ∂ν := by
  sorry

/-- A circuit that touches every site is locally invariant. -/
theorem locallyInvariant_circuitLaw {L : ℕ} (S : Fin L → Edge n) (hS : EveryTouched S) :
    LocallyInvariant (circuitLaw q S) := by
  sorry

theorem locallyInvariant_scheduleLaw (X : RandomSchedule n) (hX : ∀ ω, X.prob ω ≠ 0 → EveryTouched (X.sched ω).get) :
    LocallyInvariant (scheduleLaw q X) := by
  sorry

end ApproxDesign
