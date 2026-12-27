import Designs.KCopies.TwoHalves.Proof
import Designs.Operational.Coherent.Hybrid

/-!
# Coherent and strong designs agree up to a factor 2 in the depth

* `coherent_tv_le_of_measure`: the two-block lift for coherent queries and arbitrary laws. If `A` and the inverse of `B` have
  parallel errors at most `η₁` and `η₂`, and the law of `A` is invariant under a global phase, then `B A` has coherent error
  at most `(2t + 1)(√(2η₁) + √(2η₂))`.
* `aFwdLe_conjTranspose_of_isStrongDesign`: the inverse of a strong design has small parallel errors.
* `isCoherentDesign_append`: two independent strong designs, one after the other, are a coherent design.
* `coherentDoubling`: the statement `CoherentDoubling`.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q t : ℕ}

/-- **The two-block lift for coherent queries.** `StrongKDesign.sErrLe_of_measure` with coherent queries. Only here is the
invariance under a global phase used: an experiment with prescribed types never sees a phase. -/
theorem coherent_tv_le_of_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m₁ : Measure X) (m₂ : Measure Y)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] (A : X → UG (Reg n q)) (B : Y → UG (Reg n q))
    (hA : Measurable A) (hB : Measurable B)
    (hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ = ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁)
    {η₁ η₂ : ℝ} (h₁ : AFwdLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) t η₁)
    (h₂ : AFwdLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) t η₂)
    (x : CoherentExperiment (Reg n q) t) :
    tv (fun o => ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
          (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂) (x.prob (haar (Reg n q))) ≤
      (2 * t + 1) * (√(2 * η₁) + √(2 * η₂)) := by
  sorry

/-- The inverse of a strong design has parallel errors at most `ε`. -/
theorem aFwdLe_conjTranspose_of_isStrongDesign [Nonempty (Reg n q)] {ν : Measure (UG (Reg n q))} {ε : ℝ}
    (h : IsStrongDesign ν t ε) : AFwdLe (fun f => ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν) t ε := by
  sorry

/-- The law of a circuit with at least one gate is invariant under a global phase. -/
theorem integral_circuit_phase (l : List (Edge n)) (hl : l ≠ []) {ζ : ℂ} (hζ : star ζ * ζ = 1)
    (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    ∫ g, f (ζ • circuit l.get g) ∂gateMeasure q l.length = ∫ g, f (circuit l.get g) ∂gateMeasure q l.length := by
  sorry

theorem integral_scheduleLaw_phase (X : RandomSchedule n) (hX : ∀ ω, X.prob ω ≠ 0 → X.sched ω ≠ []) {ζ : ℂ}
    (hζ : star ζ * ζ = 1) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, f (ζ • (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂scheduleLaw q X =
      ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂scheduleLaw q X := by
  sorry

/-- `X` followed by an independent `Y` is the product of the two circuits. -/
theorem integral_scheduleLaw_append (X Y : RandomSchedule n) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂scheduleLaw q (X.append Y) =
      ∫ p : UG (Reg n q) × UG (Reg n q), f ((p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (p.1 : Matrix (Reg n q) (Reg n q) ℂ))
        ∂(scheduleLaw q X).prod (scheduleLaw q Y) := by
  sorry

/-- **Two strong designs in a row are a coherent design**, for the same number of queries. -/
theorem isCoherentDesign_append (X Y : RandomSchedule n) (hX : ∀ ω, X.prob ω ≠ 0 → X.sched ω ≠ []) {ε₁ ε₂ : ℝ}
    (h₁ : IsStrongDesign (scheduleLaw q X) t ε₁) (h₂ : IsStrongDesign (scheduleLaw q Y) t ε₂) :
    IsCoherentDesign (scheduleLaw q (X.append Y)) t ((2 * t + 1) * (√(2 * ε₁) + √(2 * ε₂))) := by
  sorry

/-- **Coherent and strong designs agree up to a factor 2 in the depth.** -/
theorem coherentDoubling : CoherentDoubling := by
  intro n q t X ε hε hX
  refine ⟨fun h => h.isStrongDesign, fun h => ?_⟩
  have hc := isCoherentDesign_append X X hX h h
  have ht : (0 : ℝ) < 2 * t + 1 := by positivity
  have e : √(2 * (ε ^ 2 / (8 * (2 * (t : ℝ) + 1) ^ 2))) = ε / (2 * (2 * t + 1)) := by
    rw [show 2 * (ε ^ 2 / (8 * (2 * (t : ℝ) + 1) ^ 2)) = (ε / (2 * (2 * t + 1))) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have e' : (2 * (t : ℝ) + 1) * (ε / (2 * (2 * t + 1)) + ε / (2 * (2 * t + 1))) = ε := by field_simp; ring
  rwa [e, e'] at hc

end ApproxDesign
