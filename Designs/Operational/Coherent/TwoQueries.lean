import Designs.Operational.Coherent.PureState
import Designs.Operational.Coherent.QuadraticForm

/-!
# For two queries coherent and strong designs are the same

* `isCoherentDesign_two_of_locallyInvariant`: a strong 2-design that is locally invariant is a coherent 2-design, with the
  same error.
* `coherentIffStrongTwo`: the statement `CoherentIffStrongTwo`.

## Proof

The final state of the purified experiment is `ψ = ψ₊ + ψ₋ + ψ₀ + φ₊ + φ₋ + χ` (`TwoQueryParts`): both queries forward (`U` or
`Uᵀ`), both backward (`U†` or `Ū`), one of each kind, exactly one query (forward or backward), no query. Under `U ↦ ζ U` they
get the phases `ζ², ζ⁻², 1, ζ, ζ⁻¹, 1`. With `ζ` a fifth root of unity, terms of different phases do not interfere on average.
`φ±` contribute the same under `ν` and under Haar because their second moments are `E U ⊗ Ū`, and so do `χ` and the
interference of `χ` with `ψ₀`. The gains of `ψ₊, ψ₋, ψ₀` are bounded by `gain_le`, and the Haar expectations of their squared
norms add up to at most `1`; `χ` is orthogonal to `ψ₀` because the memory tells whether the last query was skipped.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The final state of a coherent experiment with two queries, split by the kinds of the two queries. The factor in front of
the last query is `1`; `Z` is the memory with the environment. -/
structure TwoQueryParts (ψ : Matrix (Reg n q) (Reg n q) ℂ → Reg n q × Z → ℂ) where
  /-- coefficients for two forward queries, in the entries of `U ⊗ U` -/
  pp : Reg n q × Z → RegPair n q → RegPair n q → ℂ
  /-- complex conjugates of the coefficients for two backward queries, in the entries of `Ū ⊗ Ū` -/
  mm : Reg n q × Z → RegPair n q → RegPair n q → ℂ
  /-- coefficients for one query of each kind, in the entries of `U ⊗ Ū` -/
  pm : Reg n q × Z → RegPair n q → RegPair n q → ℂ
  /-- coefficients for a single forward query -/
  p : Reg n q × Z → Reg n q → Reg n q → ℂ
  /-- coefficients for a single backward query -/
  m : Reg n q × Z → Reg n q → Reg n q → ℂ
  /-- no query -/
  idle : Reg n q × Z → ℂ
  pp_ends : ∀ z, EndsWithQuery fun x => pp (x, z)
  mm_ends : ∀ z, EndsWithQuery fun x => mm (x, z)
  pm_ends : ∀ z, EndsWithQuery fun x => pm (x, z)
  /-- the memory tells whether the last query was skipped -/
  idle_disjoint : ∀ z, idle z = 0 ∨ ∀ X Y, pm z X Y = 0
  eq : ∀ U z, ψ U z = ampl true pp U z + star (ampl true mm U z) + ampl false pm U z +
    ∑ x, ∑ y, U x y * p z x y + ∑ x, ∑ y, star (U x y) * m z x y + idle z

/-- **The final state of every coherent experiment with two queries has such parts.** -/
theorem exists_twoQueryParts (x : CoherentExperiment (Reg n q) 2) [DecidableEq x.Kraus]
    (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ) :
    Nonempty (TwoQueryParts (Z := x.Memory × Env n q x.Memory x.Kraus 2) fun U a =>
      cpsi x v₀ U 2 ((a.1, a.2.1), a.2.2)) := by
  sorry

/-- The gain of an effect `0 ≤ M ≤ 1` on a state with such parts. -/
theorem TwoQueryParts.gain_le {ψ : Matrix (Reg n q) (Reg n q) ℂ → Reg n q × Z → ℂ} (P : TwoQueryParts ψ)
    {ν : Measure (UG (Reg n q))} (hn : 1 ≤ n) (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsStrongDesign ν 2 ε) (hψ : ∀ U : UG (Reg n q), vecNormSq (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) = 1)
    {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    ∫ U, (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν -
        ∫ U, (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re
          ∂haar (Reg n q) ≤ ε := by
  sorry

/-- The error of a strong design is nonnegative. -/
theorem IsStrongDesign.nonneg_of_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {t : ℕ} {ν : Measure (UG ι)}
    {ε : ℝ} (h : IsStrongDesign ν t ε) : 0 ≤ ε := by
  sorry

/-- **A locally invariant strong 2-design is a coherent 2-design with the same error.** -/
theorem isCoherentDesign_two_of_locallyInvariant {ν : Measure (UG (Reg n q))} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hν : LocallyInvariant ν) {ε : ℝ} (h : IsStrongDesign ν 2 ε) : IsCoherentDesign ν 2 ε := by
  sorry

/-- **For two queries coherent and strong designs are the same**, for every circuit that touches every site. -/
theorem coherentIffStrongTwo : CoherentIffStrongTwo := by
  intro n q hn hq X hX ε
  exact ⟨fun h => h.isStrongDesign, isCoherentDesign_two_of_locallyInvariant hn hq (locallyInvariant_scheduleLaw X hX)⟩

end ApproxDesign
