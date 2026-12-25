import Designs.KCopies.TwoHalves.Proof
import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.CascadeStatement
import Designs.Model.RandomEdgeSchedule
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative

/-!
# Random edges: strong `k`-designs from parallel error in every sector

The statements are in `CascadeStatement.lean`. Split `T' = m₁ + m₂` gates with
`m₁ = T' / 2`, so that both blocks have at least `j T` gates. By submultiplicativity each block has parallel error at
most `(2β)^j / 2` in every sector, the inverse law of a block is the law of the block, and the two-block lift
`sErrLe_of_measure` applies to the two independent blocks.

## Main results

* `randomEdgeStrongOfParallel`: `RandomEdgeStrongOfParallel`;
* `randomEdgeStrongTime`: `RandomEdgeStrongTime`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong error from parallel error, random edges** (`RandomEdgeStrongOfParallel`). -/
theorem randomEdgeStrongOfParallel : RandomEdgeStrongOfParallel := by
  intro n q k w hw0 hw1 T j T' β hj h hT'
  have hβj : 0 ≤ (2 * β) ^ j := by
    have hβ : 0 ≤ β := by
      -- the trivial test of the sector `p = p' = 0`
      have : Nonempty (PReg n q 0 0 × Unit) := ⟨((fun i => i.elim0, fun i => i.elim0), ())⟩
      have : Subsingleton (PReg n q 0 0 × Unit) :=
        ⟨fun _ _ => Prod.ext (Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)) rfl⟩
      have := uniqueOfSubsingleton (Classical.arbitrary (PReg n q 0 0 × Unit))
      let t : ParTest n q 0 0 Unit Unit :=
        { ρ := 1
          ρ_psd := Matrix.PosSemidef.one
          ρ_trace := by rw [Matrix.trace_one, Fintype.card_unique, Nat.cast_one]
          M := fun _ => 1
          M_psd := fun _ => Matrix.PosSemidef.one
          M_sum := by simp }
      exact (StrongDesign.tv_nonneg _ _).trans (h 0 0 (Nat.zero_le _) Unit Unit t)
    positivity
  obtain ⟨m₁, m₂, hm, h1, h2⟩ : ∃ m₁ m₂ : ℕ, T' = m₁ + m₂ ∧ j * T ≤ m₁ ∧ j * T ≤ m₂ :=
    ⟨T' / 2, T' - T' / 2, by omega, by omega, by omega⟩
  subst hm
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 m₁
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 m₂
  let A : IidSpace n q m₁ → UG (Reg n q) := fun x => ⟨IidMeas.circ x, IidMeas.circ_mem_unitary x⟩
  let B : IidSpace n q m₂ → UG (Reg n q) := fun x => ⟨IidMeas.circ x, IidMeas.circ_mem_unitary x⟩
  have hA : Measurable A := IidMeas.continuous_circ.measurable.subtype_mk
  have hB : Measurable B := IidMeas.continuous_circ.measurable.subtype_mk
  have h₁ : AFwdLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂IidMeasW.measure n q w m₁) k
      ((2 * β) ^ j / 2) :=
    (IidMeas.aFwdLe_congr fun f hf => IidMeasW.law_eq_integral hw0 hw1 hf).1
      (aFwdLe_iidLawW_iterate hw0 hw1 h hj h1)
  have h₂ : AFwdLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂IidMeasW.measure n q w m₂) k
      ((2 * β) ^ j / 2) := by
    refine (IidMeas.aFwdLe_congr fun f hf => ?_).1 (aFwdLe_iidLawW_iterate hw0 hw1 h hj h2)
    rw [← IidMeasW.law_conjTranspose w f]
    exact IidMeasW.law_eq_integral hw0 hw1 (f := fun U => f Uᴴ) (hf.comp continuous_id.matrix_conjTranspose)
  have key := sErrLe_of_measure _ _ A B hA hB h₁ h₂
  have e : (2 * (k : ℝ) + 1) * (√(2 * ((2 * β) ^ j / 2)) + √(2 * ((2 * β) ^ j / 2))) =
      (4 * k + 2) * √((2 * β) ^ j) := by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    ring
  rw [e] at key
  refine (IidMeas.sErrLe_congr fun f hf => ?_).2 key
  rw [IidMeasW.law_add_eq_integral hw0 hw1 hf]
  exact (integral_prod (fun p : IidSpace n q m₁ × IidSpace n q m₂ => f (IidMeas.circ p.2 * IidMeas.circ p.1))
    (Rqc.integrable_of_continuous _ (hf.comp ((IidMeas.continuous_circ.comp continuous_snd).matrix_mul
      (IidMeas.continuous_circ.comp continuous_fst))))).symm

/-- **Strong time from all-sector parallel time, random edges** (`RandomEdgeStrongTime`). -/
theorem randomEdgeStrongTime : RandomEdgeStrongTime := by
  intro n q k w hw0 hw1 T T' ε hε h hT'
  set j := max 1 ⌈2 * Real.logb 2 ((4 * k + 2) / ε)⌉₊ with hjdef
  refine sErrLe_mono (randomEdgeStrongOfParallel n q k w hw0 hw1 T j T' (1 / 4) (le_max_left _ _) h hT') ?_
  have hC : (0 : ℝ) < 4 * k + 2 := by positivity
  have hx : (0 : ℝ) < (4 * k + 2) / ε := div_pos hC hε
  have hj : 2 * Real.logb 2 ((4 * k + 2) / ε) ≤ j :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have h2 : ((4 * k + 2) / ε) ^ 2 ≤ (2 : ℝ) ^ j := by
    have := (Real.logb_le_iff_le_rpow one_lt_two (pow_pos hx 2)).1
      (show Real.logb 2 (((4 * k + 2) / ε) ^ 2) ≤ j by rw [Real.logb_pow]; exact_mod_cast hj)
    rwa [Real.rpow_natCast] at this
  have h3 : √((2 * (1 / 4) : ℝ) ^ j) ≤ ε / (4 * k + 2) := by
    rw [Real.sqrt_le_left (div_nonneg hε.le hC.le), show (2 * (1 / 4) : ℝ) = 2⁻¹ by norm_num, inv_pow]
    refine (inv_anti₀ (pow_pos hx 2) h2).trans_eq ?_
    rw [← inv_pow, inv_div]
  calc (4 * k + 2) * √((2 * (1 / 4) : ℝ) ^ j) ≤ (4 * k + 2) * (ε / (4 * k + 2)) :=
        mul_le_mul_of_nonneg_left h3 hC.le
    _ = ε := mul_div_cancel₀ _ hC.ne'

end StrongKDesign

end
