import Architectures.Matchings.Complete.MatchingRelDesign
import StrongKDesign.Operational.Relative
import Misc.Designs.StrongKDesign.Matching.RelStatement
import Misc.Designs.StrongKDesign.StrongRelAdaptive

/-!
# Independent random matchings against adaptive experiments, with expectation functionals

* `matchAvgC_eq_integral`: the complex expectation `matchAvgC` of the ensemble is an integral over the sample space of
  matchings and gates.
* `matchingRelDesignAdaptive : MatchingRelDesignAdaptive`, from `matchingRelDesign`
  (`Architectures/Matchings/Complete/MatchingRelDesign.lean`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `matchAvgC` is the complex expectation of `matchA` over the sample space of matchings and gates, on every continuous
test function. -/
theorem matchAvgC_eq_integral {n q T : ℕ} (F : Matrix (Reg n q) (Reg n q) ℂ → ℂ) (hF : Continuous F) :
    matchAvgC n q T F = ∫ x, F (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (matchAvgC n q T F) =
      L (∫ x, F (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T) := by
    intro L
    have h1 := matchLaw_eq_integral (T := T) (fun U => L (F U)) (L.continuous.comp hF)
    have h2 := L.integral_comp_comm (Rqc.integrable_of_continuous (matchMeasure n q T)
      (hF.comp (continuous_subtype_val.comp (continuous_matchA (n := n) (q := q) (T := T)))))
    have h3 : matchLaw n q T (fun U => L (F U)) = ∑ σ : Fin T → Equiv.Perm (Fin n),
        (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∫ g, L (F (circuit (matchSched σ).get g)) ∂gateMeasure q (matchSched σ).length := rfl
    have h4 : matchAvgC n q T F = ∑ σ : Fin T → Equiv.Perm (Fin n),
        (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
          ∫ g, F (circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length := rfl
    have h5 : L (matchAvgC n q T F) = matchLaw n q T fun U => L (F U) := by
      rw [h3, h4, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hc := L.integral_comp_comm
        (integrable_gate_of_continuous (hF.comp (continuous_circuit (q := q) (matchSched σ).get)))
      have e : ∀ z : ℂ, (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ * z =
          (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ • z := fun z => by
        rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [e, map_smul, smul_eq_mul]
      exact congrArg (fun y : ℝ => (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ * y) hc.symm
    exact (h5.trans h1).trans h2
  refine Complex.ext ?_ ?_
  · simpa only [Complex.reCLM_apply] using key Complex.reCLM
  · simpa only [Complex.imCLM_apply] using key Complex.imCLM

/-- **Adaptive experiments**: after `(2 n k log q + log (1/ε)) / matchRate q` random matching layers, every outcome of
every adaptive experiment with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar
value. -/
theorem matchingRelDesignAdaptive : MatchingRelDesignAdaptive := by
  intro q k n ε hq hn hε T hT r hr w α κ Ω _ _ _ _ _ c o
  have h' : StrongRelLe (n := n) (q := q)
      (fun f => ∫ x, f (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T) k ε := by
    refine (strongRelLe_iff_of_secChoi (fun p p' => secChoi_integral p p' (matchMeasure n q T)
      (Ψ := fun x => (matchA (n := n) (q := q) (T := T) x).1) (continuous_subtype_val.comp continuous_matchA))
      k ε).2 fun p p' hpk => ?_
    have e : secChoi (n := n) (q := q) p p'
        (fun F => ∫ x, F (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T) =
          secChoi p p' (matchAvgC n q T) := by
      ext s s'
      have hR : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => parRep p p' U := continuous_parRep p p' continuous_id
      exact (matchAvgC_eq_integral (T := T) (fun U => parRep p p' U s.1 s.2 * star (parRep p p' U s'.1 s'.2))
        ((hR.matrix_elem s.1 s.2).mul (hR.matrix_elem s'.1 s'.2).star)).symm
    have hm := (strongRelLe_matchLaw_iff n q T k ε).1
      ((isStrongRelativeDesign_matchingSchedule_iff (by omega) T k ε).1 (matchingRelDesign q k n ε hq hn hε T hT)) p p' hpk
    rw [← e] at hm
    exact hm
  have hp := strongRelProbLe_of_strongRelLe (matchMeasure n q T)
    (Ψ := fun x => (matchA (n := n) (q := q) (T := T) x).1) (continuous_subtype_val.comp continuous_matchA) h'
    r hr w α κ Ω c o
  have el := matchLaw_eq_integral (T := T) (fun U => kProb w c U o) (continuous_kProb w c continuous_id o)
  rw [el]
  exact hp

end StrongKDesign

end
