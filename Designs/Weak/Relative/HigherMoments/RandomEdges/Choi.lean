import Designs.Model.ChoiAdaptive
import Designs.KCopies.Averages.RandomEdge
import Designs.Model.RandomEdgeSchedule
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap
import Designs.Weak.Relative.HigherMoments.Merging.Choi
import Designs.Operational.ChoiForms
import RqcLean.Channel.HSToRelativeError
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls

/-!
# Relative-error `k`-designs from random edges: Choi matrices and adaptive experiments

## Main results

* `relIidDesignLe_of_hsN`: bounds on the squared norm after `a` and after `b` random gates give relative error for
  `a + b` random gates.
* `hsRe_annChanW`: the averaged channel of `s` random gates is self-adjoint in the Hilbert-Schmidt product.
* `iidChoi_eq_submatrix`: `iidChoi t w T` is a submatrix of the image of the entangled state under this channel.
* `choiOf_iidMeasW`: `iidChoi r w T` is the Choi matrix of the measure `IidMeasW.measure n q w T`.
* `wordErrLe_iidLawW_of_choi_lower`: the lower PSD bound on the Choi matrix of the random circuit bounds the error of
  every adaptive experiment with queries of one direction.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The averaged channel of `s` random gates is self-adjoint in the Hilbert-Schmidt product. -/
theorem hsRe_annChanW {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (s : ℕ)
    (X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.hsRe X (annChanW p p' α w s Y) = Rqc.hsRe (annChanW p p' α w s X) Y := by
  have h1 : ∀ X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      Rqc.hsRe X (avgGateCEw p p' α w Y) = Rqc.hsRe (avgGateCEw p p' α w X) Y := fun X Y => by
    simp only [avgGateCEw_apply, Rqc.hsRe, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h := Rqc.hsRe_condExp (isCondExp_gateCE (q := q) p p' α e) X Y
    exact (Rqc.hsRe_smul_right (w e) X _).trans ((congrArg _ h.symm).trans (Rqc.hsRe_smul_left (w e) _ Y).symm)
  induction s generalizing X Y with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ s ih => rw [annChanW_succ, h1, ih, annChanW_succ']

/-- The Choi matrix of the random circuit is a submatrix of the image of the entangled state under the averaged channel
of its gates. -/
theorem iidChoi_eq_submatrix {n q : ℕ} (t : ℕ) (w : Edge n → ℝ) (T : ℕ) :
    iidChoi (q := q) t w T =
      (annChanW t 0 (Fin t → Reg n q) w T (choiOmega t)).submatrix (choiIdx t) (choiIdx t) := by
  ext s s'
  simp only [iidChoi, annChanW_eq_sum, lawChoi_eq_submatrix, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply]

/-- If `a` and `b` random gates bring the squared norm of every PSD matrix within the factor `1 + ε` of its Haar value,
then the circuit of `a + b` random gates has relative error `ε`. -/
theorem relIidDesignLe_of_hsN {n q t : ℕ} {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {a b : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ s ∈ [a, b], ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ,
      Y.PosSemidef → hsN (annChanW t 0 _ w s Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y)) :
    RelIidDesignLe q t w (a + b) ε := by
  have hsand := relSandwich_of_hsN (M := annChanW t 0 (Fin t → Reg n q) w (a + b)) (M₁ := annChanW t 0 _ w a)
    (M₂ := annChanW t 0 _ w b) (N₂ := annChanW t 0 _ w b) (isCondExp_haarCE (n := n) (q := q) t 0 (Fin t → Reg n q))
    (annChanW_add t 0 _ w a b) (hsRe_annChanW t 0 _ w b) (fun X hX => posSemidef_annChanW t 0 _ w hw0 _ hX)
    (annChanW_haarCE t 0 _ w hw1 _) (haarCE_annChanW t 0 _ w hw1 a) (haarCE_annChanW t 0 _ w hw1 b)
    (fun A B X hA hB => annChanW_mul_mul_of_fixed _ w _ hA hB X) hε (h a (by simp)) (h b (by simp))
    (posSemidef_choiOmega t)
  unfold RelIidDesignLe
  rw [iidChoi_eq_submatrix, haarChoi_eq_submatrix]
  exact ⟨hsand.1.submatrix (choiIdx t), hsand.2.submatrix (choiIdx t)⟩

/-- The Choi matrix of the random circuit is that of the joint law of the pairs of sites and the gates. -/
theorem choiOf_iidMeasW {n q : ℕ} {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (r T : ℕ) :
    choiOf r (IidMeasW.measure n q w T) IidMeas.circ = iidChoi r w T := by
  have := IidMeasW.isProbabilityMeasure_schedMeasure hw0 hw1 T
  ext s s'
  have hf : Continuous fun x : IidSpace n q T =>
      vecT r (IidMeas.circ x) s * star (vecT r (IidMeas.circ x) s') :=
    (continuous_vecT r s IidMeas.continuous_circ).mul
      (continuous_star.comp (continuous_vecT r s' IidMeas.continuous_circ))
  have hint := Rqc.integrable_of_continuous ((IidMeasW.schedMeasure n w T).prod (gateMeasure q T)) hf
  simp only [choiOf, choiT, Matrix.of_apply, iidChoi, lawChoi, Matrix.sum_apply, Matrix.smul_apply]
  rw [IidMeasW.measure, integral_prod _ hint, IidMeasW.schedMeasure,
    integral_finsetSum_measure fun S _ => Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : 0 ≤ schedWeight w S := Finset.prod_nonneg fun _ _ => hw0 _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hS]
  exact Complex.real_smul

/-- If `J − (1 − δ) J₀ ⪰ 0` for the `r`-fold Choi matrices `J` of the random circuit and `J₀` of Haar, and `0 ≤ δ`, then
every word in `{U, Uᵀ}^r` (`fw = true`) or in `{U†, Ū}^r` (`fw = false`) has error at most `δ` (half trace norm). -/
theorem wordErrLe_iidLawW_of_choi_lower {n q : ℕ} {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ)
    (fw : Bool) {r : ℕ} (v : Word r) (hv : ∀ j, (v j).forward = fw) {δ : ℝ} (hδ : 0 ≤ δ)
    (hJ : (iidChoi (q := q) r w T - ((1 - δ : ℝ) : ℂ) • haarChoi r).PosSemidef) :
    WordErrLe (iidLawW n q w T) v δ := by
  intro α κ Ω _ _ _ _ _ c
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T
  have hlaw : (fun o => iidLawW n q w T fun U => kProb v c U o) =
      fun o => ∫ x, kProb v c (IidMeas.circ x) o ∂IidMeasW.measure n q w T :=
    funext fun o => IidMeasW.law_eq_integral hw0 hw1 (continuous_kProb v c continuous_id o)
  unfold wordErr
  rw [hlaw]
  exact tv_kProb_le (IidMeasW.measure n q w T) IidMeas.continuous_circ IidMeas.circ_mem_unitary fw v hv hδ
    (by rw [choiOf_iidMeasW hw0 hw1]; exact hJ) c

end StrongKDesign

end
