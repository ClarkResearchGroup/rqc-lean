import Designs.ApproxDesign.MomentOrder
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Results.Weak.Relative.EntryMoments
import RqcLean.Haar.Commutant
import RqcLean.Haar.Index
import RqcLean.Haar.RowDirichlet
import Mathlib.Analysis.MeanInequalities

/-!
# Moments of matrix entries in weak relative-error designs

A weak relative-error `k`-design has every moment of `k` matrix entries and `k` conjugate entries close to its Haar
value, at the scale of the Haar moments. The statements are in `Results/Weak/Relative/EntryMoments.lean`.

## Main results

* `entryMomentsOfRelative : EntryMomentsOfRelative`: on a register of dimension `N`, a relative-error `k`-design with
  error `δ` has every such moment within `2 δ min(1, k!/Nᵏ)` of the Haar moment.
* `entryMomentsCircuit : EntryMomentsCircuit`: a fixed circuit with the number of windows of `relKDesign` at error
  `δ = ε max(1/k!, q^(-nk)) / 2` has every such moment within `ε q^(-nk)` of the Haar moment.

## Proof

Relative error bounds the average of `|∑ₓ conj(a_x) m_x(U)|²` for every vector `a`, where the `m_x` are the
monomials of degree `k` in the entries. Polarisation over the four phases of `a = δ_x + u δ_y` gives the moment
`E m_x conj(m_y)`. The Haar value of `E |m_x|²` is at most `1`, and at most `k!/Nᵏ` by the arithmetic-geometric mean
inequality and the Dirichlet moments of a row of a Haar unitary.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

section Haar

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The moment of order `2k` of one entry of a Haar unitary is at most `k!/Nᵏ`. -/
theorem integral_norm_entry_pow_le (k : ℕ) (r c : ι) :
    ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) r c‖ ^ (2 * k) ∂haar ι ≤
      (k.factorial : ℝ) / (Fintype.card ι : ℝ) ^ k := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨r⟩).ne'
  obtain ⟨e, he⟩ : ∃ e : ι ≃ Fin (m + 1), e r = 0 :=
    ⟨(Fintype.equivFinOfCardEq hm).trans (Equiv.swap (Fintype.equivFinOfCardEq hm r) 0), by
      rw [Equiv.trans_apply, Equiv.swap_apply_left]⟩
  have her : e.symm 0 = r := by rw [← he, e.symm_apply_apply]
  -- move the entry `(r, c)` to `(r, r)`
  have hperm : ∀ U : UG ι, ((U * Rqc.permU (Equiv.swap r c) : UG ι) : Matrix ι ι ℂ) r r =
      (U : Matrix ι ι ℂ) r c := by
    intro U
    show ((U : Matrix ι ι ℂ) * (Equiv.swap r c).permMatrix ℂ) r r = _
    simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq,
      Equiv.symm_swap, Equiv.swap_apply_left]
  have h1 : ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) r c‖ ^ (2 * k) ∂haar ι =
      ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) r r‖ ^ (2 * k) ∂(Rqc.haarι ι) := by
    have h := integral_mul_right_eq_self (μ := Rqc.haarι ι)
      (fun U : UG ι => ‖(U : Matrix ι ι ℂ) r r‖ ^ (2 * k)) (Rqc.permU (Equiv.swap r c))
    simp only [hperm] at h
    exact h
  -- reindex to `Fin (m + 1)` with `r` at `0`
  have h2 : ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) r r‖ ^ (2 * k) ∂(Rqc.haarι ι) =
      ∫ V : Rqc.UG (m + 1), ‖(V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0‖ ^ (2 * k) ∂(Rqc.haarU) := by
    have h := Rqc.integral_reindexUG (E := ℝ) e
      (fun V : Rqc.UGι (Fin (m + 1)) => ‖(V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0‖ ^ (2 * k))
    have h0 : ∀ U : Rqc.UGι ι,
        ((Rqc.reindexUG e U : Rqc.UGι (Fin (m + 1))) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0 =
          (U : Matrix ι ι ℂ) r r := by
      intro U
      rw [Rqc.coe_reindexUG, Matrix.reindex_apply, Matrix.submatrix_apply, her]
    simp only [h0] at h
    exact h
  -- the Dirichlet moment
  obtain ⟨a, ha⟩ : ∃ a : Fin (m + 1) → ℕ, a = fun i => if i = 0 then k else 0 := ⟨_, rfl⟩
  have ha0 : a 0 = k := by simp [ha]
  have han : ∀ i, i ≠ 0 → a i = 0 := fun i hi => by simp [ha, hi]
  have hsum : ∑ i, a i = k := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun i _ hi => han i hi)
      (fun h => absurd (Finset.mem_univ _) h), ha0]
  have hfac : ∏ i, ((a i).factorial : ℝ) = (k.factorial : ℝ) := by
    rw [Finset.prod_eq_single (0 : Fin (m + 1)) (fun i _ hi => by simp [han i hi])
      (fun h => absurd (Finset.mem_univ _) h), ha0]
  have h3 : ∫ V : Rqc.UG (m + 1), ‖(V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0‖ ^ (2 * k) ∂(Rqc.haarU) =
      ∫ V : Rqc.UG (m + 1), ∏ i, Rqc.HC.rowNormSq V i ^ a i ∂(Rqc.haarU) := by
    refine integral_congr_ae (.of_forall fun V => ?_)
    have h : ∏ i, Rqc.HC.rowNormSq V i ^ a i = Rqc.HC.rowNormSq V 0 ^ k := by
      rw [Finset.prod_eq_single (0 : Fin (m + 1)) (fun i _ hi => by rw [han i hi, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), ha0]
    have h' : Rqc.HC.rowNormSq V 0 = ‖(V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    show ‖(V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0‖ ^ (2 * k) = ∏ i, Rqc.HC.rowNormSq V i ^ a i
    rw [h, h', ← pow_mul]
  rw [h1, h2, h3, Rqc.HC.dirichlet_moment m a, hsum, hfac, hm]
  have hnat : (m.factorial : ℝ) * ((m : ℝ) + 1) ^ k ≤ ((m + k).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_pow_le_factorial : m.factorial * (m + 1) ^ k ≤ (m + k).factorial)
  have hpos : (0 : ℝ) < ((m + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hpos' : (0 : ℝ) < (((m + 1 : ℕ)) : ℝ) ^ k := by positivity
  rw [div_le_div_iff₀ hpos hpos']
  rw [Nat.cast_add, Nat.cast_one]
  calc (m.factorial : ℝ) * (k.factorial : ℝ) * ((m : ℝ) + 1) ^ k
      = (k.factorial : ℝ) * ((m.factorial : ℝ) * ((m : ℝ) + 1) ^ k) := by ring
    _ ≤ (k.factorial : ℝ) * ((m + k).factorial : ℝ) := mul_le_mul_of_nonneg_left hnat (Nat.cast_nonneg _)

/-- The monomial `∏ⱼ U (f j) (g j)`. -/
def entryMono {k : ℕ} (f g : Fin k → ι) (U : Matrix ι ι ℂ) : ℂ := ∏ j, U (f j) (g j)

theorem continuous_entryMono {k : ℕ} (f g : Fin k → ι) :
    Continuous fun U : UG ι => entryMono f g (U : Matrix ι ι ℂ) := by
  unfold entryMono
  exact continuous_finsetProd _ fun j _ => continuous_subtype_val.matrix_elem _ _

/-- The Haar average of the squared modulus of a monomial is at most `min(1, k!/Nᵏ)`. -/
theorem integral_normSq_entryMono_le {k : ℕ} (f g : Fin k → ι) :
    ∫ U : UG ι, Complex.normSq (entryMono f g (U : Matrix ι ι ℂ)) ∂haar ι ≤
      min 1 ((k.factorial : ℝ) / (Fintype.card ι : ℝ) ^ k) := by
  have : IsProbabilityMeasure (haar ι) := inferInstanceAs (IsProbabilityMeasure (Rqc.haarι ι))
  have heq : ∀ U : UG ι, Complex.normSq (entryMono f g (U : Matrix ι ι ℂ)) =
      ∏ j, ‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ 2 := by
    intro U
    rw [entryMono, map_prod]
    exact Finset.prod_congr rfl fun j _ => Complex.normSq_eq_norm_sq _
  have hi : Integrable (fun U : UG ι => Complex.normSq (entryMono f g (U : Matrix ι ι ℂ))) (haar ι) :=
    Rqc.integrable_of_continuous _ (Complex.continuous_normSq.comp (continuous_entryMono f g))
  have hone : ∫ U : UG ι, Complex.normSq (entryMono f g (U : Matrix ι ι ℂ)) ∂haar ι ≤ 1 := by
    refine (integral_mono hi (integrable_const (1 : ℝ)) fun U => ?_).trans_eq (by simp)
    show Complex.normSq (entryMono f g (U : Matrix ι ι ℂ)) ≤ 1
    rw [heq]
    exact Finset.prod_le_one₀ (fun j _ => by positivity) fun j _ =>
      pow_le_one₀ (norm_nonneg _) (entry_norm_bound_of_unitary U.2 _ _)
  refine le_min hone ?_
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simpa using hone
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hij : ∀ j : Fin k, Integrable
      (fun U : UG ι => (k : ℝ)⁻¹ * ‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ (2 * k)) (haar ι) := fun j =>
    Rqc.integrable_of_continuous _
      (continuous_const.mul ((continuous_subtype_val.matrix_elem _ _).norm.pow _))
  have hamgm : ∀ U : UG ι, Complex.normSq (entryMono f g (U : Matrix ι ι ℂ)) ≤
      ∑ j, (k : ℝ)⁻¹ * ‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ (2 * k) := by
    intro U
    have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin k)) (fun _ => (k : ℝ)⁻¹)
      (fun j => (‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ 2) ^ k)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk0])
      (fun _ _ => by positivity)
    have hroot : ∀ j : Fin k, ((‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ 2) ^ k) ^ ((k : ℝ)⁻¹) =
        ‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ 2 := fun j =>
      Real.pow_rpow_inv_natCast (by positivity) hk.ne'
    simp only [hroot] at h
    simp only [← pow_mul] at h
    rw [heq]
    exact h
  calc ∫ U : UG ι, Complex.normSq (entryMono f g (U : Matrix ι ι ℂ)) ∂haar ι
      ≤ ∫ U : UG ι, ∑ j, (k : ℝ)⁻¹ * ‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ (2 * k) ∂haar ι :=
        integral_mono hi (integrable_finsetSum _ fun j _ => hij j) hamgm
    _ = ∑ j : Fin k, (k : ℝ)⁻¹ * ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) (f j) (g j)‖ ^ (2 * k) ∂haar ι := by
        rw [integral_finsetSum _ fun j _ => hij j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ ∑ _j : Fin k, (k : ℝ)⁻¹ * ((k.factorial : ℝ) / (Fintype.card ι : ℝ) ^ k) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (integral_norm_entry_pow_le k (f j) (g j))
          (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = (k.factorial : ℝ) / (Fintype.card ι : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hk0, one_mul]

end Haar

/-- **Entry moments of a weak relative-error design**: the proof of `EntryMomentsOfRelative`. -/
theorem entryMomentsOfRelative : EntryMomentsOfRelative := by
  intro ι _ _ _ ν k δ hδ h r c r' c'
  have : IsProbabilityMeasure ν := h.1
  have : IsProbabilityMeasure (haar ι) := inferInstanceAs (IsProbabilityMeasure (Rqc.haarι ι))
  -- relative error for the quadratic form at `δ_x + conj u δ_y`
  have hmo : ApproxDesign.MomentOrder ν k (1 - δ) (1 + δ) :=
    (ApproxDesign.likelihood_iff_momentOrder ν k (1 - δ) (1 + δ)).1 fun x hx o => by
      have h' := abs_le.1 (h.2 x hx o)
      constructor <;> linarith only [h'.1, h'.2]
  have hform := (ApproxDesign.momentOrder_iff ν k (1 - δ) (1 + δ)).1 hmo
  have hrel : ∀ u : ℂ,
      |(∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            u * entryMono r' c' (U : Matrix ι ι ℂ)) ∂ν) -
          ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            u * entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι| ≤
        δ * ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
          u * entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι := by
    intro u
    obtain ⟨z, hz⟩ : ∃ z : (Fin k → ι) × (Fin k → ι) → ℂ,
        z = Pi.single (r, c) 1 + Pi.single (r', c') (star u) := ⟨_, rfl⟩
    have hcf : ∀ U : UG ι,
        (ApproxDesign.copyForm (ApproxDesign.entangled (Fin k → ι)) z (U : Matrix ι ι ℂ)).re =
          Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) + u * entryMono r' c' (U : Matrix ι ι ℂ)) := by
      intro U
      have hlin : ∑ f, ∑ g, ApproxDesign.tensorPow k (U : Matrix ι ι ℂ) f g * star (z (f, g)) =
          entryMono r c (U : Matrix ι ι ℂ) + u * entryMono r' c' (U : Matrix ι ι ℂ) := by
        have h1 : ∀ p : (Fin k → ι) × (Fin k → ι),
            ApproxDesign.tensorPow k (U : Matrix ι ι ℂ) p.1 p.2 * star (z p) =
              (if p = (r, c) then entryMono p.1 p.2 (U : Matrix ι ι ℂ) else 0) +
                (if p = (r', c') then u * entryMono p.1 p.2 (U : Matrix ι ι ℂ) else 0) := by
          intro p
          have ht : ApproxDesign.tensorPow k (U : Matrix ι ι ℂ) p.1 p.2 =
              entryMono p.1 p.2 (U : Matrix ι ι ℂ) := rfl
          rw [ht, hz, Pi.add_apply, star_add, mul_add]
          congr 1
          · rw [Pi.single_apply]
            split_ifs <;> simp
          · rw [Pi.single_apply]
            split_ifs
            · rw [star_star, mul_comm]
            · rw [star_zero, mul_zero]
        refine (Fintype.sum_prod_type (fun p : (Fin k → ι) × (Fin k → ι) =>
          ApproxDesign.tensorPow k (U : Matrix ι ι ℂ) p.1 p.2 * star (z p))).symm.trans ?_
        rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
      rw [ApproxDesign.copyForm_entangled, Complex.ofReal_re, hlin]
    have h2 := hform (Fin k → ι) (ApproxDesign.entangled (Fin k → ι)) (ApproxDesign.entangled_posSemidef _) z
    simp only [hcf] at h2
    rw [abs_le]
    constructor <;> linarith only [h2.1, h2.2]
  -- polarisation, for any finite measure
  have hsq : ∀ (η : Measure (UG ι)) [IsFiniteMeasure η] (u : ℂ),
      Integrable (fun U : UG ι => Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
        u * entryMono r' c' (U : Matrix ι ι ℂ))) η := fun η _ u =>
    Rqc.integrable_of_continuous η (Complex.continuous_normSq.comp
      ((continuous_entryMono r c).add (continuous_const.mul (continuous_entryMono r' c'))))
  have habs : ∀ (η : Measure (UG ι)) [IsFiniteMeasure η] (f g : Fin k → ι),
      Integrable (fun U : UG ι => Complex.normSq (entryMono f g (U : Matrix ι ι ℂ))) η := fun η _ f g =>
    Rqc.integrable_of_continuous η (Complex.continuous_normSq.comp (continuous_entryMono f g))
  have hprod : ∀ (η : Measure (UG ι)) [IsFiniteMeasure η],
      Integrable (fun U : UG ι => entryMono r c (U : Matrix ι ι ℂ) *
        star (entryMono r' c' (U : Matrix ι ι ℂ))) η := fun η _ =>
    Rqc.integrable_of_continuous η ((continuous_entryMono r c).mul (continuous_entryMono r' c').star)
  have hre : ∀ (η : Measure (UG ι)) [IsFiniteMeasure η],
      (∫ U : UG ι, entryMono r c (U : Matrix ι ι ℂ) * star (entryMono r' c' (U : Matrix ι ι ℂ)) ∂η).re =
        ((∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            (1 : ℂ) * entryMono r' c' (U : Matrix ι ι ℂ)) ∂η) -
          ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            (-1 : ℂ) * entryMono r' c' (U : Matrix ι ι ℂ)) ∂η) / 4 := by
    intro η _
    have h0 : ∫ U : UG ι, (entryMono r c (U : Matrix ι ι ℂ) * star (entryMono r' c' (U : Matrix ι ι ℂ))).re ∂η =
        (∫ U : UG ι, entryMono r c (U : Matrix ι ι ℂ) * star (entryMono r' c' (U : Matrix ι ι ℂ)) ∂η).re :=
      integral_re (hprod η)
    rw [← h0, ← integral_sub (hsq η 1) (hsq η (-1)), ← integral_div]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have him : ∀ (η : Measure (UG ι)) [IsFiniteMeasure η],
      (∫ U : UG ι, entryMono r c (U : Matrix ι ι ℂ) * star (entryMono r' c' (U : Matrix ι ι ℂ)) ∂η).im =
        ((∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            Complex.I * entryMono r' c' (U : Matrix ι ι ℂ)) ∂η) -
          ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            (-Complex.I) * entryMono r' c' (U : Matrix ι ι ℂ)) ∂η) / 4 := by
    intro η _
    have h0 : ∫ U : UG ι, (entryMono r c (U : Matrix ι ι ℂ) * star (entryMono r' c' (U : Matrix ι ι ℂ))).im ∂η =
        (∫ U : UG ι, entryMono r c (U : Matrix ι ι ℂ) * star (entryMono r' c' (U : Matrix ι ι ℂ)) ∂η).im :=
      integral_im (hprod η)
    rw [← h0, ← integral_sub (hsq η Complex.I) (hsq η (-Complex.I)), ← integral_div]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hpar : ∀ u : ℂ, Complex.normSq u = 1 →
      (∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            u * entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι) +
          (∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
            (-u) * entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι) =
        2 * (∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ)) ∂haar ι) +
          2 * ∫ U : UG ι, Complex.normSq (entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι := by
    intro u hu
    rw [← integral_add (hsq (haar ι) u) (hsq (haar ι) (-u)), ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((habs (haar ι) r c).const_mul 2) ((habs (haar ι) r' c').const_mul 2)]
    refine integral_congr_ae (.of_forall fun U => ?_)
    have hb : Complex.normSq (u * entryMono r' c' (U : Matrix ι ι ℂ)) =
        Complex.normSq (entryMono r' c' (U : Matrix ι ι ℂ)) := by
      rw [map_mul, hu, one_mul]
    have key : ∀ a b : ℂ, Complex.normSq (a + b) + Complex.normSq (a + -b) =
        2 * Complex.normSq a + 2 * Complex.normSq b := by
      intro a b
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
      ring
    show Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) + u * entryMono r' c' (U : Matrix ι ι ℂ)) +
        Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) + (-u) * entryMono r' c' (U : Matrix ι ι ℂ)) =
      2 * Complex.normSq (entryMono r c (U : Matrix ι ι ℂ)) +
        2 * Complex.normSq (entryMono r' c' (U : Matrix ι ι ℂ))
    rw [neg_mul, key, hb]
  -- assembly
  have hmono : ∀ U : UG ι,
      (∏ j, (U : Matrix ι ι ℂ) (r j) (c j)) * ∏ j, star ((U : Matrix ι ι ℂ) (r' j) (c' j)) =
        entryMono r c (U : Matrix ι ι ℂ) * star (entryMono r' c' (U : Matrix ι ι ℂ)) := fun U => by
    rw [entryMono, entryMono, star_prod]
  simp only [hmono]
  have hX := integral_normSq_entryMono_le (ι := ι) r c
  have hY := integral_normSq_entryMono_le (ι := ι) r' c'
  set M := min 1 ((k.factorial : ℝ) / (Fintype.card ι : ℝ) ^ k) with hM
  have hsum : ∀ u : ℂ, Complex.normSq u = 1 → ∀ D : ℝ,
      D = (((∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
              u * entryMono r' c' (U : Matrix ι ι ℂ)) ∂ν) -
            ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
              (-u) * entryMono r' c' (U : Matrix ι ι ℂ)) ∂ν) / 4 -
          ((∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
              u * entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι) -
            ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ) +
              (-u) * entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι) / 4) → |D| ≤ δ * M := by
    intro u hu D hD
    have h1 := abs_le.1 (hrel u)
    have h2 := abs_le.1 (hrel (-u))
    have h3 := hpar u hu
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hX hY) hδ
    have h5 := congrArg (fun t => δ * t) h3
    simp only [mul_add] at h4 h5
    have h6 : δ * (2 * ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ)) ∂haar ι) =
        2 * (δ * ∫ U : UG ι, Complex.normSq (entryMono r c (U : Matrix ι ι ℂ)) ∂haar ι) := by ring
    have h7 : δ * (2 * ∫ U : UG ι, Complex.normSq (entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι) =
        2 * (δ * ∫ U : UG ι, Complex.normSq (entryMono r' c' (U : Matrix ι ι ℂ)) ∂haar ι) := by ring
    rw [h6, h7] at h5
    rw [abs_le, hD]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h4, h5]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (hsum 1 (by simp) _ ?_) (hsum Complex.I Complex.normSq_I _ ?_)).trans_eq (by ring)
  · rw [Complex.sub_re, hre ν, hre (haar ι)]
  · rw [Complex.sub_im, him ν, him (haar ι)]

/-- **Entry moments of every fixed circuit**: the proof of `EntryMomentsCircuit`, from `relKDesign`. -/
theorem entryMomentsCircuit : EntryMomentsCircuit := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK r c r' c'
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) ^ (n * k) := one_le_pow₀ hq1
  have hQ : (0 : ℝ) < (q : ℝ) ^ (n * k) := lt_of_lt_of_le one_pos hQ1
  have hmax0 : 0 < max (1 / (k.factorial : ℝ)) (((q : ℝ) ^ (n * k))⁻¹) :=
    lt_of_lt_of_le (inv_pos.2 hQ) (le_max_right _ _)
  have hmax1 : max (1 / (k.factorial : ℝ)) (((q : ℝ) ^ (n * k))⁻¹) ≤ 1 := by
    refine max_le ?_ (inv_le_one_of_one_le₀ hQ1)
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
  have hδ0 : 0 < entryErr q k n ε := by
    unfold entryErr
    exact div_pos (mul_pos hε hmax0) two_pos
  have hδ1 : entryErr q k n ε ≤ 1 := by
    have h := mul_le_mul hε1 hmax1 hmax0.le zero_le_one
    unfold entryErr
    linarith only [h]
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have h := relKDesign q k n L K S (entryErr q k n ε) hq hk hn hδ0 hδ1 hS hK
  refine (entryMomentsOfRelative (Reg n q) (circuitLaw q S) k _ hδ0.le h r c r' c').trans ?_
  have hcard : (Fintype.card (Reg n q) : ℝ) ^ k = (q : ℝ) ^ (n * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  rw [hcard]
  have h2 : 2 * entryErr q k n ε = ε * max (1 / (k.factorial : ℝ)) (((q : ℝ) ^ (n * k))⁻¹) := by
    unfold entryErr
    ring
  rw [h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  rcases le_total ((q : ℝ) ^ (n * k)) (k.factorial : ℝ) with hle | hle
  · have hm : max (1 / (k.factorial : ℝ)) (((q : ℝ) ^ (n * k))⁻¹) = ((q : ℝ) ^ (n * k))⁻¹ := by
      refine max_eq_right ?_
      rw [one_div]
      exact inv_anti₀ hQ hle
    rw [hm]
    exact mul_le_of_le_one_right (inv_nonneg.2 hQ.le) (min_le_left _ _)
  · have hm : max (1 / (k.factorial : ℝ)) (((q : ℝ) ^ (n * k))⁻¹) = 1 / (k.factorial : ℝ) := by
      refine max_eq_left ?_
      rw [one_div]
      exact inv_anti₀ hfac hle
    rw [hm]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    have hf0 : (k.factorial : ℝ) ≠ 0 := hfac.ne'
    have hQ0 : (q : ℝ) ^ (n * k) ≠ 0 := hQ.ne'
    field_simp

end StrongKDesign

end
