import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.MomentOrder
import Designs.ApproxDesign.ScheduleLawStatement
import Designs.ApproxDesign.StrongMono
import Designs.ApproxDesign.VariantStatement
import Designs.Operational.Strong
import Designs.Model.RandomEdgeErrors
import Designs.Model.RandomSchedule
import Designs.Operational.RelativeForms
import RqcLean.Channel.Choi
import Designs.Operational.AdaptiveExperiments

/-!
# Relative error: the operational definitions and the order of the Choi matrices

`ApproxDesign.IsRelativeDesign ν k ε` and `ApproxDesign.IsStrongRelativeDesign ν k ε` bound the probability of every
outcome of every adaptive experiment with `k` queries, to `U` alone or to any of `U, Uᵀ, U†, Ū`. `WeakRelLe μ k ε` and
`StrongRelLe μ k ε` (`Designs/Model/RelativeErrorStatement.lean`) are the order of the Choi matrices in the sectors
`(t, 0)` with `t ≤ k`, respectively in all sectors with `p + p' ≤ k`. This file proves that they are the same
conditions, for every `k` and `ε` and for `q ≥ 1`.

## Main results

* `isRelativeDesign_iff_weakRelLe`, `isStrongRelativeDesign_iff_strongRelLe`: the equivalences for any ensemble, where
  `IsLawOf μ ν` says that the functional `μ : Avg n q` is the expectation of the measure `ν`.
* `isRelativeDesign_circuitLaw_iff`, `isRelativeDesign_randomEdgeLaw_iff`, `isRelativeDesign_scheduleLaw_iff`: weak
  relative error of a fixed circuit, of random edges and of a random schedule.
* `isStrongRelativeDesign_circuitLaw_iff`, `isStrongRelativeDesign_randomEdgeLaw_iff`,
  `isStrongRelativeDesign_scheduleLaw_iff`, `isStrongRelativeDesign_matchingSchedule_iff`: the same for strong relative
  error.
* `ApproxDesign.IsStrongRelativeDesign.of_le`: a strong relative-error design for `k` queries is one for fewer queries.

## Proof

* **Quadratic forms.** For a vector `z` on the index pairs of `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}` let
  `secForm z U = ∑ₛ conj(z_s) R(U)_s`. The quadratic form of the Choi matrix of `ν` at `z` is `formAvg ν z`, the average
  of `|secForm z U|²` (`re_form_measChoi`). So the bounds in a sector compare `formAvg ν z` with its Haar value
  (`IsLawOf.secRelLower_iff`, `IsLawOf.secRelUpper_iff`).
* **From experiments to Choi matrices.** Up to a positive factor, `formAvg ν z` is the probability of an outcome of a
  parallel test in the sector `(p, p')`: apply `R(U)` to one half of the maximally entangled state and measure the
  projector on `z` (`parProb_formTest`). A parallel test is an adaptive experiment with `p + p'` queries (`parComb'`),
  which queries only `U` if `p' = 0` (`exists_prob_eq_formAvg`). Designs for `k` queries are designs for `p + p' ≤ k`
  queries, which gives all sectors.
* **From Choi matrices to experiments.** For strong error an outcome probability is a linear function of the Choi matrix
  of one sector, nonnegative on positive semidefinite matrices (`choiProb`,
  `Designs/Operational/AdaptiveExperiments.lean`).
  For experiments that query only `U` it is a finite sum of values `formAvg ν z` in the sector `(k, 0)`
  (`prob_eq_sum_copyForm`, `Designs/ApproxDesign/MomentOrder.lean`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

/-! ## Fewer queries -/

namespace ApproxDesign

open StrongDesign (UG haar)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} {ν : Measure (UG ι)} {ε : ℝ}

/-- A strong relative-error design for `t + 1` queries is one for `t` queries. -/
theorem IsStrongRelativeDesign.of_succ (h : IsStrongRelativeDesign ν (t + 1) ε) : IsStrongRelativeDesign ν t ε := by
  refine ⟨h.1, fun x o => ?_⟩
  obtain ⟨y, f, -, hy⟩ := x.exists_succ
  simpa [hy] using h.2 y (f.symm o)

/-- A strong relative-error design for `t` queries is one for any smaller number of queries. -/
theorem IsStrongRelativeDesign.of_le {s : ℕ} (hst : s ≤ t) (h : IsStrongRelativeDesign ν t ε) :
    IsStrongRelativeDesign ν s ε := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

end ApproxDesign

namespace StrongKDesign

open StrongDesign hiding Experiment
open ApproxDesign (Experiment IsRelativeDesign IsStrongRelativeDesign circuitLaw randomEdgeLaw scheduleLaw)

variable {n q : ℕ}

/-! ## The Choi matrices of a measure -/

/-- `μ` is the expectation functional of the measure `ν`, on continuous functions. -/
def IsLawOf (μ : Avg n q) (ν : Measure (UG (Reg n q))) : Prop :=
  ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
    ∫ U : UG (Reg n q), f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν = μ f

theorem isLawOf_haar : IsLawOf (haarLaw : Avg n q) (haar (Reg n q)) := by
  intro f _
  rfl

/-- The Choi matrix in the sector `(p, p')` of the ensemble given by the measure `ν`. -/
def measChoi (p p' : ℕ) (ν : Measure (UG (Reg n q))) :
    Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ :=
  secChoi (n := n) (q := q) p p' fun F => ∫ U : UG (Reg n q), F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν

/-- A measure whose expectation functional maps `1` to `1` is a probability measure. -/
theorem IsLawOf.isProbabilityMeasure {μ : Avg n q} {ν : Measure (UG (Reg n q))} (h : IsLawOf μ ν)
    (h1 : μ (fun _ => 1) = 1) : IsProbabilityMeasure ν := by
  have h2 : ∫ _U : UG (Reg n q), (1 : ℝ) ∂ν = 1 := (h (fun _ => 1) continuous_const).trans h1
  rw [integral_const, smul_eq_mul, mul_one] at h2
  exact ⟨(ENNReal.toReal_eq_one_iff (ν Set.univ)).mp h2⟩

theorem IsLawOf.cAvg_eq {μ : Avg n q} {ν : Measure (UG (Reg n q))} [IsFiniteMeasure ν] (h : IsLawOf μ ν)
    {F : Matrix (Reg n q) (Reg n q) ℂ → ℂ} (hF : Continuous F) :
    cAvg μ F = ∫ U : UG (Reg n q), F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν := by
  have hi : Integrable (fun U : UG (Reg n q) => F (U : Matrix (Reg n q) (Reg n q) ℂ)) ν :=
    Rqc.integrable_of_continuous ν (hF.comp continuous_subtype_val)
  have hre : μ (fun U => (F U).re) = ∫ U : UG (Reg n q), (F (U : Matrix (Reg n q) (Reg n q) ℂ)).re ∂ν :=
    (h (fun U => (F U).re) (Complex.continuous_re.comp hF)).symm
  have him : μ (fun U => (F U).im) = ∫ U : UG (Reg n q), (F (U : Matrix (Reg n q) (Reg n q) ℂ)).im ∂ν :=
    (h (fun U => (F U).im) (Complex.continuous_im.comp hF)).symm
  show (⟨μ fun U => (F U).re, μ fun U => (F U).im⟩ : ℂ) = _
  rw [hre, him]
  exact Complex.ext (integral_re hi) (integral_im hi)

theorem IsLawOf.secChoi_eq {μ : Avg n q} {ν : Measure (UG (Reg n q))} [IsFiniteMeasure ν] (h : IsLawOf μ ν)
    (p p' : ℕ) : secChoi p p' (cAvg μ) = measChoi p p' ν := by
  ext s s'
  exact h.cAvg_eq (continuous_secChoi_entry p p' s s')

theorem measChoi_isHermitian (p p' : ℕ) (ν : Measure (UG (Reg n q))) : (measChoi p p' ν).IsHermitian := by
  ext s s'
  simp only [conjTranspose_apply, measChoi, secChoi, Matrix.of_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [map_mul, Complex.conj_conj]
  exact mul_comm _ _

/-! ## Quadratic forms of the Choi matrices -/

section Form

variable {p p' : ℕ}

/-- The linear form `∑ₛ conj(z_s) R(U)_s` in the entries of `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}`. -/
def secForm (z : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) : ℂ :=
  ∑ s, star (z s) * parRep p p' U s.1 s.2

/-- The average of `|secForm z U|²` over `ν`. -/
def formAvg (ν : Measure (UG (Reg n q))) (z : PReg n q p p' × PReg n q p p' → ℂ) : ℝ :=
  ∫ U : UG (Reg n q), Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν

theorem sum_eq_normSq_secForm (z : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∑ s, ∑ s', star (z s) * (parRep p p' U s.1 s.2 * star (parRep p p' U s'.1 s'.2) * z s') =
      (Complex.normSq (secForm z U) : ℂ) := by
  have h : star (secForm z U) = ∑ s', z s' * star (parRep p p' U s'.1 s'.2) := by
    simp only [secForm, star_sum, star_mul', star_star]
  rw [← Complex.mul_conj, ← Complex.star_def, h, secForm, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring

/-- The quadratic form of the Choi matrix is the average of `|secForm z U|²`. -/
theorem re_form_measChoi (ν : Measure (UG (Reg n q))) [IsFiniteMeasure ν]
    (z : PReg n q p p' × PReg n q p p' → ℂ) : (star z ⬝ᵥ measChoi p p' ν *ᵥ z).re = formAvg ν z := by
  have hc : ∀ s s' : PReg n q p p' × PReg n q p p', Continuous fun U : UG (Reg n q) =>
      parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 *
        star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s'.1 s'.2) := fun s s' =>
    (continuous_secChoi_entry p p' s s').comp continuous_subtype_val
  have hi : ∀ s s' : PReg n q p p' × PReg n q p p', Integrable (fun U : UG (Reg n q) =>
      star (z s) * (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 *
        star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s'.1 s'.2) * z s')) ν := fun s s' =>
    Rqc.integrable_of_continuous ν (continuous_const.mul ((hc s s').mul continuous_const))
  have h : star z ⬝ᵥ measChoi p p' ν *ᵥ z =
      ∫ U : UG (Reg n q), (Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ) ∂ν := by
    calc star z ⬝ᵥ measChoi p p' ν *ᵥ z
        = ∑ s, ∑ s', ∫ U : UG (Reg n q), star (z s) * (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 *
            star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s'.1 s'.2) * z s') ∂ν := by
          simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
          rw [integral_const_mul, integral_mul_const]
          rfl
      _ = ∫ U : UG (Reg n q), ∑ s, ∑ s', star (z s) * (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 *
            star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s'.1 s'.2) * z s') ∂ν := by
          rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => hi s s']
          exact Finset.sum_congr rfl fun s _ => (integral_finsetSum _ fun s' _ => hi s s').symm
      _ = ∫ U : UG (Reg n q), (Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ) ∂ν :=
          integral_congr_ae (.of_forall fun U => sum_eq_normSq_secForm z (U : Matrix (Reg n q) (Reg n q) ℂ))
  unfold formAvg
  rw [h, integral_complex_ofReal, Complex.ofReal_re]

/-- The lower bound in a sector compares the averages of `|secForm z U|²`. -/
theorem IsLawOf.secRelLower_iff {μ : Avg n q} {ν : Measure (UG (Reg n q))} [IsFiniteMeasure ν] (h : IsLawOf μ ν)
    (p p' : ℕ) (c : ℝ) : SecRelLower μ p p' c ↔
      ∀ z : PReg n q p p' × PReg n q p p' → ℂ, c * formAvg (haar (Reg n q)) z ≤ formAvg ν z := by
  have h1 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' ν)
    (measChoi_isHermitian p p' (haar (Reg n q))) 1 c
  simp only [Complex.ofReal_one, one_smul, one_mul, re_form_measChoi] at h1
  unfold SecRelLower
  rw [h.secChoi_eq p p', (isLawOf_haar (n := n) (q := q)).secChoi_eq p p']
  exact h1

/-- The upper bound in a sector compares the averages of `|secForm z U|²`. -/
theorem IsLawOf.secRelUpper_iff {μ : Avg n q} {ν : Measure (UG (Reg n q))} [IsFiniteMeasure ν] (h : IsLawOf μ ν)
    (p p' : ℕ) (C : ℝ) : SecRelUpper μ p p' C ↔
      ∀ z : PReg n q p p' × PReg n q p p' → ℂ, formAvg ν z ≤ C * formAvg (haar (Reg n q)) z := by
  have h1 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' (haar (Reg n q)))
    (measChoi_isHermitian p p' ν) C 1
  simp only [Complex.ofReal_one, one_smul, one_mul, re_form_measChoi] at h1
  unfold SecRelUpper
  rw [h.secChoi_eq p p', (isLawOf_haar (n := n) (q := q)).secChoi_eq p p']
  exact h1

end Form

/-! ## Experiments of the two kinds -/

/-- An operational experiment as an experiment on the fixed word of its query types. -/
private abbrev expComb {k : ℕ} (x : Experiment (Reg n q) k) : KComb n q k x.Memory x.Kraus x.Outcome where
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  K := x.K
  K_tp := x.K_sum
  M := x.M
  M_psd := x.M_psd
  M_sum := x.M_sum

/-- An experiment on a fixed word as an operational experiment. -/
private abbrev combExp {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] {r : ℕ} (w : Word r)
    (c : KComb n q r α κ Ω) : Experiment (Reg n q) r where
  Memory := α
  Kraus := κ
  Outcome := Ω
  query := w
  ρ := c.ρ
  ρ_psd := c.ρ_psd
  ρ_trace := c.ρ_trace
  K := c.K
  K_sum := c.K_tp
  M := c.M
  M_psd := c.M_psd
  M_sum := c.M_sum

/-! ## A quadratic form as an outcome probability -/

section FormTest

variable {p p' : ℕ}

private theorem trace_bellOmega (X : Type*) [Fintype X] [DecidableEq X] :
    (bellOmega X).trace = (Fintype.card X : ℂ) := by
  have h : ∀ x : X × X, bellVec X x * star (bellVec X x) = if x.1 = x.2 then 1 else 0 := by
    intro x
    unfold bellVec
    split_ifs <;> simp
  calc (bellOmega X).trace = ∑ x : X × X, bellVec X x * star (bellVec X x) := rfl
    _ = ∑ x : X × X, if x.1 = x.2 then (1 : ℂ) else 0 := Finset.sum_congr rfl fun x _ => h x
    _ = (Fintype.card X : ℂ) := by
      rw [Fintype.sum_prod_type]
      simp

/-- The quadratic form at `z` of the image of the entangled state under `R(U) ⊗ 1` is `|secForm z U|²`. -/
theorem form_conj_bellOmega (z : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    star z ⬝ᵥ ((parRep p p' U ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)) * bellOmega (PReg n q p p') *
      (parRep p p' U ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ))ᴴ) *ᵥ z =
        (Complex.normSq (secForm z U) : ℂ) := by
  rw [← sum_eq_normSq_secForm]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, bellOmega_conj_apply]

/-- The parallel test in the sector `(p, p')` on the normalized maximally entangled state, with the outcome `true` for
the effect `d |z⟩⟨z|`. -/
private def formTest [Nonempty (Reg n q)] (z : PReg n q p p' × PReg n q p p' → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hd1 : (1 - (d : ℂ) • vecMulVec z (star z)).PosSemidef) : ParTest n q p p' (PReg n q p p') Bool where
  ρ := (((Fintype.card (PReg n q p p') : ℝ)⁻¹ : ℝ) : ℂ) • bellOmega (PReg n q p p')
  ρ_psd := (posSemidef_bellOmega (PReg n q p p')).smul
    (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  ρ_trace := by
    rw [trace_smul, trace_bellOmega, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  M := fun b => cond b ((d : ℂ) • vecMulVec z (star z)) (1 - (d : ℂ) • vecMulVec z (star z))
  M_psd := fun b => by
    cases b
    · exact hd1
    · exact (posSemidef_vecMulVec_self_star z).smul (Complex.zero_le_real.mpr hd)
  M_sum := by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    convert add_sub_cancel ((d : ℂ) • vecMulVec z (star z)) 1

private theorem parProb_formTest [Nonempty (Reg n q)] (z : PReg n q p p' × PReg n q p p' → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hd1 : (1 - (d : ℂ) • vecMulVec z (star z)).PosSemidef) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parProb (formTest z d hd hd1) U true =
      d * (Fintype.card (PReg n q p p') : ℝ)⁻¹ * Complex.normSq (secForm z U) := by
  show (((d : ℂ) • vecMulVec z (star z)) *
    ((parRep p p' U ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)) *
      ((((Fintype.card (PReg n q p p') : ℝ)⁻¹ : ℝ) : ℂ) • bellOmega (PReg n q p p')) *
        (parRep p p' U ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ))ᴴ)).trace.re = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, vecMulVec_mul,
    trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, form_conj_bellOmega, Complex.ofReal_re]
  ring

/-- Up to a positive factor, `formAvg ν z` is an outcome probability of an experiment with `p` queries to `U` and `p'`
queries to `Ū`. The experiment and the factor do not depend on `ν`. -/
theorem exists_prob_eq_formAvg [Nonempty (Reg n q)] {z : PReg n q p p' × PReg n q p p' → ℂ} (hz : z ≠ 0) :
    ∃ (y : Experiment (Reg n q) (p + p')) (o : y.Outcome) (c : ℝ), y.query = parWord p p' ∧ 0 < c ∧
      ∀ ν : Measure (UG (Reg n q)), y.prob ν o = c * formAvg ν z := by
  obtain ⟨d, hd, hd1⟩ := ApproxDesign.exists_effect hz
  refine ⟨combExp (parWord p p') (parComb' (formTest z d hd.le hd1) (Classical.arbitrary (Reg n q))), true,
    d * (Fintype.card (PReg n q p p') : ℝ)⁻¹, rfl,
    mul_pos hd (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)), fun ν => ?_⟩
  calc (combExp (parWord p p') (parComb' (formTest z d hd.le hd1) (Classical.arbitrary (Reg n q)))).prob ν true
      = ∫ U : UG (Reg n q), kProb (parWord p p') (parComb' (formTest z d hd.le hd1) (Classical.arbitrary (Reg n q)))
          (U : Matrix (Reg n q) (Reg n q) ℂ) true ∂ν := rfl
    _ = ∫ U : UG (Reg n q), d * (Fintype.card (PReg n q p p') : ℝ)⁻¹ *
          Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν :=
        integral_congr_ae (.of_forall fun U => (kProb_parComb' _ _ _ _).trans (parProb_formTest z d hd.le hd1 _))
    _ = d * (Fintype.card (PReg n q p p') : ℝ)⁻¹ * formAvg ν z := integral_const_mul _ _

end FormTest

/-! ## From experiments to the Choi matrices -/

private theorem bounds_of_abs {A B a b c ε : ℝ} (hc : 0 < c) (ha : A = c * a) (hb : B = c * b)
    (h : |A - B| ≤ ε * B) : (1 - ε) * b ≤ a ∧ a ≤ (1 + ε) * b := by
  rw [ha, hb, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine le_of_mul_le_mul_left ?_ hc
    linarith
  · refine le_of_mul_le_mul_left ?_ hc
    linarith

private theorem formAvg_zero {p p' : ℕ} (ν : Measure (UG (Reg n q))) :
    formAvg ν (0 : PReg n q p p' × PReg n q p p' → ℂ) = 0 := by
  simp [formAvg, secForm]

/-- The word of the sector `(t, 0)` has only queries to `U`. -/
theorem parWord_zero_right (t : ℕ) (j : Fin (t + 0)) : parWord t 0 j = Query.fwd := by
  refine Fin.addCases (fun i => ?_) (fun i => i.elim0) j
  exact Fin.append_left _ _ i

/-- A strong relative-error design for `k` queries bounds the quadratic forms in every sector `p + p' ≤ k`. -/
theorem formAvg_bounds_of_isStrongRelativeDesign [Nonempty (Reg n q)] {ν : Measure (UG (Reg n q))} {k : ℕ} {ε : ℝ}
    (h : IsStrongRelativeDesign ν k ε) {p p' : ℕ} (hp : p + p' ≤ k) (z : PReg n q p p' × PReg n q p p' → ℂ) :
    (1 - ε) * formAvg (haar (Reg n q)) z ≤ formAvg ν z ∧ formAvg ν z ≤ (1 + ε) * formAvg (haar (Reg n q)) z := by
  by_cases hz : z = 0
  · rw [hz, formAvg_zero, formAvg_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨y, o, c, -, hc, hy⟩ := exists_prob_eq_formAvg hz
  exact bounds_of_abs hc (hy ν) (hy (haar (Reg n q))) ((h.of_le hp).2 y o)

/-- A relative-error design for `k` queries bounds the quadratic forms in the sectors `(t, 0)`, `t ≤ k`. -/
theorem formAvg_bounds_of_isRelativeDesign [Nonempty (Reg n q)] {ν : Measure (UG (Reg n q))} {k : ℕ} {ε : ℝ}
    (h : IsRelativeDesign ν k ε) {t : ℕ} (ht : t ≤ k) (z : PReg n q t 0 × PReg n q t 0 → ℂ) :
    (1 - ε) * formAvg (haar (Reg n q)) z ≤ formAvg ν z ∧ formAvg ν z ≤ (1 + ε) * formAvg (haar (Reg n q)) z := by
  by_cases hz : z = 0
  · rw [hz, formAvg_zero, formAvg_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨y, o, c, hq, hc, hy⟩ := exists_prob_eq_formAvg hz
  have h' : IsRelativeDesign ν (t + 0) ε := h.of_le ht
  exact bounds_of_abs hc (hy ν) (hy (haar (Reg n q)))
    (h'.2 y (fun j => (congrFun hq j).trans (parWord_zero_right t j)) o)

/-! ## From the Choi matrices to experiments -/

/-- Bounds on the Choi matrices in all sectors `p + p' ≤ k` give a strong relative-error design. -/
theorem isStrongRelativeDesign_of_measChoi {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {k : ℕ} {ε : ℝ}
    (h : ∀ p p' : ℕ, p + p' ≤ k →
      (measChoi p p' ν - ((1 - ε : ℝ) : ℂ) • measChoi p p' (haar (Reg n q))).PosSemidef ∧
        (((1 + ε : ℝ) : ℂ) • measChoi p p' (haar (Reg n q)) - measChoi p p' ν).PosSemidef) :
    IsStrongRelativeDesign ν k ε := by
  refine ⟨inferInstance, fun x o => ?_⟩
  obtain ⟨p, p', I, T, _, _, N, e, hp, hrep⟩ := kOutput_parRep x.query (expComb x)
  have h1 : ∀ (η : Measure (UG (Reg n q))) [IsProbabilityMeasure η],
      x.prob η o = choiProb (x.M o) x.ρ N e (measChoi p p' η) := fun η _ =>
    integral_kProb_eq η x.query (expComb x) N e hrep
      (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val o
  obtain ⟨hl, hu⟩ := h p p' hp.le
  have tl := choiProb_nonneg (x.M_psd o) x.ρ_psd N e hl
  have tu := choiProb_nonneg (x.M_psd o) x.ρ_psd N e hu
  rw [choiProb_sub, choiProb_smul] at tl tu
  rw [h1 ν, h1 (haar (Reg n q)), abs_le]
  constructor <;> linarith

/-- In the sector `(t, 0)` the form `secForm` is a linear form in the entries of `U^{⊗t}`. -/
theorem secForm_zero_right (t : ℕ) (z : (Fin t → Reg n q) × (Fin t → Reg n q) → ℂ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm (fun s : PReg n q t 0 × PReg n q t 0 => z (s.1.1, s.2.1)) U =
      ∑ f, ∑ g, ApproxDesign.tensorPow t U f g * star (z (f, g)) := by
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun s : (Fin t → Reg n q) × (Fin t → Reg n q) =>
    ApproxDesign.tensorPow t U s.1 s.2 * star (z s)))
  unfold secForm
  refine Fintype.sum_equiv (secIdx t) _ _ fun s => ?_
  exact (congrArg (fun c : ℂ => star (z (s.1.1, s.2.1)) * c) (parRep_zero_right t U s)).trans (mul_comm _ _)

/-- Bounds on the quadratic forms in the sector `(k, 0)` give a relative-error design for `k` queries. -/
theorem isRelativeDesign_of_formAvg {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {k : ℕ} {ε : ℝ}
    (h : ∀ z : PReg n q k 0 × PReg n q k 0 → ℂ, (1 - ε) * formAvg (haar (Reg n q)) z ≤ formAvg ν z ∧
      formAvg ν z ≤ (1 + ε) * formAvg (haar (Reg n q)) z) : IsRelativeDesign ν k ε := by
  refine ⟨inferInstance, fun x hx o => ?_⟩
  obtain ⟨S, _, z, hz⟩ := ApproxDesign.prob_eq_sum_copyForm x hx o
  have h1 : ∀ (η : Measure (UG (Reg n q))) [IsProbabilityMeasure η], x.prob η o =
      ∑ r, formAvg η (fun s : PReg n q k 0 × PReg n q k 0 => z r (s.1.1, s.2.1)) := fun η _ => by
    rw [hz η]
    unfold formAvg
    refine Finset.sum_congr rfl fun r _ => integral_congr_ae (.of_forall fun U => ?_)
    exact (congrArg Complex.re (ApproxDesign.copyForm_entangled (z r) (U : Matrix (Reg n q) (Reg n q) ℂ))).trans
      ((Complex.ofReal_re _).trans (congrArg (fun w : ℂ => Complex.normSq w)
        (secForm_zero_right k (z r) (U : Matrix (Reg n q) (Reg n q) ℂ)).symm))
  have hl : (1 - ε) * x.prob (haar (Reg n q)) o ≤ x.prob ν o := by
    rw [h1 ν, h1 (haar (Reg n q)), Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (h _).1
  have hu : x.prob ν o ≤ (1 + ε) * x.prob (haar (Reg n q)) o := by
    rw [h1 ν, h1 (haar (Reg n q)), Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (h _).2
  rw [abs_le]
  constructor <;> linarith

/-! ## The equivalences for any ensemble -/

/-- **Weak relative error is the operational definition.** Every outcome of every experiment with `k` queries to `U` has
probability within a factor `1 ± ε` of its Haar value iff the Choi matrices in the sectors `(t, 0)`, `t ≤ k`, are within
these factors of those of Haar in PSD order. -/
theorem isRelativeDesign_iff_weakRelLe (hq : 1 ≤ q) {μ : Avg n q} {ν : Measure (UG (Reg n q))} (h : IsLawOf μ ν)
    (h1 : μ (fun _ => 1) = 1) (k : ℕ) (ε : ℝ) : IsRelativeDesign ν k ε ↔ WeakRelLe μ k ε := by
  have := nonempty_reg (n := n) hq
  have := h.isProbabilityMeasure h1
  constructor
  · intro hd t ht
    rw [h.secRelLower_iff, h.secRelUpper_iff]
    exact ⟨fun z => (formAvg_bounds_of_isRelativeDesign hd ht z).1,
      fun z => (formAvg_bounds_of_isRelativeDesign hd ht z).2⟩
  · intro hd
    obtain ⟨hl, hu⟩ := hd k le_rfl
    rw [h.secRelLower_iff] at hl
    rw [h.secRelUpper_iff] at hu
    exact isRelativeDesign_of_formAvg fun z => ⟨hl z, hu z⟩

/-- **Strong relative error is the operational definition.** Every outcome of every experiment with `k` queries to any
of `U, Uᵀ, U†, Ū` has probability within a factor `1 ± ε` of its Haar value iff the Choi matrices in all sectors
`p + p' ≤ k` are within these factors of those of Haar in PSD order. -/
theorem isStrongRelativeDesign_iff_strongRelLe (hq : 1 ≤ q) {μ : Avg n q} {ν : Measure (UG (Reg n q))}
    (h : IsLawOf μ ν) (h1 : μ (fun _ => 1) = 1) (k : ℕ) (ε : ℝ) :
    IsStrongRelativeDesign ν k ε ↔ StrongRelLe μ k ε := by
  have := nonempty_reg (n := n) hq
  have := h.isProbabilityMeasure h1
  constructor
  · intro hd p p' hp
    rw [h.secRelLower_iff, h.secRelUpper_iff]
    exact ⟨fun z => (formAvg_bounds_of_isStrongRelativeDesign hd hp z).1,
      fun z => (formAvg_bounds_of_isStrongRelativeDesign hd hp z).2⟩
  · intro hd
    refine isStrongRelativeDesign_of_measChoi fun p p' hp => ?_
    have h2 := hd p p' hp
    unfold SecRelLower SecRelUpper at h2
    rwa [h.secChoi_eq p p', (isLawOf_haar (n := n) (q := q)).secChoi_eq p p'] at h2

/-! ## The laws of random circuits -/

private theorem lawAvg_const_one {L : ℕ} (S : Fin L → Edge n) : lawAvg (q := q) S (fun _ => 1) = 1 := by
  show ∫ _g, (1 : ℝ) ∂gateMeasure q L = 1
  rw [integral_const, probReal_univ, one_smul]

private theorem randLaw_const_one (X : RandomSchedule n) : randLaw q X (fun _ => 1) = 1 := by
  show ∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get (fun _ => 1) = 1
  simp only [lawAvg_const_one, mul_one]
  exact X.sum_prob

private theorem iidLawW_const_one {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) (T : ℕ) : iidLawW n q w T (fun _ => 1) = 1 := by
  show ∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) S (fun _ => 1) = 1
  simp only [lawAvg_const_one, mul_one]
  exact sum_schedWeight w T hw1

section Laws

open ApproxDesign

theorem isLawOf_circuitLaw {L : ℕ} (S : Fin L → Edge n) : IsLawOf (lawAvg (q := q) S) (circuitLaw q S) := by
  intro f hf
  exact integral_circuitLaw S hf

theorem isLawOf_randomEdgeLaw {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ) :
    IsLawOf (iidLawW n q w T) (randomEdgeLaw q w T) := by
  intro f hf
  exact integral_randomEdgeLaw hw T hf

theorem isLawOf_scheduleLaw (X : RandomSchedule n) : IsLawOf (randLaw q X) (scheduleLaw q X) := by
  intro f hf
  exact integral_scheduleLaw X hf

end Laws

/-- Weak relative error of a fixed circuit. -/
theorem isRelativeDesign_circuitLaw_iff (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n) (k : ℕ) (ε : ℝ) :
    IsRelativeDesign (circuitLaw q S) k ε ↔ WeakRelLe (lawAvg (q := q) S) k ε :=
  isRelativeDesign_iff_weakRelLe hq (isLawOf_circuitLaw S) (lawAvg_const_one S) k ε

/-- Weak relative error of a circuit with random edges drawn from the probability vector `w`. -/
theorem isRelativeDesign_randomEdgeLaw_iff (hq : 1 ≤ q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    (T k : ℕ) (ε : ℝ) : IsRelativeDesign (randomEdgeLaw q w T) k ε ↔ WeakRelLe (iidLawW n q w T) k ε :=
  isRelativeDesign_iff_weakRelLe hq (isLawOf_randomEdgeLaw hw T) (iidLawW_const_one hw1 T) k ε

/-- Weak relative error of a circuit with a random schedule. -/
theorem isRelativeDesign_scheduleLaw_iff (hq : 1 ≤ q) (X : RandomSchedule n) (k : ℕ) (ε : ℝ) :
    IsRelativeDesign (scheduleLaw q X) k ε ↔ WeakRelLe (randLaw q X) k ε :=
  isRelativeDesign_iff_weakRelLe hq (isLawOf_scheduleLaw X) (randLaw_const_one X) k ε

/-- Strong relative error of a fixed circuit. -/
theorem isStrongRelativeDesign_circuitLaw_iff (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n) (k : ℕ) (ε : ℝ) :
    IsStrongRelativeDesign (circuitLaw q S) k ε ↔ StrongRelLe (lawAvg (q := q) S) k ε :=
  isStrongRelativeDesign_iff_strongRelLe hq (isLawOf_circuitLaw S) (lawAvg_const_one S) k ε

/-- Strong relative error of a circuit with random edges drawn from the probability vector `w`. -/
theorem isStrongRelativeDesign_randomEdgeLaw_iff (hq : 1 ≤ q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (T k : ℕ) (ε : ℝ) :
    IsStrongRelativeDesign (randomEdgeLaw q w T) k ε ↔ StrongRelLe (iidLawW n q w T) k ε :=
  isStrongRelativeDesign_iff_strongRelLe hq (isLawOf_randomEdgeLaw hw T) (iidLawW_const_one hw1 T) k ε

/-- Strong relative error of a circuit with a random schedule. -/
theorem isStrongRelativeDesign_scheduleLaw_iff (hq : 1 ≤ q) (X : RandomSchedule n) (k : ℕ) (ε : ℝ) :
    IsStrongRelativeDesign (scheduleLaw q X) k ε ↔ StrongRelLe (randLaw q X) k ε :=
  isStrongRelativeDesign_iff_strongRelLe hq (isLawOf_scheduleLaw X) (randLaw_const_one X) k ε

/-- Strong relative error of independent random matchings of the complete graph. -/
theorem isStrongRelativeDesign_matchingSchedule_iff (hq : 1 ≤ q) (T k : ℕ) (ε : ℝ) :
    IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε ↔ StrongRelLe (matchLaw n q T) k ε := by
  rw [isStrongRelativeDesign_scheduleLaw_iff hq, randLaw_matchingSchedule]

end StrongKDesign

end
