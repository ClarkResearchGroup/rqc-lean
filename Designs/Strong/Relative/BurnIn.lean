import Designs.KCopies.Averages.Circuit
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Designs.KCopies.HilbertSchmidt.TraceMoments
import Designs.Operational.Relative
import Designs.Strong.Relative.Contraction
import Designs.Weak.Relative.HigherMoments.Merging.Count
import Mathlib.Analysis.CStarAlgebra.Matrix
import Results.Weak.Relative.HigherMoments

/-!
# Strong relative error from a burn-in with weak relative error

Let the random unitary be a product of two independent parts. If the first part (the burn-in) is a weak `k`-design with
relative error `1`, and the second part is within `δ` of Haar in Hilbert–Schmidt operator norm on `k` copies, then the
product is a strong `k`-design with relative error `q^(nk) √(2 k!) δ`. Without a burn-in the first part contributes
`q^(nk)` in place of `√(2 k!)`.

The second hypothesis is stated for the Choi matrices `measChoi p p' ν`: the second part maps the Choi matrix of the first
part to the one of the product, and the Choi matrix of Haar to itself.

## Proof

* **The burn-in.** `tr J²` for the Choi matrix `J` of `ν₁` in the sector `(p, p')` is the average of
  `|tr (V† U)|^(2 (p + p'))` over independent `U`, `V` with the law `ν₁`. This does not see which of the queries go to `Ū`, so
  the weak design property in the sector `(p + p', 0)` bounds it by `2 (p + p')!` (`hsN_measChoi_le_of_isRelativeDesign`).
* **The smallest nonzero eigenvalue.** On the span of the matrices `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}` the Choi matrix `J₀` of Haar is at
  least `1 / N`, where `N = q^(n (p + p'))` is the dimension of `R` (`hsN_le_card_mul_formAvg`). For `A` in the span,
  `A ⊗ 1` commutes with `J₀`; the partial trace of `J₀ (A ⊗ 1)` is `A`, and `‖J₀ (A ⊗ 1)‖²` is the quadratic form of `J₀` at
  `A`, because Haar measure is invariant.
* All quadratic forms vanish on the orthogonal complement of the span (`exists_span_form`).

## Main results

* `isStrongRelativeDesign_of_hsN`: Choi matrices within `η` of the one of Haar in Hilbert–Schmidt norm give strong relative
  error `q^(nk) η`;
* `hsN_measChoi_le_of_isRelativeDesign`: `tr J² ≤ 2 k!` after the burn-in;
* **`isStrongRelativeDesign_of_burnIn`**: the two together;
* `isStrongRelativeDesign_of_burnIn_count`: the same as a count of layers, for every `k ≥ 1`. The version for
  the law of a product of two independent unitaries is in `Misc/Designs/Sharpenings/BurnInProduct.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign)

variable {n q : ℕ} {p p' : ℕ}

/-- The entries of `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}` as a vector. -/
def sectorVec (p p' : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) : PReg n q p p' × PReg n q p p' → ℂ :=
  fun s => parRep p p' U s.1 s.2

theorem continuous_sectorVec : Continuous fun U : UG (Reg n q) => sectorVec p p' (U : Matrix (Reg n q) (Reg n q) ℂ) :=
  continuous_pi fun s => continuous_parRep_apply p p' s.1 s.2 continuous_subtype_val

theorem continuous_sectorOuter : Continuous fun U : UG (Reg n q) =>
    vecMulVec (sectorVec p p' (U : Matrix (Reg n q) (Reg n q) ℂ)) (star (sectorVec p p' (U : Matrix (Reg n q) (Reg n q) ℂ))) :=
  continuous_sectorVec.matrix_vecMulVec continuous_sectorVec.star

theorem measChoi_eq_mint (ν : Measure (UG (Reg n q))) : measChoi p p' ν =
    Rqc.mint ν fun U => vecMulVec (sectorVec p p' (U : Matrix (Reg n q) (Reg n q) ℂ))
      (star (sectorVec p p' (U : Matrix (Reg n q) (Reg n q) ℂ))) := rfl

theorem measChoi_haar : measChoi p p' (haar (Reg n q)) = haarCE p p' (PReg n q p p') (bellOmega (PReg n q p p')) :=
  secChoi_haarAvgC n q p p'

/-- `tr (M J)` is the average of the quadratic form of `M` at `R(V)`. -/
theorem re_trace_mul_measChoi (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν]
    (M : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ) :
    (M * measChoi p p' ν).trace.re = ∫ V : UG (Reg n q),
      (star (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ M *ᵥ sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)).re ∂ν := by
  have hc : Continuous fun U : UG (Reg n q) => M * vecMulVec (sectorVec p p' (U : Matrix (Reg n q) (Reg n q) ℂ))
      (star (sectorVec p p' (U : Matrix (Reg n q) (Reg n q) ℂ))) := continuous_const.matrix_mul continuous_sectorOuter
  rw [measChoi_eq_mint, Rqc.mint_mul_left M continuous_sectorOuter, Rqc.trace_mint hc]
  refine (integral_re (Rqc.integrable_of_cont hc.matrix_trace)).symm.trans
    (integral_congr_ae (.of_forall fun V => ?_))
  simp only [mul_vecMulVec, trace_vecMulVec]
  rw [dotProduct_comm]
  rfl

/-! ## The forms of matrices -/

theorem norm_trace_le_card (ι : Type*) [Fintype ι] [DecidableEq ι] (U : UG ι) :
    ‖(U : Matrix ι ι ℂ).trace‖ ≤ Fintype.card ι := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary U.2 i i).trans (le_of_eq ?_))
  simp

/-- `|tr (U^{⊗p} ⊗ Ū^{⊗p'})| = |tr U|^(p + p')`. -/
theorem norm_trace_parRep (U : Matrix (Reg n q) (Reg n q) ℂ) : ‖(parRep p p' U).trace‖ = ‖U.trace‖ ^ (p + p') := by
  have h : (parRep p p' U).trace = U.trace ^ p * star U.trace ^ p' := by
    simp only [Matrix.trace, Matrix.diag_apply, parRep, Matrix.of_apply]
    rw [Fintype.sum_prod_type, star_sum, Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum]
  rw [h, norm_mul, norm_pow, norm_pow, norm_star, pow_add]

theorem secForm_matrix (A : Matrix (PReg n q p p') (PReg n q p p') ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm (fun s => A s.1 s.2) U = (Aᴴ * parRep p p' U).trace := by
  rw [secForm, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem formAvg_sectorVec (ν : Measure (UG (Reg n q))) (V : UG (Reg n q)) :
    formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) =
      ∫ U : UG (Reg n q), ‖((V : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * (U : Matrix (Reg n q) (Reg n q) ℂ)).trace‖ ^
        (2 * (p + p')) ∂ν := by
  refine integral_congr_ae (.of_forall fun U => ?_)
  change Complex.normSq (secForm (fun s => parRep p p' (V : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2) _) = _
  rw [secForm_matrix, ← parRep_conjTranspose, ← parRep_mul, Complex.normSq_eq_norm_sq, norm_trace_parRep, ← pow_mul,
    mul_comm (p + p') 2]

/-! ## The burn-in -/

/-- Haar: the form at `R(V)` is at most `(p + p')!`. -/
theorem formAvg_haar_sectorVec_le (V : UG (Reg n q)) :
    formAvg (haar (Reg n q)) (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤ ((p + p').factorial : ℝ) := by
  rw [formAvg_sectorVec]
  have h := integral_mul_left_eq_self (μ := haar (Reg n q))
    (fun U : UG (Reg n q) => ‖(U : Matrix (Reg n q) (Reg n q) ℂ).trace‖ ^ (2 * (p + p'))) V⁻¹
  exact h.trans_le (OrderLower.integral_norm_trace_pow_le (Reg n q) (p + p'))

/-- The forms at the `R(V)` after a weak `k`-design with relative error `1` are at most `2 k!`. -/
theorem formAvg_sectorVec_le [Nonempty (Reg n q)] {ν : Measure (UG (Reg n q))} {k : ℕ} (h : IsRelativeDesign ν k 1)
    (hp : p + p' ≤ k) (V : UG (Reg n q)) :
    formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤ 2 * (k.factorial : ℝ) := by
  have e : formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) =
      formAvg ν (sectorVec (p + p') 0 (V : Matrix (Reg n q) (Reg n q) ℂ)) := by
    rw [formAvg_sectorVec, formAvg_sectorVec, add_zero]
  have h2 := (formAvg_bounds_of_isRelativeDesign h hp (sectorVec (p + p') 0 (V : Matrix (Reg n q) (Reg n q) ℂ))).2
  have h3 : ((p + p' + 0).factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hp
  have h4 := formAvg_haar_sectorVec_le (p := p + p') (p' := 0) V
  rw [e]
  linarith only [h2, h3, h4]

/-- `tr J²` is the average of the forms at the `R(V)`. -/
theorem hsN_measChoi_le {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {B : ℝ}
    (h : ∀ V : UG (Reg n q), formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤ B) :
    hsN (measChoi p p' ν) ≤ B := by
  have h5 : hsN (measChoi p p' ν) = ∫ V : UG (Reg n q), formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν := by
    rw [hsN, measChoi_isHermitian, re_trace_mul_measChoi]
    exact integral_congr_ae (.of_forall fun V => re_form_measChoi ν _)
  rw [h5]
  refine (integral_mono_of_nonneg (.of_forall fun V => integral_nonneg fun U => Complex.normSq_nonneg _)
    (integrable_const B) (.of_forall h)).trans_eq ?_
  simp

/-- **The Choi matrix after the burn-in**: `tr J² ≤ 2 k!` in every sector `p + p' ≤ k` for a weak `k`-design with relative
error `1`. -/
theorem hsN_measChoi_le_of_isRelativeDesign [Nonempty (Reg n q)] {ν : Measure (UG (Reg n q))} {k : ℕ}
    (h : IsRelativeDesign ν k 1) (hp : p + p' ≤ k) : hsN (measChoi p p' ν) ≤ 2 * (k.factorial : ℝ) :=
  have := h.1
  hsN_measChoi_le (formAvg_sectorVec_le h hp)

/-! ## The smallest nonzero eigenvalue of the Choi matrix of Haar -/

theorem kron_one_mulVec_sectorVec (A : Matrix (PReg n q p p') (PReg n q p p') ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (A ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)) *ᵥ sectorVec p p' U = fun s => (A * parRep p p' U) s.1 s.2 := by
  ext s
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single s.2 (fun w _ hw => by rw [kroneckerMap_apply, one_apply_ne hw.symm, mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), kroneckerMap_apply, one_apply_eq, mul_one]
  rfl

/-- The form at `A R(V)` is the one at `A`: Haar measure is invariant. -/
theorem formAvg_haar_mul (A : Matrix (PReg n q p p') (PReg n q p p') ℂ) (V : UG (Reg n q)) :
    formAvg (haar (Reg n q)) (fun s => (A * parRep p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) s.1 s.2) =
      formAvg (haar (Reg n q)) (fun s => A s.1 s.2) := by
  have h := integral_mul_right_eq_self (μ := haar (Reg n q)) (fun U : UG (Reg n q) =>
    Complex.normSq (Aᴴ * parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ)).trace) V⁻¹
  unfold formAvg
  simp only [secForm_matrix]
  rw [← h]
  refine integral_congr_ae (.of_forall fun U => ?_)
  have e : ((U * V⁻¹ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      (U : Matrix (Reg n q) (Reg n q) ℂ) * (V : Matrix (Reg n q) (Reg n q) ℂ)ᴴ := rfl
  simp only [e, parRep_mul, parRep_conjTranspose, conjTranspose_mul]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- The partial trace of the Choi matrix of Haar over the second register is `1`. -/
theorem sum_measChoi_haar (x u : PReg n q p p') :
    ∑ y, measChoi p p' (haar (Reg n q)) (x, y) (u, y) = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) x u := by
  have hi : ∀ y ∈ Finset.univ, Integrable (fun U : UG (Reg n q) =>
      parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) u y))
      (haar (Reg n q)) := fun y _ =>
    Rqc.integrable_of_cont ((continuous_secChoi_entry p p' (x, y) (u, y)).comp continuous_subtype_val)
  refine (integral_finsetSum _ hi).symm.trans ?_
  have e : ∀ U : UG (Reg n q), ∑ y, parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) x y *
      star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) u y) = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) x u :=
    fun U => congrFun (congrFun (mem_unitaryGroup_iff.1 (parRep_mem p p' U.2)) x) u
  simp only [e, integral_const, probReal_univ, one_smul]

/-- `A ⊗ 1` commutes with the Choi matrix of Haar. -/
def CommHaar (A : Matrix (PReg n q p p') (PReg n q p p') ℂ) : Prop :=
  (A ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)) * measChoi p p' (haar (Reg n q)) =
    measChoi p p' (haar (Reg n q)) * (A ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ))

theorem kron_one_mul_haarCE {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (V : UG (Reg n q)) :
    (parRep p p' (V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * haarCE p p' α X =
      haarCE p p' α X * (parRep p p' (V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) :=
  Rqc.inRepCommutant_groupTwirl (haar (Reg n q)) (parRepA p p' α) X V

theorem commHaar_parRep (V : UG (Reg n q)) : CommHaar (parRep p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) := by
  unfold CommHaar
  rw [measChoi_haar]
  exact kron_one_mul_haarCE _ V

/-- The partial trace over a register of dimension `|κ|` increases the squared norm by a factor of at most `|κ|`. -/
theorem hsN_le_of_partialTrace {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℂ} {B : Matrix (ι × κ) (ι × κ) ℂ}
    (h : ∀ x x', ∑ y, B (x, y) (x', y) = A x x') : hsN A ≤ Fintype.card κ * hsN B := by
  have h3 : ∀ i j, ‖A j i‖ ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ y, ‖B (j, y) (i, y)‖ ^ 2 := fun i j => by
    rw [← h j i]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have h4 : ∀ i j y, ‖B (j, y) (i, y)‖ ^ 2 ≤ ∑ y', ‖B (j, y') (i, y)‖ ^ 2 := fun i j y =>
    Finset.single_le_sum (f := fun y' => ‖B (j, y') (i, y)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ y)
  rw [hsN_eq_sum, hsN_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => h3 i j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => h4 i j y) (Nat.cast_nonneg _)

/-- **The Choi matrix of Haar is at least `1 / N` on the span of the `R(U)`.** -/
theorem hsN_le_card_mul_formAvg {A : Matrix (PReg n q p p') (PReg n q p p') ℂ} (hA : CommHaar A) :
    hsN A ≤ Fintype.card (PReg n q p p') * formAvg (haar (Reg n q)) (fun s => A s.1 s.2) := by
  set J := measChoi p p' (haar (Reg n q)) with hJ
  set K := A ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) with hK
  have hA' : K * J = J * K := hA
  -- the partial trace of `J (A ⊗ 1)` is `A`
  have h1 : ∀ x x', ∑ y, (J * K) (x, y) (x', y) = A x x' := by
    intro x x'
    have e : ∀ y, (J * K) (x, y) (x', y) = ∑ u, J (x, y) (u, y) * A u x' := by
      intro y
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single y (fun w _ hw => by rw [hK, kroneckerMap_apply, one_apply_ne hw, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hK, kroneckerMap_apply, one_apply_eq, mul_one]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hJ, sum_measChoi_haar]
    rw [← Matrix.mul_apply, Matrix.one_mul]
  have h2 := hsN_le_of_partialTrace h1
  -- the norm of `J (A ⊗ 1)` is the form at `A`
  have h4 : hsN (J * K) = formAvg (haar (Reg n q)) (fun s => A s.1 s.2) := by
    have e1 : (J * K)ᴴ * (J * K) = (Kᴴ * J * K) * J := by
      rw [conjTranspose_mul, (measChoi_isHermitian p p' (haar (Reg n q)) : Jᴴ = J), Matrix.mul_assoc _ K J, hA']
    rw [hsN, e1, re_trace_mul_measChoi]
    have e2 : ∀ V : UG (Reg n q), (star (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
        (Kᴴ * J * K) *ᵥ sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)).re =
          formAvg (haar (Reg n q)) (fun s => A s.1 s.2) := by
      intro V
      rw [← formAvg_haar_mul A V, ← kron_one_mulVec_sectorVec, ← re_form_measChoi, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    simp only [e2, integral_const, probReal_univ, one_smul]
  rw [h4] at h2
  exact h2

/-! ## Reduction to the span -/

theorem commHaar_add {A B : Matrix (PReg n q p p') (PReg n q p p') ℂ} (hA : CommHaar A) (hB : CommHaar B) :
    CommHaar (A + B) := by
  rw [CommHaar, add_kronecker, Matrix.add_mul, Matrix.mul_add, hA, hB]

theorem commHaar_smul (c : ℂ) {A : Matrix (PReg n q p p') (PReg n q p p') ℂ} (hA : CommHaar A) : CommHaar (c • A) := by
  rw [CommHaar, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, hA]

/-- The span of the vectors `R(U)`. -/
def sectorSpan (n q p p' : ℕ) : Submodule ℂ (EuclideanSpace ℂ (PReg n q p p' × PReg n q p p')) :=
  Submodule.span ℂ (Set.range fun V : UG (Reg n q) => WithLp.toLp 2 (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)))

/-- `A ⊗ 1` commutes with the Choi matrix of Haar for every `A` in the span of the `R(U)`. -/
theorem commHaar_of_mem_sectorSpan {a : EuclideanSpace ℂ (PReg n q p p' × PReg n q p p')} (ha : a ∈ sectorSpan n q p p') :
    CommHaar (Matrix.of fun x y => a (x, y)) := by
  rw [sectorSpan] at ha
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨V, rfl⟩ := hv
    exact commHaar_parRep V
  | zero =>
    change CommHaar (0 : Matrix (PReg n q p p') (PReg n q p p') ℂ)
    rw [CommHaar, zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  | add v w _ _ hv hw => exact commHaar_add hv hw
  | smul c v _ hv => exact commHaar_smul c hv

/-- The form of a vector orthogonal to the span vanishes. -/
theorem secForm_of_mem_orthogonal {b : EuclideanSpace ℂ (PReg n q p p' × PReg n q p p')} (hb : b ∈ (sectorSpan n q p p')ᗮ)
    (U : UG (Reg n q)) : secForm (fun s => b s) (U : Matrix (Reg n q) (Reg n q) ℂ) = 0 := by
  have h := (Submodule.mem_orthogonal' _ b).1 hb _ (Submodule.subset_span ⟨U, rfl⟩)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [← h, secForm, dotProduct]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- Every form is the form at a vector in the span of the `R(U)`. -/
theorem exists_span_form (z : PReg n q p p' × PReg n q p p' → ℂ) :
    ∃ A : Matrix (PReg n q p p') (PReg n q p p') ℂ, CommHaar A ∧
      ∀ ν : Measure (UG (Reg n q)), formAvg ν z = formAvg ν (fun s => A s.1 s.2) := by
  obtain ⟨a, ha, b, hb, hz⟩ := (sectorSpan n q p p').exists_add_mem_mem_orthogonal (WithLp.toLp 2 z)
  have hz' : ∀ s, z s = a s + b s := fun s => congrArg (fun v : EuclideanSpace ℂ _ => v s) hz
  have h1 : ∀ U : UG (Reg n q), secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) =
      secForm (fun s => a s) (U : Matrix (Reg n q) (Reg n q) ℂ) := fun U => by
    have e : secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) = secForm (fun s => a s) (U : Matrix (Reg n q) (Reg n q) ℂ) +
        secForm (fun s => b s) (U : Matrix (Reg n q) (Reg n q) ℂ) := by
      simp only [secForm, hz', star_add, add_mul, Finset.sum_add_distrib]
    rw [e, secForm_of_mem_orthogonal hb, add_zero]
  exact ⟨_, commHaar_of_mem_sectorSpan ha, fun ν => integral_congr_ae (.of_forall fun U => congrArg Complex.normSq (h1 U))⟩

/-- The quadratic form of a matrix is at most its Hilbert–Schmidt norm times the squared length. -/
theorem abs_re_form_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (a : ι → ℂ) :
    |(star a ⬝ᵥ M *ᵥ a).re| ≤ hsNorm M * ∑ i, ‖a i‖ ^ 2 := by
  have h := abs_re_trace_le M (vecMulVec a (star a))
  have e : hsN (vecMulVec a (star a)) = (∑ i, ‖a i‖ ^ 2) ^ 2 := by
    rw [hsN_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow, mul_comm]
  rw [hM, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h
  rwa [hsNorm, hsNorm, e, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity)] at h

/-! ## The criteria -/

/-- **Strong relative error from the Hilbert–Schmidt distance of the Choi matrices**, with the factor `q^(nk)`. -/
theorem isStrongRelativeDesign_of_hsN (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {k : ℕ}
    {η ε : ℝ} (hη : 0 ≤ η)
    (h : ∀ p p' : ℕ, p + p' ≤ k → hsN (measChoi p p' ν - measChoi p p' (haar (Reg n q))) ≤ η ^ 2)
    (hε : (q : ℝ) ^ (k * n) * η ≤ ε) : IsStrongRelativeDesign ν k ε := by
  refine isStrongRelativeDesign_of_measChoi fun p p' hp => ?_
  have hd : ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      |formAvg ν z - formAvg (haar (Reg n q)) z| ≤ ε * formAvg (haar (Reg n q)) z := by
    intro z
    obtain ⟨A, hA, hz⟩ := exists_span_form z
    rw [hz, hz]
    set f := formAvg (haar (Reg n q)) (fun s => A s.1 s.2) with hf
    have hf0 : 0 ≤ f := integral_nonneg fun U => Complex.normSq_nonneg _
    have h1 := abs_re_form_le _ ((measChoi_isHermitian p p' ν).sub (measChoi_isHermitian p p' (haar (Reg n q))))
      (fun s => A s.1 s.2)
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, re_form_measChoi, re_form_measChoi] at h1
    have h2 : ∑ s : PReg n q p p' × PReg n q p p', ‖A s.1 s.2‖ ^ 2 ≤ (q : ℝ) ^ (k * n) * f := by
      have e : ∑ s : PReg n q p p' × PReg n q p p', ‖A s.1 s.2‖ ^ 2 = hsN A := by
        rw [hsN_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
      rw [e]
      exact (hsN_le_card_mul_formAvg hA).trans (mul_le_mul_of_nonneg_right (card_preg_le hq hp) hf0)
    have h3 : hsNorm (measChoi p p' ν - measChoi p p' (haar (Reg n q))) ≤ η :=
      Real.sqrt_le_iff.2 ⟨hη, h p p' hp⟩
    calc _ ≤ _ := h1
      _ ≤ η * ((q : ℝ) ^ (k * n) * f) := mul_le_mul h3 h2 (Finset.sum_nonneg fun _ _ => by positivity) hη
      _ = (q : ℝ) ^ (k * n) * η * f := by ring
      _ ≤ ε * f := mul_le_mul_of_nonneg_right hε hf0
  have h1 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' ν)
    (measChoi_isHermitian p p' (haar (Reg n q))) 1 (1 - ε)
  have h2 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' (haar (Reg n q)))
    (measChoi_isHermitian p p' ν) (1 + ε) 1
  simp only [Complex.ofReal_one, one_smul, one_mul, re_form_measChoi] at h1 h2
  exact ⟨h1.2 fun z => by linarith only [(abs_le.1 (hd z)).1], h2.2 fun z => by linarith only [(abs_le.1 (hd z)).2]⟩

/-- **Strong relative error from a burn-in with weak relative error.** `ν` is the law of a product of two independent parts:
the first part has the law `ν₁`, a weak `k`-design with relative error `1`, and the second part contracts the distance of the
Choi matrix from the one of Haar by `δ`. Then the relative error of `ν` with the strong queries is at most
`q^(nk) √(2 k!) δ`. -/
theorem isStrongRelativeDesign_of_burnIn (hq : 1 ≤ q) {ν ν₁ : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {k : ℕ}
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hweak : IsRelativeDesign ν₁ k 1)
    (h : ∀ p p' : ℕ, p + p' ≤ k →
      hsN (measChoi p p' ν - measChoi p p' (haar (Reg n q))) ≤ δ ^ 2 * hsN (measChoi p p' ν₁))
    (hε : (q : ℝ) ^ (k * n) * (√(2 * k.factorial) * δ) ≤ ε) : IsStrongRelativeDesign ν k ε := by
  have := nonempty_reg (n := n) hq
  refine isStrongRelativeDesign_of_hsN hq (by positivity) (fun p p' hp => (h p p' hp).trans ?_) hε
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (hsN_measChoi_le_of_isRelativeDesign hweak hp) (sq_nonneg δ)

/-! ## The norm after the burn-in in terms of `relCount` -/

theorem relCount_one (k n : ℕ) :
    relCount k n 1 = k * min (Real.log (2 * k)) n + Real.log (2 * k) * Real.log n := by
  rw [relCount, div_one, Real.log_one, add_zero]

/-- `1 ≤ 6 log(q) relCount k n 1`. -/
theorem one_le_log_mul_relCount (hq : 2 ≤ q) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    1 ≤ 6 * (Real.log q * relCount k n 1) := by
  have hlog2 := Real.log_two_gt_d9
  have hL := log_two_le_log_two_mul hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / 3 ≤ min (Real.log (2 * k)) (n : ℝ) :=
    le_min (by linarith only [hlog2, hL]) (by linarith only [hn'])
  have h2 : min (Real.log (2 * k)) (n : ℝ) ≤ k * min (Real.log (2 * k)) (n : ℝ) :=
    le_mul_of_one_le_left (by linarith only [h1]) hk'
  have h3 : 0 ≤ Real.log (2 * k) * Real.log n :=
    mul_nonneg (by linarith only [hlog2, hL]) (Real.log_natCast_nonneg n)
  have h4 : 1 ≤ 3 * relCount k n 1 := by
    rw [relCount_one]
    linarith only [h1, h2, h3]
  have h5 := mul_le_mul_of_nonneg_right (half_le_log_q hq)
    (show 0 ≤ relCount k n 1 by linarith only [h4])
  linarith only [h4, h5]

/-- `k log (2k)` or `k n` is at most `2 relCount k n 1`. -/
theorem le_relCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    k * Real.log (2 * k) ≤ 2 * relCount k n 1 ∨ k * n ≤ 2 * relCount k n 1 := by
  have hL : 0 ≤ Real.log (2 * k) := (Real.log_nonneg one_le_two).trans (log_two_le_log_two_mul hk)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 ≤ Real.log (2 * k) * Real.log n := mul_nonneg hL (Real.log_natCast_nonneg n)
  rw [relCount_one]
  rcases le_total (Real.log (2 * k)) n with h | h
  · have h2 : 0 ≤ k * Real.log (2 * k) := mul_nonneg hk0 hL
    rw [min_eq_left h]
    exact .inl (by linarith only [h1, h2])
  · have h2 : (0 : ℝ) ≤ k * n := mul_nonneg hk0 (Nat.cast_nonneg n)
    rw [min_eq_right h]
    exact .inr (by linarith only [h1, h2])

/-- `4 k! ≤ exp (k log (2k))²`. -/
theorem four_mul_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    4 * (k.factorial : ℝ) ≤ Real.exp (k * Real.log (2 * k)) ^ 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h2 : (4 : ℝ) ≤ 4 ^ k := le_self_pow₀ (by norm_num) (by omega)
  have h3 : (4 : ℝ) * k ≤ (2 * k) ^ 2 := by nlinarith only [hk']
  rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hk']), ← pow_mul, mul_comm k 2, pow_mul]
  calc 4 * (k.factorial : ℝ) ≤ 4 ^ k * (k : ℝ) ^ k := mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)
    _ = (4 * k) ^ k := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 k

/-- The form at `R(V)` is at most `q^(2nk)` for every law. -/
theorem formAvg_sectorVec_le_pow (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {k : ℕ}
    (hp : p + p' ≤ k) (V : UG (Reg n q)) :
    formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤ ((q : ℝ) ^ (k * n)) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : ∀ U : UG (Reg n q), ‖((V : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * (U : Matrix (Reg n q) (Reg n q) ℂ)).trace‖ ^
      (2 * (p + p')) ≤ ((q : ℝ) ^ (k * n)) ^ 2 := by
    intro U
    have h2 := norm_trace_le_card (Reg n q) (V⁻¹ * U)
    have h3 : ‖((V : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * (U : Matrix (Reg n q) (Reg n q) ℂ)).trace‖ ≤ (q : ℝ) ^ n := by
      refine h2.trans_eq ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    calc _ ≤ ((q : ℝ) ^ n) ^ (2 * (p + p')) := pow_le_pow_left₀ (norm_nonneg _) h3 _
      _ ≤ ((q : ℝ) ^ n) ^ (2 * k) := pow_le_pow_right₀ hq1 (by omega)
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [formAvg_sectorVec]
  refine (integral_mono_of_nonneg (.of_forall fun U => by positivity) (integrable_const _) (.of_forall h1)).trans_eq ?_
  simp

/-- **The norm after the burn-in**: `tr J² ≤ exp (6 log(q) relCount k n 1)²`, if the forms at the `R(V)` are at most `4 k!`. -/
theorem hsN_measChoi_le_exp (hq : 2 ≤ q) {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {k : ℕ} (hk : 1 ≤ k)
    (hp : p + p' ≤ k)
    (h : ∀ V : UG (Reg n q), formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤ 4 * (k.factorial : ℝ)) :
    hsN (measChoi p p' ν) ≤ Real.exp (6 * (Real.log q * relCount k n 1)) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlq : 1 ≤ 3 * Real.log q := by linarith only [half_le_log_q hq]
  rw [show 6 * (Real.log q * relCount k n 1) = 3 * Real.log q * (2 * relCount k n 1) by ring]
  rcases le_relCount hk n with h1 | h1
  · refine (hsN_measChoi_le h).trans ((four_mul_factorial_le hk).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) 2))
    have h4 : 0 ≤ (k : ℝ) * Real.log (2 * k) :=
      mul_nonneg (Nat.cast_nonneg _) ((Real.log_nonneg one_le_two).trans (log_two_le_log_two_mul hk))
    exact h1.trans (le_mul_of_one_le_left (h4.trans h1) hlq)
  · refine (hsN_measChoi_le fun V => formAvg_sectorVec_le_pow hq1 hp V).trans
      (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h4 : (0 : ℝ) ≤ k * n := by positivity
    have e : (q : ℝ) ^ (k * n) = Real.exp (((k * n : ℕ) : ℝ) * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    rw [e, Nat.cast_mul, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul (by linarith only [hlq]) h1 h4 (by linarith only [hlq]))

/-- **The count**: a burn-in, and then a part that contracts by `exp (−D)` with
`D ≥ n k log q + log (1/ε) + 6 log(q) relCount k n 1`. -/
theorem isStrongRelativeDesign_of_burnIn_count (hq : 2 ≤ q) {ν ν₁ : Measure (UG (Reg n q))} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν₁] {k : ℕ} (hk : 1 ≤ k) {D ε : ℝ} (hε : 0 < ε)
    (hburn : ∀ p p' : ℕ, p + p' ≤ k → ∀ V : UG (Reg n q),
      formAvg ν₁ (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤ 4 * (k.factorial : ℝ))
    (h : ∀ p p' : ℕ, p + p' ≤ k →
      hsN (measChoi p p' ν - measChoi p p' (haar (Reg n q))) ≤ Real.exp (-D) ^ 2 * hsN (measChoi p p' ν₁))
    (hD : n * k * Real.log q + Real.log (1 / ε) + 6 * (Real.log q * relCount k n 1) ≤ D) : IsStrongRelativeDesign ν k ε := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine isStrongRelativeDesign_of_hsN (by omega) (η := Real.exp (-D) * Real.exp (6 * (Real.log q * relCount k n 1))) (by positivity)
    (fun p p' hp => (h p p' hp).trans ?_) ?_
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hsN_measChoi_le_exp hq hk hp (hburn p p' hp)) (sq_nonneg _)
  · have e : (q : ℝ) ^ (k * n) = Real.exp (((k * n : ℕ) : ℝ) * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    rw [e, ← Real.exp_add, ← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hε).le
    rw [one_div, Real.log_inv] at hD
    push_cast
    linarith only [hD]

end StrongKDesign

end
