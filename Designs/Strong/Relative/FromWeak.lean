import Designs.Strong.Relative.BurnIn
import Results.Strong.Relative

/-!
# Weak relative error implies strong relative error

For every ensemble of unitaries on `n` sites of dimension `q`, a weak `k`-design with relative error `δ` is a strong `k`-design
with relative error `q^(2nk) δ`. No property of the circuit is used.

## Proof

Let `J` and `J₀` be the Choi matrices of the ensemble and of Haar in the sector `(p, p')`, with `p + p' ≤ k`.

* `‖J - J₀‖²` is the average over `V`, first with the law of the ensemble and then with Haar, of the quadratic form of `J - J₀`
  at `R(V) = V^{⊗p} ⊗ V̄^{⊗p'}` (`hsN_measChoi_sub_haar`). This form depends on `p + p'` only, because it is the difference of the
  averages of `|tr (V† U)|^(2 (p + p'))`. So the norm is the same as in the sector `(p + p', 0)`.
* There the weak design property gives `(1 - δ) J₀ ≤ J ≤ (1 + δ) J₀`, and therefore `‖J - J₀‖ ≤ δ ‖J₀‖`
  (`hsN_sub_le_of_sandwich`). Moreover `‖J₀‖ ≤ q^(nk)`.
* A Hilbert–Schmidt distance `δ q^(nk)` in all sectors gives strong relative error `q^(nk) · δ q^(nk)`
  (`isStrongRelativeDesign_of_hsN`).

## Main results

* **`isStrongRelativeDesign_of_isRelativeDesign`**, and `weakToStrongRelative : WeakToStrongRelative`;
* `isStrongRelativeDesign_of_div_pow`: weak relative error `ε / q^(2nk)` gives strong relative error `ε`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign)

/-! ## Matrices between two multiples of `J₀` -/

theorem hsN_ofReal_smul {ι : Type*} [Fintype ι] (c : ℝ) (X : Matrix ι ι ℂ) : hsN ((c : ℂ) • X) = c ^ 2 * hsN X := by
  rw [hsN_eq_sum, hsN_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `‖P - Q‖ ≤ ‖P + Q‖` for positive semidefinite matrices, because `tr (P Q) ≥ 0`. -/
theorem hsN_sub_le_hsN_add {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : hsN (P - Q) ≤ hsN (P + Q) := by
  have h : 0 ≤ (Pᴴ * Q).trace.re := by
    rw [hP.1.eq]
    exact Rqc.re_trace_mul_nonneg hP hQ
  have h1 := hsN_add P Q
  have h2 := hsN_add P (-Q)
  rw [hsN_neg, Matrix.mul_neg, trace_neg, Complex.neg_re, ← sub_eq_add_neg] at h2
  linarith only [h, h1, h2]

/-- If `(1 - δ) J₀ ≤ J ≤ (1 + δ) J₀`, then `‖J - J₀‖² ≤ δ² ‖J₀‖²`. -/
theorem hsN_sub_le_of_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] {J J₀ : Matrix ι ι ℂ} {δ : ℝ}
    (h1 : (J - ((1 - δ : ℝ) : ℂ) • J₀).PosSemidef) (h2 : (((1 + δ : ℝ) : ℂ) • J₀ - J).PosSemidef) :
    hsN (J - J₀) ≤ δ ^ 2 * hsN J₀ := by
  have h := hsN_sub_le_hsN_add h2 h1
  have e1 : ((1 + δ : ℝ) : ℂ) • J₀ - J - (J - ((1 - δ : ℝ) : ℂ) • J₀) = ((-2 : ℝ) : ℂ) • (J - J₀) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have e2 : ((1 + δ : ℝ) : ℂ) • J₀ - J + (J - ((1 - δ : ℝ) : ℂ) • J₀) = ((2 * δ : ℝ) : ℂ) • J₀ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [e1, e2, hsN_ofReal_smul, hsN_ofReal_smul] at h
  have e3 : (-2 : ℝ) ^ 2 * hsN (J - J₀) = 4 * hsN (J - J₀) := by ring
  have e4 : (2 * δ) ^ 2 * hsN J₀ = 4 * (δ ^ 2 * hsN J₀) := by ring
  rw [e3, e4] at h
  exact le_of_mul_le_mul_left h (by norm_num)

/-! ## The distance from Haar depends on the number of queries only -/

variable {n q : ℕ}

/-- `‖J - J₀‖²` in terms of the forms at the `R(V)`. -/
theorem hsN_measChoi_sub_haar (p p' : ℕ) (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] :
    hsN (measChoi p p' ν - measChoi p p' (haar (Reg n q))) =
      (∫ V : UG (Reg n q), (formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) -
          formAvg (haar (Reg n q)) (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ))) ∂ν) -
        ∫ V : UG (Reg n q), (formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) -
          formAvg (haar (Reg n q)) (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ))) ∂(haar (Reg n q)) := by
  have hH := (measChoi_isHermitian p p' ν).sub (measChoi_isHermitian p p' (haar (Reg n q)))
  have hf : ∀ V : UG (Reg n q), (star (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
      (measChoi p p' ν - measChoi p p' (haar (Reg n q))) *ᵥ
        sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)).re =
      formAvg ν (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) -
        formAvg (haar (Reg n q)) (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) := fun V => by
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, re_form_measChoi, re_form_measChoi]
  rw [hsN, hH.eq, Matrix.mul_sub, trace_sub, Complex.sub_re, re_trace_mul_measChoi, re_trace_mul_measChoi]
  simp only [hf]

/-- `‖J - J₀‖²` in the sector `(p, p')` is the one in the sector `(p + p', 0)`. -/
theorem hsN_measChoi_sub_haar_sector (p p' : ℕ) (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] :
    hsN (measChoi p p' ν - measChoi p p' (haar (Reg n q))) =
      hsN (measChoi (p + p') 0 ν - measChoi (p + p') 0 (haar (Reg n q))) := by
  rw [hsN_measChoi_sub_haar p p' ν, hsN_measChoi_sub_haar (p + p') 0 ν]
  simp only [formAvg_sectorVec, add_zero]

/-! ## The conversion -/

/-- **Weak relative error `δ` implies strong relative error `q^(2nk) δ`**, for every ensemble. -/
theorem isStrongRelativeDesign_of_isRelativeDesign (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : IsRelativeDesign ν k δ) : IsStrongRelativeDesign ν k ((q : ℝ) ^ (2 * n * k) * δ) := by
  have := nonempty_reg (n := n) hq
  have := h.1
  refine isStrongRelativeDesign_of_hsN hq (η := δ * (q : ℝ) ^ (k * n)) (mul_nonneg hδ (by positivity))
    (fun p p' hp => ?_) (le_of_eq (by ring))
  have hb := formAvg_bounds_of_isRelativeDesign h hp
  have h1 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian (p + p') 0 ν)
    (measChoi_isHermitian (p + p') 0 (haar (Reg n q))) 1 (1 - δ)
  have h2 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian (p + p') 0 (haar (Reg n q)))
    (measChoi_isHermitian (p + p') 0 ν) (1 + δ) 1
  simp only [Complex.ofReal_one, one_smul, one_mul, re_form_measChoi] at h1 h2
  have h3 : hsN (measChoi (p + p') 0 (haar (Reg n q))) ≤ ((q : ℝ) ^ (k * n)) ^ 2 :=
    hsN_measChoi_le fun V => formAvg_sectorVec_le_pow hq (show p + p' + 0 ≤ k from hp) V
  rw [hsN_measChoi_sub_haar_sector p p' ν, mul_pow]
  exact (hsN_sub_le_of_sandwich (h1.2 fun z => (hb z).1) (h2.2 fun z => (hb z).2)).trans
    (mul_le_mul_of_nonneg_left h3 (sq_nonneg δ))

/-- **Weak relative error implies strong relative error**: the proof of `WeakToStrongRelative`. -/
theorem weakToStrongRelative : WeakToStrongRelative := by
  intro n q k ν δ hq hδ h
  exact isStrongRelativeDesign_of_isRelativeDesign hq hδ h

/-- Weak relative error `ε / q^(2nk)` implies strong relative error `ε`. -/
theorem isStrongRelativeDesign_of_div_pow (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsRelativeDesign ν k (ε / (q : ℝ) ^ (2 * n * k))) : IsStrongRelativeDesign ν k ε := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hQ : 0 < (q : ℝ) ^ (2 * n * k) := pow_pos hq0 _
  have h1 := isStrongRelativeDesign_of_isRelativeDesign hq (div_nonneg hε hQ.le) h
  rwa [← mul_div_assoc, mul_div_cancel_left₀ _ hQ.ne'] at h1

end StrongKDesign

end
