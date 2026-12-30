import Mathlib.LinearAlgebra.Complex.Module
import RqcLean.Haar.Weingarten.SiteMoment

/-!
# Negative moments of a random gate for every local dimension `q ≥ 3`

`RqcLean/Haar/Weingarten/SiteMoment.lean` has the setting: `M = g† ω g` for a Haar random gate `g` on two sites of
dimension `q`, and `u`, `w` are the squared norms of the parts of `M` on the first and on the second site.

* **`integral_site_ibp`**: `E [φ(u) (1 - w - q² u) + φ'(u) κ] = 0` for `κ = ‖[Z, M]‖²` and every differentiable `φ`.
* `integral_siteU`: `E u = 1 / (q² + 1)`.
* `integral_one_sub_siteW_mul_le`: `E (1 - w) (u + ε)^(-1/2) ≤ 3q/2`, from `φ(x) = (x + ε)^(-1/2)`.
* `integral_inv_one_sub_siteU_le`: `E 1 / (1 - u + ε) ≤ 25/22`, from `φ(x) = 1 / (1 - x + ε)`. The same holds for `w`,
  because the two sites can be exchanged.
* `lintegral_siteU_rpow_le`: `E u^(-1/4) ≤ √(75 q / 44)`, by the Cauchy–Schwarz inequality.
* **`siteMoments_of_three_le`**: `SiteMoments E lam (√(75 q / 44))` with `lam = 1936 / (5625 q²)`, for `q ≥ 3`, and
  `lt_siteMomentConst`: `q^(-3) < lam`.
-/

open MeasureTheory Matrix Rqc.Poincare Filter
open scoped ENNReal Kronecker Topology ComplexStarModule

noncomputable section

namespace Rqc.Weingarten

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

/-! ## The rotated operator -/

/-- `g† ω g` -/
def rot (ω : Matrix (δ × δ) (δ × δ) ℂ) (g : UGι (δ × δ)) : Matrix (δ × δ) (δ × δ) ℂ :=
  (g : Matrix (δ × δ) (δ × δ) ℂ)ᴴ * ω * (g : Matrix (δ × δ) (δ × δ) ℂ)

/-- the assumptions on `ω`: Hermitian, traceless, normalised -/
structure IsUnitTraceless (ω : Matrix (δ × δ) (δ × δ) ℂ) : Prop where
  isHermitian : ω.IsHermitian
  trace_eq_zero : ω.trace = 0
  trace_sq : (ω * ω).trace = 1

theorem IsUnitTraceless.rot {ω : Matrix (δ × δ) (δ × δ) ℂ} (hω : IsUnitTraceless ω) (g : UGι (δ × δ)) :
    IsUnitTraceless (rot ω g) where
  isHermitian := by
    rw [Matrix.IsHermitian, Weingarten.rot, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hω.isHermitian.eq, Matrix.mul_assoc]
  trace_eq_zero := by
    rw [Weingarten.rot, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup g.2,
      Matrix.one_mul, hω.trace_eq_zero]
  trace_sq := by
    have h : Weingarten.rot ω g * Weingarten.rot ω g =
        (g : Matrix (δ × δ) (δ × δ) ℂ)ᴴ * (ω * ω) * (g : Matrix (δ × δ) (δ × δ) ℂ) := by
      calc _ = (g : Matrix (δ × δ) (δ × δ) ℂ)ᴴ * ω *
            ((g : Matrix (δ × δ) (δ × δ) ℂ) * (g : Matrix (δ × δ) (δ × δ) ℂ)ᴴ) * ω *
              (g : Matrix (δ × δ) (δ × δ) ℂ) := by simp only [Weingarten.rot, Matrix.mul_assoc]
        _ = _ := by
            rw [mul_conjTranspose_self_of_mem_unitaryGroup g.2, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup g.2, Matrix.one_mul,
      hω.trace_sq]

theorem continuous_rot (ω : Matrix (δ × δ) (δ × δ) ℂ) : Continuous (rot ω) := by
  have h : Continuous fun g : UGι (δ × δ) => (g : Matrix (δ × δ) (δ × δ) ℂ) := continuous_subtype_val
  exact (h.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h

omit [DecidableEq δ] in
theorem continuous_siteU : Continuous (siteU (δ := δ)) := by
  have h : Continuous (ptrR (δ := δ)) := ptrR.continuous_of_finiteDimensional
  exact (Complex.continuous_re.comp (h.matrix_mul h).matrix_trace).div_const _

omit [DecidableEq δ] in
theorem continuous_siteW : Continuous (siteW (δ := δ)) := by
  have h : Continuous (ptrL (δ := δ)) := ptrL.continuous_of_finiteDimensional
  exact (Complex.continuous_re.comp (h.matrix_mul h).matrix_trace).div_const _

theorem continuous_siteComm : Continuous (siteComm (δ := δ)) := by
  have h : Continuous (siteProj (δ := δ)) := siteProj.continuous_of_finiteDimensional
  exact ((h.matrix_mul continuous_id).sub (continuous_id.matrix_mul h)).const_smul Complex.I

theorem continuous_dSiteComm_gen (H : Matrix (δ × δ) (δ × δ) ℂ) : Continuous fun M => dSiteComm M (gen M H) := by
  have h : Continuous (siteProj (δ := δ)) := siteProj.continuous_of_finiteDimensional
  have hg : Continuous fun M => gen M H :=
    ((continuous_id.matrix_mul continuous_const).sub (continuous_const.matrix_mul continuous_id)).const_smul Complex.I
  exact ((((h.comp hg).matrix_mul continuous_id).add (h.matrix_mul hg)).sub
    ((hg.matrix_mul h).add (continuous_id.matrix_mul (h.comp hg)))).const_smul Complex.I

/-! ## Integration by parts -/

/-- the derivative of `φ(u) (i[Z, M])_{ab}` in the direction `H` -/
def ibpTerm (φ φ' : ℝ → ℝ) (a b : δ × δ) (M H : Matrix (δ × δ) (δ × δ) ℂ) : ℂ :=
  ((2 * φ' (siteU M) : ℝ) : ℂ) * (H * siteComm M).trace * siteComm M a b +
    ((φ (siteU M) : ℝ) : ℂ) * dSiteComm M (gen M H) a b

theorem ibpTerm_add_smul (φ φ' : ℝ → ℝ) (a b : δ × δ) (M H₁ H₂ : Matrix (δ × δ) (δ × δ) ℂ) (c : ℂ) :
    ibpTerm φ φ' a b M (H₁ + c • H₂) = ibpTerm φ φ' a b M H₁ + c * ibpTerm φ φ' a b M H₂ := by
  have h1 : gen M (H₁ + c • H₂) = gen M H₁ + c • gen M H₂ := by
    simp only [gen, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    module
  have h2 : ∀ D₁ D₂, dSiteComm M (D₁ + c • D₂) = dSiteComm M D₁ + c • dSiteComm M D₂ := fun D₁ D₂ => by
    simp only [dSiteComm, map_add, map_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    module
  rw [ibpTerm, ibpTerm, ibpTerm, h1, h2, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

section Hypotheses

variable [Nonempty δ] {ω : Matrix (δ × δ) (δ × δ) ℂ} {φ φ' : ℝ → ℝ}

theorem siteU_mem_Icc {M : Matrix (δ × δ) (δ × δ) ℂ} (hM : IsUnitTraceless M) : siteU M ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨siteU_nonneg hM.isHermitian, siteU_le_one hM.isHermitian hM.trace_sq⟩

theorem continuous_comp_siteU (hω : IsUnitTraceless ω) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Continuous fun g => f (siteU (rot ω g)) :=
  hf.comp_continuous (continuous_siteU.comp (continuous_rot ω)) fun g => siteU_mem_Icc (hω.rot g)

theorem continuous_ibpTerm (hω : IsUnitTraceless ω) (hφ : ContinuousOn φ (Set.Icc 0 1))
    (hφ' : ContinuousOn φ' (Set.Icc 0 1)) (a b : δ × δ) (H : Matrix (δ × δ) (δ × δ) ℂ) :
    Continuous fun g => ibpTerm φ φ' a b (rot ω g) H := by
  have h1 := continuous_comp_siteU hω hφ
  have h2 := continuous_comp_siteU hω hφ'
  have h3 := continuous_siteComm.comp (continuous_rot ω)
  have h4 := (continuous_dSiteComm_gen H).comp (continuous_rot ω)
  exact (((Complex.continuous_ofReal.comp (continuous_const.mul h2)).mul
    (continuous_const.matrix_mul h3).matrix_trace).mul (h3.matrix_elem a b)).add
      ((Complex.continuous_ofReal.comp h1).mul (h4.matrix_elem a b))

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_ibp (hω : IsUnitTraceless ω) (hφ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (a b : δ × δ) {K : Matrix (δ × δ) (δ × δ) ℂ} (hK : K.IsHermitian) (g : UGι (δ × δ)) :
    HasDerivAt (fun θ : ℝ => ((φ (siteU (rot ω (pathUG g hK θ))) : ℝ) : ℂ) * siteComm (rot ω (pathUG g hK θ)) a b)
      (ibpTerm φ φ' a b (rot ω g) K) 0 := by
  set M := rot ω g with hM
  set X : ℝ → Matrix (δ × δ) (δ × δ) ℂ := fun θ => (pathU 1 K θ)ᴴ * M * pathU 1 K θ with hXdef
  have hX : HasDerivAt X (gen M K) 0 := hasDerivAt_conj_path hK M
  have h0 : X 0 = M := by simp [hXdef, pathU_zero]
  have hr : ∀ θ, rot ω (pathUG g hK θ) = X θ := fun θ => by
    rw [rot, coe_pathUG, hXdef]
    simp only [pathU, Matrix.one_mul, conjTranspose_mul, hM, rot, Matrix.mul_assoc]
  simp only [hr]
  have h1 : HasDerivAt φ (φ' (siteU M)) (siteU (X 0)) := by
    rw [h0]
    exact hφ _ (siteU_mem_Icc (hω.rot g))
  have h2 : HasDerivAt (fun θ => φ (siteU (X θ))) (φ' (siteU M) * (2 * (siteProj M * gen M K).trace.re)) 0 :=
    HasDerivAt.comp (0 : ℝ) h1 (hasDerivAt_siteU hX h0)
  refine (h2.ofReal_comp.mul (hasDerivAt_siteComm hX h0 a b)).congr_deriv ?_
  rw [h0, ibpTerm, trace_siteProj_mul_gen,
    ← site_ofReal_re_trace_mul hK (isHermitian_siteComm (hω.rot g).isHermitian)]
  push_cast
  simp only [Complex.ofReal_re]
  ring

/-- integration by parts for one matrix element and one direction -/
theorem integral_ibpTerm (hω : IsUnitTraceless ω) (hφ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hφ' : ContinuousOn φ' (Set.Icc 0 1)) (a b : δ × δ) (H : Matrix (δ × δ) (δ × δ) ℂ) :
    ∫ g, ibpTerm φ φ' a b (rot ω g) H ∂haarι (δ × δ) = 0 := by
  have hφc : ContinuousOn φ (Set.Icc 0 1) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hherm : ∀ K : Matrix (δ × δ) (δ × δ) ℂ, K.IsHermitian →
      ∫ g, ibpTerm φ φ' a b (rot ω g) K ∂haarι (δ × δ) = 0 := fun K hK =>
    integral_deriv_path_eq_zero hK
      (F := fun g => ((φ (siteU (rot ω g)) : ℝ) : ℂ) * siteComm (rot ω g) a b)
      ((Complex.continuous_ofReal.comp (continuous_comp_siteU hω hφc)).mul
        ((continuous_siteComm.comp (continuous_rot ω)).matrix_elem a b))
      (continuous_ibpTerm hω hφc hφ' a b K) (hasDerivAt_ibp hω hφ a b hK)
  have hint : ∀ K, Integrable (fun g => ibpTerm φ φ' a b (rot ω g) K) (haarι (δ × δ)) := fun K =>
    integrable_of_continuous _ (continuous_ibpTerm hω hφc hφ' a b K)
  rw [← realPart_add_I_smul_imaginaryPart H]
  simp only [ibpTerm_add_smul]
  rw [integral_add (hint _) ((hint _).const_mul _), integral_const_mul, hherm _ (selfAdjoint.mem_iff.1 (ℜ H).2),
    hherm _ (selfAdjoint.mem_iff.1 (ℑ H).2), mul_zero, add_zero]

/-- **Integration by parts for the part on one site.** `E [φ(u) (1 - w - q² u) + φ'(u) κ] = 0`. -/
theorem integral_site_ibp (hω : IsUnitTraceless ω) (hφ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hφ' : ContinuousOn φ' (Set.Icc 0 1)) :
    ∫ g, (φ (siteU (rot ω g)) * (1 - siteW (rot ω g) - (Fintype.card δ : ℝ) ^ 2 * siteU (rot ω g)) +
      φ' (siteU (rot ω g)) * hsRe (siteComm (rot ω g)) (siteComm (rot ω g))) ∂haarι (δ × δ) = 0 := by
  have hφc : ContinuousOn φ (Set.Icc 0 1) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hint : ∀ a b K, Integrable (fun g => ibpTerm φ φ' a b (rot ω g) K) (haarι (δ × δ)) := fun a b K =>
    integrable_of_continuous _ (continuous_ibpTerm hω hφc hφ' a b K)
  have h1 : ∫ g, ∑ a, ∑ b, ibpTerm φ φ' a b (rot ω g) (Matrix.single a b 1) ∂haarι (δ × δ) = 0 := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint a b _]
    exact Finset.sum_eq_zero fun b _ => integral_ibpTerm hω hφ hφ' a b _
  have h2 : ∀ g, ∑ a, ∑ b, ibpTerm φ φ' a b (rot ω g) (Matrix.single a b 1) =
      ((2 * (φ (siteU (rot ω g)) * (1 - siteW (rot ω g) - (Fintype.card δ : ℝ) ^ 2 * siteU (rot ω g)) +
        φ' (siteU (rot ω g)) * hsRe (siteComm (rot ω g)) (siteComm (rot ω g))) : ℝ) : ℂ) := by
    intro g
    have hM := hω.rot g
    set M := rot ω g
    have hW := isHermitian_siteComm hM.isHermitian
    have h3 : (siteComm M * siteComm M).trace = ((hsRe (siteComm M) (siteComm M) : ℝ) : ℂ) := by
      rw [hsRe, hW.eq, site_ofReal_re_trace_mul hW hW]
    simp only [ibpTerm, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [sum_trace_single_mul, h3, sum_dSiteComm hM.isHermitian hM.trace_eq_zero hM.trace_sq]
    push_cast
    ring
  simp only [h2] at h1
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero, integral_const_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-! ## Exchange of the two sites -/

/-- the exchange of the two sites as a unitary matrix -/
def siteSwap : UGι (δ × δ) :=
  ⟨Matrix.of fun i j => if i = j.swap then 1 else 0, by
    rw [mem_unitaryGroup_iff_mul_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]
    · intro k _ hk
      have h : i ≠ k.swap := fun h => hk (by rw [h, Prod.swap_swap])
      simp [h]
    · simp⟩

omit [Nonempty δ] in
theorem conj_siteSwap_apply (M : Matrix (δ × δ) (δ × δ) ℂ) (i j : δ × δ) :
    (((siteSwap : UGι (δ × δ)) : Matrix (δ × δ) (δ × δ) ℂ)ᴴ * M *
      ((siteSwap : UGι (δ × δ)) : Matrix (δ × δ) (δ × δ) ℂ)) i j = M i.swap j.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.swap]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
    · simp [siteSwap]
    · intro k _ hk
      simp [siteSwap, hk]
    · simp
  · intro k _ hk
    simp [siteSwap, hk]
  · simp

omit [Nonempty δ] in
theorem siteU_rot_mul_siteSwap (ω : Matrix (δ × δ) (δ × δ) ℂ) (g : UGι (δ × δ)) :
    siteU (rot ω (g * siteSwap)) = siteW (rot ω g) := by
  have h1 : rot ω (g * siteSwap) =
      ((siteSwap : UGι (δ × δ)) : Matrix (δ × δ) (δ × δ) ℂ)ᴴ * rot ω g *
        ((siteSwap : UGι (δ × δ)) : Matrix (δ × δ) (δ × δ) ℂ) := by
    simp only [rot, UnitaryGroup.mul_val, conjTranspose_mul, Matrix.mul_assoc]
  have h2 : ptrR (rot ω (g * siteSwap)) = ptrL (rot ω g) := by
    rw [h1]
    ext i j
    change ptraceRight _ i j = ptraceLeft _ i j
    simp only [ptraceRight_apply, ptraceLeft_apply, conj_siteSwap_apply, Prod.swap_prod_mk]
  rw [siteU, siteW, h2]

omit [Nonempty δ] in
/-- `w` has the same distribution as `u`. -/
theorem integral_comp_siteW (ω : Matrix (δ × δ) (δ × δ) ℂ) (f : ℝ → ℝ) :
    ∫ g, f (siteW (rot ω g)) ∂haarι (δ × δ) = ∫ g, f (siteU (rot ω g)) ∂haarι (δ × δ) := by
  rw [← integral_mul_right_eq_self (μ := haarι (δ × δ)) (fun g => f (siteU (rot ω g))) siteSwap]
  simp only [siteU_rot_mul_siteSwap]

/-! ## The two applications -/

omit [Nonempty δ] in
theorem integrable_siteU (ω : Matrix (δ × δ) (δ × δ) ℂ) :
    Integrable (fun g => siteU (rot ω g)) (haarι (δ × δ)) :=
  integrable_of_continuous _ (continuous_siteU.comp (continuous_rot ω))

/-- `E u = 1 / (q² + 1)` -/
theorem integral_siteU (hω : IsUnitTraceless ω) :
    ((Fintype.card δ : ℝ) ^ 2 + 1) * ∫ g, siteU (rot ω g) ∂haarι (δ × δ) = 1 := by
  have h := integral_site_ibp (φ := fun _ => 1) (φ' := fun _ => 0) hω (fun x _ => hasDerivAt_const x 1)
    continuousOn_const
  have hw : Integrable (fun g => siteW (rot ω g)) (haarι (δ × δ)) :=
    integrable_of_continuous _ (continuous_siteW.comp (continuous_rot ω))
  have hi1 : Integrable (fun g => 1 - siteW (rot ω g)) (haarι (δ × δ)) := (integrable_const _).sub hw
  have hi2 : Integrable (fun g => (Fintype.card δ : ℝ) ^ 2 * siteU (rot ω g)) (haarι (δ × δ)) :=
    (integrable_siteU ω).const_mul _
  have hsw : ∫ g, siteW (rot ω g) ∂haarι (δ × δ) = ∫ g, siteU (rot ω g) ∂haarι (δ × δ) :=
    integral_comp_siteW ω fun x => x
  simp only [one_mul, zero_mul, add_zero] at h
  rw [integral_sub hi1 hi2, integral_sub (integrable_const _) hw, integral_const_mul, hsw, integral_const,
    probReal_univ, one_smul] at h
  linarith only [h]

/-- **First application**, with `φ(x) = (x + ε)^(-1/2)`. -/
theorem integral_one_sub_siteW_mul_le (hω : IsUnitTraceless ω) (hq : 3 ≤ Fintype.card δ) {ε : ℝ} (hε : 0 < ε) :
    ∫ g, (1 - siteW (rot ω g)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ) ∂haarι (δ × δ) ≤ 3 * Fintype.card δ / 2 := by
  set q : ℝ := ((Fintype.card δ : ℕ) : ℝ) with hqdef
  have hq3 : (3 : ℝ) ≤ q := by
    rw [hqdef]
    exact_mod_cast hq
  have hq0 : 0 < q := by linarith only [hq3]
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < x + ε := fun x hx => add_pos_of_nonneg_of_pos hx.1 hε
  have hφ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun x => (x + ε) ^ (-(1 / 2) : ℝ))
      (1 * (-(1 / 2)) * (x + ε) ^ (-(1 / 2) - 1 : ℝ)) x := fun x hx =>
    ((hasDerivAt_id x).add_const ε).rpow_const (Or.inl (hpos x hx).ne')
  have hc1 : ContinuousOn (fun x : ℝ => (x + ε) ^ (-(1 / 2) : ℝ)) (Set.Icc 0 1) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun x : ℝ => 1 * (-(1 / 2)) * (x + ε) ^ (-(1 / 2) - 1 : ℝ)) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_id.add continuousOn_const).rpow_const fun x hx => Or.inl (hpos x hx).ne')
  have hibp := integral_site_ibp hω hφ hc2
  rw [← hqdef] at hibp
  have hU := continuous_siteU.comp (continuous_rot ω)
  have hW := continuous_siteW.comp (continuous_rot ω)
  have hC := continuous_siteComm.comp (continuous_rot ω)
  have hy := continuous_comp_siteU hω hc1
  have hκ : Continuous fun g => hsRe (siteComm (rot ω g)) (siteComm (rot ω g)) :=
    Complex.continuous_re.comp (hC.matrix_conjTranspose.matrix_mul hC).matrix_trace
  -- the pointwise inequality
  have hpt : ∀ g, (1 - 1 / q) * ((1 - siteW (rot ω g)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ)) ≤
      ((siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ) * (1 - siteW (rot ω g) - q ^ 2 * siteU (rot ω g)) +
        1 * (-(1 / 2)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) - 1 : ℝ) *
          hsRe (siteComm (rot ω g)) (siteComm (rot ω g))) +
        (q ^ 3 / 2 * siteU (rot ω g) + q / 2) := by
    intro g
    have hM := hω.rot g
    have hu := siteU_nonneg hM.isHermitian
    have hw := siteW_le_one hM.isHermitian hM.trace_sq
    have hk := siteKappa_le hM.isHermitian hM.trace_sq
    rw [← hqdef] at hk
    set u := siteU (rot ω g)
    set w := siteW (rot ω g)
    set κ := hsRe (siteComm (rot ω g)) (siteComm (rot ω g))
    have hue : 0 < u + ε := by linarith only [hu, hε]
    set y := (u + ε) ^ (-(1 / 2) : ℝ) with hydef
    have hy0 : 0 < y := Real.rpow_pos_of_pos hue _
    have hyy : y * y * (u + ε) = 1 := by
      rw [hydef, ← Real.rpow_add hue]
      nth_rewrite 2 [← Real.rpow_one (u + ε)]
      rw [← Real.rpow_add hue]
      norm_num
    rw [Real.rpow_sub_one hue.ne', ← hydef]
    -- the term with the commutator
    have h1 : y / (u + ε) * κ ≤ 2 / q * ((1 - w) * y) := by
      have h2 : y / (u + ε) * κ ≤ y / (u + ε) * (2 / q * (u + ε) * (1 - w)) := by
        refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hw])
        exact mul_le_mul_of_nonneg_left (by linarith only [hε]) (by positivity)
      refine h2.trans_eq ?_
      field_simp
    -- the term with `u`
    have h3 : u * y ≤ (q * u + 1 / q) / 2 := by
      have h4 : (u * y) ^ 2 ≤ u := by
        have h5 : u * (y * y) ≤ 1 := by nlinarith only [hyy, mul_pos hy0 hy0, hε]
        nlinarith only [h5, hu]
      have h6 : 0 ≤ (q * (u * y) - 1) ^ 2 / q := by positivity
      have h7 : (q * (u * y) - 1) ^ 2 / q = q * (u * y) ^ 2 - 2 * (u * y) + 1 / q := by
        field_simp
        ring
      rw [h7] at h6
      nlinarith only [h6, mul_le_mul_of_nonneg_left h4 hq0.le]
    have h8 : q ^ 2 * (u * y) ≤ q ^ 3 / 2 * u + q / 2 := by
      refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg q)).trans_eq ?_
      field_simp
    have h9 : 2 / q * ((1 - w) * y) = 2 * (1 / q * ((1 - w) * y)) := by ring
    rw [h9] at h1
    linarith only [h1, h8]
  have hi1 : Integrable (fun g => (1 - siteW (rot ω g)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ)) (haarι (δ × δ)) :=
    integrable_of_continuous _ ((continuous_const.sub hW).mul hy)
  have hi2 : Integrable (fun g => (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ) *
      (1 - siteW (rot ω g) - q ^ 2 * siteU (rot ω g)) + 1 * (-(1 / 2)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) - 1 : ℝ) *
        hsRe (siteComm (rot ω g)) (siteComm (rot ω g))) (haarι (δ × δ)) :=
    integrable_of_continuous _ ((hy.mul ((continuous_const.sub hW).sub (continuous_const.mul hU))).add
      ((continuous_comp_siteU hω hc2).mul hκ))
  have hi4 : Integrable (fun g => q ^ 3 / 2 * siteU (rot ω g)) (haarι (δ × δ)) := (integrable_siteU ω).const_mul _
  have hi3 : Integrable (fun g => q ^ 3 / 2 * siteU (rot ω g) + q / 2) (haarι (δ × δ)) :=
    hi4.add (integrable_const _)
  have h := integral_mono (hi1.const_mul (1 - 1 / q)) (hi2.add hi3) hpt
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hi2 hi3, hibp, zero_add, integral_add hi4 (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  have hE := integral_siteU hω
  rw [← hqdef] at hE
  set A := ∫ g, (1 - siteW (rot ω g)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ) ∂haarι (δ × δ)
  set Eu := ∫ g, siteU (rot ω g) ∂haarι (δ × δ)
  have hEu : q ^ 2 * Eu ≤ 1 := by
    have h1 : 0 ≤ Eu := integral_nonneg fun g => siteU_nonneg (hω.rot g).isHermitian
    linarith only [hE, h1]
  have h10 : (1 - 1 / q) * A ≤ q := by nlinarith only [h, mul_le_mul_of_nonneg_left hEu hq0.le]
  have h11 : 2 / 3 ≤ 1 - 1 / q := by
    have h12 : 1 / q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
    linarith only [h12]
  have h13 : 0 ≤ A := integral_nonneg fun g => mul_nonneg
    (by linarith only [siteW_le_one (hω.rot g).isHermitian (hω.rot g).trace_sq])
    (Real.rpow_nonneg (by linarith only [siteU_nonneg (hω.rot g).isHermitian, hε]) _)
  linarith only [h10, mul_le_mul_of_nonneg_right h11 h13]

/-- The pointwise inequality for the second application. -/
theorem site_scalar_two {q u w κ ε : ℝ} (hq3 : 3 ≤ q) (hε : 0 < ε) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (hk : κ ≤ 2 / q * u * (1 - u)) :
    (1 - u + ε)⁻¹ * (1 - w - q ^ 2 * u) + -(-1) / (1 - u + ε) ^ 2 * κ ≤
      (1 - (q ^ 2 - 2 / q)) * (1 - u + ε)⁻¹ + (q ^ 2 - 2 / q) := by
  have hq0 : 0 < q := by linarith only [hq3]
  have hv : 0 < 1 - u + ε := by linarith only [hu1, hε]
  have hK : 0 ≤ q ^ 2 - 2 / q := by
    have h1 : 2 / q ≤ 2 / 3 := div_le_div_of_nonneg_left zero_le_two (by norm_num) hq3
    nlinarith only [h1, hq3]
  obtain ⟨p, hp⟩ : ∃ p, p = (1 - u + ε)⁻¹ := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact inv_pos.2 hv
  have hp1 : (1 - u) * p ≤ 1 := by
    have h1 : (1 - u + ε) * p = 1 := by
      rw [hp]
      exact mul_inv_cancel₀ hv.ne'
    linarith only [h1, mul_pos hε hp0]
  have e1 : -(-1) / (1 - u + ε) ^ 2 = p ^ 2 := by rw [neg_neg, one_div, hp, inv_pow]
  rw [e1, ← hp]
  have h0 : 0 ≤ 2 / q * (u * p) := mul_nonneg (by positivity) (mul_nonneg hu hp0.le)
  have h1 : p ^ 2 * κ ≤ 2 / q * (u * p) := by
    calc p ^ 2 * κ ≤ p ^ 2 * (2 / q * u * (1 - u)) := mul_le_mul_of_nonneg_left hk (sq_nonneg p)
      _ = 2 / q * (u * p) * ((1 - u) * p) := by ring
      _ ≤ 2 / q * (u * p) * 1 := mul_le_mul_of_nonneg_left hp1 h0
      _ = _ := mul_one _
  have h2 : (q ^ 2 - 2 / q) * (p - 1) ≤ (q ^ 2 - 2 / q) * (u * p) :=
    mul_le_mul_of_nonneg_left (by linarith only [hp1]) hK
  linarith only [h1, h2, mul_nonneg hp0.le hw]

/-- **Second application**, with `φ(x) = 1 / (1 - x + ε)`. -/
theorem integral_inv_one_sub_siteU_le (hω : IsUnitTraceless ω) (hq : 3 ≤ Fintype.card δ) {ε : ℝ} (hε : 0 < ε) :
    ∫ g, (1 - siteU (rot ω g) + ε)⁻¹ ∂haarι (δ × δ) ≤ 25 / 22 := by
  set q : ℝ := ((Fintype.card δ : ℕ) : ℝ) with hqdef
  have hq3 : (3 : ℝ) ≤ q := by
    rw [hqdef]
    exact_mod_cast hq
  have hq0 : 0 < q := by linarith only [hq3]
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - x + ε := fun x hx => by linarith only [hx.2, hε]
  have hφ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun x => (1 - x + ε)⁻¹) (-(-1) / (1 - x + ε) ^ 2) x := fun x hx =>
    (((hasDerivAt_id x).const_sub 1).add_const ε).fun_inv (hpos x hx).ne'
  have hc0 : ContinuousOn (fun x : ℝ => 1 - x + ε) (Set.Icc 0 1) := by fun_prop
  have hc1 : ContinuousOn (fun x : ℝ => (1 - x + ε)⁻¹) (Set.Icc 0 1) := hc0.inv₀ fun x hx => (hpos x hx).ne'
  have hc2 : ContinuousOn (fun x : ℝ => -(-1) / (1 - x + ε) ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.div (hc0.pow 2) fun x hx => (pow_pos (hpos x hx) 2).ne'
  have hibp := integral_site_ibp hω hφ hc2
  rw [← hqdef] at hibp
  have hU := continuous_siteU.comp (continuous_rot ω)
  have hW := continuous_siteW.comp (continuous_rot ω)
  have hC := continuous_siteComm.comp (continuous_rot ω)
  have hy := continuous_comp_siteU hω hc1
  have hκ : Continuous fun g => hsRe (siteComm (rot ω g)) (siteComm (rot ω g)) :=
    Complex.continuous_re.comp (hC.matrix_conjTranspose.matrix_mul hC).matrix_trace
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = q ^ 2 - 2 / q := ⟨_, rfl⟩
  have hK1 : 25 / 3 ≤ K := by
    have h1 : 2 / q ≤ 2 / 3 := div_le_div_of_nonneg_left zero_le_two (by norm_num) hq3
    nlinarith only [h1, hK, hq3]
  have hpt : ∀ g, (1 - siteU (rot ω g) + ε)⁻¹ * (1 - siteW (rot ω g) - q ^ 2 * siteU (rot ω g)) +
      -(-1) / (1 - siteU (rot ω g) + ε) ^ 2 * hsRe (siteComm (rot ω g)) (siteComm (rot ω g)) ≤
        (1 - K) * (1 - siteU (rot ω g) + ε)⁻¹ + K := by
    intro g
    have hM := hω.rot g
    have hk := siteKappa_le_self hM.isHermitian hM.trace_sq
    rw [← hqdef] at hk
    rw [hK]
    exact site_scalar_two hq3 hε (siteU_nonneg hM.isHermitian) (siteU_le_one hM.isHermitian hM.trace_sq)
      (siteW_nonneg hM.isHermitian) hk
  have hi1 : Integrable (fun g => (1 - siteU (rot ω g) + ε)⁻¹) (haarι (δ × δ)) := integrable_of_continuous _ hy
  have hi2 : Integrable (fun g => (1 - siteU (rot ω g) + ε)⁻¹ * (1 - siteW (rot ω g) - q ^ 2 * siteU (rot ω g)) +
      -(-1) / (1 - siteU (rot ω g) + ε) ^ 2 * hsRe (siteComm (rot ω g)) (siteComm (rot ω g))) (haarι (δ × δ)) :=
    integrable_of_continuous _ ((hy.mul ((continuous_const.sub hW).sub (continuous_const.mul hU))).add
      ((continuous_comp_siteU hω hc2).mul hκ))
  have hi3 : Integrable (fun g => (1 - K) * (1 - siteU (rot ω g) + ε)⁻¹) (haarι (δ × δ)) := hi1.const_mul _
  have h := integral_mono hi2 (hi3.add (integrable_const K)) hpt
  simp only [Pi.add_apply] at h
  rw [hibp, integral_add hi3 (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul] at h
  set P := ∫ g, (1 - siteU (rot ω g) + ε)⁻¹ ∂haarι (δ × δ)
  by_contra hP
  rw [not_le] at hP
  nlinarith only [h, hP, hK1, mul_nonneg (sub_nonneg.2 hP.le) (sub_nonneg.2 hK1)]

/-- The two bounds combined, for any `s > 0`. -/
theorem integral_siteU_rpow_le (hω : IsUnitTraceless ω) (hq : 3 ≤ Fintype.card δ) {ε : ℝ} (hε : 0 < ε) {s : ℝ}
    (hs : 0 < s) :
    ∫ g, (siteU (rot ω g) + ε) ^ (-(1 / 4) : ℝ) ∂haarι (δ × δ) ≤
      (s * (3 * Fintype.card δ / 2 + ε ^ (1 / 2 : ℝ)) + 25 / 22 / s) / 2 := by
  have hA := integral_one_sub_siteW_mul_le hω hq hε
  have hB := integral_inv_one_sub_siteU_le hω hq hε
  rw [← integral_comp_siteW ω fun x => (1 - x + ε)⁻¹] at hB
  have hU := continuous_siteU.comp (continuous_rot ω)
  have hW := continuous_siteW.comp (continuous_rot ω)
  have hup : ∀ g, 0 < siteU (rot ω g) + ε := fun g => by
    linarith only [siteU_nonneg (hω.rot g).isHermitian, hε]
  have hvp : ∀ g, 0 < 1 - siteW (rot ω g) + ε := fun g => by
    linarith only [siteW_le_one (hω.rot g).isHermitian (hω.rot g).trace_sq, hε]
  have hpow : ∀ p : ℝ, Continuous fun g => (siteU (rot ω g) + ε) ^ p := fun p =>
    (hU.add continuous_const).rpow_const fun g => Or.inl (hup g).ne'
  have hi1 : Integrable (fun g => (1 - siteW (rot ω g)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ)) (haarι (δ × δ)) :=
    integrable_of_continuous _ ((continuous_const.sub hW).mul (hpow _))
  have hi2 : Integrable (fun g => (1 - siteW (rot ω g) + ε)⁻¹) (haarι (δ × δ)) :=
    integrable_of_continuous _ (((continuous_const.sub hW).add continuous_const).inv₀ fun g => (hvp g).ne')
  have hpt : ∀ g, (siteU (rot ω g) + ε) ^ (-(1 / 4) : ℝ) ≤
      s / 2 * ((1 - siteW (rot ω g)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ)) +
        (1 / (2 * s) * (1 - siteW (rot ω g) + ε)⁻¹ + s / 2 * ε ^ (1 / 2 : ℝ)) := by
    intro g
    have hue := hup g
    have hv := hvp g
    have hu := siteU_nonneg (hω.rot g).isHermitian
    set u := siteU (rot ω g)
    set w := siteW (rot ω g)
    set z := (u + ε) ^ (-(1 / 4) : ℝ) with hz
    have hzz : (u + ε) ^ (-(1 / 2) : ℝ) = z * z := by
      rw [hz, ← Real.rpow_add hue]
      norm_num
    have h1 : ε * (z * z) ≤ ε ^ (1 / 2 : ℝ) := by
      rw [← hzz]
      calc ε * (u + ε) ^ (-(1 / 2) : ℝ) ≤ ε * ε ^ (-(1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hε (by linarith only [hu]) (by norm_num)) hε.le
        _ = ε ^ (1 / 2 : ℝ) := by
            nth_rewrite 1 [← Real.rpow_one ε]
            rw [← Real.rpow_add hε]
            norm_num
    rw [hzz]
    set v := 1 - w + ε with hvdef
    have h2 : 0 ≤ (s * v * z - 1) ^ 2 / (2 * (s * v)) := by positivity
    have h3 : (s * v * z - 1) ^ 2 / (2 * (s * v)) = s / 2 * (v * (z * z)) - z + 1 / (2 * s) * v⁻¹ := by
      field_simp
      ring
    rw [h3] at h2
    have h4 : s / 2 * (v * (z * z)) = s / 2 * ((1 - w) * (z * z)) + s / 2 * (ε * (z * z)) := by rw [hvdef]; ring
    linarith only [h2, h4, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ s / 2)]
  have hi3 : Integrable (fun g => s / 2 * ((1 - siteW (rot ω g)) * (siteU (rot ω g) + ε) ^ (-(1 / 2) : ℝ)))
      (haarι (δ × δ)) := hi1.const_mul _
  have hi4 : Integrable (fun g => 1 / (2 * s) * (1 - siteW (rot ω g) + ε)⁻¹) (haarι (δ × δ)) := hi2.const_mul _
  have hi5 : Integrable (fun g => 1 / (2 * s) * (1 - siteW (rot ω g) + ε)⁻¹ + s / 2 * ε ^ (1 / 2 : ℝ))
      (haarι (δ × δ)) := hi4.add (integrable_const _)
  have h := integral_mono (integrable_of_continuous _ (hpow (-(1 / 4)))) (hi3.add hi5) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add hi3 hi5, integral_add hi4 (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  have h5 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ s / 2)
  have h6 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1 / (2 * s))
  have h7 : (s * (3 * Fintype.card δ / 2 + ε ^ (1 / 2 : ℝ)) + 25 / 22 / s) / 2 =
      s / 2 * (3 * Fintype.card δ / 2) + (1 / (2 * s) * (25 / 22) + s / 2 * ε ^ (1 / 2 : ℝ)) := by
    field_simp
    ring
  rw [h7]
  linarith only [h, h5, h6]

/-- **The fourth root moment**: `E u^(-1/4) ≤ √(75 q / 44)`. -/
theorem lintegral_siteU_rpow_le (hω : IsUnitTraceless ω) (hq : 3 ≤ Fintype.card δ) :
    ∫⁻ g, ENNReal.ofReal (siteU (rot ω g)) ^ (-(1 / 4) : ℝ) ∂haarι (δ × δ) ≤
      ENNReal.ofReal √(75 * Fintype.card δ / 44) := by
  set q : ℝ := ((Fintype.card δ : ℕ) : ℝ) with hqdef
  have hq3 : (3 : ℝ) ≤ q := by
    rw [hqdef]
    exact_mod_cast hq
  have hq0 : 0 < q := by linarith only [hq3]
  set c : ℝ := √(75 * q / 44) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcc : c * c = 75 * q / 44 := Real.mul_self_sqrt (by positivity)
  set s : ℝ := c / (3 * q / 2) with hs
  have hs0 : 0 < s := by positivity
  have hU := continuous_siteU.comp (continuous_rot ω)
  -- the bound for a positive shift
  have hbd : ∀ ε : ℝ, 0 < ε → ∫⁻ g, ENNReal.ofReal (siteU (rot ω g) + ε) ^ (-(1 / 4) : ℝ) ∂haarι (δ × δ) ≤
      ENNReal.ofReal (c + s / 2 * ε ^ (1 / 2 : ℝ)) := by
    intro ε hε
    have hup : ∀ g, 0 < siteU (rot ω g) + ε := fun g => by
      linarith only [siteU_nonneg (hω.rot g).isHermitian, hε]
    have h1 : ∀ g, ENNReal.ofReal (siteU (rot ω g) + ε) ^ (-(1 / 4) : ℝ) =
        ENNReal.ofReal ((siteU (rot ω g) + ε) ^ (-(1 / 4) : ℝ)) := fun g => ENNReal.ofReal_rpow_of_pos (hup g)
    simp only [h1]
    have hi : Integrable (fun g => (siteU (rot ω g) + ε) ^ (-(1 / 4) : ℝ)) (haarι (δ × δ)) :=
      integrable_of_continuous _ ((hU.add continuous_const).rpow_const fun g => Or.inl (hup g).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun g => Real.rpow_nonneg (hup g).le _)]
    refine ENNReal.ofReal_le_ofReal ((integral_siteU_rpow_le hω hq hε hs0).trans_eq ?_)
    rw [← hqdef]
    have h2 : s * (3 * q / 2) = c := div_mul_cancel₀ _ (by positivity)
    have h3 : 25 / 22 / s = c := by
      rw [div_eq_iff hs0.ne', hs, ← mul_div_assoc, hcc]
      field_simp
      norm_num
    rw [h3, mul_add, h2]
    ring
  -- the limit
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ g, Tendsto (fun n => ENNReal.ofReal (siteU (rot ω g) + ε n) ^ (-(1 / 4) : ℝ)) atTop
      (𝓝 (ENNReal.ofReal (siteU (rot ω g)) ^ (-(1 / 4) : ℝ))) := by
    intro g
    have h1 : Tendsto (fun n => siteU (rot ω g) + ε n) atTop (𝓝 (siteU (rot ω g))) := by
      simpa only [add_zero] using tendsto_const_nhds.add hεt
    exact (ENNReal.continuous_rpow_const.tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp h1)
  have hcl : Tendsto (fun n => ENNReal.ofReal (c + s / 2 * ε n ^ (1 / 2 : ℝ))) atTop (𝓝 (ENNReal.ofReal c)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun n => ε n ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h2 := hεt.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      rwa [Real.zero_rpow (by norm_num)] at h2
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (h1.const_mul (s / 2))
  have hmeas : ∀ n, Measurable fun g => ENNReal.ofReal (siteU (rot ω g) + ε n) ^ (-(1 / 4) : ℝ) := fun n =>
    (ENNReal.measurable_ofReal.comp (hU.add continuous_const).measurable).pow_const _
  calc ∫⁻ g, ENNReal.ofReal (siteU (rot ω g)) ^ (-(1 / 4) : ℝ) ∂haarι (δ × δ)
      = ∫⁻ g, liminf (fun n => ENNReal.ofReal (siteU (rot ω g) + ε n) ^ (-(1 / 4) : ℝ)) atTop ∂haarι (δ × δ) :=
        lintegral_congr fun g => (hlim g).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ g, ENNReal.ofReal (siteU (rot ω g) + ε n) ^ (-(1 / 4) : ℝ) ∂haarι (δ × δ)) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ liminf (fun n => ENNReal.ofReal (c + s / 2 * ε n ^ (1 / 2 : ℝ))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => hbd _ (hε0 n))
    _ = ENNReal.ofReal c := hcl.liminf_eq

end Hypotheses

/-! ## The moments of `siteXi` -/

/-- `ξ_ω(g)` is the squared norm of the part of `g† ω g` on the first site. -/
theorem siteXi_eq_siteU [Nonempty δ] {W : Type*} [Fintype W] [DecidableEq W] {e : W → Matrix δ δ ℂ}
    (he : IsTracelessBasis e) {ω : Matrix (δ × δ) (δ × δ) ℂ} (hω : IsUnitTraceless ω) (g : UGι (δ × δ)) :
    siteXi (fun a => siteEmb δ (e a)) ω g = siteU (rot ω g) := by
  have hM := hω.rot g
  have hq0 : (0 : ℝ) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  set T := ptrR (rot ω g) with hT
  have hTH : T.IsHermitian := isHermitian_ptrR hM.isHermitian
  have hT0 : T.trace = 0 := (trace_ptraceRight _).trans hM.trace_eq_zero
  have h1 : ∀ a, (ω * (g : Matrix (δ × δ) (δ × δ) ℂ) * siteEmb δ (e a) * (g : Matrix (δ × δ) (δ × δ) ℂ)ᴴ).trace.re =
      (√(Fintype.card δ : ℝ))⁻¹ * (e a * T).trace.re := by
    intro a
    have h2 : (ω * (g : Matrix (δ × δ) (δ × δ) ℂ) * siteEmb δ (e a) * (g : Matrix (δ × δ) (δ × δ) ℂ)ᴴ).trace =
        (siteEmb δ (e a) * rot ω g).trace := by
      rw [rot, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h2, siteEmb, Matrix.smul_mul, Matrix.trace_smul, trace_kronecker_one_mul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  have h3 : (T * T).trace.re = ∑ a, (e a * T).trace.re ^ 2 := by
    have h4 : (T * T).trace = ∑ a, (e a * T).trace * (e a * T).trace := by
      nth_rewrite 1 [he.eq_sum hT0]
      rw [Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h4, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← site_ofReal_re_trace_mul (he.isHermitian a) hTH, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re, sq]
  rw [siteXi, siteU, ← hT, h3, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1, mul_pow, inv_pow, Real.sq_sqrt hq0.le, inv_mul_eq_div]

/-- the constant `1936 / (5625 q²)` in the moment of order `-1/512` -/
def siteMomentConst (q : ℕ) : ℝ := 1936 / (5625 * (q : ℝ) ^ 2)

theorem lt_siteMomentConst {q : ℕ} (hq : 3 ≤ q) : ((q : ℝ) ^ 3)⁻¹ < siteMomentConst q := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq3]
  rw [siteMomentConst, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hq3 (sq_nonneg (q : ℝ)), pow_pos hq0 2]

/-- **The negative moments of a random gate for every local dimension `q ≥ 3`.** -/
theorem siteMoments_of_three_le (hq : 3 ≤ Fintype.card δ) {W : Type*} [Fintype W] [DecidableEq W]
    {e : W → Matrix δ δ ℂ} (he : IsTracelessBasis e) :
    SiteMoments (fun a => siteEmb δ (e a)) (siteMomentConst (Fintype.card δ)) √(75 * Fintype.card δ / 44) := by
  have : Nonempty δ := Fintype.card_pos_iff.1 (by omega)
  intro ω h1 h2 h3
  have hω : IsUnitTraceless ω := ⟨h1, h2, h3⟩
  simp only [siteXi_eq_siteU he hω]
  have h4 := lintegral_siteU_rpow_le hω hq
  refine ⟨?_, h4⟩
  set q : ℝ := ((Fintype.card δ : ℕ) : ℝ) with hqdef
  have hq3 : (3 : ℝ) ≤ q := by
    rw [hqdef]
    exact_mod_cast hq
  have hc0 : (0 : ℝ) < 75 * q / 44 := by positivity
  have hm : Measurable fun g => ENNReal.ofReal (siteU (rot ω g)) ^ (-(1 / 512) : ℝ) :=
    (ENNReal.measurable_ofReal.comp (continuous_siteU.comp (continuous_rot ω)).measurable).pow_const _
  have h5 := ENNReal.lintegral_mul_le_Lp_mul_Lq (haarι (δ × δ)) (p := 128) (q := 128 / 127)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, ← ENNReal.rpow_mul] at h5
  refine h5.trans ?_
  rw [show (-(1 / 512) * 128 : ℝ) = -(1 / 4) by norm_num]
  refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
  have h6 : siteMomentConst (Fintype.card δ) = (75 * q / 44) ^ (-2 : ℝ) := by
    rw [siteMomentConst, ← hqdef, Real.rpow_neg hc0.le, Real.rpow_two, div_pow, mul_pow, inv_div]
    norm_num
  rw [h6, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc0 _),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc0 _), ← Real.rpow_mul hc0.le, ← Real.rpow_mul hc0.le]
  norm_num

end Rqc.Weingarten

end
