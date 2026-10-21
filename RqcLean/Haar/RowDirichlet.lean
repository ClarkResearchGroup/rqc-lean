import RqcLean.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.ProductMeasure

/-!
# HC stage S5: the squared moduli of one row of a Haar unitary are uniform on the simplex

Main results (namespace `HC`):

* `map_rowNormSq_haar`: for `V` Haar on `U(k+1)`, the law of `w = (|V₀ᵢ|²)ᵢ` is the image of
  `k! · Lebesgue` on the projected simplex `simplexSet k = {x ∈ ℝ^k : x ≥ 0, Σ x ≤ 1}` under
  `x ↦ Fin.snoc x (1 - Σ x)` (Dirichlet(1,…,1)).
* `integral_rowNormSq_haar`: the corresponding integral identity for measurable `f`.
* `lintegral_rowNormSq_haar`: the `ℝ≥0∞`-valued version (for measurable `g`).
* `dirichlet_moment` (last section): the Dirichlet moments `E ∏ᵢ wᵢ^{aᵢ} = k! ∏ᵢ aᵢ! / (k + Σᵢ aᵢ)!`, with
  `lintegral_prod_pow_expLaw` and `lintegral_radial_nrm_expLaw`.

Route.
1. (orbit argument, `lintegral_wt_eq_haar`) If `μ` is a probability measure on `ℂ^{k+1}`, invariant
   under every `z ↦ z V` (`V` unitary), with `μ {0} = 0`, then the weights
   `wt z = (|z_i|² / Σ|z_j|²)_i` have under `μ` the law of `rowNormSq` under Haar measure:
   Fubini + invariance of `μ`, then for `z ≠ 0` write `z = ‖z‖ · (row 0 of W)` for a unitary `W`
   (`exists_unitary_row0`) and use left invariance of Haar measure.
2. (`cGauss`) the standard complex Gaussian `ofLp_* stdGaussian (EuclideanSpace ℂ (Fin (k+1)))` is
   invariant (`stdGaussian_map` for the real linear isometry `rowAct V`), and
   `(|z_j|²/2)_j` are i.i.d. `Exp(1)` (`map_cGauss`: real orthonormal basis `e_j, i e_j`,
   `infinitePi_map_piCurry`, `pi_map_pi`, polar coordinates in `ℝ²` + substitution `t = r²/2`).
3. (`lintegral_nrm_expLaw`) normalised i.i.d. `Exp(1)` variables are `k!`·uniform on the simplex:
   split off the last coordinate, shear `t = s - Σ y`, Tonelli, scale `y = s x`, `Γ(k+1) = k!`.
-/

open MeasureTheory Set Matrix ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Rqc.HC

/-! ## Exponential law and pi-products of densities -/

/-- density of the exponential law `Exp(1)` -/
def expDens (t : ℝ) : ℝ≥0∞ := (Ici (0:ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t

theorem measurable_expDens : Measurable expDens :=
  (Measurable.ennreal_ofReal (Real.measurable_exp.comp measurable_neg)).indicator measurableSet_Ici

/-- the exponential law `Exp(1)` -/
def expLaw : Measure ℝ := volume.withDensity expDens

theorem lintegral_expDens : ∫⁻ t, expDens t = 1 := by
  unfold expDens
  rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

instance : IsProbabilityMeasure expLaw :=
  ⟨by rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_expDens]⟩

theorem lintegral_pi_prod (ν : Measure ℝ) [SigmaFinite ν] :
    ∀ (k : ℕ) (g : Fin k → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin k => ν) = ∏ i, ∫⁻ t, g i t ∂ν
  | 0, g, _ => by simp
  | k + 1, g, hg => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0
    have h1 : ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin (k + 1) => ν) =
        ∫⁻ x, (fun p : ℝ × (Fin k → ℝ) => g 0 p.1 * ∏ i : Fin k, g i.succ (p.2 i))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 x)
          ∂(Measure.pi fun _ : Fin (k + 1) => ν) := by
      congr 1
      ext x
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]
    rw [h1, hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
        (fun p : ℝ × (Fin k → ℝ) => g 0 p.1 * ∏ i : Fin k, g i.succ (p.2 i)),
      lintegral_prod_mul (f := g 0) (g := fun y : Fin k → ℝ => ∏ i : Fin k, g i.succ (y i))
        (hg 0).aemeasurable
        (Finset.measurable_prod _ fun i _ => (hg i.succ).comp (measurable_pi_apply i)).aemeasurable,
      lintegral_pi_prod ν k (fun i => g i.succ) (fun i => hg i.succ), Fin.prod_univ_succ]

theorem pi_withDensity (k : ℕ) (ν : Measure ℝ) [SigmaFinite ν] (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [SigmaFinite (ν.withDensity f)] :
    Measure.pi (fun _ : Fin k => ν.withDensity f) =
      (Measure.pi fun _ : Fin k => ν).withDensity (fun x => ∏ i, f (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : (univ.pi s).indicator (fun x : Fin k → ℝ => ∏ i, f (x i)) =
      fun x => ∏ i, (s i).indicator f (x i) := by
    ext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) f).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
  rw [this, lintegral_pi_prod ν k _ fun i => hf.indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]


/-! ## Normalisation and the simplex -/

/-- normalisation `e ↦ e / Σ e` -/
def nrm {n : ℕ} (e : Fin n → ℝ) : Fin n → ℝ := fun i => e i / ∑ j, e j

theorem measurable_nrm {n : ℕ} : Measurable (nrm (n := n)) := by
  unfold nrm; fun_prop

theorem nrm_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (e : Fin n → ℝ) : nrm (c • e) = nrm e := by
  ext i
  simp only [nrm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

theorem nrm_of_sum_eq_one {n : ℕ} (e : Fin n → ℝ) (h : ∑ j, e j = 1) : nrm e = e := by
  ext i; simp [nrm, h]

/-- the (projected) standard simplex `{x ∈ ℝ^k : x ≥ 0, Σ x ≤ 1}` -/
def simplexSet (k : ℕ) : Set (Fin k → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem measurableSet_simplexSet (k : ℕ) : MeasurableSet (simplexSet k) := by
  have h1 : {x : Fin k → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext; simp
  rw [simplexSet, ofPred_and, h1]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)

/-- the point of the full simplex with free coordinates `x` -/
def snocS {k : ℕ} (x : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.snoc x (1 - ∑ i, x i)

theorem sum_snocS {k : ℕ} (x : Fin k → ℝ) : ∑ i, snocS x i = 1 := by
  simp [snocS, Fin.sum_univ_castSucc]

theorem piFinSuccAbove_last_symm {k : ℕ} (t : ℝ) (y : Fin k → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm (t, y) =
      (Fin.snoc y t : Fin (k + 1) → ℝ) :=
  Fin.insertNth_last' t y

theorem measurable_snoc2 {k : ℕ} :
    Measurable fun p : (Fin k → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (k + 1) → ℝ) := by
  have : (fun p : (Fin k → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (k + 1) → ℝ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm ∘ Prod.swap := by
    ext p i; simp
  rw [this]
  exact (MeasurableEquiv.measurable _).comp measurable_swap

theorem measurable_snocS {k : ℕ} : Measurable (snocS (k := k)) :=
  measurable_snoc2.comp (measurable_id.prodMk
    (measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)))

/-- the joint density of `(y, s)` with `y` the first `k` exponentials and `s` the total sum -/
theorem dens_eq {k : ℕ} (y : Fin k → ℝ) (s : ℝ) :
    (∏ i, expDens (y i)) * expDens (s - ∑ i, y i) =
      if (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s then ENNReal.ofReal (Real.exp (-s)) else 0 := by
  split_ifs with h
  · have h1 : ∀ i, expDens (y i) = ENNReal.ofReal (Real.exp (-y i)) := fun i =>
      indicator_of_mem (show y i ∈ Ici 0 from h.1 i) _
    have h2 : expDens (s - ∑ i, y i) = ENNReal.ofReal (Real.exp (-(s - ∑ i, y i))) :=
      indicator_of_mem (show s - ∑ i, y i ∈ Ici 0 from sub_nonneg.2 h.2) _
    simp_rw [h1, h2]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Real.exp_add]
    congr 2
    rw [Finset.sum_neg_distrib]; ring
  · rcases not_and_or.1 h with h | h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (show y i ∉ Ici 0 from
        by simpa using hi) _), zero_mul]
    · push Not at h
      rw [show expDens (s - ∑ i, y i) = 0 from indicator_of_notMem (show s - ∑ i, y i ∉ Ici 0 from
        by simpa using h) _, mul_zero]

/-- scaling in `ℝ^k` -/
theorem lintegral_eq_smul {k : ℕ} {s : ℝ} (hs : s ≠ 0) (K : (Fin k → ℝ) → ℝ≥0∞)
    (hK : Measurable K) :
    ∫⁻ y, K y = ENNReal.ofReal (|s ^ k|) * ∫⁻ x, K (s • x) := by
  have h := Measure.map_addHaar_smul (volume : Measure (Fin k → ℝ)) hs
  rw [Module.finrank_fin_fun] at h
  rw [← lintegral_map hK (measurable_const_smul s), h, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
    mul_inv_cancel₀ (pow_ne_zero _ hs), abs_one, ENNReal.ofReal_one, one_mul]

theorem lintegral_gamma_nat (k : ℕ) :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s) * s ^ k) = (k.factorial : ℝ≥0∞) := by
  have hG := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hG
  have hI := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at hG hI
  rw [← ofReal_integral_eq_lintegral_ofReal hI, ← hG, ENNReal.ofReal_natCast]
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs =>
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt hs) _))

instance : SigmaFinite (volume.withDensity expDens) := (inferInstance : SigmaFinite expLaw)

theorem pi_expLaw (k : ℕ) :
    Measure.pi (fun _ : Fin k => expLaw) = volume.withDensity (fun y => ∏ i, expDens (y i)) := by
  rw [expLaw, pi_withDensity k volume expDens measurable_expDens, volume_pi]

/-- **Normalised i.i.d. exponentials are uniform on the simplex** (lintegral form). -/
theorem lintegral_nrm_expLaw (k : ℕ) (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ e, g (nrm e) ∂(Measure.pi fun _ : Fin (k + 1) => expLaw) =
      (k.factorial : ℝ≥0∞) * ∫⁻ x in simplexSet k, g (snocS x) := by
  set G : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun e => g (nrm e) with hG
  have hGm : Measurable G := hg.comp measurable_nrm
  set I := ∫⁻ x in simplexSet k, g (snocS x)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => expLaw) (Fin.last k)).symm
  have hsum : Measurable fun y : Fin k → ℝ => ∑ i, y i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hprod : Measurable fun y : Fin k → ℝ => ∏ i, expDens (y i) :=
    Finset.measurable_prod _ fun i _ => measurable_expDens.comp (measurable_pi_apply i)
  -- the integrand after the shear `t = s - Σ y`
  set H : (Fin k → ℝ) → ℝ → ℝ≥0∞ := fun y s =>
    (∏ i, expDens (y i)) * expDens (s - ∑ i, y i) * G (Fin.snoc y (s - ∑ i, y i)) with hH
  have hHm : Measurable (Function.uncurry H) := by
    refine ((hprod.comp measurable_fst).mul (measurable_expDens.comp
      (measurable_snd.sub (hsum.comp measurable_fst)))).mul (hGm.comp ?_)
    exact measurable_snoc2.comp (measurable_fst.prodMk (measurable_snd.sub (hsum.comp measurable_fst)))
  calc ∫⁻ e, G e ∂(Measure.pi fun _ : Fin (k + 1) => expLaw)
      = ∫⁻ y, ∫⁻ t, G (Fin.snoc y t) ∂expLaw ∂(Measure.pi fun _ : Fin k => expLaw) := by
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
          lintegral_prod_symm
            (fun p => G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm p))
            (hGm.comp (MeasurableEquiv.measurable _)).aemeasurable]
        simp only [piFinSuccAbove_last_symm]
    _ = ∫⁻ y, (∏ i, expDens (y i)) * ∫⁻ t, expDens t * G (Fin.snoc y t) := by
        rw [pi_expLaw, lintegral_withDensity_eq_lintegral_mul _ hprod
          (g := fun y => ∫⁻ t, G (Fin.snoc y t) ∂expLaw)
          (Measurable.lintegral_prod_right' (hGm.comp (measurable_snoc2)))]
        refine lintegral_congr fun y => ?_
        simp only [Pi.mul_apply]
        congr 1
        rw [expLaw, lintegral_withDensity_eq_lintegral_mul _ measurable_expDens
          (g := fun t => G (Fin.snoc y t)) (hGm.comp (measurable_snoc2.comp (measurable_const.prodMk measurable_id)))]
        rfl
    _ = ∫⁻ y, ∫⁻ s, H y s := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_sub_right_eq_self _ (∑ i, y i), ← lintegral_const_mul]
        · simp only [hH, mul_assoc]
        · exact (measurable_expDens.comp (measurable_id.sub_const _)).mul
            (hGm.comp (measurable_snoc2.comp (measurable_const.prodMk (measurable_id.sub_const _))))
    _ = ∫⁻ s, ∫⁻ y, H y s := lintegral_lintegral_swap hHm.aemeasurable
    _ = ∫⁻ s, (Ioi (0:ℝ)).indicator (fun s => ENNReal.ofReal (Real.exp (-s) * s ^ k) * I) s := by
        refine lintegral_congr_ae ?_
        have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [h0] with s hs0
        rcases lt_or_gt_of_ne hs0 with hs | hs
        · rw [indicator_of_notMem (show s ∉ Ioi 0 from fun h => lt_asymm hs h)]
          refine (lintegral_congr fun y => ?_).trans lintegral_zero
          simp only [hH]
          have hne : ¬ ((∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s) := by
            rintro ⟨h1, h2⟩
            have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => h1 i
            linarith
          rw [dens_eq, ite_eq_right hne, zero_mul]
        · rw [indicator_of_mem (show s ∈ Ioi 0 from hs),
            lintegral_eq_smul hs.ne' (fun y => H y s) (hHm.comp (measurable_id.prodMk measurable_const))]
          have hpt : ∀ x : Fin k → ℝ, H (s • x) s =
              (simplexSet k).indicator (fun x => ENNReal.ofReal (Real.exp (-s)) * g (snocS x)) x := by
            intro x
            have hsn : (Fin.snoc (s • x) (s - ∑ i, (s • x) i) : Fin (k + 1) → ℝ) = s • snocS x := by
              ext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [snocS, Finset.mul_sum, mul_sub]
              · simp [snocS]
            have hcond : ((∀ i, 0 ≤ (s • x) i) ∧ ∑ i, (s • x) i ≤ s) ↔ x ∈ simplexSet k := by
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, simplexSet, mem_ofPred_eq]
              refine and_congr (forall_congr' fun i => ?_) ?_
              · exact mul_nonneg_iff_of_pos_left hs
              · constructor <;> intro h <;> nlinarith
            simp only [hH]
            rw [dens_eq, hsn]
            simp only [hG]
            rw [nrm_smul hs.ne', nrm_of_sum_eq_one _ (sum_snocS x)]
            by_cases hx : x ∈ simplexSet k
            · rw [ite_eq_left (hcond.2 hx), indicator_of_mem hx]
            · rw [ite_eq_right (fun h => hx (hcond.1 h)), indicator_of_notMem hx, zero_mul]
          simp_rw [hpt]
          rw [lintegral_indicator (measurableSet_simplexSet k), lintegral_const_mul (f := fun x => g (snocS x)) _
            (hg.comp measurable_snocS), ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
            abs_of_pos (pow_pos hs k), mul_comm (s ^ k)]
    _ = (k.factorial : ℝ≥0∞) * I := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const, lintegral_gamma_nat]
        exact (Measurable.ennreal_ofReal ((Real.measurable_exp.comp measurable_neg).mul
          (measurable_id.pow_const k)))

/-- sum of squared moduli of a vector -/
theorem sum_normSq_eq_norm_sq {n : ℕ} (u : Fin n → ℂ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ^ 2 = ∑ i, Complex.normSq (u i) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Complex.sq_norm]

/-- **A unit vector is the first row of some unitary matrix.** -/
theorem exists_unitary_row0 {k : ℕ} (u : Fin (k + 1) → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1) :
    ∃ W : Rqc.UG (k + 1), (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0 = u := by
  set v : Fin (k + 1) → EuclideanSpace ℂ (Fin (k + 1)) := fun _ => WithLp.toLp 2 (star u)
  have hv : Orthonormal ℂ (({0} : Set (Fin (k + 1))).domRestrict v) := by
    refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    have h2 : ‖v 0‖ ^ 2 = 1 := by
      rw [sum_normSq_eq_norm_sq]
      simpa [Pi.star_apply, Complex.normSq_conj] using hu
    have : ‖v 0‖ = 1 := by
      have h0 : 0 ≤ ‖v 0‖ := norm_nonneg _
      nlinarith
    exact this
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hM := (EuclideanSpace.basisFun (Fin (k + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨⟨star ((EuclideanSpace.basisFun (Fin (k + 1)) ℂ).toBasis.toMatrix b),
    Unitary.star_mem hM⟩, ?_⟩
  ext i
  have hb0 : b 0 = v 0 := hb 0 rfl
  simp [Matrix.star_apply, Module.Basis.toMatrix_apply, hb0, v]

/-- squared moduli of row 0 -/
def rowNormSq {k : ℕ} (V : Rqc.UG (k + 1)) : Fin (k + 1) → ℝ :=
  fun i => Complex.normSq ((V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0 i)

theorem sum_rowNormSq {k : ℕ} (V : Rqc.UG (k + 1)) : ∑ i, rowNormSq V i = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp V.2
  have h00 : ((V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * star (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) 0 0 = 1 := by rw [h]; simp
  rw [Matrix.mul_apply] at h00
  have : ∑ j, (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0 j * (star (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) j 0 =
      ((∑ j, rowNormSq V j : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [rowNormSq, Matrix.star_apply, Complex.mul_conj]
  rw [this] at h00
  exact_mod_cast h00

theorem continuous_rowNormSq {k : ℕ} : Continuous (rowNormSq (k := k)) :=
  continuous_pi fun i => Complex.continuous_normSq.comp
    ((continuous_apply i).comp ((continuous_apply 0).comp Rqc.continuous_coe))

theorem measurable_rowNormSq {k : ℕ} : Measurable (rowNormSq (k := k)) :=
  continuous_rowNormSq.measurable

/-- the weight map `z ↦ (|z_i|² / Σ |z_j|²)_i` -/
def wt {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ := nrm fun i => Complex.normSq (z i)

theorem measurable_wt {n : ℕ} : Measurable (wt (n := n)) :=
  measurable_nrm.comp (measurable_pi_iff.2 fun i =>
    Complex.continuous_normSq.measurable.comp (measurable_pi_apply i))

theorem wt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin n → ℂ) : wt (c • z) = wt z := by
  have : (fun i => Complex.normSq ((c • z) i)) = Complex.normSq c • fun i => Complex.normSq (z i) := by
    ext i; simp
  rw [wt, this, nrm_smul (Complex.normSq_pos.2 hc).ne', wt]

theorem wt_row {k : ℕ} (V : Rqc.UG (k + 1)) :
    wt ((V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0) = rowNormSq V :=
  nrm_of_sum_eq_one _ (sum_rowNormSq V)

/-- the inner (Haar) integral of the orbit argument is constant off the origin -/
theorem lintegral_orbit {k : ℕ} (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (z : Fin (k + 1) → ℂ) (hz : z ≠ 0) :
    ∫⁻ V : Rqc.UG (k + 1), g (wt (z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))) ∂Rqc.haarU =
      ∫⁻ V : Rqc.UG (k + 1), g (rowNormSq V) ∂Rqc.haarU := by
  set S := ∑ i, Complex.normSq (z i)
  have hS : 0 < S := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i))
  set c : ℝ := Real.sqrt S
  have hc : 0 < c := Real.sqrt_pos.2 hS
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set u : Fin (k + 1) → ℂ := ((c : ℂ)⁻¹) • z
  have hu : ∑ i, Complex.normSq (u i) = 1 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_inv,
      Complex.normSq_ofReal, ← Finset.mul_sum]
    have : c * c = S := Real.mul_self_sqrt hS.le
    rw [this]; exact inv_mul_cancel₀ hS.ne'
  obtain ⟨W, hW⟩ := exists_unitary_row0 u hu
  have hz' : z = (c : ℂ) • (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0 := by
    rw [hW]; simp only [u, smul_smul, mul_inv_cancel₀ hcC, one_smul]
  have hrow : ∀ V : Rqc.UG (k + 1),
      z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) = (c : ℂ) • (W * V).1 0 := by
    intro V
    rw [hz', Matrix.smul_vecMul]
    congr 1
  simp_rw [hrow, wt_smul hcC, wt_row]
  exact lintegral_mul_left_eq_self (fun V => g (rowNormSq V)) W

/-- **Orbit argument.** A probability measure on `ℂ^{k+1}` which is invariant under all
`z ↦ z V` (`V` unitary) and has no atom at `0` gives the weights `|z_i|²/Σ|z_j|²` the law of
`rowNormSq` under Haar measure. -/
theorem lintegral_wt_eq_haar {k : ℕ} (μ : Measure (Fin (k + 1) → ℂ)) [IsProbabilityMeasure μ]
    (hinv : ∀ V : Rqc.UG (k + 1),
      Measure.map (fun z => z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) μ = μ)
    (h0 : μ {0} = 0) (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g (wt z) ∂μ = ∫⁻ V : Rqc.UG (k + 1), g (rowNormSq V) ∂Rqc.haarU := by
  have hF : Measurable fun z : Fin (k + 1) → ℂ => g (wt z) := hg.comp measurable_wt
  have hact : Continuous fun p : Rqc.UG (k + 1) × (Fin (k + 1) → ℂ) =>
      p.2 ᵥ* (p.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :=
    continuous_snd.matrix_vecMul (Rqc.continuous_coe.comp continuous_fst)
  have hactm : ∀ V : Rqc.UG (k + 1),
      Measurable fun z : Fin (k + 1) → ℂ => z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :=
    fun V => (continuous_id.matrix_vecMul continuous_const).measurable
  have hactmeas : Measurable fun p : Rqc.UG (k + 1) × (Fin (k + 1) → ℂ) =>
      p.2 ᵥ* (p.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := hact.measurable
  calc ∫⁻ z, g (wt z) ∂μ
      = ∫⁻ V : Rqc.UG (k + 1), ∫⁻ z, g (wt (z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))) ∂μ
          ∂Rqc.haarU := by
        have : ∀ V : Rqc.UG (k + 1),
            ∫⁻ z, g (wt (z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))) ∂μ =
              ∫⁻ z, g (wt z) ∂μ := by
          intro V
          rw [← lintegral_map hF (hactm V), hinv V]
        simp_rw [this]
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ z, ∫⁻ V : Rqc.UG (k + 1), g (wt (z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))) ∂Rqc.haarU
          ∂μ := lintegral_lintegral_swap
            (f := fun (V : Rqc.UG (k + 1)) z =>
              g (wt (z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))))
            (hF.comp hactmeas).aemeasurable
    _ = ∫⁻ z, ∫⁻ V : Rqc.UG (k + 1), g (rowNormSq V) ∂Rqc.haarU ∂μ := by
        refine lintegral_congr_ae ?_
        have : ∀ᵐ z ∂μ, z ≠ 0 := by
          rw [ae_iff]; simpa using h0
        filter_upwards [this] with z hz
        exact lintegral_orbit g z hz
    _ = ∫⁻ V : Rqc.UG (k + 1), g (rowNormSq V) ∂Rqc.haarU := by
        rw [lintegral_const, measure_univ, mul_one]

/-! ## Two independent standard Gaussians: `(a² + b²)/2 ~ Exp(1)` -/

theorem gaussianPDF_mul (a b : ℝ) : gaussianPDF 0 1 a * gaussianPDF 0 1 b =
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-((a ^ 2 + b ^ 2) / 2))) := by
  simp only [gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h := Real.mul_self_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  rw [mul_mul_mul_comm, ← mul_inv, h, ← Real.exp_add]
  congr 2; ring

theorem image_half_sq : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
  ext t
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨r, hr, rfl⟩; positivity
  · intro ht
    refine ⟨Real.sqrt (2 * t), Real.sqrt_pos.2 (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith)]; ring

theorem lintegral_expLaw_eq (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ t, F t ∂expLaw =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (-(r ^ 2 / 2))) * F (r ^ 2 / 2)) := by
  rw [expLaw, lintegral_withDensity_eq_lintegral_mul _ measurable_expDens hF]
  have h1 : ∫⁻ t, (expDens * F) t =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) * F t := by
    rw [setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply, expDens]
    by_cases ht : t ∈ Ici (0:ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
  rw [h1]
  conv_lhs => rw [← image_half_sq]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun r => r)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [abs_of_pos hr]
  · intro r _
    simpa using ((hasDerivAt_pow 2 r).div_const 2).hasDerivWithinAt
  · intro r hr r' hr' h
    have h' : r ^ 2 = r' ^ 2 := by simpa using h
    exact (pow_left_inj₀ (le_of_lt hr) (le_of_lt hr') two_ne_zero).1 h'

theorem lintegral_gauss2 (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F ((y 0 ^ 2 + y 1 ^ 2) / 2) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) =
      ∫⁻ t, F t ∂expLaw := by
  have hmp := measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hFm : Measurable fun p : ℝ × ℝ => F ((p.1 ^ 2 + p.2 ^ 2) / 2) := hF.comp (by fun_prop)
  have e1 : ∫⁻ y, F ((y 0 ^ 2 + y 1 ^ 2) / 2) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) =
      ∫⁻ p, F ((p.1 ^ 2 + p.2 ^ 2) / 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun p : ℝ × ℝ => F ((p.1 ^ 2 + p.2 ^ 2) / 2))
  rw [e1, gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity (measurable_gaussianPDF 0 1)
    (measurable_gaussianPDF 0 1), lintegral_withDensity_eq_lintegral_mul _
      (f := fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2)
      (((measurable_gaussianPDF 0 1).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd)) hFm, ← Measure.volume_eq_prod]
  simp only [Pi.mul_apply, gaussianPDF_mul]
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod]
  · rw [lintegral_expLaw_eq F hF]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hpt : ∀ θ : ℝ, ENNReal.ofReal (r, θ).1 • (ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        Real.exp (-(((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) / 2))) *
        F ((((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) / 2))) =
        ENNReal.ofReal ((2 * Real.pi)⁻¹) *
          (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (-(r ^ 2 / 2))) * F (r ^ 2 / 2))) := by
      intro θ
      have hsq : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
        simp only [polarCoord_symm_apply]
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
      ring
    simp_rw [hpt]
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm, ← mul_assoc,
      ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
    congr 2
    field_simp
    ring
  · exact (Measurable.smul (ENNReal.measurable_ofReal.comp measurable_fst) (by fun_prop)).aemeasurable

theorem measurable_half_sq2 : Measurable fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2) / 2 := by
  fun_prop

theorem map_gauss2 : Measure.map (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2) / 2)
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) = expLaw := by
  ext A hA
  rw [Measure.map_apply measurable_half_sq2 hA, ← lintegral_indicator_one (measurable_half_sq2 hA),
    ← lintegral_indicator_one hA, ← lintegral_gauss2 _ (measurable_one.indicator hA)]
  rfl

/-! ## The complex standard Gaussian on `ℂ^{k+1}` -/

/-- `ℂ^n` as a Euclidean space -/
abbrev CE (n : ℕ) := EuclideanSpace ℂ (Fin n)

theorem sum_normSq_vecMul {k : ℕ} (x : Fin (k + 1) → ℂ) (V : Rqc.UG (k + 1)) :
    ∑ i, Complex.normSq ((x ᵥ* V.1) i) = ∑ i, Complex.normSq (x i) := by
  have key : ∀ y : Fin (k + 1) → ℂ, ((∑ i, Complex.normSq (y i) : ℝ) : ℂ) = y ⬝ᵥ star y := by
    intro y; push_cast; simp [dotProduct, Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp V.2, Matrix.vecMul_one]

/-- right multiplication by a unitary, as a real linear isometry of `ℂ^{k+1}` -/
def rowAct {k : ℕ} (V : Rqc.UG (k + 1)) : CE (k + 1) ≃ₗᵢ[ℝ] CE (k + 1) where
  toFun x := WithLp.toLp 2 (WithLp.ofLp x ᵥ* V.1)
  invFun x := WithLp.toLp 2 (WithLp.ofLp x ᵥ* star V.1)
  map_add' x y := by ext i; simp [Matrix.add_vecMul]
  map_smul' r x := by ext i; simp [Matrix.smul_vecMul]
  left_inv x := by simp [Matrix.vecMul_vecMul, Matrix.mem_unitaryGroup_iff.mp V.2]
  right_inv x := by simp [Matrix.vecMul_vecMul, Matrix.mem_unitaryGroup_iff'.mp V.2]
  norm_map' x := by
    have h1 := sum_normSq_eq_norm_sq (WithLp.ofLp x ᵥ* V.1)
    have h2 := sum_normSq_eq_norm_sq (WithLp.ofLp x)
    rw [sum_normSq_vecMul] at h1
    simp only [WithLp.toLp_ofLp] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)

theorem measurable_ofLpC {n : ℕ} : Measurable (WithLp.ofLp : CE n → (Fin n → ℂ)) :=
  (PiLp.continuous_ofLp 2 _).measurable

/-- the standard complex Gaussian on `ℂ^{k+1}` (real and imaginary parts i.i.d. `N(0,1)`) -/
def cGauss (k : ℕ) : Measure (Fin (k + 1) → ℂ) :=
  Measure.map WithLp.ofLp (stdGaussian (CE (k + 1)))

instance (k : ℕ) : IsProbabilityMeasure (cGauss k) :=
  by unfold cGauss; infer_instance

theorem measurable_vecMul {k : ℕ} (V : Rqc.UG (k + 1)) :
    Measurable fun z : Fin (k + 1) → ℂ => z ᵥ* V.1 :=
  (continuous_id.matrix_vecMul continuous_const).measurable

theorem cGauss_invariant {k : ℕ} (V : Rqc.UG (k + 1)) :
    Measure.map (fun z => z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) (cGauss k) = cGauss k := by
  rw [cGauss, Measure.map_map (measurable_vecMul V) measurable_ofLpC]
  have : (fun z : Fin (k + 1) → ℂ => z ᵥ* (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) ∘
      WithLp.ofLp = WithLp.ofLp ∘ (rowAct V) := rfl
  rw [this, ← Measure.map_map measurable_ofLpC (rowAct V).continuous.measurable, stdGaussian_map]

/-- a real orthonormal basis of `ℂ^{k+1}`: `e_j` and `i e_j` -/
def bC (k : ℕ) : OrthonormalBasis ((_ : Fin (k + 1)) × Fin 2) ℝ (CE (k + 1)) :=
  Pi.orthonormalBasis fun _ => Complex.orthonormalBasisOneI

theorem ofLp_sum_bC {k : ℕ} (x : ((_ : Fin (k + 1)) × Fin 2) → ℝ) (j : Fin (k + 1)) :
    WithLp.ofLp (∑ p, x p • bC k p) j = (x ⟨j, 0⟩ : ℂ) + (x ⟨j, 1⟩ : ℂ) * Complex.I := by
  classical
  simp [bC, Pi.orthonormalBasis_apply, Fintype.sum_sigma, Fin.sum_univ_two,
    Complex.coe_orthonormalBasisOneI, Pi.single_apply, Finset.sum_add_distrib]

/-- `z ↦ (|z_j|²/2)_j` -/
def halfNormSq {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ := fun j => Complex.normSq (z j) / 2

theorem measurable_halfNormSq {n : ℕ} : Measurable (halfNormSq (n := n)) := by
  unfold halfNormSq
  exact measurable_pi_iff.2 fun j =>
    (Complex.continuous_normSq.measurable.comp (measurable_pi_apply j)).div_const _

/-- **Law of the squared moduli of a complex Gaussian vector**: `(|z_j|²/2)_j` are i.i.d. `Exp(1)`. -/
theorem map_cGauss (k : ℕ) :
    Measure.map halfNormSq (cGauss k) = Measure.pi fun _ : Fin (k + 1) => expLaw := by
  have hsum : Measurable fun x : ((_ : Fin (k + 1)) × Fin 2) → ℝ => ∑ p, x p • bC k p := by
    fun_prop
  rw [cGauss, stdGaussian_eq_map_pi_orthonormalBasis (bC k), Measure.map_map measurable_ofLpC hsum,
    Measure.map_map measurable_halfNormSq (measurable_ofLpC.comp hsum)]
  have hcomp : halfNormSq ∘ WithLp.ofLp ∘ (fun x : ((_ : Fin (k + 1)) × Fin 2) → ℝ =>
      ∑ p, x p • bC k p) =
      (fun (y : Fin (k + 1) → Fin 2 → ℝ) j => (y j 0 ^ 2 + y j 1 ^ 2) / 2) ∘
        (MeasurableEquiv.piCurry (fun (_ : Fin (k + 1)) (_ : Fin 2) => ℝ)) := by
    ext x j
    simp only [Function.comp_apply, halfNormSq, ofLp_sum_bC, Complex.normSq_add_mul_I,
      MeasurableEquiv.coe_piCurry, Sigma.curry]
  rw [hcomp, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),
    ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_map_piCurry (fun (_ : Fin (k + 1)) (_ : Fin 2) => gaussianReal 0 1)]
  simp_rw [Measure.infinitePi_eq_pi]
  rw [Measure.pi_map_pi (fun _ => measurable_half_sq2.aemeasurable), map_gauss2]

theorem wt_eq_nrm_halfNormSq {n : ℕ} (z : Fin n → ℂ) : wt z = nrm (halfNormSq z) := by
  have : halfNormSq z = (1 / 2 : ℝ) • fun i => Complex.normSq (z i) := by
    ext i; simp [halfNormSq, div_eq_inv_mul]
  rw [this, nrm_smul (by norm_num), wt]

theorem cGauss_zero (k : ℕ) : cGauss k {0} = 0 := by
  have hsub : ({0} : Set (Fin (k + 1) → ℂ)) ⊆ halfNormSq ⁻¹' ((fun e => e 0) ⁻¹' {0}) := by
    intro z hz
    simp only [mem_singleton_iff] at hz
    simp [hz, halfNormSq]
  have hS : MeasurableSet ((fun e : Fin (k + 1) → ℝ => e 0) ⁻¹' {(0 : ℝ)}) :=
    measurable_pi_apply 0 (measurableSet_singleton 0)
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply measurable_halfNormSq hS, map_cGauss,
    ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
    (measurePreserving_eval (fun _ : Fin (k + 1) => expLaw) 0).map_eq]
  exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

/-- **S5, lintegral form.** -/
theorem lintegral_rowNormSq_haar (k : ℕ) (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ V, g (rowNormSq V) ∂Rqc.haarU =
      (k.factorial : ℝ≥0∞) * ∫⁻ x in simplexSet k, g (snocS x) := by
  rw [← lintegral_wt_eq_haar (cGauss k) cGauss_invariant (cGauss_zero k) g hg,
    ← lintegral_nrm_expLaw k g hg, ← map_cGauss k,
    lintegral_map (f := fun e => g (nrm e)) (hg.comp measurable_nrm) measurable_halfNormSq]
  simp_rw [wt_eq_nrm_halfNormSq]

/-- **S5.** For `V` Haar on `U(k+1)`, `w = (|V₀ᵢ|²)ᵢ` is uniform on the simplex
(Dirichlet(1,…,1)): its law is the image of `k! · Lebesgue` on the projected simplex
`{x ∈ ℝ^k : x ≥ 0, Σ x ≤ 1}` under `x ↦ (x, 1 - Σ x)`. -/
theorem map_rowNormSq_haar (k : ℕ) :
    Measure.map (fun V : Rqc.UG (k + 1) =>
        fun i => Complex.normSq ((V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0 i)) Rqc.haarU
      = Measure.map (fun x : Fin k → ℝ => (Fin.snoc x (1 - ∑ i, x i) : Fin (k + 1) → ℝ))
          ((k.factorial : ENNReal) • volume.restrict (simplexSet k)) := by
  change Measure.map rowNormSq Rqc.haarU = Measure.map snocS _
  ext s hs
  rw [Measure.map_apply measurable_rowNormSq hs, Measure.map_apply measurable_snocS hs,
    Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one (measurable_rowNormSq hs),
    ← lintegral_indicator_one (μ := volume.restrict (simplexSet k)) (measurable_snocS hs)]
  exact lintegral_rowNormSq_haar k (s.indicator 1) (measurable_one.indicator hs)

/-- **S5, integral form.** -/
theorem integral_rowNormSq_haar (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ) (hf : Measurable f) :
    ∫ V : Rqc.UG (k + 1),
        f (fun i => Complex.normSq ((V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0 i))
          ∂Rqc.haarU
      = (k.factorial : ℝ) * ∫ x in simplexSet k, f (Fin.snoc x (1 - ∑ i, x i)) := by
  have h : ∫ y, f y ∂(Measure.map rowNormSq Rqc.haarU) =
      ∫ y, f y ∂(Measure.map snocS ((k.factorial : ENNReal) • volume.restrict (simplexSet k))) :=
    congrArg (fun μ => ∫ y, f y ∂μ) (map_rowNormSq_haar k)
  rw [integral_map measurable_rowNormSq.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_snocS.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure] at h
  rw [ENNReal.toReal_natCast, smul_eq_mul] at h
  exact h

/-! ## Dirichlet moments

The flat Dirichlet law of `w = (|V₀ᵢ|²)ᵢ` has the moments `E ∏ wᵢ^{aᵢ} = k! ∏ aᵢ! / (k + Σ aᵢ)!` (`dirichlet_moment`). Route: the law of
`w` is that of `nrm e` for i.i.d. `Exp(1)` coordinates `e` (`lintegral_rowNormSq_eq_expLaw`, read off from the proof of
`lintegral_rowNormSq_haar`); the radial/angular factorisation `lintegral_radial_nrm_expLaw` (the proof of
`lintegral_nrm_expLaw`, which is the case `h = 1`, with the extra radial weight `h(Σe)`: shear `t = s − Σy`, scale `y = s x`,
Tonelli) gives, with `h(s) = s^K`, `E ∏ eᵢ^{aᵢ} = (k+K)! · ∫_simplex ∏ x^a` (`lintegral_prod_pow_expLaw`). -/

section dirichletMoments

open scoped ENNReal

/-- the Haar law of row `0` is the law of normalised i.i.d. `Exp(1)` variables (lintegral form;
the first two rewrites of the proof of `Rqc.HC.lintegral_rowNormSq_haar`) -/
theorem lintegral_rowNormSq_eq_expLaw (k : ℕ) (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ V, g (Rqc.HC.rowNormSq V) ∂Rqc.haarU
      = ∫⁻ e, g (Rqc.HC.nrm e) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw) := by
  rw [Rqc.HC.lintegral_rowNormSq_haar k g hg, Rqc.HC.lintegral_nrm_expLaw k g hg]

/-- radial/angular factorisation of i.i.d. `Exp(1)`: `Σe` and `nrm e` are independent, `Σe ∼ Γ(k+1)`
(generalises `Rqc.HC.lintegral_nrm_expLaw`, which is `h = 1`) -/
theorem lintegral_radial_nrm_expLaw (k : ℕ) (h : ℝ → ℝ≥0∞) (hh : Measurable h)
    (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ e, h (∑ i, e i) * g (Rqc.HC.nrm e) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = (∫⁻ s in Ioi (0 : ℝ), h s * ENNReal.ofReal (Real.exp (-s) * s ^ k))
        * ∫⁻ x in Rqc.HC.simplexSet k, g (Rqc.HC.snocS x) := by
  have hsumk1 : Measurable fun e : Fin (k + 1) → ℝ => ∑ i, e i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  set G : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun e => h (∑ i, e i) * g (Rqc.HC.nrm e) with hG
  have hGm : Measurable G := (hh.comp hsumk1).mul (hg.comp Rqc.HC.measurable_nrm)
  set I := ∫⁻ x in Rqc.HC.simplexSet k, g (Rqc.HC.snocS x)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => Rqc.HC.expLaw) (Fin.last k)).symm
  have hsum : Measurable fun y : Fin k → ℝ => ∑ i, y i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hprod : Measurable fun y : Fin k → ℝ => ∏ i, Rqc.HC.expDens (y i) :=
    Finset.measurable_prod _ fun i _ => Rqc.HC.measurable_expDens.comp (measurable_pi_apply i)
  set H : (Fin k → ℝ) → ℝ → ℝ≥0∞ := fun y s =>
    (∏ i, Rqc.HC.expDens (y i)) * Rqc.HC.expDens (s - ∑ i, y i) * G (Fin.snoc y (s - ∑ i, y i)) with hH
  have hHm : Measurable (Function.uncurry H) := by
    refine ((hprod.comp measurable_fst).mul (Rqc.HC.measurable_expDens.comp
      (measurable_snd.sub (hsum.comp measurable_fst)))).mul (hGm.comp ?_)
    exact Rqc.HC.measurable_snoc2.comp
      (measurable_fst.prodMk (measurable_snd.sub (hsum.comp measurable_fst)))
  calc ∫⁻ e, G e ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = ∫⁻ y, ∫⁻ t, G (Fin.snoc y t) ∂Rqc.HC.expLaw ∂(Measure.pi fun _ : Fin k => Rqc.HC.expLaw) := by
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
          lintegral_prod_symm
            (fun p => G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm p))
            (hGm.comp (MeasurableEquiv.measurable _)).aemeasurable]
        simp only [Rqc.HC.piFinSuccAbove_last_symm]
    _ = ∫⁻ y, (∏ i, Rqc.HC.expDens (y i)) * ∫⁻ t, Rqc.HC.expDens t * G (Fin.snoc y t) := by
        rw [Rqc.HC.pi_expLaw, lintegral_withDensity_eq_lintegral_mul _ hprod
          (g := fun y => ∫⁻ t, G (Fin.snoc y t) ∂Rqc.HC.expLaw)
          (Measurable.lintegral_prod_right' (hGm.comp (Rqc.HC.measurable_snoc2)))]
        refine lintegral_congr fun y => ?_
        simp only [Pi.mul_apply]
        congr 1
        rw [Rqc.HC.expLaw, lintegral_withDensity_eq_lintegral_mul _ Rqc.HC.measurable_expDens
          (g := fun t => G (Fin.snoc y t))
          (hGm.comp (Rqc.HC.measurable_snoc2.comp (measurable_const.prodMk measurable_id)))]
        rfl
    _ = ∫⁻ y, ∫⁻ s, H y s := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_sub_right_eq_self _ (∑ i, y i), ← lintegral_const_mul]
        · simp only [hH, mul_assoc]
        · exact (Rqc.HC.measurable_expDens.comp (measurable_id.sub_const _)).mul
            (hGm.comp (Rqc.HC.measurable_snoc2.comp (measurable_const.prodMk (measurable_id.sub_const _))))
    _ = ∫⁻ s, ∫⁻ y, H y s := lintegral_lintegral_swap hHm.aemeasurable
    _ = ∫⁻ s, (Ioi (0:ℝ)).indicator
          (fun s => h s * ENNReal.ofReal (Real.exp (-s) * s ^ k) * I) s := by
        refine lintegral_congr_ae ?_
        have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [h0] with s hs0
        rcases lt_or_gt_of_ne hs0 with hs | hs
        · rw [indicator_of_notMem (show s ∉ Ioi 0 from fun h => lt_asymm hs h)]
          refine (lintegral_congr fun y => ?_).trans lintegral_zero
          simp only [hH]
          have hne : ¬ ((∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s) := by
            rintro ⟨h1, h2⟩
            have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => h1 i
            linarith
          rw [Rqc.HC.dens_eq, ite_eq_right hne, zero_mul]
        · rw [indicator_of_mem (show s ∈ Ioi 0 from hs),
            Rqc.HC.lintegral_eq_smul hs.ne' (fun y => H y s) (hHm.comp (measurable_id.prodMk measurable_const))]
          have hpt : ∀ x : Fin k → ℝ, H (s • x) s =
              (Rqc.HC.simplexSet k).indicator
                (fun x => ENNReal.ofReal (Real.exp (-s)) * (h s * g (Rqc.HC.snocS x))) x := by
            intro x
            have hsn : (Fin.snoc (s • x) (s - ∑ i, (s • x) i) : Fin (k + 1) → ℝ) = s • Rqc.HC.snocS x := by
              ext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [Rqc.HC.snocS, Finset.mul_sum, mul_sub]
              · simp [Rqc.HC.snocS]
            have hcond : ((∀ i, 0 ≤ (s • x) i) ∧ ∑ i, (s • x) i ≤ s) ↔ x ∈ Rqc.HC.simplexSet k := by
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Rqc.HC.simplexSet, mem_ofPred_eq]
              refine and_congr (forall_congr' fun i => ?_) ?_
              · exact mul_nonneg_iff_of_pos_left hs
              · constructor <;> intro h <;> nlinarith
            have hsS : ∑ i, (s • Rqc.HC.snocS x) i = s := by
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Rqc.HC.sum_snocS, mul_one]
            simp only [hH]
            rw [Rqc.HC.dens_eq, hsn]
            simp only [hG]
            rw [hsS, Rqc.HC.nrm_smul hs.ne', Rqc.HC.nrm_of_sum_eq_one _ (Rqc.HC.sum_snocS x)]
            by_cases hx : x ∈ Rqc.HC.simplexSet k
            · rw [ite_eq_left (hcond.2 hx), indicator_of_mem hx]
            · rw [ite_eq_right (fun h => hx (hcond.1 h)), indicator_of_notMem hx, zero_mul]
          simp_rw [hpt]
          rw [lintegral_indicator (Rqc.HC.measurableSet_simplexSet k),
            lintegral_const_mul (f := fun x => h s * g (Rqc.HC.snocS x)) _
              (measurable_const.mul (hg.comp Rqc.HC.measurable_snocS)),
            lintegral_const_mul (f := fun x => g (Rqc.HC.snocS x)) _ (hg.comp Rqc.HC.measurable_snocS),
            abs_of_pos (pow_pos hs k), ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
    _ = (∫⁻ s in Ioi (0 : ℝ), h s * ENNReal.ofReal (Real.exp (-s) * s ^ k)) * I := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const]
        exact hh.mul (Measurable.ennreal_ofReal ((Real.measurable_exp.comp measurable_neg).mul
          (measurable_id.pow_const k)))

/-- `E ∏ e_i^{a_i} = ∏ a_i!` for i.i.d. `Exp(1)` (`Rqc.HC.lintegral_pi_prod`, `Rqc.HC.lintegral_gamma_nat`) -/
theorem lintegral_prod_pow_expLaw (k : ℕ) (a : Fin (k + 1) → ℕ) :
    ∫⁻ e, ∏ i, ENNReal.ofReal (e i ^ a i) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = ∏ i, ((a i).factorial : ℝ≥0∞) := by
  rw [Rqc.HC.lintegral_pi_prod Rqc.HC.expLaw (k + 1) (fun i t => ENNReal.ofReal (t ^ a i))
    (fun i => (measurable_id.pow_const _).ennreal_ofReal)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Rqc.HC.expLaw, lintegral_withDensity_eq_lintegral_mul _ Rqc.HC.measurable_expDens
    (g := fun t => ENNReal.ofReal (t ^ a i)) (measurable_id.pow_const _).ennreal_ofReal]
  have hpt : ∀ t : ℝ, (Rqc.HC.expDens * fun t => ENNReal.ofReal (t ^ a i)) t
      = (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * t ^ a i)) t := by
    intro t
    by_cases ht : t ∈ Ici (0 : ℝ)
    · simp only [Pi.mul_apply, Rqc.HC.expDens, indicator_of_mem ht, ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp only [Pi.mul_apply, Rqc.HC.expDens, indicator_of_notMem ht, zero_mul]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici,
    Rqc.HC.lintegral_gamma_nat]

/-- **Dirichlet moments**: for `V` Haar on `U(k+1)` and `w = (|V₀ᵢ|²)ᵢ`,
`E ∏ w_i^{a_i} = k! ∏ a_i! / (k + Σ a_i)!` -/
theorem dirichlet_moment (k : ℕ) (a : Fin (k + 1) → ℕ) :
    ∫ V, ∏ i, Rqc.HC.rowNormSq V i ^ a i ∂Rqc.haarU
      = (k.factorial : ℝ) * (∏ i, ((a i).factorial : ℝ)) / ((k + ∑ i, a i).factorial : ℝ) := by
  set K := ∑ i, a i with hK
  set g : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (∏ i, x i ^ a i) with hg
  have hgm : Measurable g :=
    (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).ennreal_ofReal
  set I := ∫⁻ x in Rqc.HC.simplexSet k, g (Rqc.HC.snocS x) with hI
  -- the Haar side
  have hA : ∫⁻ V, g (Rqc.HC.rowNormSq V) ∂Rqc.haarU = (k.factorial : ℝ≥0∞) * I :=
    Rqc.HC.lintegral_rowNormSq_haar k g hgm
  -- the exponential side
  have hB := lintegral_radial_nrm_expLaw k (fun s => ENNReal.ofReal (s ^ K))
    (measurable_id.pow_const _).ennreal_ofReal g hgm
  have hrad : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ K) * ENNReal.ofReal (Real.exp (-s) * s ^ k)
      = ((k + K).factorial : ℝ≥0∞) := by
    rw [← Rqc.HC.lintegral_gamma_nat (k + K)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hs) _)]
    congr 1
    ring
  have hlhs : ∫⁻ e, ENNReal.ofReal ((∑ i, e i) ^ K) * g (Rqc.HC.nrm e)
        ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = ∫⁻ e, ∏ i, ENNReal.ofReal (e i ^ a i) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw) := by
    have hprod : Measurable fun y : Fin (k + 1) → ℝ => ∏ i, Rqc.HC.expDens (y i) :=
      Finset.measurable_prod _ fun i _ => Rqc.HC.measurable_expDens.comp (measurable_pi_apply i)
    rw [Rqc.HC.pi_expLaw, lintegral_withDensity_eq_lintegral_mul _ hprod
        (g := fun e => ENNReal.ofReal ((∑ i, e i) ^ K) * g (Rqc.HC.nrm e))
        (((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).pow_const _).ennreal_ofReal.mul
          (hgm.comp Rqc.HC.measurable_nrm)),
      lintegral_withDensity_eq_lintegral_mul _ hprod
        (g := fun e => ∏ i, ENNReal.ofReal (e i ^ a i))
        (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).pow_const _).ennreal_ofReal)]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    by_cases hy : ∀ i, 0 ≤ y i
    · congr 1
      set S := ∑ i, y i with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hy i
      have hmul : ∀ i, S * (y i / S) = y i := by
        intro i
        by_cases h0 : S = 0
        · have : y i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy j)).1 h0 i (Finset.mem_univ _)
          simp [this]
        · exact mul_div_cancel₀ _ h0
      simp only [hg, Rqc.HC.nrm]
      rw [← hS, ← ENNReal.ofReal_mul (pow_nonneg hS0 _), ← ENNReal.ofReal_prod_of_nonneg
          (fun i _ => pow_nonneg (hy i) _), hK, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      simp_rw [← mul_pow, hmul]
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      have : Rqc.HC.expDens (y i) = 0 := indicator_of_notMem (show y i ∉ Ici 0 by simpa using hi) _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) this, zero_mul, zero_mul]
  rw [hlhs, lintegral_prod_pow_expLaw, hrad] at hB
  -- `I = ∏ a! / (k+K)!`
  have hIeq : I = (∏ i, ((a i).factorial : ℝ≥0∞)) / ((k + K).factorial : ℝ≥0∞) :=
    (ENNReal.eq_div_iff (by exact_mod_cast (Nat.factorial_pos _).ne') (ENNReal.natCast_ne_top _)).2
      hB.symm
  have hnn : 0 ≤ᵐ[Rqc.haarU] fun V : Rqc.UG (k + 1) => ∏ i, Rqc.HC.rowNormSq V i ^ a i :=
    Filter.Eventually.of_forall fun V => Finset.prod_nonneg fun i _ =>
      pow_nonneg (Complex.normSq_nonneg _) _
  rw [integral_eq_lintegral_of_nonneg_ae hnn
      ((Finset.measurable_prod _ fun i _ =>
        ((measurable_pi_apply i).comp Rqc.HC.measurable_rowNormSq).pow_const _).aestronglyMeasurable)]
  change (∫⁻ V, g (Rqc.HC.rowNormSq V) ∂Rqc.haarU).toReal = _
  rw [hA, hIeq, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_natCast]
  ring

end dirichletMoments

end Rqc.HC
