import RqcLean.Matrix.Functions.NegativePart
import RqcLean.Entropy.Klein
import RqcLean.Matrix.Functions.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Frenkel's integral formula for the relative entropy

For positive definite `ρ, σ` (any finite index type, any traces) we prove Frenkel's formula
(P. E. Frenkel, Quantum 7, 1102 (2023), arXiv 2208.12194, eq. (1))

  `D(ρ‖σ) = re tr(ρ − σ) + ∫_ℝ tr₋((1 − t) ρ + t σ) dt / (|t| (t − 1)²)`

(`Drel_eq_frenkel`, with integrability `integrable_frenkel`; both in `frenkel_integral`), and deduce
the data processing inequality for positive trace-preserving maps (`Drel_map_le`) and joint convexity
(`Drel_convex_comb_le`) from the monotonicity and convexity of `tr₋` (`RqcLean/Matrix/Functions/NegativePart`).

The proof does not follow Frenkel's residue computation. It is real-variable:
* **Layer cake** (`ofReal_negTrace_eq_lintegral`): `tr₋ Y = ∫₀^∞ negCount(Y + r) dr`, where `negCount X` is the
  number of negative eigenvalues, defined as the largest dimension of a negative subspace (`negCount`,
  `negCount_eq_card`).
* **Sylvester's law of inertia** (`negCount_conj`): `negCount(C X Cᴴ) = negCount X` for invertible `C`. Hence for
  `M = σ^{-1/2} ρ σ^{-1/2}` with eigenvalues `μⱼ`, `negCount((1 − t) ρ + t σ) = #{j | (1 − t) μⱼ + t < 0}`, and the
  scalar integral `lintegral_frenkelWeight_ite` gives the **level identity** (`lintegral_negCount_conj_pencil`,
  `lintegral_negCount_frame`): `∫ negCount((1 − t) ρ + t σ) dt/(|t|(t − 1)²) = Σⱼ (μⱼ − 1 − log μⱼ)`.
* **Tonelli** in `(t, r)` (joint measurability via `measurable_negCount_pencil`: `negCount` is a limit of
  difference quotients of the continuous, convex function `(t, r) ↦ tr₋((1 − t) ρ + t σ + r)`), and
* the `r`-integral of the level identity at `(ρ + r, σ + r)`, computed by the fundamental theorem of calculus
  (`integral_frenkelLevel`), which gives `D(ρ‖σ) − re tr(ρ − σ)`.

Other results: `negTrace_conjDiag`, `det_conjDiag`, `posDef_conjDiag`, `posDef_convex_comb`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## `tr₋` in a fixed unitary frame -/

/-- `U diag(x) Uᴴ + U diag(y) Uᴴ = U diag(x + y) Uᴴ` -/
theorem conjDiag_add (U : Mat) (x y : ι → ℝ) :
    conjDiag U x + conjDiag U y = conjDiag U (fun i => x i + y i) := by
  unfold conjDiag
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  congr 3; funext i; push_cast; rfl

/-- `tr₋(V diag(x) Vᴴ) = Σᵢ max(−xᵢ, 0)` for unitary `V` -/
theorem negTrace_conjDiag {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) (x : ι → ℝ) :
    negTrace (conjDiag V x) = ∑ i, max (-x i) 0 := by
  have hX : (conjDiag V x).IsHermitian := conjTranspose_conjDiag V x
  refine le_antisymm ?_ ?_
  · have h := negTrace_le (X := conjDiag V x)
      (posSemidef_conjDiag V (x := fun i => max (-x i) 0) fun i => le_max_right _ _) (by
        rw [conjDiag_add]
        exact posSemidef_conjDiag V fun i => by
          rcases le_total 0 (x i) with h | h
          · rw [max_eq_right (by linarith)]; linarith
          · rw [max_eq_left (by linarith)]; linarith)
    rwa [trace_conjDiag hV, Complex.ofReal_re] at h
  · have hP : (conjDiag V (fun i => if x i < 0 then 1 else 0)).PosSemidef :=
      posSemidef_conjDiag V fun i => by split_ifs <;> norm_num
    have hP1 : (1 - conjDiag V (fun i => if x i < 0 then 1 else 0)).PosSemidef := by
      rw [← conjDiag_one hV, conjDiag_sub]
      exact posSemidef_conjDiag V fun i => by split_ifs <;> norm_num
    have h := neg_re_trace_mul_le_negTrace hX hP hP1
    rw [trace_mul_conjDiag hV rfl, Complex.ofReal_re] at h
    refine le_trans (le_of_eq ?_) h
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith [not_lt.mp h])]; ring

/-! ## Counting negative eigenvalues; Sylvester's law of inertia -/

/-- `W` is a negative subspace of `X`: `re ⟨v, X v⟩ < 0` for every nonzero `v ∈ W` -/
def IsNegSubspace (X : Mat) (W : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ v ∈ W, v ≠ 0 → (star v ⬝ᵥ (X *ᵥ v)).re < 0

/-- the **number of negative eigenvalues** of `X`, defined as the largest dimension of a negative subspace
(`negCount_eq_card` gives the eigenvalue count for Hermitian `X`) -/
def negCount (X : Mat) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℂ (ι → ℂ), IsNegSubspace X W ∧ k ≤ Module.finrank ℂ W}

omit [DecidableEq ι] in
theorem bddAbove_negCount_set (X : Mat) :
    BddAbove {k : ℕ | ∃ W : Submodule ℂ (ι → ℂ), IsNegSubspace X W ∧ k ≤ Module.finrank ℂ W} := by
  refine ⟨Fintype.card ι, ?_⟩
  rintro k ⟨W, -, hk⟩
  exact hk.trans ((Submodule.finrank_le W).trans (by rw [Module.finrank_fintype_fun_eq_card]))

omit [DecidableEq ι] in
theorem finrank_le_negCount {X : Mat} {W : Submodule ℂ (ι → ℂ)} (hW : IsNegSubspace X W) :
    Module.finrank ℂ W ≤ negCount X :=
  le_csSup (bddAbove_negCount_set X) ⟨W, hW, le_rfl⟩

omit [DecidableEq ι] in
theorem negCount_le {X : Mat} {n : ℕ}
    (h : ∀ W : Submodule ℂ (ι → ℂ), IsNegSubspace X W → Module.finrank ℂ W ≤ n) : negCount X ≤ n := by
  refine csSup_le ⟨0, ⊥, fun v hv hv0 => absurd ((Submodule.mem_bot ℂ).mp hv) hv0, Nat.zero_le _⟩ ?_
  rintro k ⟨W, hW, hk⟩
  exact hk.trans (h W hW)

omit [DecidableEq ι] in
/-- `⟨Cᴴ v, X Cᴴ v⟩ = ⟨v, (C X Cᴴ) v⟩` -/
theorem star_dotProduct_conj (X C : Mat) (v : ι → ℂ) :
    star (Cᴴ *ᵥ v) ⬝ᵥ (X *ᵥ (Cᴴ *ᵥ v)) = star v ⬝ᵥ ((C * X * Cᴴ) *ᵥ v) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem negCount_conj_le (X : Mat) {C : Mat} (hC : IsUnit C.det) :
    negCount (C * X * Cᴴ) ≤ negCount X := by
  refine negCount_le fun W hW => ?_
  have hinj : Function.Injective (Cᴴ).mulVecLin := by
    have : IsUnit Cᴴ := (isUnit_iff_isUnit_det _).mpr (by rw [det_conjTranspose]; exact hC.star)
    exact mulVec_injective_iff_isUnit.mpr this
  rw [(Submodule.equivMapOfInjective _ hinj W).finrank_eq]
  refine finrank_le_negCount ?_
  intro u hu hne
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
  have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
  have h := hW v hv hv0
  rw [mulVecLin_apply, star_dotProduct_conj]
  exact h

/-- **Sylvester's law of inertia** (negative index): `negCount (C X Cᴴ) = negCount X` for invertible `C` -/
theorem negCount_conj (X : Mat) {C : Mat} (hC : IsUnit C.det) : negCount (C * X * Cᴴ) = negCount X := by
  refine le_antisymm (negCount_conj_le X hC) ?_
  have h := negCount_conj_le (C * X * Cᴴ) (C := C⁻¹) (isUnit_nonsing_inv_det C hC)
  have hCH : IsUnit (Cᴴ).det := by rw [det_conjTranspose]; exact hC.star
  have e : C⁻¹ * (C * X * Cᴴ) * C⁻¹ᴴ = X := by
    rw [conjTranspose_nonsing_inv]
    calc C⁻¹ * (C * X * Cᴴ) * (Cᴴ)⁻¹ = (C⁻¹ * C) * X * (Cᴴ * (Cᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [nonsing_inv_mul _ hC, mul_nonsing_inv _ hCH, Matrix.one_mul, Matrix.mul_one]
  rwa [e] at h

/-- `re ⟨v, diag(x) v⟩ = Σᵢ xᵢ |vᵢ|²` -/
theorem re_star_dotProduct_diagonal (x : ι → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (diagonal (fun i => (x i : ℂ)) *ᵥ v)).re = ∑ i, x i * Complex.normSq (v i) := by
  simp only [dotProduct, mulVec_diagonal, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re, Complex.normSq_apply]
  ring

/-- the vectors supported on `{i | p i}` -/
def supportedOn (p : ι → Prop) [DecidablePred p] : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker (LinearMap.funLeft ℂ ℂ (Subtype.val : {i // ¬ p i} → ι))

omit [Fintype ι] [DecidableEq ι] in
theorem mem_supportedOn {p : ι → Prop} [DecidablePred p] {v : ι → ℂ} :
    v ∈ supportedOn p ↔ ∀ i, ¬ p i → v i = 0 := by
  simp only [supportedOn, LinearMap.mem_ker, funext_iff, LinearMap.funLeft_apply, Pi.zero_apply,
    Subtype.forall]

omit [DecidableEq ι] in
theorem card_le_finrank_supportedOn (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card ≤ Module.finrank ℂ (supportedOn p) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.funLeft ℂ ℂ (Subtype.val : {i // ¬ p i} → ι))
  have h2 : Module.finrank ℂ (LinearMap.range (LinearMap.funLeft ℂ ℂ (Subtype.val : {i // ¬ p i} → ι)))
      ≤ Fintype.card {i // ¬ p i} :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [Fintype.card_subtype] at h2
  rw [Finset.card_univ] at h3
  unfold supportedOn
  omega

/-- `negCount (diag x) = #{i | xᵢ < 0}` -/
theorem negCount_diagonal (x : ι → ℝ) :
    negCount (diagonal (fun i => (x i : ℂ))) = (Finset.univ.filter (fun i => x i < 0)).card := by
  refine le_antisymm (negCount_le fun W hW => ?_) ?_
  · by_contra hlt
    push Not at hlt
    have hU := card_le_finrank_supportedOn (ι := ι) (fun i => ¬ x i < 0)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (supportedOn (fun i => ¬ x i < 0))
    have hsup : Module.finrank ℂ ↥(W ⊔ supportedOn (fun i => ¬ x i < 0)) ≤ Fintype.card ι :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => x i < 0)
    rw [Finset.card_univ] at hc
    have hpos : Module.finrank ℂ ↥(W ⊓ supportedOn (fun i => ¬ x i < 0)) ≠ 0 := by omega
    rw [Ne, Submodule.finrank_eq_zero] at hpos
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
    have h1 := hW v (Submodule.mem_inf.mp hv).1 hv0
    have h2 := mem_supportedOn.mp (Submodule.mem_inf.mp hv).2
    rw [re_star_dotProduct_diagonal] at h1
    have : 0 ≤ ∑ i, x i * Complex.normSq (v i) := Finset.sum_nonneg fun i _ => by
      by_cases hi : x i < 0
      · rw [h2 i (not_not.mpr hi)]; simp
      · exact mul_nonneg (not_lt.mp hi) (Complex.normSq_nonneg _)
    linarith
  · refine le_trans (card_le_finrank_supportedOn (fun i => x i < 0)) (finrank_le_negCount ?_)
    intro v hv hv0
    rw [re_star_dotProduct_diagonal]
    have h2 := mem_supportedOn.mp hv
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    have hxj : x j < 0 := by by_contra h; exact hj (h2 j h)
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => x i * Complex.normSq (v i))
      (g := fun _ => (0 : ℝ)) (fun i _ => by
        by_cases hi : x i < 0
        · nlinarith [Complex.normSq_nonneg (v i)]
        · rw [h2 i hi]; simp)
      ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos hxj (Complex.normSq_pos.mpr hj)⟩
    simpa using this

/-- `negCount (V diag(x) Vᴴ) = #{i | xᵢ < 0}` for unitary `V` -/
theorem negCount_conjDiag {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) (x : ι → ℝ) :
    negCount (conjDiag V x) = (Finset.univ.filter (fun i => x i < 0)).card := by
  have hdet : IsUnit V.det := isUnit_det_of_right_inverse (mul_conjTranspose_self_of_mem_unitaryGroup hV)
  unfold conjDiag
  rw [negCount_conj _ hdet, negCount_diagonal]

/-- for Hermitian `X`, `negCount X` is the number of negative eigenvalues -/
theorem negCount_eq_card {X : Mat} (hX : X.IsHermitian) :
    negCount X = (Finset.univ.filter (fun i => hX.eigenvalues i < 0)).card := by
  have e : X = conjDiag (hX.eigenvectorUnitary : Mat) hX.eigenvalues := spec_eq hX
  conv_lhs => rw [e]
  exact negCount_conjDiag hX.eigenvectorUnitary.2 _

/-! ## The scalar integrals -/

section Scalar
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Frenkel's weight `1/(|t| (t − 1)²)` -/
def frenkelWeight (t : ℝ) : ℝ := (|t| * (t - 1) ^ 2)⁻¹

theorem frenkelWeight_nonneg (t : ℝ) : 0 ≤ frenkelWeight t := inv_nonneg.mpr (by positivity)

theorem measurable_frenkelWeight : Measurable frenkelWeight := by
  unfold frenkelWeight; fun_prop

/-- the antiderivative `−log(1 + b/u) + b/(u + b)` of `1/(u (u + b)²)`, for `b² = 1` -/
theorem hasDerivAt_frenkelPrim {b t : ℝ} (hb : b ^ 2 = 1) (ht : 0 < t) (htb : 0 < t + b) :
    HasDerivAt (fun u => -Real.log (1 + b * u⁻¹) + b * (u + b)⁻¹) ((t * (t + b) ^ 2)⁻¹) t := by
  have h1 : HasDerivAt (fun u => 1 + b * u⁻¹) (b * -(t ^ 2)⁻¹) t :=
    ((hasDerivAt_inv ht.ne').const_mul b).const_add 1
  have hpos : 1 + b * t⁻¹ = (t + b) / t := by field_simp
  have hne : 1 + b * t⁻¹ ≠ 0 := by rw [hpos]; positivity
  have h3 : HasDerivAt (fun u => b * (u + b)⁻¹) (b * (-1 / (t + b) ^ 2)) t :=
    (((hasDerivAt_id' t).add_const b).inv htb.ne').const_mul b
  convert (h1.log hne).neg.add h3 using 1
  rw [hpos]
  field_simp
  linear_combination (-1 : ℝ) * hb

theorem integral_Ioi_frenkelPrim {b c : ℝ} (hb : b ^ 2 = 1) (hc : 0 < c) (hcb : 0 < c + b) :
    IntegrableOn (fun t => (t * (t + b) ^ 2)⁻¹) (Ioi c) ∧
      ∫ t in Ioi c, (t * (t + b) ^ 2)⁻¹ = Real.log (1 + b * c⁻¹) - b * (c + b)⁻¹ := by
  have hderiv : ∀ t ∈ Ici c, HasDerivAt (fun u => -Real.log (1 + b * u⁻¹) + b * (u + b)⁻¹)
      ((t * (t + b) ^ 2)⁻¹) t := fun t ht =>
    hasDerivAt_frenkelPrim hb (hc.trans_le ht) (by linarith [ht.out])
  have hpos : ∀ t ∈ Ioi c, 0 ≤ (t * (t + b) ^ 2)⁻¹ := fun t ht =>
    inv_nonneg.mpr (mul_nonneg (hc.trans ht).le (sq_nonneg _))
  have hlim : Tendsto (fun u => -Real.log (1 + b * u⁻¹) + b * (u + b)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 + b * u⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.const_mul b).const_add 1
    have h2 : Tendsto (fun u : ℝ => Real.log (1 + b * u⁻¹)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h
      exact h
    have h3 : Tendsto (fun u : ℝ => b * (u + b)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ b tendsto_id)).const_mul b
    simpa using h2.neg.add h3
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  ring

/-- `∫⁻_{Ioi c} 1/(t (t + b)²) = log(1 + b/c) − b/(c + b)` for `b² = 1` -/
theorem lintegral_Ioi_frenkelPrim {b c : ℝ} (hb : b ^ 2 = 1) (hc : 0 < c) (hcb : 0 < c + b) :
    ∫⁻ t in Ioi c, ENNReal.ofReal ((t * (t + b) ^ 2)⁻¹)
      = ENNReal.ofReal (Real.log (1 + b * c⁻¹) - b * (c + b)⁻¹) := by
  obtain ⟨hi, he⟩ := integral_Ioi_frenkelPrim hb hc hcb
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact inv_nonneg.mpr (mul_nonneg (hc.trans ht).le (sq_nonneg _))

/-- **Scalar Frenkel integral**: `∫ 1[(1 − t) μ + t < 0] dt/(|t| (t − 1)²) = μ − 1 − log μ` for `μ > 0` -/
theorem lintegral_frenkelWeight_ite {μ : ℝ} (hμ : 0 < μ) :
    ∫⁻ t, ENNReal.ofReal (frenkelWeight t) * (if (1 - t) * μ + t < 0 then 1 else 0)
      = ENNReal.ofReal (μ - 1 - Real.log μ) := by
  rcases lt_trichotomy μ 1 with h1 | rfl | h1
  · -- `μ < 1`: the set is `t < −μ/(1 − μ)`; reflect `t ↦ −t`
    set c := μ / (1 - μ) with hc_def
    have hc : 0 < c := div_pos hμ (by linarith)
    rw [← lintegral_neg_eq_self]
    have e : (fun t : ℝ => ENNReal.ofReal (frenkelWeight (-t)) *
        (if (1 - -t) * μ + -t < 0 then (1 : ℝ≥0∞) else 0))
        = (Ioi c).indicator (fun t => ENNReal.ofReal ((t * (t + 1) ^ 2)⁻¹)) := by
      funext t
      have hiff : (1 - -t) * μ + -t < 0 ↔ c < t := by
        rw [hc_def, div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
      by_cases ht : c < t
      · have ht0 : 0 < t := hc.trans ht
        have hcond := hiff.mpr ht
        simp only [hcond, ↓reduceIte]
        rw [indicator_of_mem (show t ∈ Ioi c from ht), mul_one, frenkelWeight, abs_neg, abs_of_pos ht0]
        congr 2; ring
      · have hcond : ¬ ((1 - -t) * μ + -t < 0) := fun h => ht (hiff.mp h)
        simp only [hcond, ↓reduceIte]
        rw [indicator_of_notMem (show t ∉ Ioi c from ht), mul_zero]
    simp only [e]
    rw [lintegral_indicator measurableSet_Ioi, lintegral_Ioi_frenkelPrim (by norm_num) hc (by linarith)]
    congr 1
    have e1 : 1 + 1 * c⁻¹ = μ⁻¹ := by rw [hc_def]; field_simp; ring
    have e2 : (c + 1)⁻¹ = 1 - μ := by
      rw [hc_def]; field_simp; ring
    rw [e1, e2, Real.log_inv]; ring
  · have : ∀ t : ℝ, ¬ (1 - t) * 1 + t < 0 := fun t => by linarith
    simp only [this, ↓reduceIte, mul_zero, MeasureTheory.lintegral_zero]
    simp
  · -- `μ > 1`: the set is `t > μ/(μ − 1)`
    set c := μ / (μ - 1) with hc_def
    have hc1 : 1 < c := by rw [hc_def, lt_div_iff₀ (by linarith)]; linarith
    have e : (fun t : ℝ => ENNReal.ofReal (frenkelWeight t) *
        (if (1 - t) * μ + t < 0 then (1 : ℝ≥0∞) else 0))
        = (Ioi c).indicator (fun t => ENNReal.ofReal ((t * (t + -1) ^ 2)⁻¹)) := by
      funext t
      have hiff : (1 - t) * μ + t < 0 ↔ c < t := by
        rw [hc_def, div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
      by_cases ht : c < t
      · have ht0 : 0 < t := by linarith
        have hcond := hiff.mpr ht
        simp only [hcond, ↓reduceIte]
        rw [indicator_of_mem (show t ∈ Ioi c from ht), mul_one, frenkelWeight, abs_of_pos ht0, sub_eq_add_neg]
      · have hcond : ¬ ((1 - t) * μ + t < 0) := fun h => ht (hiff.mp h)
        simp only [hcond, ↓reduceIte]
        rw [indicator_of_notMem (show t ∉ Ioi c from ht), mul_zero]
    rw [show (fun t : ℝ => ENNReal.ofReal (frenkelWeight t) *
        (if (1 - t) * μ + t < 0 then (1 : ℝ≥0∞) else 0)) = _ from e]
    rw [lintegral_indicator measurableSet_Ioi,
      lintegral_Ioi_frenkelPrim (by norm_num) (by linarith) (by linarith)]
    congr 1
    have e1 : 1 + -1 * c⁻¹ = μ⁻¹ := by rw [hc_def]; field_simp; ring
    have e2 : (c + -1)⁻¹ = μ - 1 := by
      rw [hc_def]; field_simp; ring
    rw [e1, e2, Real.log_inv]; ring

/-- `∫₀^∞ 1[a + r < 0] dr = max(−a, 0)` -/
theorem lintegral_Ioi_ite_lt (a : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), (if a + r < 0 then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (max (-a) 0) := by
  have e : (fun r : ℝ => if a + r < 0 then (1 : ℝ≥0∞) else 0) = (Iio (-a)).indicator 1 := by
    funext r
    by_cases h : a + r < 0
    · simp only [h, ↓reduceIte]
      rw [indicator_of_mem (show r ∈ Iio (-a) from by simp only [mem_Iio]; linarith)]; rfl
    · simp only [h, ↓reduceIte]
      rw [indicator_of_notMem (show r ∉ Iio (-a) from by simp only [mem_Iio]; linarith)]
  rw [e, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  rcases le_total 0 (-a) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

/-- the right difference quotient of `y ↦ max(−y, 0)` tends to `1[y < 0]` -/
theorem tendsto_diffQuot_max (y : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (max (-y) 0 - max (-(y + 1 / ((n : ℝ) + 1))) 0)) atTop
      (𝓝 (if y < 0 then 1 else 0)) := by
  by_cases hy : y < 0
  · rw [show (if y < 0 then (1 : ℝ) else 0) = 1 from by simp [hy]]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (neg_pos.mpr hy))]
      with n hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp
    ring
  · rw [show (if y < 0 then (1 : ℝ) else 0) = 0 from by simp [hy]]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    show (0 : ℝ) = ((n : ℝ) + 1) * (max (-y) 0 - max (-(y + 1 / ((n : ℝ) + 1))) 0)
    have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [max_eq_right (by linarith [not_lt.mp hy]), max_eq_right (by linarith [not_lt.mp hy])]
    ring

end Scalar

/-! ## Layer cake, continuity and measurability along the pencil -/

section Pencil
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- `Y + r = V diag(λ + r) Vᴴ` in the eigenframe of a Hermitian `Y` -/
theorem add_smul_one_eq_conjDiag {Y : Mat} (hY : Y.IsHermitian) (r : ℝ) :
    Y + r • (1 : Mat) = conjDiag (hY.eigenvectorUnitary : Mat) (fun i => hY.eigenvalues i + r) := by
  rw [real_smul_eq, ← conjDiag_add_smul_one hY.eigenvectorUnitary.2]
  exact congrArg (· + _) (spec_eq hY)

theorem negTrace_add_smul_one {Y : Mat} (hY : Y.IsHermitian) (r : ℝ) :
    negTrace (Y + r • (1 : Mat)) = ∑ i, max (-(hY.eigenvalues i + r)) 0 := by
  rw [add_smul_one_eq_conjDiag hY, negTrace_conjDiag hY.eigenvectorUnitary.2]

theorem negCount_add_smul_one {Y : Mat} (hY : Y.IsHermitian) (r : ℝ) :
    (negCount (Y + r • (1 : Mat)) : ℝ) = ∑ i, if hY.eigenvalues i + r < 0 then (1 : ℝ) else 0 := by
  rw [add_smul_one_eq_conjDiag hY, negCount_conjDiag hY.eigenvectorUnitary.2, Finset.card_filter]
  push_cast; rfl

/-- **Layer cake** for `tr₋`: `tr₋ Y = ∫₀^∞ negCount (Y + r) dr` -/
theorem ofReal_negTrace_eq_lintegral {Y : Mat} (hY : Y.IsHermitian) :
    ENNReal.ofReal (negTrace Y) = ∫⁻ r in Ioi (0:ℝ), (negCount (Y + r • (1 : Mat)) : ℝ≥0∞) := by
  have e : ∀ r : ℝ, (negCount (Y + r • (1 : Mat)) : ℝ≥0∞)
      = ∑ i, if hY.eigenvalues i + r < 0 then (1 : ℝ≥0∞) else 0 := fun r => by
    rw [add_smul_one_eq_conjDiag hY, negCount_conjDiag hY.eigenvectorUnitary.2, Finset.card_filter]
    push_cast; rfl
  simp_rw [e]
  rw [lintegral_finsetSum _ (fun i _ => ?_), negTrace_eq_sum hY,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
  · exact Finset.sum_congr rfl fun i _ => (lintegral_Ioi_ite_lt _).symm
  · exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      measurable_const

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_pencil {ρ σ : Mat} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (t : ℝ) :
    ((1 - t) • ρ + t • σ).IsHermitian :=
  (hρ.smul (IsSelfAdjoint.all _)).add (hσ.smul (IsSelfAdjoint.all _))

/-- `(t, r) ↦ tr₋((1 − t) ρ + t σ + r)` is continuous (it is convex on `ℝ²`) -/
theorem continuous_negTrace_pencil {ρ σ : Mat} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Continuous fun p : ℝ × ℝ => negTrace ((1 - p.1) • ρ + p.1 • σ + p.2 • (1 : Mat)) := by
  have hH : ∀ p : ℝ × ℝ, ((1 - p.1) • ρ + p.1 • σ + p.2 • (1 : Mat)) ∈ {X : Mat | X.IsHermitian} :=
    fun p => (isHermitian_pencil hρ hσ p.1).add (isHermitian_one.smul (IsSelfAdjoint.all _))
  have hconv : ConvexOn ℝ univ
      (fun p : ℝ × ℝ => negTrace ((1 - p.1) • ρ + p.1 • σ + p.2 • (1 : Mat))) := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
    have e : (1 - (a • p + b • q).1) • ρ + (a • p + b • q).1 • σ + (a • p + b • q).2 • (1 : Mat)
        = a • ((1 - p.1) • ρ + p.1 • σ + p.2 • (1 : Mat))
          + b • ((1 - q.1) • ρ + q.1 • σ + q.2 • (1 : Mat)) := by
      obtain rfl : b = 1 - a := by linarith
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      module
    simp only [e]
    exact convexOn_negTrace.2 (hH p) (hH q) ha hb hab
  have h := hconv.continuousOn_interior
  rw [interior_univ] at h
  exact continuousOn_univ.mp h

/-- `(t, r) ↦ negCount((1 − t) ρ + t σ + r)` is measurable: it is the limit of the right difference
quotients of the continuous function `r ↦ −tr₋((1 − t) ρ + t σ + r)` -/
theorem measurable_of_tendsto_diffQuot {F N : ℝ × ℝ → ℝ} (hF : Continuous F)
    (h : ∀ p : ℝ × ℝ, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (F p - F (p.1, p.2 + 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (N p))) : Measurable N := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : ℝ × ℝ) => ((n : ℝ) + 1) * (F p - F (p.1, p.2 + 1 / ((n : ℝ) + 1))))
    (fun n => ?_) (tendsto_pi_nhds.mpr h)
  exact (continuous_const.mul (hF.sub (hF.comp (continuous_fst.prodMk
    (continuous_snd.add continuous_const))))).measurable

theorem measurable_negCount_pencil {ρ σ : Mat} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Measurable fun p : ℝ × ℝ => (negCount ((1 - p.1) • ρ + p.1 • σ + p.2 • (1 : Mat)) : ℝ) := by
  refine measurable_of_tendsto_diffQuot (continuous_negTrace_pencil hρ hσ) ?_
  rintro ⟨t, r⟩
  dsimp only
  have hY := isHermitian_pencil hρ hσ t
  simp only [negTrace_add_smul_one hY, negCount_add_smul_one hY]
  have e : ∀ n : ℕ, ((n : ℝ) + 1) * (∑ i, max (-(hY.eigenvalues i + r)) 0
      - ∑ i, max (-(hY.eigenvalues i + (r + 1 / ((n : ℝ) + 1)))) 0)
      = ∑ i, ((n : ℝ) + 1) * (max (-(hY.eigenvalues i + r)) 0
        - max (-((hY.eigenvalues i + r) + 1 / ((n : ℝ) + 1))) 0) := fun n => by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; simp only [add_assoc]
  simp only [e]
  exact tendsto_finsetSum _ fun i _ => tendsto_diffQuot_max _

/-- **Level identity.** For `M ≻ 0` with eigenvalues `μⱼ` and invertible `C`,
`∫ negCount((1 − t) C M Cᴴ + t C Cᴴ) dt/(|t|(t − 1)²) = Σⱼ (μⱼ − 1 − log μⱼ)`
(by Sylvester's law of inertia the count is `#{j | (1 − t) μⱼ + t < 0}`) -/
theorem lintegral_negCount_conj_pencil {M C : Mat} (hM : M.PosDef) (hC : IsUnit C.det) :
    ∫⁻ t, ENNReal.ofReal (frenkelWeight t) * (negCount ((1 - t) • (C * M * Cᴴ) + t • (C * Cᴴ)) : ℝ≥0∞)
      = ENNReal.ofReal (∑ j, (hM.1.eigenvalues j - 1 - Real.log (hM.1.eigenvalues j))) := by
  have hU := hM.1.eigenvectorUnitary.2
  have e : ∀ t : ℝ, (negCount ((1 - t) • (C * M * Cᴴ) + t • (C * Cᴴ)) : ℝ≥0∞)
      = ∑ j, if (1 - t) * hM.1.eigenvalues j + t < 0 then (1 : ℝ≥0∞) else 0 := fun t => by
    have e1 : (1 - t) • (C * M * Cᴴ) + t • (C * Cᴴ) = C * ((1 - t) • M + t • (1 : Mat)) * Cᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
    have e2 : (1 - t) • M + t • (1 : Mat)
        = conjDiag (hM.1.eigenvectorUnitary : Mat) (fun j => (1 - t) * hM.1.eigenvalues j + t) := by
      have hMe : (1 - t) • M = (1 - t) • conjDiag (hM.1.eigenvectorUnitary : Mat) hM.1.eigenvalues :=
        congrArg _ (spec_eq hM.1)
      rw [hMe]
      simp only [real_smul_eq]
      rw [smul_conjDiag, conjDiag_add_smul_one hU]
    rw [e1, negCount_conj _ hC, e2, negCount_conjDiag hU, Finset.card_filter]
    push_cast; rfl
  simp_rw [e, Finset.mul_sum]
  rw [lintegral_finsetSum _ (fun j _ => ?_)]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => ?_)]
    · exact Finset.sum_congr rfl fun j _ => lintegral_frenkelWeight_ite (hM.eigenvalues_pos j)
    · have := Real.log_le_sub_one_of_pos (hM.eigenvalues_pos j); linarith
  · exact (ENNReal.measurable_ofReal.comp measurable_frenkelWeight).mul
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)

end Pencil

/-! ## The level identity in a pair of unitary frames -/

section Frame
open MeasureTheory
open scoped ENNReal

/-- `det(U diag(x) Uᴴ) = Π xᵢ` for unitary `U` -/
theorem det_conjDiag {U : Mat} (hU : U ∈ unitaryGroup ι ℂ) (x : ι → ℝ) :
    (conjDiag U x).det = ((∏ i, x i : ℝ) : ℂ) := by
  unfold conjDiag
  rw [det_mul, det_mul, mul_comm U.det, mul_assoc, ← det_mul, mul_conjTranspose_self_of_mem_unitaryGroup hU,
    det_one, mul_one, det_diagonal]
  push_cast; rfl

/-- `U diag(x) Uᴴ ≻ 0` for unitary `U` and `x > 0` -/
theorem posDef_conjDiag {U : Mat} (hU : U ∈ unitaryGroup ι ℂ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    (conjDiag U x).PosDef := by
  unfold conjDiag
  refine PosDef.mul_mul_conjTranspose_same (posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (hx i)) ?_
  exact vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det U).mpr
    (isUnit_det_of_right_inverse (mul_conjTranspose_self_of_mem_unitaryGroup hU)))

omit [Fintype ι] in
theorem conjTranspose_diagonal_ofReal (c : ι → ℝ) :
    (diagonal (fun i => ((c i : ℝ) : ℂ)))ᴴ = diagonal (fun i => ((c i : ℝ) : ℂ)) := by
  rw [diagonal_conjTranspose]
  congr 1; funext i; simp

theorem diagonal_ofReal_mul (a b : ι → ℝ) :
    diagonal (fun i => ((a i : ℝ) : ℂ)) * diagonal (fun i => ((b i : ℝ) : ℂ))
      = diagonal (fun i => ((a i * b i : ℝ) : ℂ)) := by
  rw [diagonal_mul_diagonal]
  congr 1; funext i; push_cast; rfl

theorem diagonal_sqrt_mul_inv {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ)) * diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))
      = 1 := by
  rw [diagonal_ofReal_mul, ← diagonal_one]
  congr 1; funext i
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hs i)).ne', Complex.ofReal_one]

theorem diagonal_inv_mul_sqrt {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ)) * diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ))
      = 1 := by
  rw [diagonal_ofReal_mul, ← diagonal_one]
  congr 1; funext i
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hs i)).ne', Complex.ofReal_one]

/-- the matrix `diag(s)^{-1/2} Vᴴ ρ V diag(s)^{-1/2}`, i.e. `σ^{-1/2} ρ σ^{-1/2}` in the frame of
`σ = V diag(s) Vᴴ` -/
def frameMat (V ρ : Mat) (s : ι → ℝ) : Mat :=
  diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ)) * (Vᴴ * ρ * V) *
    diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))

/-- the frame factor `C = V diag(√s)` -/
def frameFactor (V : Mat) (s : ι → ℝ) : Mat := V * diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ))

theorem frameFactor_mul_frameMat {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (ρ : Mat) : frameFactor V s * frameMat V ρ s * (frameFactor V s)ᴴ = ρ := by
  have hVV : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
  unfold frameFactor frameMat
  rw [conjTranspose_mul, conjTranspose_diagonal_ofReal]
  calc V * diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ)) *
        (diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ)) * (Vᴴ * ρ * V) *
          diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))) *
        (diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ)) * Vᴴ)
      = V * (diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ)) *
          diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))) * (Vᴴ * ρ * V) *
          (diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ)) *
            diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ))) * Vᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (V * Vᴴ) * ρ * (V * Vᴴ) := by
        rw [diagonal_sqrt_mul_inv hs, diagonal_inv_mul_sqrt hs, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hVV, Matrix.one_mul, Matrix.mul_one]

theorem frameFactor_mul_conjTranspose {V : Mat} {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    frameFactor V s * (frameFactor V s)ᴴ = conjDiag V s := by
  unfold frameFactor conjDiag
  rw [conjTranspose_mul, conjTranspose_diagonal_ofReal, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Vᴴ,
    diagonal_ofReal_mul, ← Matrix.mul_assoc]
  congr 3; funext i
  rw [Real.mul_self_sqrt (hs i).le]

theorem isUnit_det_frameFactor {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    IsUnit (frameFactor V s).det := by
  refine isUnit_det_of_right_inverse (B := diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ)) * Vᴴ) ?_
  unfold frameFactor
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Vᴴ, diagonal_sqrt_mul_inv hs, Matrix.one_mul,
    mul_conjTranspose_self_of_mem_unitaryGroup hV]

theorem posDef_frameMat {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    {ρ : Mat} (hρ : ρ.PosDef) : (frameMat V ρ s).PosDef := by
  set B := V * diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))
  have hB : IsUnit B.det := by
    refine isUnit_det_of_right_inverse (B := diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ)) * Vᴴ) ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Vᴴ, diagonal_inv_mul_sqrt hs, Matrix.one_mul,
      mul_conjTranspose_self_of_mem_unitaryGroup hV]
  have e : frameMat V ρ s = Bᴴ * ρ * B := by
    unfold frameMat
    rw [conjTranspose_mul, conjTranspose_diagonal_ofReal]
    simp only [B, Matrix.mul_assoc]
  rw [e]
  exact hρ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det B).mpr hB))

theorem re_trace_frameMat (V ρ : Mat) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    (frameMat V ρ s).trace.re = ∑ i, ((Vᴴ * ρ * V) i i).re / s i := by
  unfold frameMat
  simp only [Matrix.trace, Matrix.diag, mul_diagonal, diagonal_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (hs i).le, div_eq_inv_mul]

theorem det_frameMat {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) (ρ : Mat) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    (frameMat V ρ s).det = ρ.det * ((∏ i, (s i)⁻¹ : ℝ) : ℂ) := by
  have h1 : (Vᴴ).det * V.det = 1 := by
    rw [← det_mul, conjTranspose_mul_self_of_mem_unitaryGroup hV, det_one]
  have h2 : (diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))).det *
      (diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))).det = ((∏ i, (s i)⁻¹ : ℝ) : ℂ) := by
    rw [← det_mul, diagonal_ofReal_mul, det_diagonal, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_inv, Real.mul_self_sqrt (hs i).le]
  unfold frameMat
  calc _ = ρ.det * ((diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))).det *
        (diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ))).det) * ((Vᴴ).det * V.det) := by
        rw [det_mul, det_mul, det_mul, det_mul]; ring
    _ = _ := by rw [h1, h2, mul_one]

/-- `Σⱼ (μⱼ − 1 − log μⱼ)` for the eigenvalues `μ` of `σ^{-1/2} ρ σ^{-1/2}`, `ρ = U diag(p) Uᴴ`,
`σ = V diag(s) Vᴴ` -/
theorem sum_eig_frameMat {U V : Mat} (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ)
    {p s : ι → ℝ} (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) (hM : (frameMat V (conjDiag U p) s).PosDef) :
    ∑ j, (hM.1.eigenvalues j - 1 - Real.log (hM.1.eigenvalues j))
      = ∑ i, (((Vᴴ * conjDiag U p * V) i i).re / s i - 1 + Real.log (s i)) - ∑ k, Real.log (p k) := by
  have hsum : ∑ j, hM.1.eigenvalues j = ∑ i, ((Vᴴ * conjDiag U p * V) i i).re / s i := by
    rw [← re_trace_eq_sum_eigenvalues hM.1, re_trace_frameMat _ _ hs]
  have hprod : ∏ j, hM.1.eigenvalues j = (∏ k, p k) * ∏ i, (s i)⁻¹ := by
    have h := hM.1.det_eq_prod_eigenvalues
    rw [det_frameMat hV _ hs, det_conjDiag hU] at h
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_prod, Complex.ofReal_mul]
    exact h.symm
  have hlog : ∑ j, Real.log (hM.1.eigenvalues j) = ∑ k, Real.log (p k) - ∑ i, Real.log (s i) := by
    rw [← Real.log_prod (fun j _ => (hM.eigenvalues_pos j).ne'), hprod,
      Real.log_mul (Finset.prod_ne_zero_iff.mpr fun k _ => (hp k).ne')
        (Finset.prod_ne_zero_iff.mpr fun i _ => (inv_pos.mpr (hs i)).ne'),
      Real.log_prod (fun k _ => (hp k).ne'), Real.log_prod (fun i _ => (inv_pos.mpr (hs i)).ne')]
    simp only [Real.log_inv, Finset.sum_neg_distrib]
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum, hlog]
  ring

/-- **Level identity in frames.** For `ρ = U diag(p) Uᴴ`, `σ = V diag(s) Vᴴ` with `p, s > 0`:
`∫ negCount((1 − t) ρ + t σ) dt/(|t|(t − 1)²)
  = Σᵢ (re(Vᴴ ρ V)ᵢᵢ / sᵢ − 1 + log sᵢ) − Σₖ log pₖ`, and this is `≥ 0`. -/
theorem lintegral_negCount_frame {U V : Mat} (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ)
    {p s : ι → ℝ} (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) :
    ∫⁻ t, ENNReal.ofReal (frenkelWeight t) *
        (negCount ((1 - t) • conjDiag U p + t • conjDiag V s) : ℝ≥0∞)
      = ENNReal.ofReal (∑ i, (((Vᴴ * conjDiag U p * V) i i).re / s i - 1 + Real.log (s i))
          - ∑ k, Real.log (p k)) ∧
    0 ≤ ∑ i, (((Vᴴ * conjDiag U p * V) i i).re / s i - 1 + Real.log (s i)) - ∑ k, Real.log (p k) := by
  have hM := posDef_frameMat hV hs (posDef_conjDiag hU hp)
  have h := lintegral_negCount_conj_pencil hM (isUnit_det_frameFactor hV hs)
  rw [frameFactor_mul_frameMat hV hs, frameFactor_mul_conjTranspose hs, sum_eig_frameMat hU hV hp hs hM] at h
  refine ⟨h, ?_⟩
  rw [← sum_eig_frameMat hU hV hp hs hM]
  exact Finset.sum_nonneg fun j _ => by
    have := Real.log_le_sub_one_of_pos (hM.eigenvalues_pos j); linarith

end Frame

/-! ## Frenkel's formula -/

section Main
open MeasureTheory Set Filter Topology
open scoped ENNReal

omit [DecidableEq ι] in
/-- the level function `Σᵢ ((wᵢ + r)/(sᵢ + r) − 1 + log(sᵢ + r)) − Σₖ log(pₖ + r)` -/
def frenkelLevel (w s p : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, ((w i + r) / (s i + r) - 1 + Real.log (s i + r)) - ∑ k, Real.log (p k + r)

omit [DecidableEq ι] in
/-- an antiderivative of `frenkelLevel` in `r` -/
def frenkelLevelPrim (w s p : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, ((w i + r) * Real.log (s i + r) - s i - r) - ∑ k, ((p k + r) * Real.log (p k + r) - p k - r)

omit [DecidableEq ι] in
theorem hasDerivAt_frenkelLevelPrim {w s p : ι → ℝ} (hs : ∀ i, 0 < s i) (hp : ∀ k, 0 < p k) {r : ℝ}
    (hr : 0 ≤ r) : HasDerivAt (frenkelLevelPrim w s p) (frenkelLevel w s p r) r := by
  have hA : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun y => (w i + y) * Real.log (s i + y) - s i - y)
      ((w i + r) / (s i + r) - 1 + Real.log (s i + r)) r := fun i _ => by
    have h1 : HasDerivAt (fun y => w i + y) 1 r := (hasDerivAt_id' r).const_add (w i)
    have h2 : HasDerivAt (fun y => s i + y) 1 r := (hasDerivAt_id' r).const_add (s i)
    have h3 := ((h1.mul (h2.log (by linarith [hs i] : s i + r ≠ 0))).sub_const (s i)).sub (hasDerivAt_id' r)
    convert h3 using 1
    ring
  have hB : ∀ k ∈ (Finset.univ : Finset ι), HasDerivAt (fun y => (p k + y) * Real.log (p k + y) - p k - y)
      (Real.log (p k + r)) r := fun k _ => by
    have h2 : HasDerivAt (fun y => p k + y) 1 r := (hasDerivAt_id' r).const_add (p k)
    have hne : p k + r ≠ 0 := by linarith [hp k]
    have h3 := ((h2.mul (h2.log hne)).sub_const (p k)).sub (hasDerivAt_id' r)
    convert h3 using 1
    rw [mul_one_div_cancel hne]
    ring
  unfold frenkelLevelPrim frenkelLevel
  exact (HasDerivAt.fun_sum hA).sub (HasDerivAt.fun_sum hB)

omit [DecidableEq ι] in
theorem tendsto_frenkelLevelPrim {w s p : ι → ℝ} (hs : ∀ i, 0 < s i) (hp : ∀ k, 0 < p k)
    (hw : ∑ i, w i = ∑ k, p k) : Tendsto (frenkelLevelPrim w s p) atTop (𝓝 0) := by
  have key : ∀ r : ℝ, 0 < r → frenkelLevelPrim w s p r = ∑ i, ((w i - p i) * Real.log (1 + s i * r⁻¹)
      + (p i + r) * Real.log (1 + (s i - p i) / (p i + r)) - s i + p i) := fun r hr => by
    have per : ∀ i, ((w i + r) * Real.log (s i + r) - s i - r) - ((p i + r) * Real.log (p i + r) - p i - r)
        = ((w i - p i) * Real.log (1 + s i * r⁻¹) + (p i + r) * Real.log (1 + (s i - p i) / (p i + r))
          - s i + p i) + (w i - p i) * Real.log r := fun i => by
      have hpr : 0 < p i + r := by linarith [hp i]
      have h1 : Real.log (s i + r) = Real.log r + Real.log (1 + s i * r⁻¹) := by
        rw [← Real.log_mul hr.ne' (by have := hs i; positivity)]
        congr 1; field_simp; ring
      have h2 : Real.log (s i + r) = Real.log (p i + r) + Real.log (1 + (s i - p i) / (p i + r)) := by
        have e : 1 + (s i - p i) / (p i + r) = (s i + r) / (p i + r) := by field_simp; ring
        rw [e, ← Real.log_mul hpr.ne' (by have := hs i; positivity)]
        congr 1; field_simp
      linear_combination (w i - p i) * h1 + (p i + r) * h2
    unfold frenkelLevelPrim
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => per i), Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_sub_distrib, hw, sub_self, zero_mul, add_zero]
  refine Tendsto.congr' (EventuallyEq.symm ((eventually_gt_atTop 0).mono fun r hr => key r hr)) ?_
  have hlim : Tendsto (fun r : ℝ => ∑ i, ((w i - p i) * Real.log (1 + s i * r⁻¹)
      + (p i + r) * Real.log (1 + (s i - p i) / (p i + r)) - s i + p i)) atTop
      (𝓝 (∑ i, ((w i - p i) * 0 + (s i - p i) - s i + p i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have a1 : Tendsto (fun r : ℝ => Real.log (1 + s i * r⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => 1 + s i * u⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_inv_atTop_zero.const_mul (s i)).const_add 1
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h
      exact h
    have a2 : Tendsto (fun r : ℝ => (p i + r) * Real.log (1 + (s i - p i) / (p i + r))) atTop
        (𝓝 (s i - p i)) :=
      (Real.tendsto_mul_log_one_add_div_atTop (s i - p i)).comp
        (tendsto_atTop_add_const_left _ (p i) tendsto_id)
    exact (((a1.const_mul _).add a2).sub_const _).add_const _
  convert hlim using 2
  symm
  exact Finset.sum_eq_zero fun i _ => by ring

omit [DecidableEq ι] in
/-- `∫₀^∞ frenkelLevel = Σ pₖ log pₖ − Σ wᵢ log sᵢ − (Σ pₖ − Σ sᵢ)` -/
theorem integral_frenkelLevel {w s p : ι → ℝ} (hs : ∀ i, 0 < s i) (hp : ∀ k, 0 < p k)
    (hw : ∑ i, w i = ∑ k, p k) (hnn : ∀ r, 0 < r → 0 ≤ frenkelLevel w s p r) :
    IntegrableOn (frenkelLevel w s p) (Ioi 0) ∧
      ∫ r in Ioi (0:ℝ), frenkelLevel w s p r
        = ∑ k, p k * Real.log (p k) - ∑ i, w i * Real.log (s i) - (∑ k, p k - ∑ i, s i) := by
  have hderiv : ∀ r ∈ Ici (0:ℝ), HasDerivAt (frenkelLevelPrim w s p) (frenkelLevel w s p r) r :=
    fun r hr => hasDerivAt_frenkelLevelPrim hs hp hr
  have hlim := tendsto_frenkelLevelPrim hs hp hw
  have hnn' : ∀ r ∈ Ioi (0:ℝ), 0 ≤ frenkelLevel w s p r := fun r hr => hnn r hr
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn' hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn' hlim]
  simp only [frenkelLevelPrim, add_zero, Finset.sum_sub_distrib]
  ring

/-- `re (Vᴴ (ρ + r) V)ᵢᵢ = re (Vᴴ ρ V)ᵢᵢ + r` for unitary `V` -/
theorem re_conj_add_smul_one_apply {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) (ρ : Mat) (r : ℝ) (i : ι) :
    ((Vᴴ * (ρ + r • (1 : Mat)) * V) i i).re = ((Vᴴ * ρ * V) i i).re + r := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    conjTranspose_mul_self_of_mem_unitaryGroup hV]
  simp

/-- **Frenkel's integral formula** (arXiv 2208.12194, eq. (1)), for positive definite `ρ, σ` of arbitrary
trace: the integrand `t ↦ tr₋((1 − t) ρ + t σ)/(|t| (t − 1)²)` is integrable on `ℝ` and
`D(ρ‖σ) = re tr(ρ − σ) + ∫ tr₋((1 − t) ρ + t σ) dt/(|t| (t − 1)²)`. -/
theorem frenkel_integral {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Integrable (fun t => frenkelWeight t * negTrace ((1 - t) • ρ + t • σ)) ∧
      Drel ρ σ = (ρ - σ).trace.re + ∫ t, frenkelWeight t * negTrace ((1 - t) • ρ + t • σ) := by
  have hU : (hρ.1.eigenvectorUnitary : Mat) ∈ unitaryGroup ι ℂ := hρ.1.eigenvectorUnitary.2
  have hV : (hσ.1.eigenvectorUnitary : Mat) ∈ unitaryGroup ι ℂ := hσ.1.eigenvectorUnitary.2
  have hp : ∀ k, 0 < hρ.1.eigenvalues k := hρ.eigenvalues_pos
  have hs : ∀ i, 0 < hσ.1.eigenvalues i := hσ.eigenvalues_pos
  set U := (hρ.1.eigenvectorUnitary : Mat)
  set V := (hσ.1.eigenvectorUnitary : Mat)
  set p := hρ.1.eigenvalues
  set s := hσ.1.eigenvalues
  set w : ι → ℝ := fun i => ((Vᴴ * ρ * V) i i).re with hw_def
  -- the level identity at every `r > 0`
  have hlevel : ∀ r : ℝ, 0 < r →
      ∫⁻ t, ENNReal.ofReal (frenkelWeight t) *
          (negCount ((1 - t) • ρ + t • σ + r • (1 : Mat)) : ℝ≥0∞)
        = ENNReal.ofReal (frenkelLevel w s p r) ∧ 0 ≤ frenkelLevel w s p r := by
    intro r hr
    have hρr : ρ + r • (1 : Mat) = conjDiag U (fun k => p k + r) := add_smul_one_eq_conjDiag hρ.1 r
    have hσr : σ + r • (1 : Mat) = conjDiag V (fun i => s i + r) := add_smul_one_eq_conjDiag hσ.1 r
    have e : ∀ t : ℝ, (1 - t) • ρ + t • σ + r • (1 : Mat)
        = (1 - t) • conjDiag U (fun k => p k + r) + t • conjDiag V (fun i => s i + r) := fun t => by
      rw [← hρr, ← hσr]; module
    have hw' : ∀ i, ((Vᴴ * conjDiag U (fun k => p k + r) * V) i i).re = w i + r := fun i => by
      rw [← hρr, re_conj_add_smul_one_apply hV]
    obtain ⟨h1, h2⟩ := lintegral_negCount_frame hU hV (p := fun k => p k + r) (s := fun i => s i + r)
      (fun k => by linarith [hp k]) (fun i => by linarith [hs i])
    simp only [hw'] at h1 h2
    simp only [e]
    exact ⟨h1, h2⟩
  have hnn : ∀ r, 0 < r → 0 ≤ frenkelLevel w s p r := fun r hr => (hlevel r hr).2
  -- the `r`-integral
  have hwsum : ∑ i, w i = ∑ k, p k := by
    have h : (Vᴴ * ρ * V).trace = ρ.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup hV, Matrix.one_mul]
    have h2 := congrArg Complex.re h
    rw [re_trace_eq_sum_eigenvalues hρ.1] at h2
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at h2
    exact h2
  obtain ⟨hint, hJ⟩ := integral_frenkelLevel hs hp hwsum hnn
  have hD : Drel ρ σ = ∑ k, p k * Real.log (p k) - ∑ i, w i * Real.log (s i) := by
    rw [Drel, Matrix.mul_sub, trace_sub, Complex.sub_re, re_trace_self_mul_mlog hρ.1,
      re_trace_mul_mlog ρ hσ.1]
  have htr : (ρ - σ).trace.re = ∑ k, p k - ∑ i, s i := by
    rw [trace_sub, Complex.sub_re, re_trace_eq_sum_eigenvalues hρ.1, re_trace_eq_sum_eigenvalues hσ.1]
  have hJnn : 0 ≤ ∫ r in Ioi (0:ℝ), frenkelLevel w s p r :=
    setIntegral_nonneg measurableSet_Ioi fun r hr => hnn r hr
  -- Tonelli
  have hmeas : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (frenkelWeight x.1) *
      (negCount ((1 - x.1) • ρ + x.1 • σ + x.2 • (1 : Mat)) : ℝ≥0∞) := by
    refine Measurable.mul (ENNReal.measurable_ofReal.comp (measurable_frenkelWeight.comp measurable_fst)) ?_
    have h := ENNReal.measurable_ofReal.comp (measurable_negCount_pencil hρ.1 hσ.1)
    simpa only [Function.comp_def, ENNReal.ofReal_natCast] using h
  have hlin : ∫⁻ t, ENNReal.ofReal (frenkelWeight t * negTrace ((1 - t) • ρ + t • σ))
      = ENNReal.ofReal (∫ r in Ioi (0:ℝ), frenkelLevel w s p r) := by
    calc ∫⁻ t, ENNReal.ofReal (frenkelWeight t * negTrace ((1 - t) • ρ + t • σ))
        = ∫⁻ t, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (frenkelWeight t) *
            (negCount ((1 - t) • ρ + t • σ + r • (1 : Mat)) : ℝ≥0∞) := by
          refine lintegral_congr fun t => ?_
          rw [ENNReal.ofReal_mul (frenkelWeight_nonneg t),
            ofReal_negTrace_eq_lintegral (isHermitian_pencil hρ.1 hσ.1 t),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ r in Ioi (0:ℝ), ∫⁻ t, ENNReal.ofReal (frenkelWeight t) *
            (negCount ((1 - t) • ρ + t • σ + r • (1 : Mat)) : ℝ≥0∞) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (frenkelLevel w s p r) :=
          setLIntegral_congr_fun measurableSet_Ioi fun r hr => (hlevel r hr).1
      _ = ENNReal.ofReal (∫ r in Ioi (0:ℝ), frenkelLevel w s p r) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => hnn r hr)).symm
  -- integrability and the value
  have hcont : Continuous fun t : ℝ => negTrace ((1 - t) • ρ + t • σ) := by
    have h := (continuous_negTrace_pencil hρ.1 hσ.1).comp
      (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => (t, (0 : ℝ)))
    simpa [Function.comp_def] using h
  have hGmeas : AEStronglyMeasurable (fun t => frenkelWeight t * negTrace ((1 - t) • ρ + t • σ)) volume :=
    (measurable_frenkelWeight.mul hcont.measurable).aestronglyMeasurable
  have hGnn : 0 ≤ᵐ[volume] (fun t => frenkelWeight t * negTrace ((1 - t) • ρ + t • σ)) :=
    Eventually.of_forall fun t => mul_nonneg (frenkelWeight_nonneg t) (negTrace_nonneg _)
  have hInt : Integrable (fun t => frenkelWeight t * negTrace ((1 - t) • ρ + t • σ)) :=
    ⟨hGmeas, (hasFiniteIntegral_iff_ofReal hGnn).mpr (by rw [hlin]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hGnn hGmeas, hlin, ENNReal.toReal_ofReal hJnn]
  linarith [hJ, hD, htr]

/-- the Frenkel integrand is integrable -/
theorem integrable_frenkel {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Integrable (fun t => frenkelWeight t * negTrace ((1 - t) • ρ + t • σ)) :=
  (frenkel_integral hρ hσ).1

/-- **Frenkel's formula**: `D(ρ‖σ) = re tr(ρ − σ) + ∫ tr₋((1 − t) ρ + t σ) dt/(|t| (t − 1)²)` -/
theorem Drel_eq_frenkel {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Drel ρ σ = (ρ - σ).trace.re + ∫ t, frenkelWeight t * negTrace ((1 - t) • ρ + t • σ) :=
  (frenkel_integral hρ hσ).2

/-- Frenkel's formula for matrices of equal trace (e.g. states): `D(ρ‖σ) = ∫ tr₋((1 − t) ρ + t σ) dt/(|t|(t − 1)²)` -/
theorem Drel_eq_frenkel_of_trace_eq {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace = σ.trace) :
    Drel ρ σ = ∫ t, frenkelWeight t * negTrace ((1 - t) • ρ + t • σ) := by
  rw [Drel_eq_frenkel hρ hσ, trace_sub, htr, sub_self, Complex.zero_re, zero_add]

/-! ## Corollaries: data processing and joint convexity -/

/-- **Data processing inequality** for positive trace-preserving maps (Müller-Hermes–Reeb; Frenkel's proof):
`D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)` for a positive trace-preserving linear map `Φ` and positive definite `ρ, σ, Φ ρ, Φ σ`.
Complete positivity is not needed. -/
theorem Drel_map_le {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef) (htp : ∀ X : Mat, (Φ X).trace = X.trace)
    {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (hΦρ : (Φ ρ).PosDef) (hΦσ : (Φ σ).PosDef) :
    Drel (Φ ρ) (Φ σ) ≤ Drel ρ σ := by
  rw [Drel_eq_frenkel hΦρ hΦσ, Drel_eq_frenkel hρ hσ, ← map_sub, htp]
  refine add_le_add le_rfl (integral_mono (integrable_frenkel hΦρ hΦσ) (integrable_frenkel hρ hσ)
    fun t => ?_)
  have e : (1 - t) • Φ ρ + t • Φ σ = Φ ((1 - t) • ρ + t • σ) := by
    simp only [real_smul_eq, map_add, map_smul]
  rw [e]
  exact mul_le_mul_of_nonneg_left (negTrace_map_le_of_tp Φ hpos htp (isHermitian_pencil hρ.1 hσ.1 t))
    (frenkelWeight_nonneg t)

omit [Fintype ι] [DecidableEq ι] in
/-- a convex combination of positive definite matrices is positive definite -/
theorem posDef_convex_comb {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : (a • X + b • Y).PosDef := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hY
  · exact (hX.smul ha').add_posSemidef (hY.posSemidef.smul hb)

/-- **Joint convexity** of the relative entropy on positive definite pairs -/
theorem Drel_convex_comb_le {ρ₁ ρ₂ σ₁ σ₂ : Mat} (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef)
    (hσ₂ : σ₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Drel (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≤ a * Drel ρ₁ σ₁ + b * Drel ρ₂ σ₂ := by
  have hρ := posDef_convex_comb hρ₁ hρ₂ ha hb hab
  have hσ := posDef_convex_comb hσ₁ hσ₂ ha hb hab
  rw [Drel_eq_frenkel hρ hσ, Drel_eq_frenkel hρ₁ hσ₁, Drel_eq_frenkel hρ₂ hσ₂]
  have htr : ((a • ρ₁ + b • ρ₂) - (a • σ₁ + b • σ₂)).trace.re
      = a * (ρ₁ - σ₁).trace.re + b * (ρ₂ - σ₂).trace.re := by
    simp only [trace_sub, trace_add, trace_smul, Complex.sub_re, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    ring
  have hint : Integrable (fun t => a * (frenkelWeight t * negTrace ((1 - t) • ρ₁ + t • σ₁))
      + b * (frenkelWeight t * negTrace ((1 - t) • ρ₂ + t • σ₂))) :=
    ((integrable_frenkel hρ₁ hσ₁).const_mul a).add ((integrable_frenkel hρ₂ hσ₂).const_mul b)
  have hle := integral_mono (integrable_frenkel hρ hσ) hint fun t => by
    have e : (1 - t) • (a • ρ₁ + b • ρ₂) + t • (a • σ₁ + b • σ₂)
        = a • ((1 - t) • ρ₁ + t • σ₁) + b • ((1 - t) • ρ₂ + t • σ₂) := by module
    have hc := convexOn_negTrace.2 (isHermitian_pencil hρ₁.1 hσ₁.1 t) (isHermitian_pencil hρ₂.1 hσ₂.1 t)
      ha hb hab
    simp only [smul_eq_mul] at hc
    show frenkelWeight t * negTrace ((1 - t) • (a • ρ₁ + b • ρ₂) + t • (a • σ₁ + b • σ₂))
      ≤ a * (frenkelWeight t * negTrace ((1 - t) • ρ₁ + t • σ₁))
        + b * (frenkelWeight t * negTrace ((1 - t) • ρ₂ + t • σ₂))
    rw [e]
    have := mul_le_mul_of_nonneg_left hc (frenkelWeight_nonneg t)
    linarith
  rw [integral_add ((integrable_frenkel hρ₁ hσ₁).const_mul a) ((integrable_frenkel hρ₂ hσ₂).const_mul b),
    integral_const_mul, integral_const_mul] at hle
  rw [htr]
  nlinarith [hle]

end Main

end Rqc
