import Mathlib
import Misc.NewEigenvalues.Cosine.Statement

/-!
# Cosines, projectors and the dual-unitary limit: proofs

Proves the statements of `Misc/NewEigenvalues/Cosine/Statement.lean`:

* `cosMoment : CosMoment` (Lemma 7.5, cosine moments),
* `cosSqLaw : CosSqLaw` (Lemma 7.5, law of `cos² θ`),
* `projSpec : ProjSpec` (Lemma 7.6),
* `corXiMean : CorXiMean` and `corXiBounds : CorXiBounds` (Corollary 7.7).
-/

open MeasureTheory Real Matrix
open scoped ComplexOrder

noncomputable section

namespace NewEigenvalues

private lemma intCos (m : ℤ) :
    ∫ θ in (0 : ℝ)..(π / 2), Real.cos (2 * m * θ) = if m = 0 then π / 2 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hc : (2 * (m : ℝ)) ≠ 0 := by simpa using hm
    simp only [hm, ↓reduceIte]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc,
      integral_cos]
    have : Real.sin (2 * (m : ℝ) * (π / 2)) = 0 := by
      have := Real.sin_int_mul_pi m
      rw [show 2 * (m : ℝ) * (π / 2) = m * π by ring]; exact this
    simp [this]

private lemma intCosEven (j : ℤ) (hj : Even j) :
    ∫ θ in (0 : ℝ)..(π / 2), Real.cos (j * θ) = if j = 0 then π / 2 else 0 := by
  obtain ⟨m, rfl⟩ := hj
  have := intCos m
  have h2 : ((m + m : ℤ) : ℝ) = 2 * m := by push_cast; ring
  rw [h2]
  rw [this]
  simp

theorem cosMoment : CosMoment := by
  intro κ hκ
  have key : ∀ θ : ℝ, Real.cos (κ * θ) * cosDensity θ =
      2 / π * (Real.cos (κ * θ) - (Real.cos ((κ + 2 : ℤ) * θ) + Real.cos ((κ - 2 : ℤ) * θ)) / 2) := by
    intro θ
    unfold cosDensity
    have h1 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    have h2 : Real.cos (κ * θ) * Real.cos (2 * θ) =
        (Real.cos (((κ + 2 : ℤ) : ℝ) * θ) + Real.cos (((κ - 2 : ℤ) : ℝ) * θ)) / 2 := by
      push_cast
      rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    rw [h1]
    linear_combination (-(2 / π)) * h2
  have hcont : ∀ j : ℤ, IntervalIntegrable (fun θ : ℝ => Real.cos (j * θ)) volume 0 (π / 2) :=
    fun j => (by fun_prop : Continuous fun θ : ℝ => Real.cos (j * θ)).intervalIntegrable _ _
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hcont κ)
    (((hcont _).add (hcont _)).div_const 2), intervalIntegral.integral_div,
    intervalIntegral.integral_add (hcont _) (hcont _), intCosEven κ hκ,
    intCosEven _ (hκ.add (by decide)), intCosEven _ (hκ.sub (by decide))]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  by_cases h0 : κ = 0
  · subst h0; simp
  by_cases h2 : κ = 2
  · subst h2; simp; field_simp
  by_cases h3 : κ = -2
  · subst h3; simp; field_simp
  have a : κ + 2 ≠ 0 := fun h => h3 (by omega)
  have b : κ - 2 ≠ 0 := fun h => h2 (by omega)
  simp [h0, h2, h3, a, b]


theorem cosSqLaw : CosSqLaw := by
  intro g hg
  set G : ℝ → ℝ := fun y => g y * (2 / π * y ^ (-(1 / 2 : ℝ)) * (1 - y) ^ (1 / 2 : ℝ)) with hG
  have hcpos : ∀ θ ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hspos : ∀ θ ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.sin θ := fun θ hθ =>
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have himg : (fun θ : ℝ => Real.cos θ ^ 2) '' Set.Ioo 0 (π / 2) = Set.Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := hcpos θ hθ
      have h2 := hspos θ hθ
      exact ⟨pow_pos h1 2, by nlinarith [Real.sin_sq_add_cos_sq θ]⟩
    · rintro ⟨h0, h1⟩
      have hs1 : Real.sqrt y < 1 := by
        have := Real.sqrt_lt_sqrt h0.le h1
        simpa using this
      refine ⟨Real.arccos (Real.sqrt y), ⟨Real.arccos_pos.2 hs1,
        Real.arccos_lt_pi_div_two.2 (Real.sqrt_pos.2 h0)⟩, ?_⟩
      show Real.cos (Real.arccos (Real.sqrt y)) ^ 2 = y
      rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg y]) hs1.le, Real.sq_sqrt h0.le]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 2), HasDerivWithinAt (fun θ : ℝ => Real.cos θ ^ 2)
      (-(2 * Real.cos x * Real.sin x)) (Set.Ioo 0 (π / 2)) x := by
    intro x _
    have := ((Real.hasDerivAt_cos x).pow 2).hasDerivWithinAt (s := Set.Ioo 0 (π / 2))
    convert this using 1
    simp
  have hinj : Set.InjOn (fun θ : ℝ => Real.cos θ ^ 2) (Set.Ioo 0 (π / 2)) := by
    intro a ha b hb h
    have h' : Real.cos a ^ 2 = Real.cos b ^ 2 := h
    have hc : Real.cos a = Real.cos b := (sq_eq_sq₀ (hcpos a ha).le (hcpos b hb).le).1 h'
    exact Real.injOn_cos ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩
      ⟨hb.1.le, by linarith [hb.2, Real.pi_pos]⟩ hc
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (0 : ℝ) (π / 2))
    (f := fun θ : ℝ => Real.cos θ ^ 2) (f' := fun θ => -(2 * Real.cos θ * Real.sin θ))
    measurableSet_Ioo hderiv hinj G
  rw [himg] at hsub
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  show _ = ∫ y in Set.Ioo (0 : ℝ) 1, G y
  rw [hsub]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hc := hcpos θ hθ
  have hs := hspos θ hθ
  have e1 : (Real.cos θ ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.cos θ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num [Real.rpow_neg_one]
  have e2 : (1 - Real.cos θ ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ := by
    rw [← Real.sin_sq, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  simp only [hG, smul_eq_mul, e1, e2, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.cos θ * Real.sin θ), cosDensity]
  field_simp
  norm_num

private lemma psd_nonneg {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hB : B.PosSemidef) {v : n → ℂ} (hv : v ≠ 0) {t : ℝ} (h : B *ᵥ v = t • v) : 0 ≤ t := by
  have hq := (posSemidef_iff_dotProduct_mulVec.1 hB).2 v
  rw [h, dotProduct_smul] at hq
  have hz := dotProduct_star_self_pos_iff.2 hv
  have h1 := (Complex.lt_def.1 hz).1
  have h2 := (Complex.le_def.1 hq).1
  simp only [Complex.zero_re, Complex.smul_re, smul_eq_mul] at h1 h2
  exact nonneg_of_mul_nonneg_left h2 h1

private lemma eigGe {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (a : ℝ) (h : (A + (a : ℂ) • 1).PosSemidef) (i : n) :
    -a ≤ hA.eigenvalues i := by
  have hne : (⇑(hA.eigenvectorBasis i) : n → ℂ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have := psd_nonneg h hne (t := hA.eigenvalues i + a) (by
    rw [add_mulVec, smul_mulVec, one_mulVec, hA.mulVec_eigenvectorBasis i, add_smul,
      Complex.coe_smul])
  linarith

private lemma eigLe {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (b : ℝ) (h : ((b : ℂ) • 1 - A).PosSemidef) (i : n) :
    hA.eigenvalues i ≤ b := by
  have hne : (⇑(hA.eigenvectorBasis i) : n → ℂ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have := psd_nonneg h hne (t := b - hA.eigenvalues i) (by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hA.mulVec_eigenvectorBasis i, sub_smul,
      Complex.coe_smul])
  linarith

private lemma projPsd {d : ℕ} (s : Finset ℤ) (P : ℤ → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ κ, (P κ).PosSemidef) (hs : ∀ κ ∉ s, P κ = 0) (hsum : ∑ κ ∈ s, P κ = 1) :
    (projL P + (1 / 2 : ℂ) • 1).PosSemidef ∧ (1 - projL P).PosSemidef := by
  classical
  set T : Finset ℤ := {0, 2, -2} with hT
  set S : Finset ℤ := s ∪ T with hS
  have hsum' : ∑ κ ∈ S, P κ = 1 := by
    rw [← hsum]
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro κ _ hκ
    exact hs κ hκ
  have hTsum : ∑ κ ∈ T, P κ = P 0 + P 2 + P (-2) := by
    rw [hT, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  have hdec : P 0 + P 2 + P (-2) + ∑ κ ∈ S \ T, P κ = 1 := by
    rw [← hTsum, add_comm, Finset.sum_sdiff (Finset.subset_union_right), hsum']
  have hR : (∑ κ ∈ S \ T, P κ).PosSemidef := posSemidef_sum _ (fun κ _ => hP κ)
  set R := ∑ κ ∈ S \ T, P κ
  have h3 : (0 : ℂ) ≤ 3 / 2 := by rw [Complex.le_def]; norm_num
  have h12 : (0 : ℂ) ≤ 1 / 2 := by rw [Complex.le_def]; norm_num
  constructor
  · have : projL P + (1 / 2 : ℂ) • 1 = (3 / 2 : ℂ) • P 0 + (1 / 2 : ℂ) • R := by
      calc projL P + (1 / 2 : ℂ) • 1
          = projL P + (1 / 2 : ℂ) • (P 0 + P 2 + P (-2) + R) := by rw [hdec]
        _ = _ := by unfold projL; module
    rw [this]
    exact ((hP 0).smul h3).add (hR.smul h12)
  · have : 1 - projL P = (3 / 2 : ℂ) • (P 2 + P (-2)) + R := by
      calc 1 - projL P = (P 0 + P 2 + P (-2) + R) - projL P := by rw [hdec]
        _ = _ := by unfold projL; module
    rw [this]
    exact (((hP 2).add (hP (-2))).smul h3).add hR

private lemma projHerm {d : ℕ} (P : ℤ → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ κ, (P κ).PosSemidef) : (projL P).IsHermitian := by
  unfold Matrix.IsHermitian projL
  simp [conjTranspose_sub, conjTranspose_smul, conjTranspose_add, (hP _).isHermitian.eq]

theorem projSpec : ProjSpec := by
  intro d s P hP hs hsum
  obtain ⟨h1, h2⟩ := projPsd s P hP hs hsum
  have hH := projHerm P hP
  refine ⟨h1, h2, hH, fun i => ⟨?_, ?_⟩⟩
  · have := eigGe hH (1 / 2) (by simpa using h1) i
    linarith
  · exact eigLe hH 1 (by simpa using h2) i

theorem corXiBounds : CorXiBounds := by
  intro d n s P hP hs hsum
  obtain ⟨h1, h2⟩ := projPsd s P hP hs hsum
  have hH := projHerm P hP
  have hM : (((3 / 2 : ℂ) * (-1) ^ n) • projL P).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hH.eq]
    simp
  refine ⟨hM, fun i => ?_⟩
  have h3 : (0 : ℂ) ≤ 3 / 2 := by rw [Complex.le_def]; norm_num
  rcases Nat.even_or_odd n with hn | hn
  · simp only [hn, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have := eigGe hM (3 / 4) (by
        have e : ((3 / 2 : ℂ) * (-1) ^ n) • projL P + ((3 / 4 : ℝ) : ℂ) • 1
            = (3 / 2 : ℂ) • (projL P + (1 / 2 : ℂ) • 1) := by
          rw [hn.neg_one_pow]; push_cast; module
        rw [e]; exact h1.smul h3) i
      linarith
    · exact eigLe hM (3 / 2) (by
        have e : ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
              - ((3 / 2 : ℂ) * (-1) ^ n) • projL P
            = (3 / 2 : ℂ) • (1 - projL P) := by
          rw [hn.neg_one_pow]; push_cast; module
        rw [e]; exact h2.smul h3) i
  · have hn' : ¬ Even n := Nat.not_even_iff_odd.2 hn
    simp only [hn', ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have := eigGe hM (3 / 2) (by
        have e : ((3 / 2 : ℂ) * (-1) ^ n) • projL P + ((3 / 2 : ℝ) : ℂ) • 1
            = (3 / 2 : ℂ) • (1 - projL P) := by
          rw [hn.neg_one_pow]; push_cast; module
        rw [e]; exact h2.smul h3) i
      linarith
    · exact eigLe hM (3 / 4) (by
        have e : ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
              - ((3 / 2 : ℂ) * (-1) ^ n) • projL P
            = (3 / 2 : ℂ) • (projL P + (1 / 2 : ℂ) • 1) := by
          rw [hn.neg_one_pow]; push_cast; module
        rw [e]; exact h1.smul h3) i


theorem corXiMean : CorXiMean := by
  classical
  intro d n s P hev hs
  ext i j
  set w : ℤ → ℝ := fun κ => if κ = 0 then 1 else if κ = 2 ∨ κ = -2 then -1 / 2 else 0 with hw
  have hcont : ∀ κ : ℤ, Continuous fun θ : ℝ => ((Real.cos (κ * θ) * cosDensity θ : ℝ) : ℂ) := by
    intro κ
    unfold cosDensity
    fun_prop
  have hint : ∀ θ : ℝ, duTransfer n s P θ i j * (cosDensity θ : ℂ) =
      (-1 : ℂ) ^ n * ∑ κ ∈ s, P κ i j * ((Real.cos (κ * θ) * cosDensity θ : ℝ) : ℂ) := by
    intro θ
    simp only [duTransfer, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun κ _ => ?_)
    push_cast; ring
  simp_rw [hint]
  have hi : ∀ κ ∈ s, IntervalIntegrable
      (fun θ : ℝ => P κ i j * ((Real.cos (κ * θ) * cosDensity θ : ℝ) : ℂ)) volume 0 (π / 2) :=
    fun κ _ => (continuous_const.mul (hcont κ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have h1 : ∀ κ ∈ s, P κ i j * ((∫ θ in (0 : ℝ)..(π / 2), Real.cos (κ * θ) * cosDensity θ : ℝ) : ℂ)
      = P κ i j * (w κ : ℂ) := by
    intro κ hκ
    rw [cosMoment κ (hev κ hκ)]
  rw [Finset.sum_congr rfl h1]
  have hT : ∑ κ ∈ s, P κ i j * (w κ : ℂ) = P 0 i j - (1 / 2 : ℂ) * (P 2 i j + P (-2) i j) := by
    set T : Finset ℤ := {0, 2, -2} with hT
    have e1 : ∑ κ ∈ s, P κ i j * (w κ : ℂ) = ∑ κ ∈ s ∪ T, P κ i j * (w κ : ℂ) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro κ _ hκ
      simp [hs κ hκ]
    have e2 : ∑ κ ∈ T, P κ i j * (w κ : ℂ) = ∑ κ ∈ s ∪ T, P κ i j * (w κ : ℂ) := by
      apply Finset.sum_subset Finset.subset_union_right
      intro κ _ hκ
      have : κ ≠ 0 ∧ κ ≠ 2 ∧ κ ≠ -2 := by
        simp only [hT, Finset.mem_insert, Finset.mem_singleton, not_or] at hκ
        exact hκ
      simp [hw, this.1, this.2.1, this.2.2]
    rw [e1, ← e2, hT, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [hw]
    ring
  rw [hT]
  simp [projL]
  ring

end NewEigenvalues
