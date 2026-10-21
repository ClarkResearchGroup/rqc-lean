import Noisy.TheoremA.ChainMarkov
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Noisy/TheoremA/Lemma12: moments in `L²` ⇒ convergence of spectral statistics, in particular the entropy

Module `Lemma12` of the Theorem A plan (`writeups/noisy/thmA_formal_plan.md`, §4; math: `moment_theorem.tex`,
Lemma 12). Everything is stated for a *finite list* `x : Fin d → ℝ` of nonnegative numbers (the eigenvalues of
`d X / tr X`) and a probability measure `μ` on `ℝ` supported in `[0, R]`
(`μ (Iio 0) = 0`, `μ (Ioi R) = 0`), with `m_k = ∫ y^k dμ`.

## Contents
* `entropy_list`, `vNE_eq` (**entropy identity**): for `x ≥ 0` with `∑ x = d`,
  `-∑ (x_i/d) log (x_i/d) = log d - (∑ x_i log x_i)/d`; for `X ⪰ 0`, `tr X > 0`,
  `vNE X = log d - (∑ x_i log x_i)/d` with `x = eigNorm X` (`x_i = d λ_i/tr X`); zero eigenvalues allowed.
  `mt_eq_sum`: `mt k X = (∑ x_i^k)/d` (`k ≥ 1`).
* `approx_det` (**Weierstrass step, pathwise**): for `f` continuous on `[0, ∞)` with `|f| ≤ C(1+x²)`, every `δ > 0`
  gives `q`, coefficients `c`, `Cp` such that, for every list `x ≥ 0`, every such `μ` and every `j`,
  `|(∑ f(x_i))/d - ∫ f dμ| ≤ 2δ + |∑_{k ≤ q} c_k ((∑ x_i^k)/d - m_k)| + Cp (∑ x_i^{q+2j})/d / (R+1)^{2j}`.
* `approx_det_moments`: consequently `|(∑ f(x_i))/d - ∫ f dμ| ≤ 3δ + A ∑_{k=1}^K |(∑ x_i^k)/d - m_k|`,
  with `K, A` depending only on `f, C, R, δ`.
* `prob_approx` (**probabilistic consequence**): there are `K` and `η' > 0` (depending only on `f, C, R, δ`) such that for every
  probability space, every `d > 0`, every random list `x ≥ 0` and every `μ` as above, if
  `E |M_k - m_k|² ≤ η'` for all `1 ≤ k ≤ K` (`M_k = (∑ x_i^k)/d` a.s.), then
  `P(|(∑ f(x_i))/d - ∫ f dμ| ≥ δ) ≤ δ`. Constants are independent of `d`, the space and any index
  (uniformity in `t` is built in).
* `entropy_prob`: the same for the chain: `X : Ω → M_d(ℂ)` a.s. positive semidefinite with positive trace,
  moments `mt k (X ω)`, conclusion `P(|vNE (X ω) - (log d - ∫ y log y dμ)| ≥ δ) ≤ δ`.
* `measure_Ioi_eq_zero_of_moment_le`, `measure_Ioi_eq_zero_of_moments`: a probability measure on `[0, ∞)` whose moments
  satisfy `∫ y^k = m_k`, `1 ≤ m_k ≤ A R^k`, is supported in `[0, R]` (integrability of `y^k` is automatic from
  `m_k ≠ 0`, `integrable_of_integral_ne_zero`). `mt_one_of_pos`: `m̃_1 = 1` (the case `k = 1`, not covered by Theorem A).
-/

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder ENNReal

noncomputable section

namespace NoisyA

namespace Lemma12

/-! ## 1. Entropy identity -/

/-- the entropy of the list `x / d` -/
theorem entropy_list {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) :
    -∑ i, (x i / d) * Real.log (x i / d) = Real.log d - (∑ i, x i * Real.log (x i)) / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have key : ∀ i, (x i / d) * Real.log (x i / d)
      = (x i * Real.log (x i)) / d - (x i / d) * Real.log d := by
    intro i
    rcases (hx i).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' hd'.ne']; ring
  simp_rw [key]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div, hs, div_self hd'.ne']
  ring

/-- the eigenvalue vector `x_i = d λ_i / tr X` of a Hermitian matrix, `0` for a non-Hermitian one -/
def specVec {d : ℕ} (X : Mat d) : Fin d → ℝ :=
  fun i => if h : X.IsHermitian then eigNorm X h i else 0

theorem specVec_eq {d : ℕ} {X : Mat d} (hX : X.IsHermitian) : specVec X = eigNorm X hX := by
  funext i; simp [specVec, hX]

/-- **Entropy identity**: `S(X / tr X) = log d - (1/d) ∑ x_i log x_i`, `x_i = d λ_i/tr X` (zero eigenvalues allowed). -/
theorem vNE_eq {d : ℕ} {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) (hd : 0 < d) :
    NoisyStatement.vNE X = Real.log d - (∑ i, specVec X i * Real.log (specVec X i)) / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ∑ j, hX.1.eigenvalues j = X.trace.re := by
    have := (Rqc.trace_pow_eq_sum hX.1 1).symm
    simpa using this
  rw [specVec_eq hX.1, ← entropy_list hd (eigNorm_nonneg hX) (eigNorm_sum hX hT)]
  unfold NoisyStatement.vNE
  rw [dite_eq_left_of_eq_true (eq_true hX.1), h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold eigNorm
  have hxi : d * hX.1.eigenvalues i / X.trace.re / d = hX.1.eigenvalues i / X.trace.re := by
    field_simp
  rw [hxi]

/-- `m̃_k(X/tr X) = (1/d) ∑ x_i^k`, `x = specVec X` (for `k ≥ 1`) -/
theorem mt_eq_sum {d : ℕ} {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 1 ≤ k) :
    mt k X = (∑ i, specVec X i ^ k) / d := by
  rw [mt_eq_logConvex hX hT hk, specVec_eq hX.1]
  rfl

/-! ## 2. Deterministic approximation (Weierstrass step, pathwise) -/

/-- a measure on `ℝ` supported in `[0, R]` is a.e. in `[0, R]` -/
theorem ae_mem_Icc {μ : Measure ℝ} {R : ℝ} (h0 : μ (Set.Iio 0) = 0) (hR : μ (Set.Ioi R) = 0) :
    ∀ᵐ y ∂μ, y ∈ Set.Icc 0 R := by
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null h0 hR)
  intro y hy
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hy
  rcases hy with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- a function continuous on `[0, ∞)` is integrable for a finite measure supported in `[0, R]` -/
theorem integrable_of_supp {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (h0 : μ (Set.Iio 0) = 0)
    (hR : μ (Set.Ioi R) = 0) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) : Integrable g μ := by
  have hres : μ.restrict (Set.Icc 0 R) = μ := Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc h0 hR)
  have : IntegrableOn g (Set.Icc 0 R) μ :=
    (hg.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, hres] at this

/-- **Weierstrass step of Lemma 12, pathwise.** `f` continuous on `[0, ∞)` with `|f| ≤ C (1 + x²)`, `μ` a probability
measure on `[0, R]`. For every `δ > 0` there are `q ≥ 2`, coefficients `c` and `Cp ≥ 0` such that for every list
`x ≥ 0` and every `j`:
`|(∑ f(x_i))/d - ∫ f dμ| ≤ 2δ + |∑_{k ≤ q} c_k ((∑ x_i^k)/d - ∫ y^k dμ)| + Cp ((∑ x_i^{q+2j})/d)/(R+1)^{2j}`. -/
theorem approx_det {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x ^ 2)) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℕ) (c : ℕ → ℝ) (Cp : ℝ), 2 ≤ q ∧ 0 ≤ Cp ∧
      ∀ (d : ℕ), 0 < d → ∀ (x : Fin d → ℝ), (∀ i, 0 ≤ x i) → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        μ (Set.Iio 0) = 0 → μ (Set.Ioi R) = 0 → ∀ j : ℕ,
        |(∑ i, f (x i)) / d - ∫ y, f y ∂μ|
          ≤ 2 * δ + |∑ k ∈ Finset.range (q + 1), c k * ((∑ i, x i ^ k) / d - ∫ y, y ^ k ∂μ)|
            + Cp * ((∑ i, x i ^ (q + 2 * j)) / d) / (R + 1) ^ (2 * j) := by
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one] at this
    exact le_trans (abs_nonneg _) this
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 (R + 1) f
    (hf.mono Set.Icc_subset_Ici_self) δ hδ
  set q : ℕ := max P.natDegree 2 with hq
  set c : ℕ → ℝ := fun k => P.coeff k with hc
  set Cp : ℝ := 2 * C + ∑ k ∈ Finset.range (q + 1), |c k| with hCp
  have hCp0 : 0 ≤ Cp := by
    have : 0 ≤ ∑ k ∈ Finset.range (q + 1), |c k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    rw [hCp]; linarith
  refine ⟨q, c, Cp, le_max_right _ _, hCp0, ?_⟩
  intro d hd x hx μ _ h0 hR' j
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hPeval : ∀ y : ℝ, P.eval y = ∑ k ∈ Finset.range (q + 1), c k * y ^ k := fun y =>
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self q)) y
  have hR1 : (1 : ℝ) < R + 1 := by linarith
  have hR1pos : (0 : ℝ) < R + 1 := by linarith
  -- pointwise bound on `g = f - P`
  have hg : ∀ y : ℝ, 0 ≤ y →
      |f y - P.eval y| ≤ δ + Cp * (y ^ (q + 2 * j) / (R + 1) ^ (2 * j)) := by
    intro y hy
    have htail : 0 ≤ Cp * (y ^ (q + 2 * j) / (R + 1) ^ (2 * j)) := by positivity
    rcases le_or_gt y (R + 1) with h | h
    · have := hP y ⟨hy, h⟩
      rw [abs_sub_comm]
      linarith
    · have hy1 : 1 ≤ y := by linarith
      have hq2 : 2 ≤ q := le_max_right _ _
      have hyq : y ^ 2 ≤ y ^ q := pow_le_pow_right₀ hy1 hq2
      have hf1 : |f y| ≤ 2 * C * y ^ q := by
        calc |f y| ≤ C * (1 + y ^ 2) := hC y hy
          _ ≤ C * (2 * y ^ q) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            have : 1 ≤ y ^ 2 := one_le_pow₀ hy1
            linarith
          _ = 2 * C * y ^ q := by ring
      have hP1 : |P.eval y| ≤ (∑ k ∈ Finset.range (q + 1), |c k|) * y ^ q := by
        rw [hPeval y, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ k)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact pow_le_pow_right₀ hy1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hratio : y ^ q ≤ y ^ (q + 2 * j) / (R + 1) ^ (2 * j) := by
        have h1 : 1 ≤ (y / (R + 1)) ^ (2 * j) :=
          one_le_pow₀ ((one_le_div hR1pos).mpr h.le)
        have h2 : y ^ (q + 2 * j) / (R + 1) ^ (2 * j) = y ^ q * (y / (R + 1)) ^ (2 * j) := by
          rw [div_pow, pow_add]; ring
        rw [h2]
        have : 0 ≤ y ^ q := by positivity
        nlinarith
      have hsum : |f y - P.eval y| ≤ Cp * y ^ q := by
        calc |f y - P.eval y| ≤ |f y| + |P.eval y| := abs_sub _ _
          _ ≤ 2 * C * y ^ q + (∑ k ∈ Finset.range (q + 1), |c k|) * y ^ q := by linarith
          _ = Cp * y ^ q := by rw [hCp]; ring
      have : Cp * y ^ q ≤ Cp * (y ^ (q + 2 * j) / (R + 1) ^ (2 * j)) :=
        mul_le_mul_of_nonneg_left hratio hCp0
      linarith
  -- integrability
  have hfint : Integrable f μ := integrable_of_supp h0 hR' hf
  have hPint : Integrable (fun y => P.eval y) μ :=
    integrable_of_supp h0 hR' P.continuous.continuousOn
  have hmon : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ := fun k =>
    integrable_of_supp h0 hR' (continuous_pow k).continuousOn
  -- polynomial part
  have hpoly : (∑ i, P.eval (x i)) / d - ∫ y, P.eval y ∂μ
      = ∑ k ∈ Finset.range (q + 1), c k * ((∑ i, x i ^ k) / d - ∫ y, y ^ k ∂μ) := by
    have e1 : (∑ i, P.eval (x i)) / d = ∑ k ∈ Finset.range (q + 1), c k * ((∑ i, x i ^ k) / d) := by
      simp_rw [hPeval]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    have e2 : ∫ y, P.eval y ∂μ = ∑ k ∈ Finset.range (q + 1), c k * ∫ y, y ^ k ∂μ := by
      simp_rw [hPeval]
      rw [integral_finsetSum _ fun k _ => (hmon k).const_mul (c k)]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [e1, e2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- remainder part
  have hrem1 : |(∑ i, (f (x i) - P.eval (x i))) / d|
      ≤ δ + Cp * ((∑ i, x i ^ (q + 2 * j)) / d) / (R + 1) ^ (2 * j) := by
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |f (x i) - P.eval (x i)|
        ≤ ∑ i, (δ + Cp * (x i ^ (q + 2 * j) / (R + 1) ^ (2 * j))) :=
          Finset.sum_le_sum fun i _ => hg (x i) (hx i)
      _ = d * δ + Cp * (∑ i, x i ^ (q + 2 * j)) / (R + 1) ^ (2 * j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = (δ + Cp * ((∑ i, x i ^ (q + 2 * j)) / d) / (R + 1) ^ (2 * j)) * d := by
          field_simp
  have hrem2 : |∫ y, (f y - P.eval y) ∂μ| ≤ δ := by
    have hb : ∀ᵐ y ∂μ, ‖f y - P.eval y‖ ≤ δ := by
      filter_upwards [ae_mem_Icc h0 hR'] with y hy
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hP y ⟨hy.1, hy.2.trans (by linarith)⟩).le
    have := norm_integral_le_of_norm_le_const hb
    simpa [Real.norm_eq_abs] using this
  -- assemble
  have hsplit : (∑ i, f (x i)) / d - ∫ y, f y ∂μ
      = ((∑ i, P.eval (x i)) / d - ∫ y, P.eval y ∂μ)
        + ((∑ i, (f (x i) - P.eval (x i))) / d - ∫ y, (f y - P.eval y) ∂μ) := by
    rw [integral_sub hfint hPint, Finset.sum_sub_distrib]
    ring
  rw [hsplit, hpoly]
  calc _ ≤ |∑ k ∈ Finset.range (q + 1), c k * ((∑ i, x i ^ k) / d - ∫ y, y ^ k ∂μ)|
        + |(∑ i, (f (x i) - P.eval (x i))) / d - ∫ y, (f y - P.eval y) ∂μ| := abs_add_le _ _
    _ ≤ |∑ k ∈ Finset.range (q + 1), c k * ((∑ i, x i ^ k) / d - ∫ y, y ^ k ∂μ)|
        + (|(∑ i, (f (x i) - P.eval (x i))) / d| + |∫ y, (f y - P.eval y) ∂μ|) := by
          gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

/-- **Pathwise Lemma 12 in terms of low moments only.** There are `K` and `A > 0` (depending only on
`f, C, R, δ`) such that for every list `x ≥ 0` and every probability measure `μ` on `[0, R]`,
`|(∑ f(x_i))/d - ∫ f dμ| ≤ 3δ + A ∑_{k=1}^{K} |(∑ x_i^k)/d - ∫ y^k dμ|`. -/
theorem approx_det_moments {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x ^ 2)) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (A : ℝ), 0 < A ∧
      ∀ (d : ℕ), 0 < d → ∀ (x : Fin d → ℝ), (∀ i, 0 ≤ x i) → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        μ (Set.Iio 0) = 0 → μ (Set.Ioi R) = 0 →
        |(∑ i, f (x i)) / d - ∫ y, f y ∂μ|
          ≤ 3 * δ + A * ∑ k ∈ Finset.Icc 1 K, |(∑ i, x i ^ k) / d - ∫ y, y ^ k ∂μ| := by
  obtain ⟨q, c, Cp, hq2, hCp0, H⟩ := approx_det hf hC hR hδ
  have hR1pos : (0 : ℝ) < R + 1 := by linarith
  have hr0 : 0 ≤ (R / (R + 1)) ^ 2 := by positivity
  have hr1 : (R / (R + 1)) ^ 2 < 1 := by
    have : R / (R + 1) < 1 := by rw [div_lt_one hR1pos]; linarith
    have h0 : 0 ≤ R / (R + 1) := by positivity
    nlinarith
  have hlim : Tendsto (fun j : ℕ => Cp * R ^ q * ((R / (R + 1)) ^ 2) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (Cp * R ^ q)
  obtain ⟨j, hj⟩ := (hlim.eventually (ge_mem_nhds hδ)).exists
  set K : ℕ := q + 2 * j with hK
  set a : ℝ := ∑ k ∈ Finset.range (q + 1), |c k| with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hb0 : 0 ≤ Cp / (R + 1) ^ (2 * j) := by positivity
  refine ⟨K, a + Cp / (R + 1) ^ (2 * j) + 1, by positivity, ?_⟩
  intro d hd x hx μ _ h0 hR'
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set D : ℕ → ℝ := fun k => |(∑ i, x i ^ k) / d - ∫ y, y ^ k ∂μ| with hD
  set S : ℝ := ∑ k ∈ Finset.Icc 1 K, D k with hS
  have hD0 : ∀ k, 0 ≤ D k := fun k => abs_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hD0 k
  have hDzero : D 0 = 0 := by
    simp only [hD, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      integral_const, probReal_univ (μ := μ), smul_eq_mul]
    rw [div_self hd'.ne']; simp
  have hDS : ∀ k, k ≤ K → D k ≤ S := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, hDzero]; exact hS0
    · exact Finset.single_le_sum (f := D) (fun k _ => hD0 k) (Finset.mem_Icc.mpr ⟨h, hk⟩)
  -- the polynomial term
  have hpoly : |∑ k ∈ Finset.range (q + 1), c k * ((∑ i, x i ^ k) / d - ∫ y, y ^ k ∂μ)| ≤ a * S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [ha, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hDS k (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
  -- the tail term
  have hmK : ∫ y, y ^ K ∂μ ≤ R ^ K := by
    have hb : ∀ᵐ y ∂μ, ‖y ^ K‖ ≤ R ^ K := by
      filter_upwards [ae_mem_Icc h0 hR'] with y hy
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact pow_le_pow_left₀ hy.1 hy.2 K
    have := norm_integral_le_of_norm_le_const hb
    simp only [Real.norm_eq_abs, probReal_univ (μ := μ), mul_one] at this
    exact (le_abs_self _).trans this
  have hempK : (∑ i, x i ^ K) / d ≤ R ^ K + D K := by
    have : (∑ i, x i ^ K) / d - ∫ y, y ^ K ∂μ ≤ D K := le_abs_self _
    linarith
  have htail : Cp * ((∑ i, x i ^ K) / d) / (R + 1) ^ (2 * j)
      ≤ δ + Cp / (R + 1) ^ (2 * j) * S := by
    have h1 : Cp * ((∑ i, x i ^ K) / d) / (R + 1) ^ (2 * j)
        ≤ Cp * (R ^ K + D K) / (R + 1) ^ (2 * j) := by
      gcongr
    have h2 : Cp * (R ^ K + D K) / (R + 1) ^ (2 * j)
        = Cp * R ^ q * ((R / (R + 1)) ^ 2) ^ j + Cp / (R + 1) ^ (2 * j) * D K := by
      rw [← pow_mul, div_pow, hK, pow_add]; field_simp
    have h3 : Cp / (R + 1) ^ (2 * j) * D K ≤ Cp / (R + 1) ^ (2 * j) * S :=
      mul_le_mul_of_nonneg_left (hDS K le_rfl) (by positivity)
    linarith
  have := H d hd x hx μ h0 hR' j
  have hS' : 0 ≤ S := hS0
  calc _ ≤ _ := this
    _ ≤ 2 * δ + a * S + (δ + Cp / (R + 1) ^ (2 * j) * S) := by linarith
    _ ≤ _ := by nlinarith

/-! ## 3. Probabilistic consequence -/

/-- **Lemma 12, probabilistic form.** For `f` continuous on `[0, ∞)` with `|f| ≤ C (1 + x²)`, `R > 0`, `δ > 0`
there are `K` and `η' > 0` (depending only on `f, C, R, δ`; not on `d`, the probability space, the
random list or `μ`) with the following property. Let `x : Ω → (Fin d → ℝ)` be a random list, a.s. `≥ 0`, with
`M_k = (∑ x_i^k)/d` a.s. (`k ≥ 1`) and `M_k` a.e.-measurable, and let `μ` be a probability measure supported in
`[0, R]`. If `E (M_k - ∫ y^k dμ)² ≤ η'` for `1 ≤ k ≤ K` (as a lower Lebesgue integral), then
`P(|(1/d) ∑ f(x_i) - ∫ f dμ| ≥ δ) ≤ δ`. -/
theorem prob_approx {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x ^ 2)) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ), 0 < d →
        ∀ (x : Ω → Fin d → ℝ) (M : ℕ → Ω → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        μ (Set.Iio 0) = 0 → μ (Set.Ioi R) = 0 →
        (∀ k, AEMeasurable (M k) P) →
        (∀ᵐ ω ∂P, (∀ i, 0 ≤ x ω i) ∧ ∀ k, 1 ≤ k → (∑ i, x ω i ^ k) / d = M k ω) →
        (∀ k, 1 ≤ k → k ≤ K →
          ∫⁻ ω, ENNReal.ofReal ((M k ω - ∫ y, y ^ k ∂μ) ^ 2) ∂P ≤ ENNReal.ofReal η') →
        (P {ω | δ ≤ |(∑ i, f (x ω i)) / d - ∫ y, f y ∂μ|}).toReal ≤ δ := by
  obtain ⟨K, A, hA, H⟩ := approx_det_moments hf hC hR (δ := δ / 4) (by positivity)
  set a : ℝ := δ / (4 * A * (K + 1)) with ha
  have ha0 : 0 < a := by positivity
  set η' : ℝ := δ * a ^ 2 / (K + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  refine ⟨K, η', hη'0, ?_⟩
  intro Ω _ P _ d hd x M μ _ h0 hR' hMeas hgood hmom
  -- Chebyshev for each `k`
  have hcheb : ∀ k, 1 ≤ k → k ≤ K →
      P {ω | a ≤ |M k ω - ∫ y, y ^ k ∂μ|} ≤ ENNReal.ofReal (η' / a ^ 2) := by
    intro k hk1 hkK
    have hm : AEMeasurable (fun ω => ENNReal.ofReal ((M k ω - ∫ y, y ^ k ∂μ) ^ 2)) P :=
      ((hMeas k).sub_const _).pow_const 2 |>.ennreal_ofReal
    have h1 := meas_ge_le_lintegral_div hm (ε := ENNReal.ofReal (a ^ 2))
      (by simpa using ha0.ne') ENNReal.ofReal_ne_top
    refine le_trans (measure_mono ?_) (h1.trans ?_)
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_abs (M k ω - ∫ y, y ^ k ∂μ), abs_nonneg (M k ω - ∫ y, y ^ k ∂μ)]
    · rw [ENNReal.ofReal_div_of_pos (by positivity)]
      exact ENNReal.div_le_div_right (hmom k hk1 hkK) _
  -- inclusion of events
  have hsub : {ω | δ ≤ |(∑ i, f (x ω i)) / d - ∫ y, f y ∂μ|}
      ≤ᵐ[P] ⋃ k ∈ Finset.Icc 1 K, {ω | a ≤ |M k ω - ∫ y, y ^ k ∂μ|} := by
    filter_upwards [hgood] with ω hω hS
    have hS : δ ≤ |(∑ i, f (x ω i)) / d - ∫ y, f y ∂μ| := hS
    have hH := H d hd (x ω) hω.1 μ h0 hR'
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hD : ∀ k ∈ Finset.Icc 1 K, |(∑ i, x ω i ^ k) / d - ∫ y, y ^ k ∂μ| ≤ a := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [hω.2 k hk'.1]
      exact (hnot k hk).le
    have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 K)
      (fun k => |(∑ i, x ω i ^ k) / d - ∫ y, y ^ k ∂μ|) a hD
    simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have h4 : A * (K * a) < δ / 4 := by
      have : (K : ℝ) * a < δ / (4 * A) := by
        rw [ha, lt_div_iff₀ (by positivity)]
        have hK1 : (0 : ℝ) < K + 1 := by positivity
        calc (K : ℝ) * (δ / (4 * A * (K + 1))) * (4 * A)
            = δ * (K / (K + 1)) := by field_simp
          _ < δ * 1 := by
            apply mul_lt_mul_of_pos_left _ hδ
            rw [div_lt_one hK1]; linarith
          _ = δ := mul_one _
      calc A * (K * a) < A * (δ / (4 * A)) := mul_lt_mul_of_pos_left this hA
        _ = δ / 4 := by field_simp
    have := mul_le_mul_of_nonneg_left hsum hA.le
    linarith
  -- union bound
  have hunion : P {ω | δ ≤ |(∑ i, f (x ω i)) / d - ∫ y, f y ∂μ|} ≤ ENNReal.ofReal δ := by
    refine (measure_mono_ae hsub).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ k ∈ Finset.Icc 1 K, P {ω | a ≤ |M k ω - ∫ y, y ^ k ∂μ|}
        ≤ ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal (η' / a ^ 2) :=
          Finset.sum_le_sum fun k hk =>
            hcheb k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      _ = ENNReal.ofReal (K * (η' / a ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal δ := by
          apply ENNReal.ofReal_le_ofReal
          have hK1 : (0 : ℝ) < K + 1 := by positivity
          have : (K : ℝ) * (η' / a ^ 2) = δ * (K / (K + 1)) := by
            rw [hη']; field_simp
          rw [this]
          have : (K : ℝ) / (K + 1) ≤ 1 := by rw [div_le_one hK1]; linarith
          nlinarith
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hunion

/-! ## 4. The entropy -/

/-- `|y log y| ≤ 1 + y²` on `[0, ∞)` -/
theorem abs_mul_log_le {y : ℝ} (hy : 0 ≤ y) : |y * Real.log y| ≤ 1 * (1 + y ^ 2) := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos h
    have h2 : -Real.log y ≤ y⁻¹ - 1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
      rwa [Real.log_inv] at this
    have h3 : -(y * Real.log y) ≤ 1 - y := by
      have := mul_le_mul_of_nonneg_left h2 h.le
      rw [mul_sub, mul_inv_cancel₀ h.ne'] at this
      linarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y]

/-- **Entropy form of Lemma 12.** There are `K` and `η' > 0` (depending only on `R, δ`; not on `d`, the probability space,
the random matrix or `μ`) such that: if `X : Ω → M_d(ℂ)` is a.s. positive semidefinite with positive trace, `μ` is a
probability measure on `[0, R]`, and `E (m̃_k(X) - ∫ y^k dμ)² ≤ η'` for all `1 ≤ k ≤ K`
(`m̃_k = mt k`), then
`P(|S(X/tr X) - (log d - ∫ y log y dμ)| ≥ δ) ≤ δ`. -/
theorem entropy_prob {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}, 0 < d →
        ∀ (X : Ω → Mat d) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        μ (Set.Iio 0) = 0 → μ (Set.Ioi R) = 0 →
        (∀ k, AEMeasurable (fun ω => mt k (X ω)) P) →
        (∀ᵐ ω ∂P, (X ω).PosSemidef ∧ 0 < (X ω).trace.re) →
        (∀ k, 1 ≤ k → k ≤ K → ∫ ω, (mt k (X ω) - ∫ y, y ^ k ∂μ) ^ 2 ∂P ≤ η') →
        (P {ω | δ ≤ |NoisyStatement.vNE (X ω) - (Real.log d - ∫ y, y * Real.log y ∂μ)|}).toReal ≤ δ := by
  obtain ⟨K, η', hη', H⟩ := prob_approx (f := fun y : ℝ => y * Real.log y) (C := 1)
    Real.continuous_mul_log.continuousOn (fun y hy => abs_mul_log_le hy) hR hδ
  refine ⟨K, η', hη', ?_⟩
  intro Ω _ P _ d hd X μ _ h0 hR' hMeas hX hmom
  have hgood : ∀ᵐ ω ∂P, (∀ i, 0 ≤ specVec (X ω) i) ∧
      ∀ k, 1 ≤ k → (∑ i, specVec (X ω) i ^ k) / d = mt k (X ω) := by
    filter_upwards [hX] with ω hω
    refine ⟨fun i => ?_, fun k hk => (mt_eq_sum hω.1 hω.2 hk).symm⟩
    rw [specVec_eq hω.1.1]
    exact eigNorm_nonneg hω.1 i
  have hmom' : ∀ k, 1 ≤ k → k ≤ K →
      ∫⁻ ω, ENNReal.ofReal ((mt k (X ω) - ∫ y, y ^ k ∂μ) ^ 2) ∂P ≤ ENNReal.ofReal η' := by
    intro k hk1 hkK
    set m : ℝ := ∫ y, y ^ k ∂μ with hm
    have hint : Integrable (fun ω => (mt k (X ω) - m) ^ 2) P := by
      refine Integrable.of_bound (((hMeas k).sub_const m).pow_const 2).aestronglyMeasurable
        (((d : ℝ) ^ (k - 1) + |m|) ^ 2) ?_
      filter_upwards [hX] with ω hω
      have h1 := mt_nonneg hω.1 k
      have h2 := mt_le_pow hω.1 hk1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have : |mt k (X ω) - m| ≤ (d : ℝ) ^ (k - 1) + |m| := by
        calc |mt k (X ω) - m| ≤ |mt k (X ω)| + |m| := abs_sub _ _
          _ ≤ _ := by rw [abs_of_nonneg h1]; linarith
      calc (mt k (X ω) - m) ^ 2 = |mt k (X ω) - m| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hmom k hk1 hkK)
  have hmain := H P d hd (fun ω => specVec (X ω)) (fun k ω => mt k (X ω)) μ h0 hR' hMeas hgood hmom'
  have hsub : {ω | δ ≤ |NoisyStatement.vNE (X ω) - (Real.log d - ∫ y, y * Real.log y ∂μ)|}
      ≤ᵐ[P] {ω | δ ≤ |(∑ i, specVec (X ω) i * Real.log (specVec (X ω) i)) / d
        - ∫ y, y * Real.log y ∂μ|} := by
    filter_upwards [hX] with ω hω hS
    have hS : δ ≤ |NoisyStatement.vNE (X ω) - (Real.log d - ∫ y, y * Real.log y ∂μ)| := hS
    show δ ≤ _
    rw [vNE_eq hω.1 hω.2 hd] at hS
    rw [← abs_neg]
    convert hS using 2
    ring
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans hmain

/-! ## 5. Support of the limit law from moment bounds -/

/-- a probability measure on `[0, ∞)` with `∫ y^k ≤ A R^k` for all `k` has support in `[0, R]` -/
theorem measure_Ioi_eq_zero_of_moment_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    {A R : ℝ} (hR : 0 ≤ R) (hint : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ)
    (hb : ∀ k : ℕ, ∫ y, y ^ k ∂μ ≤ A * R ^ k) : μ (Set.Ioi R) = 0 := by
  have hnn : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
    rw [this]; exact h0
  -- `μ (Ioi R') = 0` for each `R' > R`
  have key : ∀ R' : ℝ, R < R' → μ (Set.Ioi R') = 0 := by
    intro R' hRR'
    have hR'0 : 0 < R' := lt_of_le_of_lt hR hRR'
    have hk : ∀ k : ℕ, μ.real (Set.Ioi R') ≤ A * (R / R') ^ k := by
      intro k
      have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun y : ℝ => y ^ k)
        (hnn.mono fun y hy => pow_nonneg hy k) (hint k) (R' ^ k)
      have h2 : μ.real (Set.Ioi R') ≤ μ.real {y : ℝ | R' ^ k ≤ y ^ k} := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro y hy
        exact pow_le_pow_left₀ hR'0.le (le_of_lt hy) k
      have h3 : R' ^ k * μ.real (Set.Ioi R') ≤ A * R ^ k :=
        calc R' ^ k * μ.real (Set.Ioi R') ≤ R' ^ k * μ.real {y : ℝ | R' ^ k ≤ y ^ k} :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ ∫ y, y ^ k ∂μ := h1
          _ ≤ A * R ^ k := hb k
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    have hlim : Tendsto (fun k : ℕ => A * (R / R') ^ k) atTop (𝓝 0) := by
      have h0' : 0 ≤ R / R' := by positivity
      have h1' : R / R' < 1 := by rw [div_lt_one hR'0]; exact hRR'
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0' h1').const_mul A
    have : μ.real (Set.Ioi R') ≤ 0 := ge_of_tendsto' hlim hk
    have h2 : μ.real (Set.Ioi R') = 0 := le_antisymm this measureReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp h2).resolve_right (measure_ne_top _ _)
  have hU : Set.Ioi R = ⋃ n : ℕ, Set.Ioi (R + 1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hU]
  exact measure_iUnion_null fun n => key _ (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)

/-- Bochner integrals of non-integrable functions vanish, so a nonzero integral forces integrability -/
theorem integrable_of_integral_ne_zero {μ : Measure ℝ} {g : ℝ → ℝ} (h : ∫ y, g y ∂μ ≠ 0) :
    Integrable g μ := by
  by_contra hg
  exact h (integral_undef hg)

/-- the form needed by the assembly: `∫ y^k dμ = m_k` with `1 ≤ m_k ≤ A R^k` (all `k`) puts `μ` on `[0, R]` -/
theorem measure_Ioi_eq_zero_of_moments {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    {A R : ℝ} (hR : 0 ≤ R) {m : ℕ → ℝ} (hm : ∀ k : ℕ, ∫ y, y ^ k ∂μ = m k) (hm1 : ∀ k, 1 ≤ m k)
    (hmb : ∀ k, m k ≤ A * R ^ k) : μ (Set.Ioi R) = 0 :=
  measure_Ioi_eq_zero_of_moment_le h0 hR
    (fun k => integrable_of_integral_ne_zero (by rw [hm k]; linarith [hm1 k]))
    (fun k => by rw [hm k]; exact hmb k)

/-- `m̃_1 = 1` when `tr X > 0` -/
theorem mt_one_of_pos {d : ℕ} {X : Mat d} (hT : 0 < X.trace.re) : mt 1 X = 1 := by
  simp [mt, hT.ne']

end Lemma12

end NoisyA

end

#print axioms NoisyA.Lemma12.vNE_eq
#print axioms NoisyA.Lemma12.mt_eq_sum
#print axioms NoisyA.Lemma12.approx_det
#print axioms NoisyA.Lemma12.approx_det_moments
#print axioms NoisyA.Lemma12.prob_approx
#print axioms NoisyA.Lemma12.entropy_prob
#print axioms NoisyA.Lemma12.measure_Ioi_eq_zero_of_moments
#print axioms NoisyA.Lemma12.mt_one_of_pos
