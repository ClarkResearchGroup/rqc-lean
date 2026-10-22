import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import RqcLean.Matrix.SpecSum

/-!
# Differentiating `n ↦ ∫ F · gⁿ` and `n ↦ ∫ F · Σᵢ λᵢ(M)ⁿ` under the integral

The exponent `n` of a Mellin-type moment `n ↦ E[F · gⁿ]` is differentiated under the integral sign by
dominated differentiation (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).  The domination is automatic
as soon as `log g` is bounded, which is the case for a positive continuous `g` on a compact space and for
spectra in a window `[a, b]` with `0 < a`.

Main results:
* `Rqc.exists_bound_rpow_log`: if `|log y| ≤ L` then `|y^x|` and `|y^x log y|` are bounded by one constant `K`,
  for all `x` within `1` of `n₀`;
* `Rqc.hasDerivAt_integral_mul_of_bounded`: the abstract form (bounded weight `F`, bounded `Φ' x`);
* `Rqc.hasDerivAt_integral_mul_rpow`: on a compact space with a finite measure, for continuous `F` and
  continuous positive `g`, `d/dn E[F gⁿ] = E[F gⁿ log g]` at every `n₀`;
* `Rqc.hasDerivAt_integral_mul_specSum_rpow`: the spectral-sum version, for a continuous matrix-valued map
  with spectra in a window `[a, b]`, `0 < a`, and a bounded measurable weight `F`:
  `d/dn E[F · tr Mⁿ] = E[F · tr (Mⁿ log M)]` at every `n₀`;
* `Rqc.abs_specSum_le`, `Rqc.abs_specSum_id_le`: spectral sums over a window are bounded by `d` times the
  bound of the summand (`|tr M| ≤ d b`).
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace Rqc

/-! ## Elementary bounds -/

/-- If `|log y| ≤ L` then `|y^x|` and `|y^x log y|` are bounded by one constant `K` (depending on `L`,
`n₀` only) for every `x` within `1` of `n₀`. -/
theorem exists_bound_rpow_log (L n₀ : ℝ) :
    ∃ K : ℝ, ∀ y : ℝ, 0 < y → |Real.log y| ≤ L → ∀ x ∈ Ioo (n₀ - 1) (n₀ + 1),
      |y ^ x| ≤ K ∧ |y ^ x * Real.log y| ≤ K := by
  refine ⟨Real.exp (L * (|n₀| + 1)) * (1 + L), fun y hy hL x hx => ?_⟩
  have hL0 : 0 ≤ L := (abs_nonneg _).trans hL
  have hx' : |x| ≤ |n₀| + 1 := by
    rw [abs_le]
    constructor
    · linarith [hx.1, neg_abs_le n₀]
    · linarith [hx.2, le_abs_self n₀]
  have hpow : y ^ x ≤ Real.exp (L * (|n₀| + 1)) := by
    rw [Real.rpow_def_of_pos hy]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log y * x ≤ |Real.log y * x| := le_abs_self _
      _ = |Real.log y| * |x| := abs_mul _ _
      _ ≤ L * (|n₀| + 1) := mul_le_mul hL hx' (abs_nonneg _) hL0
  have hy0 : 0 ≤ y ^ x := (Real.rpow_pos_of_pos hy x).le
  have hE : 0 < Real.exp (L * (|n₀| + 1)) := Real.exp_pos _
  constructor
  · rw [abs_of_nonneg hy0]
    nlinarith
  · rw [abs_mul, abs_of_nonneg hy0]
    calc y ^ x * |Real.log y| ≤ Real.exp (L * (|n₀| + 1)) * L :=
          mul_le_mul hpow hL (abs_nonneg _) hE.le
      _ ≤ Real.exp (L * (|n₀| + 1)) * (1 + L) := by nlinarith

/-- `y ∈ [a, b]`, `0 < a` gives `|log y| ≤ |log a| + |log b|`. -/
theorem abs_log_le_of_mem_Icc {a b y : ℝ} (ha : 0 < a) (hy : y ∈ Icc a b) :
    |Real.log y| ≤ |Real.log a| + |Real.log b| := by
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  have h1 : Real.log a ≤ Real.log y := Real.log_le_log ha hy.1
  have h2 : Real.log y ≤ Real.log b := Real.log_le_log hy0 hy.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

/-! ## The abstract statement -/

/-- **Differentiation under the integral, bounded form.**  For a finite measure `μ`, a bounded measurable
weight `F`, a family `Φ n` of measurable functions with `Φ n₀` and the derivatives `Φ' x` (`x` within `1` of
`n₀`) uniformly bounded and `n ↦ Φ n ω` differentiable with derivative `Φ' x ω` at every `x` near `n₀`:
`d/dn ∫ F Φ n = ∫ F Φ' n₀` at `n₀`. -/
theorem hasDerivAt_integral_mul_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} {Φ Φ' : ℝ → Ω → ℝ} {n₀ C K : ℝ}
    (hF : AEStronglyMeasurable F μ) (hFC : ∀ᵐ ω ∂μ, |F ω| ≤ C)
    (hΦ : ∀ n, AEStronglyMeasurable (Φ n) μ) (hΦ' : AEStronglyMeasurable (Φ' n₀) μ)
    (hΦb : ∀ ω, |Φ n₀ ω| ≤ K) (hΦ'b : ∀ ω, ∀ x ∈ Ioo (n₀ - 1) (n₀ + 1), |Φ' x ω| ≤ K)
    (hΦd : ∀ ω, ∀ x ∈ Ioo (n₀ - 1) (n₀ + 1), HasDerivAt (fun n => Φ n ω) (Φ' x ω) x) :
    HasDerivAt (fun n => ∫ ω, F ω * Φ n ω ∂μ) (∫ ω, F ω * Φ' n₀ ω ∂μ) n₀ := by
  have hs : Ioo (n₀ - 1) (n₀ + 1) ∈ 𝓝 n₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun n ω => F ω * Φ n ω) (x₀ := n₀) (bound := fun _ => C * K) hs
    (Eventually.of_forall fun n => hF.mul (hΦ n))
    (Integrable.of_bound (hF.mul (hΦ n₀)) (C * K) (by
      filter_upwards [hFC] with ω h
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h (hΦb ω) (abs_nonneg _) ((abs_nonneg _).trans h)))
    (F' := fun n ω => F ω * Φ' n ω) (hF.mul hΦ')
    (by
      filter_upwards [hFC] with ω h x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h (hΦ'b ω x hx) (abs_nonneg _) ((abs_nonneg _).trans h))
    (integrable_const _)
    (Eventually.of_forall fun ω x hx => (hΦd ω x hx).const_mul (F ω))
  exact hmain.2

/-! ## Continuous functions on a compact space -/

/-- **`d/dn E[F gⁿ] = E[F gⁿ log g]`**: on a compact space with a finite measure, for continuous `F` and
continuous positive `g`, at every real `n₀` (`log g` is bounded, hence so is `gˣ log g` near `n₀`). -/
theorem hasDerivAt_integral_mul_rpow {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F g : Ω → ℝ} (hF : Continuous F) (hg : Continuous g) (hpos : ∀ ω, 0 < g ω) (n₀ : ℝ) :
    HasDerivAt (fun n : ℝ => ∫ ω, F ω * g ω ^ n ∂μ)
      (∫ ω, F ω * (g ω ^ n₀ * Real.log (g ω)) ∂μ) n₀ := by
  have hrpow : ∀ n : ℝ, Continuous fun ω => g ω ^ n := fun n =>
    hg.rpow_const fun ω => Or.inl (hpos ω).ne'
  have hlog : Continuous fun ω => Real.log (g ω) := hg.log fun ω => (hpos ω).ne'
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hlog.continuousOn
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨K, hK⟩ := exists_bound_rpow_log L n₀
  have hb : ∀ ω, ∀ x ∈ Ioo (n₀ - 1) (n₀ + 1),
      |g ω ^ x| ≤ K ∧ |g ω ^ x * Real.log (g ω)| ≤ K := fun ω x hx =>
    hK (g ω) (hpos ω) (by simpa [Real.norm_eq_abs] using hL ω (mem_univ ω)) x hx
  refine hasDerivAt_integral_mul_of_bounded (Φ := fun n ω => g ω ^ n)
    (Φ' := fun n ω => g ω ^ n * Real.log (g ω)) (C := C) (K := K) hF.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω (mem_univ ω))
    (fun n => (hrpow n).aestronglyMeasurable) ((hrpow n₀).mul hlog).aestronglyMeasurable
    (fun ω => (hb ω n₀ ⟨by linarith, by linarith⟩).1) (fun ω x hx => (hb ω x hx).2)
    (fun ω x _ => (Real.hasStrictDerivAt_const_rpow (hpos ω) x).hasDerivAt)

/-! ## Spectral sums over a window -/

variable {d : ℕ}

/-- a spectral sum over the window `[a, b]` is bounded by `d` times the bound of the summand -/
theorem abs_specSum_le {a b K : ℝ} {f : ℝ → ℝ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ specIn a b) (hf : ∀ y ∈ Icc a b, |f y| ≤ K) : |specSum f M| ≤ d * K := by
  rw [specSum_of_isHermitian hM.1]
  calc |∑ i, f (hM.1.eigenvalues i)| ≤ ∑ i, |f (hM.1.eigenvalues i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, K := Finset.sum_le_sum fun i _ => hf _ (mem_Icc_eigenvalues hM i)
    _ = d * K := by simp

/-- `|tr M| ≤ d b` for `M` with spectrum in `[a, b]`, `0 ≤ a` -/
theorem abs_specSum_id_le {a b : ℝ} (ha : 0 ≤ a) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ specIn a b) : |specSum id M| ≤ d * b :=
  abs_specSum_le hM fun y hy => by
    rw [id, abs_of_nonneg (ha.trans hy.1)]
    exact hy.2

/-- **`d/dn E[F · tr Mⁿ] = E[F · tr (Mⁿ log M)]`**: `M` a continuous matrix-valued map with spectra in a
window `[a, b]`, `0 < a`, `F` a bounded measurable weight, `μ` a finite measure; at every real `n₀`. -/
theorem hasDerivAt_integral_mul_specSum_rpow {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {a b : ℝ} (ha : 0 < a)
    {M : Ω → Matrix (Fin d) (Fin d) ℂ} (hM : Continuous M) (hMs : ∀ ω, M ω ∈ specIn a b)
    {F : Ω → ℝ} {C : ℝ} (hF : AEStronglyMeasurable F μ) (hFC : ∀ᵐ ω ∂μ, |F ω| ≤ C) (n₀ : ℝ) :
    HasDerivAt (fun n : ℝ => ∫ ω, F ω * specSum (fun x => x ^ n) (M ω) ∂μ)
      (∫ ω, F ω * specSum (fun x => x ^ n₀ * Real.log x) (M ω) ∂μ) n₀ := by
  have hpos : ∀ y ∈ Icc a b, 0 < y := fun y hy => lt_of_lt_of_le ha hy.1
  have hne : ∀ y ∈ Icc a b, y ≠ 0 := fun y hy => (hpos y hy).ne'
  have hrpow : ∀ n : ℝ, ContinuousOn (fun x : ℝ => x ^ n) (Icc a b) := fun n =>
    continuousOn_id.rpow_const fun y hy => Or.inl (hne y hy)
  have hrpowlog : ∀ n : ℝ, ContinuousOn (fun x : ℝ => x ^ n * Real.log x) (Icc a b) := fun n =>
    (hrpow n).mul (Real.continuousOn_log.mono fun y hy => hne y hy)
  obtain ⟨K, hK⟩ := exists_bound_rpow_log (|Real.log a| + |Real.log b|) n₀
  have hb : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (n₀ - 1) (n₀ + 1),
      |y ^ x| ≤ K ∧ |y ^ x * Real.log y| ≤ K := fun y hy x hx =>
    hK y (hpos y hy) (abs_log_le_of_mem_Icc ha hy) x hx
  refine hasDerivAt_integral_mul_of_bounded (Φ := fun n ω => specSum (fun x => x ^ n) (M ω))
    (Φ' := fun n ω => specSum (fun x => x ^ n * Real.log x) (M ω)) (C := C) (K := d * K) hF hFC
    (fun n => (continuous_specSum_comp _ (hrpow n) hM hMs).aestronglyMeasurable)
    (continuous_specSum_comp _ (hrpowlog n₀) hM hMs).aestronglyMeasurable
    (fun ω => abs_specSum_le (hMs ω) fun y hy => (hb y hy n₀ ⟨by linarith, by linarith⟩).1)
    (fun ω x hx => abs_specSum_le (hMs ω) fun y hy => (hb y hy x hx).2) ?_
  intro ω x hx
  simp only [specSum_of_isHermitian (hMs ω).1]
  exact HasDerivAt.fun_sum fun i _ =>
    (Real.hasStrictDerivAt_const_rpow (hpos _ (mem_Icc_eigenvalues (hMs ω) i)) x).hasDerivAt

end Rqc
