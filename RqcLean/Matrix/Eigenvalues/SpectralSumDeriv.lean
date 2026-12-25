import RqcLean.Analysis.MellinDeriv
import RqcLean.Matrix.Eigenvalues.SpectralSum

/-!
# Differentiating `n ↦ ∫ F · Σᵢ λᵢ(M)ⁿ` under the integral

The spectral-sum form of `Rqc.hasDerivAt_integral_mul_rpow` (module `RqcLean.Analysis.MellinDeriv`, which holds the
scalar domination argument): for a continuous matrix-valued map `M` with spectra in a window `[a, b]`, `0 < a`, the
eigenvalues stay in `[a, b]`, `log` is bounded there, and the exponent can be differentiated under the integral.

Main results:
* `Rqc.abs_specSum_le`, `Rqc.abs_specSum_id_le`: spectral sums over a window are bounded by `d` times the
  bound of the summand (`|tr M| ≤ d b`);
* `Rqc.hasDerivAt_integral_mul_specSum_rpow`: for a continuous matrix-valued map with spectra in a window
  `[a, b]`, `0 < a`, and a bounded measurable weight `F`, `d/dn E[F · tr Mⁿ] = E[F · tr (Mⁿ log M)]` at every
  `n₀`.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace Rqc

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
