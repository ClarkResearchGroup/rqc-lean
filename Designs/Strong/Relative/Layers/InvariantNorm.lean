import RqcLean.Haar.GroupTwirl
import RqcLean.Matrix.Functions.SquareRoot
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.PartialTrace

/-!
# The Hilbert–Schmidt norm of an invariant positive matrix and of its partial trace

Let `π` be a unitary representation of a compact group on `ℂ^R`, with normalized Haar measure, and let
`M = ∫ |tr π(g)| dg`. A positive semidefinite matrix `W` on `ℂ^R ⊗ ℂ^α` that commutes with `π(g) ⊗ 1` for every `g` satisfies
`‖W‖² ≤ M ‖tr_R W‖²`. For the trivial group this is the bound with the dimension of `R`, for `W` not constrained at all.

## Proof

* `integral_norm_trace_mul_sq_le`: `∫ |tr(π(g) A)|² dg ≤ M ‖A‖²`. Put `f(g) = tr(π(g) A)` and `B = ∫ conj f(g) π(g) dg`. Then
  `∫ |f|² = tr(B A) ≤ ‖B‖ ‖A‖`, and `‖B‖² = ∫∫ conj f(g) f(h) tr(π(h)ᴴ π(g)) ≤ M ∫ |f|²` by `2 |f(g) f(h)| ≤ |f(g)|² + |f(h)|²`.
* Write `W = C Cᴴ`. As `W` is invariant, `‖W‖² = tr(W (π(g) ⊗ 1) W (π(g) ⊗ 1)ᴴ)`, which is a sum of terms `|tr(π(g) A)|²`. The
  average over `g` and the first step give the claim.

## Main results

* `integral_norm_trace_mul_sq_le`;
* **`hsN_le_of_inRepCommutant`**: `‖W‖² ≤ M ‖tr_R W‖²`;
* `hsN_ptraceLeft_le`: `‖tr_R X‖² ≤ |R| ‖X‖²`.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open Rqc

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {R : Type*} [Fintype R] [DecidableEq R] (π : G →ₜ* Matrix.unitaryGroup R ℂ)

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem continuous_trace_rep : Continuous fun g => ((π g : Matrix R R ℂ)).trace :=
  (continuous_rep π).matrix_trace

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem trace_conjTranspose_rep_mul (h g : G) :
    ((π h : Matrix R R ℂ)ᴴ * (π g : Matrix R R ℂ)).trace = (π (h⁻¹ * g) : Matrix R R ℂ).trace := by
  rw [map_mul, map_inv]
  rfl

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem norm_trace_rep_inv_mul_comm (h g : G) :
    ‖(π (h⁻¹ * g) : Matrix R R ℂ).trace‖ = ‖(π (g⁻¹ * h) : Matrix R R ℂ).trace‖ := by
  rw [← trace_conjTranspose_rep_mul, ← trace_conjTranspose_rep_mul, ← norm_star, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- **Schur's test for a convolution**: `|∫ conj f(g) ∫ f(h) K(h⁻¹ g) dh dg| ≤ (∫ |K|) ∫ |f|²`, if `|K(h⁻¹ g)|` is symmetric in
`g` and `h`. -/
theorem norm_integral_convolution_le {f K : G → ℂ} (hf : Continuous f) (hK : Continuous K)
    (hs : ∀ h g, ‖K (h⁻¹ * g)‖ = ‖K (g⁻¹ * h)‖) :
    ‖∫ g, star (f g) * ∫ h, f h * K (h⁻¹ * g) ∂μ ∂μ‖ ≤ (∫ g, ‖K g‖ ∂μ) * ∫ g, ‖f g‖ ^ 2 ∂μ := by
  let F : G → G → ℝ := fun g h => ‖f h‖ ^ 2 * ‖K (h⁻¹ * g)‖
  let F' : G → G → ℝ := fun g h => ‖f g‖ ^ 2 * ‖K (h⁻¹ * g)‖
  have hc2 : Continuous fun x : G × G => ‖K (x.2⁻¹ * x.1)‖ := (hK.comp (continuous_snd.inv.mul continuous_fst)).norm
  have hc3 : Continuous (Function.uncurry F) := ((hf.comp continuous_snd).norm.pow 2).mul hc2
  have hc4 : Continuous (Function.uncurry F') := ((hf.comp continuous_fst).norm.pow 2).mul hc2
  have i3 : Integrable (Function.uncurry F) (μ.prod μ) := integrable_of_cont_re hc3
  have i4 : Integrable (Function.uncurry F') (μ.prod μ) := integrable_of_cont_re hc4
  have hinv : ∀ g, ∫ h, ‖K (g⁻¹ * h)‖ ∂μ = ∫ h, ‖K h‖ ∂μ := fun g => integral_mul_left_eq_self (fun h => ‖K h‖) g⁻¹
  have s4 : ∫ g, ∫ h, F' g h ∂μ ∂μ = (∫ g, ‖K g‖ ∂μ) * ∫ g, ‖f g‖ ^ 2 ∂μ := by
    have e : ∀ g, ∫ h, F' g h ∂μ = ‖f g‖ ^ 2 * ∫ h, ‖K h‖ ∂μ := fun g => by
      rw [← hinv g, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun h => congrArg (‖f g‖ ^ 2 * ·) (hs h g))
    simp only [e]
    rw [integral_mul_const, mul_comm]
  have s3 : ∫ g, ∫ h, F g h ∂μ ∂μ = (∫ g, ‖K g‖ ∂μ) * ∫ g, ‖f g‖ ^ 2 ∂μ := by
    rw [integral_integral_swap i3]
    have e : ∀ h, ∫ g, F g h ∂μ = ‖f h‖ ^ 2 * ∫ g, ‖K g‖ ∂μ := fun h => by
      rw [← hinv h, ← integral_const_mul]
    simp only [e]
    rw [integral_mul_const, mul_comm]
  have hpt : ∀ g, ‖star (f g) * ∫ h, f h * K (h⁻¹ * g) ∂μ‖ ≤ ((∫ h, F g h ∂μ) + ∫ h, F' g h ∂μ) / 2 := fun g => by
    have j3 : Integrable (F g) μ := integrable_of_cont_re (hc3.comp (Continuous.prodMk_right g))
    have j4 : Integrable (F' g) μ := integrable_of_cont_re (hc4.comp (Continuous.prodMk_right g))
    have j5 : Integrable (fun h => (F g h + F' g h) / 2) μ := (j3.add j4).div_const 2
    have e1 : ((∫ h, F g h ∂μ) + ∫ h, F' g h ∂μ) / 2 = ∫ h, (F g h + F' g h) / 2 ∂μ := by
      rw [integral_div, integral_add j3 j4]
    rw [e1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le j5 (Filter.Eventually.of_forall fun h => ?_)
    rw [norm_mul, norm_mul, norm_star]
    show ‖f g‖ * (‖f h‖ * ‖K (h⁻¹ * g)‖) ≤ (‖f h‖ ^ 2 * ‖K (h⁻¹ * g)‖ + ‖f g‖ ^ 2 * ‖K (h⁻¹ * g)‖) / 2
    have := mul_le_mul_of_nonneg_right (two_mul_le_add_sq ‖f g‖ ‖f h‖) (norm_nonneg (K (h⁻¹ * g)))
    linarith only [this]
  have i5 : Integrable (fun g => ∫ h, F g h ∂μ) μ := i3.integral_prod_left
  have i6 : Integrable (fun g => ∫ h, F' g h ∂μ) μ := i4.integral_prod_left
  refine (norm_integral_le_of_norm_le ((i5.add i6).div_const 2) (Filter.Eventually.of_forall hpt)).trans (le_of_eq ?_)
  have e2 : ∫ g, ((∫ h, F g h ∂μ) + ∫ h, F' g h ∂μ) / 2 ∂μ = ((∫ g, ∫ h, F g h ∂μ ∂μ) + ∫ g, ∫ h, F' g h ∂μ ∂μ) / 2 := by
    rw [integral_div, integral_add i5 i6]
  refine e2.trans ?_
  rw [s3, s4]
  ring

/-- `∫ |tr(π(g) A)|² dg ≤ (∫ |tr π(g)| dg) ‖A‖²`. -/
theorem integral_norm_trace_mul_sq_le (A : Matrix R R ℂ) :
    ∫ g, ‖((π g : Matrix R R ℂ) * A).trace‖ ^ 2 ∂μ ≤ (∫ g, ‖(π g : Matrix R R ℂ).trace‖ ∂μ) * hsN A := by
  have hπ := continuous_rep π
  let f : G → ℂ := fun g => ((π g : Matrix R R ℂ) * A).trace
  have hf : Continuous f := (hπ.matrix_mul continuous_const).matrix_trace
  let χ : G → ℝ := fun g => ‖(π g : Matrix R R ℂ).trace‖
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ g, ‖f g‖ ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ g, χ g ∂μ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ integral_nonneg fun g => sq_nonneg _
  let F : G → Matrix R R ℂ := fun g => star (f g) • (π g : Matrix R R ℂ)
  have hF : Continuous F := hf.star.smul hπ
  let B := mint μ F
  -- `tr(B A) = ∫ |f|²`
  have h1 : (B * A).trace = (N : ℂ) := by
    rw [mint_mul_right A hF, trace_mint (hF.matrix_mul continuous_const), hN, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show (star (f g) • (π g : Matrix R R ℂ) * A).trace = ((‖f g‖ ^ 2 : ℝ) : ℂ)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    show star (f g) * f g = _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- `‖B‖² ≤ M ∫ |f|²`
  have h2 : hsN B ≤ M * N := by
    have e1 : ∀ g, (Bᴴ * (π g : Matrix R R ℂ)).trace = ∫ h, f h * (π (h⁻¹ * g) : Matrix R R ℂ).trace ∂μ := fun g => by
      rw [conjTranspose_mint, mint_mul_right _ hF.matrix_conjTranspose,
        trace_mint (hF.matrix_conjTranspose.matrix_mul continuous_const)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      show ((star (f h) • (π h : Matrix R R ℂ))ᴴ * (π g : Matrix R R ℂ)).trace = _
      rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.trace_smul, trace_conjTranspose_rep_mul, smul_eq_mul]
    have e2 : (Bᴴ * B).trace = ∫ g, star (f g) * (Bᴴ * (π g : Matrix R R ℂ)).trace ∂μ := by
      rw [mint_mul_left _ hF, trace_mint (continuous_const.matrix_mul hF)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      show (Bᴴ * (star (f g) • (π g : Matrix R R ℂ))).trace = _
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h3 := norm_integral_convolution_le μ hf (continuous_trace_rep π) (norm_trace_rep_inv_mul_comm π)
    calc hsN B = (Bᴴ * B).trace.re := rfl
      _ ≤ ‖(Bᴴ * B).trace‖ := Complex.re_le_norm _
      _ ≤ M * N := by
          rw [e2, hM, hN]
          simp only [e1]
          exact h3
  -- Cauchy–Schwarz
  have h3 : N ^ 2 ≤ (M * N) * hsN A := by
    have h4 := abs_re_trace_le Bᴴ A
    rw [Matrix.conjTranspose_conjTranspose, h1, Complex.ofReal_re, abs_of_nonneg hN0] at h4
    have h5 : hsN Bᴴ = hsN B := by
      show ((Bᴴ)ᴴ * Bᴴ).trace.re = (Bᴴ * B).trace.re
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    have h6 := pow_le_pow_left₀ hN0 h4 2
    rw [mul_pow, hsNorm_sq, hsNorm_sq, h5] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right h2 (hsN_nonneg A))
  show ∫ g, ‖f g‖ ^ 2 ∂μ ≤ (∫ g, χ g ∂μ) * hsN A
  rw [← hN, ← hM]
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (hM ▸ integral_nonneg fun g => norm_nonneg _) (hsN_nonneg A)
  · refine le_of_mul_le_mul_right ?_ h0
    linarith only [h3]

/-! ## Invariant positive matrices -/

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq R] in
theorem conj_kron_one_apply {κ : Type*} (P : Matrix R R ℂ) (C : Matrix (R × α) κ ℂ) (i j : κ) :
    (Cᴴ * (P ⊗ₖ (1 : Matrix α α ℂ)) * C) i j =
      (P * ((Matrix.of fun r a => C (r, a) j) * (Matrix.of fun r a => C (r, a) i)ᴴ)).trace := by
  have e1 : (Cᴴ * (P ⊗ₖ (1 : Matrix α α ℂ)) * C) i j =
      ∑ s, ∑ b, ∑ r, star (C (r, b) i) * P r s * C (s, b) j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [ha]) (fun h => absurd (mem_univ b) h)]
    simp [Matrix.conjTranspose_apply]
  have e2 : (P * ((Matrix.of fun r a => C (r, a) j) * (Matrix.of fun r a => C (r, a) i)ᴴ)).trace =
      ∑ r, ∑ s, ∑ b, star (C (r, b) i) * P r s * C (s, b) j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
    ring
  rw [e1, e2]
  refine Eq.trans (sum_congr rfl fun s _ => sum_comm) sum_comm

/-- **An invariant positive semidefinite matrix**: `‖W‖² ≤ (∫ |tr π(g)| dg) ‖tr_R W‖²`. -/
theorem hsN_le_of_inRepCommutant {W : Matrix (R × α) (R × α) ℂ} (hW : W.PosSemidef)
    (hinv : ∀ g, ((π g : Matrix R R ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * W = W * ((π g : Matrix R R ℂ) ⊗ₖ (1 : Matrix α α ℂ))) :
    hsN W ≤ (∫ g, ‖(π g : Matrix R R ℂ).trace‖ ∂μ) * hsN (ptraceLeft W) := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix (R × α) (R × α) ℂ, W = C * Cᴴ :=
    ⟨msqrt W, by rw [(msqrt_posSemidef hW).1.eq, msqrt_mul_msqrt_of_posSemidef hW]⟩
  let Y : R × α → Matrix R α ℂ := fun i => Matrix.of fun r a => C (r, a) i
  -- the norm of `W` as a sum of squares, for every `g`
  have h1 : ∀ g, hsN W = ∑ i, ∑ j, ‖((π g : Matrix R R ℂ) * (Y i * (Y j)ᴴ)).trace‖ ^ 2 := fun g => by
    let P := (π g : Matrix R R ℂ) ⊗ₖ (1 : Matrix α α ℂ)
    have hP : Pᴴ * P = 1 := by
      show ((π g : Matrix R R ℂ) ⊗ₖ (1 : Matrix α α ℂ))ᴴ * _ = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        conjTranspose_mul_self_of_mem_unitaryGroup (π g).2, Matrix.one_mul, Matrix.one_kronecker_one]
    have e : hsN W = hsN (Cᴴ * P * C) := by
      show (Wᴴ * W).trace.re = ((Cᴴ * P * C)ᴴ * (Cᴴ * P * C)).trace.re
      congr 1
      calc (Wᴴ * W).trace = (W * W).trace := by rw [hW.1.eq]
        _ = (Pᴴ * P * W * W).trace := by rw [hP, Matrix.one_mul]
        _ = (Pᴴ * (W * P) * W).trace := by rw [Matrix.mul_assoc Pᴴ P W, hinv g]
        _ = ((Pᴴ * C) * ((Cᴴ * P * C) * Cᴴ)).trace := by
            rw [hC]; simp only [Matrix.mul_assoc]
        _ = ((Cᴴ * P * C) * Cᴴ * (Pᴴ * C)).trace := Matrix.trace_mul_comm _ _
        _ = ((Cᴴ * Pᴴ * C) * (Cᴴ * P * C)).trace := by
            rw [Matrix.mul_assoc _ Cᴴ, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, hsN_eq_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [conj_kron_one_apply]
  -- the norm of the partial trace
  have h2 : ∑ i, ∑ j, hsN (Y i * (Y j)ᴴ) = hsN (ptraceLeft W) := by
    let S : Matrix α α ℂ := ∑ i, (Y i)ᴴ * Y i
    have hS : S = (ptraceLeft W)ᵀ := by
      ext a b
      show (∑ i, (Y i)ᴴ * Y i) a b = ∑ r, W (r, b) (r, a)
      rw [Matrix.sum_apply]
      simp only [Matrix.mul_apply, hC, Matrix.conjTranspose_apply]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => mul_comm _ _
    have e1 : ∀ i j, ((Y i * (Y j)ᴴ)ᴴ * (Y i * (Y j)ᴴ)).trace = ((Y i)ᴴ * Y i * ((Y j)ᴴ * Y j)).trace := fun i j => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 : ∑ i, ∑ j, ((Y i)ᴴ * Y i * ((Y j)ᴴ * Y j)).trace = (S * S).trace := by
      simp only [S, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      exact sum_comm
    have hh : (ptraceLeft W)ᴴ = ptraceLeft W := by rw [← ptraceLeft_conjTranspose, hW.1.eq]
    calc ∑ i, ∑ j, hsN (Y i * (Y j)ᴴ) = (∑ i, ∑ j, ((Y i)ᴴ * Y i * ((Y j)ᴴ * Y j)).trace).re := by
          rw [Complex.re_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [Complex.re_sum]
          exact sum_congr rfl fun j _ => congrArg Complex.re (e1 i j)
      _ = hsN (ptraceLeft W) := by
          rw [e2, hS, ← Matrix.transpose_mul, Matrix.trace_transpose]
          show _ = ((ptraceLeft W)ᴴ * ptraceLeft W).trace.re
          rw [hh]
  -- the average over the group
  have hcont : ∀ i j, Continuous fun g => ‖((π g : Matrix R R ℂ) * (Y i * (Y j)ᴴ)).trace‖ ^ 2 := fun i j =>
    ((((continuous_rep π).matrix_mul continuous_const).matrix_trace).norm).pow 2
  have h3 : hsN W = ∑ i, ∑ j, ∫ g, ‖((π g : Matrix R R ℂ) * (Y i * (Y j)ᴴ)).trace‖ ^ 2 ∂μ := by
    have e : ∫ _g : G, hsN W ∂μ = hsN W := by simp
    rw [← e, integral_congr_ae (Filter.Eventually.of_forall h1),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_of_cont_re (hcont i j)]
    exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => integrable_of_cont_re (hcont i j)
  rw [h3, ← h2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => integral_norm_trace_mul_sq_le μ π _

end Average

/-- `‖tr_R X‖² ≤ |R| ‖X‖²`. -/
theorem hsN_ptraceLeft_le {R α : Type*} [Fintype R] [Fintype α] (X : Matrix (R × α) (R × α) ℂ) :
    hsN (ptraceLeft X) ≤ Fintype.card R * hsN X := by
  rw [hsN_eq_sum, hsN_eq_sum, mul_sum, Fintype.sum_prod_type, sum_comm]
  have h1 : ∀ a b, ‖ptraceLeft X b a‖ ^ 2 ≤ Fintype.card R * ∑ r, ‖X (r, b) (r, a)‖ ^ 2 := fun a b => by
    rw [ptraceLeft_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset R)) (f := fun r => ‖X (r, b) (r, a)‖)
    rwa [card_univ] at h2
  rw [sum_comm]
  calc ∑ a, ∑ b, ‖ptraceLeft X b a‖ ^ 2 ≤ ∑ a, ∑ b, Fintype.card R * ∑ r, ‖X (r, b) (r, a)‖ ^ 2 :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => h1 a b
    _ = ∑ a, ∑ r, Fintype.card R * ∑ b, ‖X (r, b) (r, a)‖ ^ 2 := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, ← mul_sum, sum_comm]
    _ ≤ ∑ a, ∑ r, Fintype.card R * ∑ y : R × α, ‖X y (r, a)‖ ^ 2 := by
        refine sum_le_sum fun a _ => sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Fintype.sum_prod_type]
        exact single_le_sum (f := fun s => ∑ b, ‖X (s, b) (r, a)‖ ^ 2) (fun s _ => sum_nonneg fun b _ => sq_nonneg _)
          (mem_univ r)
    _ = ∑ r, ∑ a, Fintype.card R * ∑ y : R × α, ‖X y (r, a)‖ ^ 2 := sum_comm

end StrongKDesign

end
