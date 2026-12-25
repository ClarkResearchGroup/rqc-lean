import RqcLean.Entropy.JensenShannon.Basic
import RqcLean.Analysis.LogCosh
import RqcLean.Matrix.Adjoint
import RqcLean.Matrix.Eigenvalues.KyFan

/-!
# The square root of the S-divergence is a metric (Sra)

`sdiv A B = log det ½(A + B) − ½ log det A − ½ log det B` (`RqcLean/Entropy/JensenShannon/Basic.lean`). Following Sra
(arXiv 1110.1773, Theorem 3.1), for positive definite `A, B, C`:

1. congruence invariance `sdiv (Pᴴ A P) (Pᴴ B P) = sdiv A B` for `det P ≠ 0`;
2. reduction to `A = 1` through `P = U D^{-1/2}` (`U` the eigenvector unitary of `A`);
3. `sdiv 1 M = Σᵢ δ²(1, μᵢ)` over the eigenvalues `μ` of `M`, with `δ² = sdivReal` (`RqcLean/Analysis/LogCosh.lean`);
4. the Fiedler bound `∏ (b↓ᵢ + c↓ᵢ) ≤ det (B + C)` (`RqcLean/Matrix/Eigenvalues/KyFan.lean`) gives
   `Σᵢ δ²(b↓ᵢ, c↓ᵢ) ≤ sdiv B C`;
5. the scalar triangle inequality for `√δ²` and Minkowski in `ℝⁿ` assemble the triangle inequality.

## Main results

* `Rqc.sqrt_sum_le_of_sqrt_le`: vector Minkowski for termwise `√f ≤ √g + √h`.
* `Rqc.sum_eigenvalues_eq_sum_eigenvalues₀`, `Rqc.det_eq_ofReal_prod_eigenvalues₀`,
  `Rqc.det_re_pos_of_posDef`, `Rqc.log_det_re_eq_sum_log_eigenvalues₀`.
* `Rqc.det_conjTranspose_mul_mul_re`, `Rqc.conjTranspose_eigenvectorUnitary_mul_mul`,
  `Rqc.exists_conjTranspose_mul_mul_eq_one`.
* `Rqc.sdiv_conj : sdiv (Pᴴ * A * P) (Pᴴ * B * P) = sdiv A B`.
* `Rqc.sdiv_one_left : sdiv 1 M = ∑ j, sdivReal 1 (eigenvalues₀ M j)`, `Rqc.sdiv_nonneg`.
* `Rqc.sum_sdivReal_le_sdiv` (from the Fiedler bound for the pair).
* `Rqc.sqrt_sdiv_triangle : √(sdiv A C) ≤ √(sdiv A B) + √(sdiv B C)` for positive definite `A, B, C`.
-/

namespace Rqc

open Matrix
open scoped ComplexOrder

universe u

/-- **Minkowski** in `ℝⁿ` in the form used for metrics: termwise `√f ≤ √g + √h` sums to
`√Σf ≤ √Σg + √Σh`. -/
theorem sqrt_sum_le_of_sqrt_le {κ : Type*} (s : Finset κ) {f g h : κ → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hfgh : ∀ i ∈ s, √(f i) ≤ √(g i) + √(h i)) :
    √(∑ i ∈ s, f i) ≤ √(∑ i ∈ s, g i) + √(∑ i ∈ s, h i) := by
  have hf : ∀ i ∈ s, f i ≤ g i + h i + 2 * (√(g i) * √(h i)) := by
    intro i hi
    have e : (√(g i) + √(h i)) ^ 2 = g i + h i + 2 * (√(g i) * √(h i)) := by
      rw [add_sq, Real.sq_sqrt (hg i hi), Real.sq_sqrt (hh i hi)]; ring
    rw [← e]
    by_cases h0 : 0 ≤ f i
    · rw [← Real.sq_sqrt h0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hfgh i hi) 2
    · exact (lt_of_not_ge h0).le.trans (sq_nonneg _)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(g i)) (fun i => √(h i))
  rw [Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi),
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)] at hCS
  have hG := Real.sq_sqrt (Finset.sum_nonneg hg)
  have hH := Real.sq_sqrt (Finset.sum_nonneg hh)
  have hsum : ∑ i ∈ s, f i ≤ (√(∑ i ∈ s, g i) + √(∑ i ∈ s, h i)) ^ 2 := by
    calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, (g i + h i + 2 * (√(g i) * √(h i))) := Finset.sum_le_sum hf
      _ = ∑ i ∈ s, g i + ∑ i ∈ s, h i + 2 * ∑ i ∈ s, √(g i) * √(h i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by rw [add_sq, hG, hH]; linarith
  calc √(∑ i ∈ s, f i) ≤ √((√(∑ i ∈ s, g i) + √(∑ i ∈ s, h i)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = _ := Real.sqrt_sq (by positivity)

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem sum_eigenvalues_eq_sum_eigenvalues₀ {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ j, f (hA.eigenvalues₀ j) :=
  Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun j => f (hA.eigenvalues₀ j))

theorem det_eq_ofReal_prod_eigenvalues₀ {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.det = ((∏ j, hA.eigenvalues₀ j : ℝ) : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues, Complex.ofReal_prod]
  exact Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun j => ((hA.eigenvalues₀ j : ℝ) : ℂ))

theorem det_re_pos_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < A.det.re := by
  rw [det_eq_ofReal_prod_eigenvalues₀ hA.isHermitian, Complex.ofReal_re]
  exact Finset.prod_pos fun j _ => eigenvalues₀_pos hA j

theorem log_det_re_eq_sum_log_eigenvalues₀ {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    Real.log A.det.re = ∑ j, Real.log (hA.isHermitian.eigenvalues₀ j) := by
  rw [det_eq_ofReal_prod_eigenvalues₀ hA.isHermitian, Complex.ofReal_re,
    Real.log_prod fun j _ => (eigenvalues₀_pos hA j).ne']

/-- `Re det (Pᴴ X P) = |det P|² Re det X` for Hermitian `X`. -/
theorem det_conjTranspose_mul_mul_re {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (P : Matrix ι ι ℂ) :
    (Pᴴ * X * P).det.re = Complex.normSq P.det * X.det.re := by
  have him : X.det.im = 0 := by rw [det_eq_ofReal_prod_eigenvalues₀ hX, Complex.ofReal_im]
  rw [det_mul, det_mul, det_conjTranspose, Complex.star_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, him, Complex.normSq_apply]
  ring

/-- **Congruence invariance** of the S-divergence. -/
theorem sdiv_conj {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) {P : Matrix ι ι ℂ} (hP : P.det ≠ 0) :
    sdiv (Pᴴ * A * P) (Pᴴ * B * P) = sdiv A B := by
  have hM : ((1 / 2 : ℂ) • (A + B)).PosDef := (hA.add hB).smul (by rw [Complex.pos_iff]; norm_num)
  have hsum : (1 / 2 : ℂ) • (Pᴴ * A * P + Pᴴ * B * P) = Pᴴ * ((1 / 2 : ℂ) • (A + B)) * P := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have hn : 0 < Complex.normSq P.det := Complex.normSq_pos.2 hP
  unfold sdiv
  rw [hsum, det_conjTranspose_mul_mul_re hM.isHermitian, det_conjTranspose_mul_mul_re hA.isHermitian,
    det_conjTranspose_mul_mul_re hB.isHermitian, Real.log_mul hn.ne' (det_re_pos_of_posDef hM).ne',
    Real.log_mul hn.ne' (det_re_pos_of_posDef hA).ne', Real.log_mul hn.ne' (det_re_pos_of_posDef hB).ne']
  ring

/-- The eigenvector unitary diagonalizes: `Uᴴ A U = diag (λ)`. -/
theorem conjTranspose_eigenvectorUnitary_mul_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * A * hA.eigenvectorUnitary =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
  have := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at this
  exact this

/-- Every positive definite `A` is congruent to `1`: `Pᴴ A P = 1` with `P = U D^{-1/2}`. -/
theorem exists_conjTranspose_mul_mul_eq_one {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    ∃ P : Matrix ι ι ℂ, P.det ≠ 0 ∧ Pᴴ * A * P = 1 := by
  set U : Matrix ι ι ℂ := ↑hA.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hA.isHermitian.eigenvectorUnitary.2
  set e := hA.isHermitian.eigenvalues
  set D : Matrix ι ι ℂ := diagonal (fun i => (((√(e i))⁻¹ : ℝ) : ℂ))
  have he : ∀ i, 0 < e i := hA.eigenvalues_pos
  refine ⟨U * D, ?_, ?_⟩
  · have hdU : U.det ≠ 0 := by
      have := congrArg det (mul_conjTranspose_self_of_mem_unitaryGroup hU)
      rw [det_mul, det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    rw [det_mul, det_diagonal]
    refine mul_ne_zero hdU (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (he i)).ne')
  · have hD : Dᴴ = D := by
      simp only [D, diagonal_conjTranspose]
      congr 1; funext i; simp [Complex.conj_ofReal]
    rw [conjTranspose_mul, hD, show D * Uᴴ * A * (U * D) = D * (Uᴴ * A * U) * D by
      simp only [Matrix.mul_assoc], conjTranspose_eigenvectorUnitary_mul_mul, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have h1 : (√(e i))⁻¹ * e i * (√(e i))⁻¹ = 1 := by
      have := Real.mul_self_sqrt (he i).le
      have h0 := (Real.sqrt_pos.2 (he i)).ne'
      field_simp; linarith
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) h1
    simpa using h2

/-- Distances from `1` are spectral: `sdiv 1 M = Σ δ²(1, μⱼ)`. -/
theorem sdiv_one_left {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    sdiv 1 M = ∑ j, sdivReal 1 (hM.isHermitian.eigenvalues₀ j) := by
  set U : Matrix ι ι ℂ := ↑hM.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hM.isHermitian.eigenvectorUnitary.2
  set e := hM.isHermitian.eigenvalues
  have he : ∀ i, 0 < e i := hM.eigenvalues_pos
  have hconj : Uᴴ * ((1 / 2 : ℂ) • (1 + M)) * U = diagonal (fun i => (((1 + e i) / 2 : ℝ) : ℂ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      conjTranspose_mul_self_of_mem_unitaryGroup hU, conjTranspose_eigenvectorUnitary_mul_mul, ← diagonal_one,
      diagonal_add, ← diagonal_smul]
    congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul, e]; push_cast; ring
  have hdet : ((1 / 2 : ℂ) • (1 + M)).det = ∏ i, (((1 + e i) / 2 : ℝ) : ℂ) := by
    rw [← det_diagonal, ← hconj, det_mul, det_mul, mul_comm (det Uᴴ), mul_assoc, ← det_mul,
      conjTranspose_mul_self_of_mem_unitaryGroup hU, det_one, mul_one]
  unfold sdiv
  rw [hdet, ← Complex.ofReal_prod, Complex.ofReal_re, det_one, Complex.one_re, Real.log_one,
    log_det_re_eq_sum_log_eigenvalues₀ hM,
    Real.log_prod fun i _ => (div_pos (add_pos one_pos (he i)) two_pos).ne',
    sum_eigenvalues_eq_sum_eigenvalues₀ hM.isHermitian (fun x => Real.log ((1 + x) / 2))]
  unfold sdivReal
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Real.log_one, zero_add]

theorem sdiv_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) : 0 ≤ sdiv A B := by
  obtain ⟨P, hP, hPA⟩ := exists_conjTranspose_mul_mul_eq_one hA
  have inj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hP))
  have hB' := hB.conjTranspose_mul_mul_same inj
  rw [← sdiv_conj hA hB hP, hPA, sdiv_one_left hB']
  exact Finset.sum_nonneg fun j _ => sdivReal_nonneg one_pos (eigenvalues₀_pos hB' j)

/-- The Fiedler bound for the pair `(B, C)` gives `Σ δ²(b↓ⱼ, c↓ⱼ) ≤ sdiv B C`. -/
theorem sum_sdivReal_le_sdiv {B C : Matrix ι ι ℂ} (hB : B.PosDef) (hC : C.PosDef)
    (hF : ∏ j, (hB.isHermitian.eigenvalues₀ j + hC.isHermitian.eigenvalues₀ j) ≤ (B + C).det.re) :
    ∑ j, sdivReal (hB.isHermitian.eigenvalues₀ j) (hC.isHermitian.eigenvalues₀ j) ≤ sdiv B C := by
  set b := hB.isHermitian.eigenvalues₀
  set c := hC.isHermitian.eigenvalues₀
  have hb : ∀ j, 0 < b j := eigenvalues₀_pos hB
  have hc : ∀ j, 0 < c j := eigenvalues₀_pos hC
  have hdet : ((1 / 2 : ℂ) • (B + C)).det.re = (1 / 2) ^ Fintype.card ι * (B + C).det.re := by
    rw [det_smul, show (1 / 2 : ℂ) ^ Fintype.card ι = (((1 / 2) ^ Fintype.card ι : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have hprod : ∏ j, ((b j + c j) / 2) = (1 / 2) ^ Fintype.card ι * ∏ j, (b j + c j) := by
    calc ∏ j, ((b j + c j) / 2) = ∏ j, ((1 / 2) * (b j + c j)) := Finset.prod_congr rfl fun j _ => by ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < ∏ j, ((b j + c j) / 2) := Finset.prod_pos fun j _ => by linarith [hb j, hc j]
  have hlog : ∑ j, Real.log ((b j + c j) / 2) ≤ Real.log ((1 / 2 : ℂ) • (B + C)).det.re := by
    rw [← Real.log_prod fun j _ => (by linarith [hb j, hc j] : (b j + c j) / 2 ≠ 0)]
    refine Real.log_le_log hpos ?_
    rw [hdet, hprod]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  unfold sdiv sdivReal
  rw [log_det_re_eq_sum_log_eigenvalues₀ hB, log_det_re_eq_sum_log_eigenvalues₀ hC, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- **Sra's theorem**: `√sdiv` satisfies the triangle inequality on positive definite matrices,
`√(sdiv A C) ≤ √(sdiv A B) + √(sdiv B C)`. The Fiedler bound `∏ (λ↓ᵢ(B) + λ↓ᵢ(C)) ≤ det (B + C)` enters through
`prod_eigenvalues₀_add_le_det` (`RqcLean/Matrix/Eigenvalues/KyFan.lean`). -/
theorem sqrt_sdiv_triangle {A B C : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    √(sdiv A C) ≤ √(sdiv A B) + √(sdiv B C) := by
  obtain ⟨P, hP, hPA⟩ := exists_conjTranspose_mul_mul_eq_one hA
  have inj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hP))
  have hB' := hB.conjTranspose_mul_mul_same inj
  have hC' := hC.conjTranspose_mul_mul_same inj
  rw [← sdiv_conj hA hC hP, ← sdiv_conj hA hB hP, ← sdiv_conj hB hC hP, hPA, sdiv_one_left hC',
    sdiv_one_left hB']
  have hb := eigenvalues₀_pos hB'
  have hc := eigenvalues₀_pos hC'
  calc _ ≤ √(∑ j, sdivReal 1 (hB'.isHermitian.eigenvalues₀ j)) +
        √(∑ j, sdivReal (hB'.isHermitian.eigenvalues₀ j) (hC'.isHermitian.eigenvalues₀ j)) :=
        sqrt_sum_le_of_sqrt_le _ (fun j _ => sdivReal_nonneg one_pos (hb j))
          (fun j _ => sdivReal_nonneg (hb j) (hc j)) (fun j _ => sqrt_sdivReal_triangle one_pos (hb j) (hc j))
    _ ≤ _ := add_le_add le_rfl (Real.sqrt_le_sqrt (sum_sdivReal_le_sdiv hB' hC' (prod_eigenvalues₀_add_le_det hB' hC')))

end Rqc
