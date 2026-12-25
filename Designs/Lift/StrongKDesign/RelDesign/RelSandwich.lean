import RqcLean.Entropy.GapFactor
import RqcLean.Entropy.DPI
import RqcLean.Entropy.WeightedKlein
import StrongKDesign.BlockMiddle.HsSweepDefs
import StrongKDesign.IntervalProj.ChoiFloor
import StrongKDesign.Tools.BellDefect.OpTools

/-!
# From Hilbert–Schmidt bounds to a two-sided PSD bound

`F` is a conditional expectation and `M` is a positive map that fixes the range of `F` and is bimodular over it. If
`|⟨Z, M Y⟩ − ⟨F Z, F Y⟩| ≤ ε ‖F Z‖ ‖F Y‖` for all positive semidefinite `Y` and `Z` (Hilbert–Schmidt pairing and norm),
then `M` is within the relative error `ε` of `F` in PSD order. This two-norm estimate is proved in two situations.

* `M = M₂ ∘ M₁`, and `M₁` and the adjoint `N₂` of `M₂` have a squared Hilbert–Schmidt norm on positive semidefinite
  matrices that is at most `1 + ε` times the one of `F`.
* `‖M X − F X‖ ≤ δ ‖X‖` for all matrices `X`. Then `ε = δ N`, where `N` is the size of the matrices.

## Main results

* `relSandwich_abs_hsRe_le`: the two-norm estimate for `M = M₂ ∘ M₁`.
* `relSandwich_abs_hsRe_le_of_contraction`: the two-norm estimate with `ε = δ N` from `‖M X − F X‖ ≤ δ ‖X‖`.
* `relSandwich_abs_trace_le`: `|re tr(Z (M Ω)) − re tr(Z (F Ω))| ≤ ε re tr(Z (F Ω))` for `Z, Ω ≻ 0`, from the two-norm
  estimate.
* `relSandwich_of_hsRe`: `(1 − ε) F Ω ⪯ M Ω ⪯ (1 + ε) F Ω` for `Ω ⪰ 0`, from the two-norm estimate.
* `relSandwich_of_hsN`: the same conclusion for `M = M₂ ∘ M₁`.
* `relSandwich_of_contraction`: `(1 − δ N) F Ω ⪯ M Ω ⪯ (1 + δ N) F Ω` for `Ω ⪰ 0`, from `‖M X − F X‖ ≤ δ ‖X‖`.

## Proof idea

For `M = M₂ ∘ M₁` the two-norm estimate is Pythagoras for `F` and Cauchy–Schwarz. For a contraction,
`⟨Z, M Y⟩ − ⟨F Z, F Y⟩ = ⟨Z, M Y − F Y⟩` is at most `δ ‖Z‖ ‖Y‖`, and for `Y ⪰ 0`
`‖Y‖² ≤ (tr Y)² = (tr F Y)² ≤ N ‖F Y‖²`.

The trace estimate is the two-norm estimate for `bᴴ Z b` and `b⁻¹ Ω (b⁻¹)ᴴ`, where `b` lies in the range of `F` and is
chosen such that both matrices have the same image `s` under `F`; then `‖s‖² = tr(Z (F Ω))`. With `r = √(F Ω)` and
`a = (r (F Z) r)^(1/4)` the choice is `b = r a⁻¹`, `s = a²`. The sandwich follows by adding a small
multiple of the identity to `Z` and `Ω` and by taking `Z` of rank one.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The two-norm estimate -/

/-- If `F ∘ G = F` and `‖G Y‖² ≤ (1 + ε) ‖F Y‖²`, then `‖G Y − F Y‖ ≤ √ε ‖F Y‖`. -/
theorem relSandwich_hsNorm_sub_le {F G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    (hFG : ∀ X, F (G X) = F X) {ε : ℝ} (hε : 0 ≤ ε) {Y : Matrix ι ι ℂ}
    (h : hsN (G Y) ≤ (1 + ε) * hsN (F Y)) : hsNorm (G Y - F Y) ≤ √ε * hsNorm (F Y) := by
  have hp := hsN_pythagoras hF (G Y)
  rw [hFG] at hp
  rw [hsNorm, hsNorm, ← Real.sqrt_mul hε]
  exact Real.sqrt_le_sqrt (by linarith)

/-- `|⟨Z, M Y⟩ − ⟨F Z, F Y⟩| ≤ ε ‖F Z‖ ‖F Y‖` for positive semidefinite `Y` and `Z`, where `M = M₂ ∘ M₁` and `N₂` is the
adjoint of `M₂`. -/
theorem relSandwich_abs_hsRe_le {F M M₁ M₂ N₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    (hM : ∀ X, M X = M₂ (M₁ X)) (hadj : ∀ X Y, Rqc.hsRe X (M₂ Y) = Rqc.hsRe (N₂ X) Y)
    (hFM₁ : ∀ X, F (M₁ X) = F X) (hFN₂ : ∀ X, F (N₂ X) = F X) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : ∀ Y, Y.PosSemidef → hsN (M₁ Y) ≤ (1 + ε) * hsN (F Y))
    (h₂ : ∀ Y, Y.PosSemidef → hsN (N₂ Y) ≤ (1 + ε) * hsN (F Y)) {Y Z : Matrix ι ι ℂ} (hY : Y.PosSemidef)
    (hZ : Z.PosSemidef) :
    |Rqc.hsRe Z (M Y) - Rqc.hsRe (F Z) (F Y)| ≤ ε * (hsNorm (F Z) * hsNorm (F Y)) := by
  have e1 : Rqc.hsRe (N₂ Z) (F Y) = Rqc.hsRe (F Z) (F Y) := by
    rw [← hF.idem Y, ← Rqc.hsRe_condExp hF, hFN₂, hF.idem]
  have e2 : Rqc.hsRe (F Z) (M₁ Y) = Rqc.hsRe (F Z) (F Y) := by
    rw [← hF.idem Z, Rqc.hsRe_condExp hF, hFM₁, hF.idem]
  have e : Rqc.hsRe Z (M Y) - Rqc.hsRe (F Z) (F Y) = Rqc.hsRe (N₂ Z - F Z) (M₁ Y - F Y) := by
    rw [Rqc.hsRe_sub_left, Rqc.hsRe_sub_right, Rqc.hsRe_sub_right, e1, e2, hM, hadj]
    ring
  rw [e]
  calc |Rqc.hsRe (N₂ Z - F Z) (M₁ Y - F Y)| ≤ hsNorm (N₂ Z - F Z) * hsNorm (M₁ Y - F Y) := abs_re_trace_le _ _
    _ ≤ (√ε * hsNorm (F Z)) * (√ε * hsNorm (F Y)) :=
        mul_le_mul (relSandwich_hsNorm_sub_le hF hFN₂ hε (h₂ Z hZ)) (relSandwich_hsNorm_sub_le hF hFM₁ hε (h₁ Y hY))
          (hsNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))
    _ = √ε * √ε * (hsNorm (F Z) * hsNorm (F Y)) := by ring
    _ = ε * (hsNorm (F Z) * hsNorm (F Y)) := by rw [Real.mul_self_sqrt hε]

/-! ## The two-norm estimate for a contraction -/

omit [DecidableEq ι] in
/-- `‖Y‖² ≤ (tr Y)²` for positive semidefinite `Y`. -/
theorem relSandwich_hsN_le_trace_sq {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) : hsN Y ≤ Y.trace.re ^ 2 := by
  have hdiag : ∀ k, 0 ≤ (Y k k).re ∧ (Y k k).im = 0 := fun k => by
    have := hY.diag_nonneg (i := k)
    exact ⟨(Complex.nonneg_iff.1 this).1, (Complex.nonneg_iff.1 this).2.symm⟩
  have hij : ∀ i j, ‖Y i j‖ ^ 2 ≤ (Y i i).re * (Y j j).re := fun i j => by
    have hdet := (hY.submatrix ![i, j]).det_nonneg
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    have hji : Y j i = star (Y i j) := by
      rw [← hY.isHermitian.apply i j, star_star]
    rw [hji] at hdet
    have hre := (Complex.nonneg_iff.1 hdet).1
    have hnorm : (Y i j * star (Y i j)).re = ‖Y i j‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Complex.sub_re, hnorm, Complex.mul_re, (hdiag i).2, zero_mul, sub_zero] at hre
    exact sub_nonneg.mp hre
  have ht : Y.trace.re = ∑ i, (Y i i).re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [hsN_eq_sum]
  calc ∑ i, ∑ j, ‖Y j i‖ ^ 2 ≤ ∑ i, ∑ j, (Y i i).re * (Y j j).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hij j i).trans_eq (mul_comm _ _)
    _ = Y.trace.re ^ 2 := by rw [ht, sq, Finset.sum_mul_sum]

/-- `‖Y‖ ≤ √N ‖F Y‖` for positive semidefinite `Y`, where `N` is the size of the matrices. -/
theorem relSandwich_hsNorm_le_condExp {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) : hsNorm Y ≤ √(Fintype.card ι : ℝ) * hsNorm (F Y) := by
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have h : hsN Y ≤ (Fintype.card ι : ℝ) * hsN (F Y) := by
    calc hsN Y ≤ Y.trace.re ^ 2 := relSandwich_hsN_le_trace_sq hY
      _ = |(F Y).trace.re| ^ 2 := by rw [hF.trace, sq_abs]
      _ ≤ ‖(F Y).trace‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ ≤ (Fintype.card ι : ℝ) * hsN (F Y) := IntervalProj.norm_trace_sq_le _
  rw [hsNorm, hsNorm, ← Real.sqrt_mul hN]
  exact Real.sqrt_le_sqrt h

/-- `|⟨Z, M Y⟩ − ⟨F Z, F Y⟩| ≤ δ N ‖F Z‖ ‖F Y‖` for positive semidefinite `Y` and `Z`, if `‖M X − F X‖ ≤ δ ‖X‖` for all
`X`. Here `N` is the size of the matrices. -/
theorem relSandwich_abs_hsRe_le_of_contraction {F M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ X, hsN (M X - F X) ≤ δ ^ 2 * hsN X) {Y Z : Matrix ι ι ℂ} (hY : Y.PosSemidef)
    (hZ : Z.PosSemidef) :
    |Rqc.hsRe Z (M Y) - Rqc.hsRe (F Z) (F Y)| ≤ δ * Fintype.card ι * (hsNorm (F Z) * hsNorm (F Y)) := by
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have e : Rqc.hsRe Z (M Y) - Rqc.hsRe (F Z) (F Y) = Rqc.hsRe Z (M Y - F Y) := by
    rw [Rqc.hsRe_sub_right, Rqc.hsRe_condExp hF, hF.idem]
  have hD : hsNorm (M Y - F Y) ≤ δ * hsNorm Y := by
    rw [hsNorm]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hδ (hsNorm_nonneg Y), ?_⟩
    rw [mul_pow, hsNorm_sq]
    exact h Y
  rw [e]
  calc |Rqc.hsRe Z (M Y - F Y)| ≤ hsNorm Z * hsNorm (M Y - F Y) := abs_re_trace_le _ _
    _ ≤ hsNorm Z * (δ * hsNorm Y) := mul_le_mul_of_nonneg_left hD (hsNorm_nonneg _)
    _ ≤ (√(Fintype.card ι : ℝ) * hsNorm (F Z)) * (δ * (√(Fintype.card ι : ℝ) * hsNorm (F Y))) :=
        mul_le_mul (relSandwich_hsNorm_le_condExp hF hZ)
          (mul_le_mul_of_nonneg_left (relSandwich_hsNorm_le_condExp hF hY) hδ)
          (mul_nonneg hδ (hsNorm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))
    _ = δ * (√(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ)) * (hsNorm (F Z) * hsNorm (F Y)) := by ring
    _ = δ * Fintype.card ι * (hsNorm (F Z) * hsNorm (F Y)) := by rw [Real.mul_self_sqrt hN]

/-! ## The balancing matrix -/

/-- The square root of a positive definite matrix is positive definite. -/
theorem relSandwich_posDef_msqrt {X : Matrix ι ι ℂ} (hX : X.PosDef) : (Rqc.msqrt X).PosDef := by
  have h := Rqc.msqrt_mul_msqrt_of_posSemidef hX.posSemidef
  refine (Rqc.msqrt_posSemidef hX.posSemidef).posDef_iff_isUnit.mpr ?_
  have hu : IsUnit (Rqc.msqrt X * Rqc.msqrt X) := by rw [h]; exact hX.isUnit
  exact isUnit_of_mul_isUnit_left hu

/-- For positive definite `S` and `T` in the range of `F` there is an invertible `b` in the range of `F`, with inverse
`c`, such that `bᴴ S b = c T cᴴ`, and the square of this matrix `s` has the trace of `S T`. -/
theorem relSandwich_exists_balance {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    {S T : Matrix ι ι ℂ} (hS : S.PosDef) (hT : T.PosDef) (hFS : F S = S) (hFT : F T = T) :
    ∃ b c s : Matrix ι ι ℂ, b * c = 1 ∧ F b = b ∧ F c = c ∧ bᴴ * S * b = s ∧ c * T * cᴴ = s ∧ sᴴ = s ∧
      (s * s).trace = (S * T).trace := by
  obtain ⟨r, hr, hrr, hFr⟩ : ∃ r : Matrix ι ι ℂ, r.PosDef ∧ r * r = T ∧ F r = r :=
    ⟨Rqc.msqrt T, relSandwich_posDef_msqrt hT, Rqc.msqrt_mul_msqrt_of_posSemidef hT.posSemidef,
      hF.cfc_mem_fixed hFT _⟩
  have hrd := (Matrix.isUnit_iff_isUnit_det r).mp hr.isUnit
  have hσ : (r * S * r).PosDef := by
    have h := hS.conjTranspose_mul_mul_same (B := r) (Matrix.mulVec_injective_of_isUnit hr.isUnit)
    rwa [hr.1.eq] at h
  have hFσ : F (r * S * r) = r * S * r := by rw [hF.map_mul_mul_of_fixed hFr hFr, hFS]
  obtain ⟨a, ha, haa, hFa⟩ : ∃ a : Matrix ι ι ℂ, a.PosDef ∧ (a * a) * (a * a) = r * S * r ∧ F a = a := by
    have h := relSandwich_posDef_msqrt hσ
    refine ⟨Rqc.msqrt (Rqc.msqrt (r * S * r)), relSandwich_posDef_msqrt h, ?_,
      hF.cfc_mem_fixed (hF.cfc_mem_fixed hFσ _) _⟩
    rw [Rqc.msqrt_mul_msqrt_of_posSemidef h.posSemidef, Rqc.msqrt_mul_msqrt_of_posSemidef hσ.posSemidef]
  have had := (Matrix.isUnit_iff_isUnit_det a).mp ha.isUnit
  have hai : a⁻¹ᴴ = a⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, ha.1.eq]
  have hri : r⁻¹ᴴ = r⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hr.1.eq]
  refine ⟨r * a⁻¹, a * r⁻¹, a * a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ had, Matrix.mul_nonsing_inv _ hrd]
  · have h := hF.mul_left r a⁻¹
    rwa [hFr, hF.inv_fixed ha hFa] at h
  · have h := hF.mul_left a r⁻¹
    rwa [hFa, hF.inv_fixed hr hFr] at h
  · calc (r * a⁻¹)ᴴ * S * (r * a⁻¹) = a⁻¹ * (r * S * r) * a⁻¹ := by
          rw [Matrix.conjTranspose_mul, hai, hr.1.eq]
          simp only [Matrix.mul_assoc]
      _ = a⁻¹ * (a * (a * a)) * (a * a⁻¹) := by
          rw [← haa]
          simp only [Matrix.mul_assoc]
      _ = a * a := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ had, Matrix.mul_nonsing_inv _ had, Matrix.mul_one]
  · calc a * r⁻¹ * T * (a * r⁻¹)ᴴ = a * (r⁻¹ * r) * (r * r⁻¹) * a := by
          rw [Matrix.conjTranspose_mul, hri, ha.1.eq, ← hrr]
          simp only [Matrix.mul_assoc]
      _ = a * a := by
          rw [Matrix.nonsing_inv_mul _ hrd, Matrix.mul_nonsing_inv _ hrd, Matrix.mul_one, Matrix.mul_one]
  · rw [Matrix.conjTranspose_mul, ha.1.eq]
  · rw [haa, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hrr]

/-! ## The trace estimate and the sandwich -/

/-- `|re tr(Z (M Ω)) − re tr(Z (F Ω))| ≤ ε re tr(Z (F Ω))` for positive definite `Z` and `Ω`, from the two-norm
estimate `hB`. -/
theorem relSandwich_abs_trace_le {F M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    (hbi : ∀ A B X, F A = A → F B = B → M (A * X * B) = A * M X * B) {ε : ℝ}
    (hB : ∀ Y Z : Matrix ι ι ℂ, Y.PosSemidef → Z.PosSemidef →
      |Rqc.hsRe Z (M Y) - Rqc.hsRe (F Z) (F Y)| ≤ ε * (hsNorm (F Z) * hsNorm (F Y))) {Z Ω : Matrix ι ι ℂ}
    (hZ : Z.PosDef) (hΩ : Ω.PosDef) :
    |(Z * M Ω).trace.re - (Z * F Ω).trace.re| ≤ ε * (Z * F Ω).trace.re := by
  obtain ⟨b, c, s, hbc, hFb, hFc, hbS, hcT, hs, htr⟩ :=
    relSandwich_exists_balance hF (hF.posDef hZ) (hF.posDef hΩ) (hF.idem Z) (hF.idem Ω)
  have hFb' : F bᴴ = bᴴ := by rw [hF.map_conjTranspose, hFb]
  have hFc' : F cᴴ = cᴴ := by rw [hF.map_conjTranspose, hFc]
  have hcb : cᴴ * bᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hbc, Matrix.conjTranspose_one]
  have h := hB _ _ (hΩ.posSemidef.mul_mul_conjTranspose_same c) (hZ.posSemidef.conjTranspose_mul_mul_same b)
  have hs2 : hsN s = (Z * F Ω).trace.re := by
    rw [hsN, hs, htr, hF.trace_mul, hF.idem]
  have e1 : Rqc.hsRe (bᴴ * Z * b) (M (c * Ω * cᴴ)) = (Z * M Ω).trace.re := by
    have hh : (bᴴ * Z * b)ᴴ = bᴴ * Z * b := (hZ.posSemidef.conjTranspose_mul_mul_same b).1.eq
    rw [Rqc.hsRe, hbi _ _ _ hFc hFc', hh]
    congr 1
    calc (bᴴ * Z * b * (c * M Ω * cᴴ)).trace = (bᴴ * Z * (b * c) * M Ω * cᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Z * M Ω).trace := by
          rw [Matrix.trace_mul_comm, hbc, Matrix.mul_one]
          simp only [← Matrix.mul_assoc]
          rw [hcb, Matrix.one_mul]
  rw [hF.map_mul_mul_of_fixed hFb' hFb, hF.map_mul_mul_of_fixed hFc hFc', hbS, hcT, e1, ← sq, hsNorm_sq, hs2] at h
  have e2 : Rqc.hsRe s s = (Z * F Ω).trace.re := hs2
  rwa [e2] at h

/-- `|re tr(Z (M Ω)) − re tr(Z (F Ω))| ≤ ε re tr(Z (F Ω))` for positive semidefinite `Z` and `Ω`, from the same bound
for positive definite matrices. -/
theorem relSandwich_abs_trace_le_of_posSemidef {F M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF1 : F 1 = 1)
    (hM1 : M 1 = 1) {ε : ℝ} (h : ∀ Z Ω : Matrix ι ι ℂ, Z.PosDef → Ω.PosDef →
      |(Z * M Ω).trace.re - (Z * F Ω).trace.re| ≤ ε * (Z * F Ω).trace.re) {Z Ω : Matrix ι ι ℂ} (hZ : Z.PosSemidef)
    (hΩ : Ω.PosSemidef) :
    |(Z * M Ω).trace.re - (Z * F Ω).trace.re| ≤ ε * (Z * F Ω).trace.re := by
  have key : ∀ δ : ℝ, 0 < δ →
      |((Z + (δ : ℂ) • 1) * (M Ω + (δ : ℂ) • 1)).trace.re - ((Z + (δ : ℂ) • 1) * (F Ω + (δ : ℂ) • 1)).trace.re| ≤
        ε * ((Z + (δ : ℂ) • 1) * (F Ω + (δ : ℂ) • 1)).trace.re := by
    intro δ hδ
    have hd : ((δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hδ)
    have h' := h _ _ (Matrix.PosDef.posSemidef_add hZ hd) (Matrix.PosDef.posSemidef_add hΩ hd)
    rwa [map_add, map_add, map_smul, map_smul, hF1, hM1] at h'
  have hc : ∀ A : Matrix ι ι ℂ, Continuous fun δ : ℝ => ((Z + (δ : ℂ) • 1) * (A + (δ : ℂ) • 1)).trace.re := by
    intro A
    fun_prop
  have hl : Filter.Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
  have h0 := le_of_tendsto_of_tendsto (((((hc (M Ω)).sub (hc (F Ω))).abs.tendsto 0).comp hl))
    ((((hc (F Ω)).const_mul ε).tendsto 0).comp hl)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => key δ hδ)
  simpa using h0

omit [DecidableEq ι] in
/-- A Hermitian matrix is positive semidefinite if its trace against every positive semidefinite matrix has a
nonnegative real part. -/
theorem relSandwich_posSemidef_of_trace {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (h : ∀ Z : Matrix ι ι ℂ, Z.PosSemidef → 0 ≤ (Z * A).trace.re) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  have hx := h _ (Matrix.posSemidef_vecMulVec_self_star x)
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at hx
  exact Complex.nonneg_iff.mpr ⟨hx, (hA.im_star_dotProduct_mulVec_self x).symm⟩

/-- **From the two-norm estimate to PSD order.** Let `F` be a conditional expectation and `M` a positive map that fixes
the range of `F` and is bimodular over it. If `|⟨Z, M Y⟩ − ⟨F Z, F Y⟩| ≤ ε ‖F Z‖ ‖F Y‖` for `Y, Z ⪰ 0`, then
`(1 − ε) F Ω ⪯ M Ω ⪯ (1 + ε) F Ω` for `Ω ⪰ 0`. -/
theorem relSandwich_of_hsRe {F M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    (hpos : ∀ X, X.PosSemidef → (M X).PosSemidef) (hMF : ∀ X, M (F X) = F X)
    (hbi : ∀ A B X, F A = A → F B = B → M (A * X * B) = A * M X * B) {ε : ℝ}
    (hB : ∀ Y Z : Matrix ι ι ℂ, Y.PosSemidef → Z.PosSemidef →
      |Rqc.hsRe Z (M Y) - Rqc.hsRe (F Z) (F Y)| ≤ ε * (hsNorm (F Z) * hsNorm (F Y))) {Ω : Matrix ι ι ℂ}
    (hΩ : Ω.PosSemidef) :
    (M Ω - ((1 - ε : ℝ) : ℂ) • F Ω).PosSemidef ∧ (((1 + ε : ℝ) : ℂ) • F Ω - M Ω).PosSemidef := by
  have hM1 : M 1 = 1 := by
    have h := hMF 1
    rwa [hF.map_one] at h
  have hT : ∀ Z : Matrix ι ι ℂ, Z.PosSemidef →
      |(Z * M Ω).trace.re - (Z * F Ω).trace.re| ≤ ε * (Z * F Ω).trace.re := fun Z hZ =>
    relSandwich_abs_trace_le_of_posSemidef hF.map_one hM1
      (fun _ _ hZ' hΩ' => relSandwich_abs_trace_le hF hbi hB hZ' hΩ') hZ hΩ
  have hMh := (hpos Ω hΩ).1
  have hFh : ∀ c : ℝ, ((c : ℂ) • F Ω).IsHermitian := fun c => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hF.isHermitian hΩ.1).eq, Complex.star_def, Complex.conj_ofReal]
  have ht : ∀ (c : ℝ) (Z : Matrix ι ι ℂ), (Z * ((c : ℂ) • F Ω)).trace.re = c * (Z * F Ω).trace.re := fun c Z => by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  constructor
  · refine relSandwich_posSemidef_of_trace (hMh.sub (hFh _)) fun Z hZ => ?_
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ht]
    linarith only [(abs_le.mp (hT Z hZ)).1]
  · refine relSandwich_posSemidef_of_trace ((hFh _).sub hMh) fun Z hZ => ?_
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ht]
    linarith only [(abs_le.mp (hT Z hZ)).2]

/-- **From Hilbert–Schmidt bounds to PSD order.** Let `F` be a conditional expectation and `M = M₂ ∘ M₁` a positive map
that is bimodular over the range of `F`. If `M₁` and the adjoint `N₂` of `M₂` satisfy `‖· Y‖² ≤ (1 + ε) ‖F Y‖²` for
`Y ⪰ 0`, then `(1 − ε) F Ω ⪯ M Ω ⪯ (1 + ε) F Ω` for `Ω ⪰ 0`. -/
theorem relSandwich_of_hsN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F M M₁ M₂ N₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F) (hM : ∀ X, M X = M₂ (M₁ X))
    (hadj : ∀ X Y, Rqc.hsRe X (M₂ Y) = Rqc.hsRe (N₂ X) Y) (hpos : ∀ X, X.PosSemidef → (M X).PosSemidef)
    (hMF : ∀ X, M (F X) = F X) (hFM₁ : ∀ X, F (M₁ X) = F X) (hFN₂ : ∀ X, F (N₂ X) = F X)
    (hbi : ∀ A B X, F A = A → F B = B → M (A * X * B) = A * M X * B) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : ∀ Y, Y.PosSemidef → hsN (M₁ Y) ≤ (1 + ε) * hsN (F Y))
    (h₂ : ∀ Y, Y.PosSemidef → hsN (N₂ Y) ≤ (1 + ε) * hsN (F Y)) {Ω : Matrix ι ι ℂ} (hΩ : Ω.PosSemidef) :
    (M Ω - ((1 - ε : ℝ) : ℂ) • F Ω).PosSemidef ∧ (((1 + ε : ℝ) : ℂ) • F Ω - M Ω).PosSemidef :=
  relSandwich_of_hsRe hF hpos hMF hbi
    (fun _ _ hY hZ => relSandwich_abs_hsRe_le hF hM hadj hFM₁ hFN₂ hε h₁ h₂ hY hZ) hΩ

/-- **From a Hilbert–Schmidt contraction to PSD order.** Let `F` be a conditional expectation and `M` a positive map
that fixes the range of `F` and is bimodular over it. If `‖M X − F X‖ ≤ δ ‖X‖` for all `X`, then
`(1 − δ N) F Ω ⪯ M Ω ⪯ (1 + δ N) F Ω` for `Ω ⪰ 0`, where `N` is the size of the matrices. -/
theorem relSandwich_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    (hpos : ∀ X, X.PosSemidef → (M X).PosSemidef) (hMF : ∀ X, M (F X) = F X)
    (hbi : ∀ A B X, F A = A → F B = B → M (A * X * B) = A * M X * B) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ X, hsN (M X - F X) ≤ δ ^ 2 * hsN X) {Ω : Matrix ι ι ℂ} (hΩ : Ω.PosSemidef) :
    (M Ω - ((1 - δ * Fintype.card ι : ℝ) : ℂ) • F Ω).PosSemidef ∧
      (((1 + δ * Fintype.card ι : ℝ) : ℂ) • F Ω - M Ω).PosSemidef :=
  relSandwich_of_hsRe hF hpos hMF hbi
    (fun _ _ hY hZ => relSandwich_abs_hsRe_le_of_contraction hF hδ h hY hZ) hΩ

end StrongKDesign

end
