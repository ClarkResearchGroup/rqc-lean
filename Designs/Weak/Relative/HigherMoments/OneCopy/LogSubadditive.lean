import Designs.Weak.Relative.HigherMoments.OneCopy.AveragedBlock
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import RqcLean.Haar.LowDegree
import RqcLean.Probability.CauchySchwarz
import RqcLean.Matrix.Projections.ShiftedPower

/-!
# The logarithm of the Casimir operator is subadditive along an edge

`regionLog q t α L S = ln(L + regionV S)`. Here `L` is any shift for which the bound for one gate holds, for example
`gateL q`. The constants depend on `q` only: `edgeConst q = 1024 (q⁴ + 1)` and
`logConst q = 512 ln 20 + 4096 (9 + 86 q⁶)`.

## Main results

* **`regionLog_insert_le`** (Lemma 1): for a region `U`, a site `x ∈ U` and a site `y ∉ U`,
  `ln(L + V_(U ∪ y)) ≤ ln(L + V_U) + edgeConst q ln(1 + V_{x,y}) + 512 ln 20` as operators.
* **`mean_regionLog_le`**: the mean values in a vector `Y`. Part (a) is Lemma 1; the term with `edgeConst q` is absent
  if `Y` is invariant under the unitaries on the edge. Part (b) adds a block `A` of any size that meets `U`, if `Y` is
  invariant under the unitaries on `A`. `exists_mean_regionLog_le` is the same with `L = gateL q`.

**Proof idea of Lemma 1.** Let `ψ` be an eigenvector of `V_(U ∪ y)` on which `V_e` lies in `[s, s + 1)`. It has degree
at most `s` on the edge `e`, so it is the average of `κ(g) R(g) ψ` over the unitaries on `e` with a kernel `κ` whose
norm is at most a power of `s + 1`: the edge has two sites, whatever the size of `U`. By the Cauchy–Schwarz inequality
`‖(L + V_U)^(-r) ψ‖²` is at most `‖κ‖²` times the average of `‖(L + V_U)^(-r) R(g) ψ‖²`, which is bounded by the
inequality for one gate. The sum over `s` gives `(L + V_U)^(-2r) ≤ C (L + V_(U ∪ y))^(-2r) (1 + V_e)^b`, and the
logarithm is operator monotone (`CFC.log_le_log`).

**Proof idea of (b).** The bound for an averaged block and `ln u ≤ u - 1`.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM vecE splitReg shiftRpow specLow SiteReg haarι reindexUG)

/-! ## A sum over the integer parts of the spectrum -/

section Shells

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {A T : H →L[ℂ] H}

/-- The spectral projection of `A` to the eigenvalues with integer part `s`. -/
def shell (A : H →L[ℂ] H) (s : ℕ) : H →L[ℂ] H := cfc (fun x : ℝ => if ⌊x⌋₊ = s then (1 : ℝ) else 0) A

theorem isStarProjection_shell (A : H →L[ℂ] H) (s : ℕ) : IsStarProjection (shell A s) where
  isIdempotentElem := by
    change shell A s * shell A s = shell A s
    unfold shell
    rw [← cfc_mul _ _ A (Rqc.continuousOn_real_spectrum A _) (Rqc.continuousOn_real_spectrum A _)]
    refine cfc_congr fun x _ => ?_
    split_ifs <;> norm_num
  isSelfAdjoint := cfc_predicate _ _

theorem shell_apply_of_eigenvector (hA : IsSelfAdjoint A) {c : ℝ} {v : H} (hv : A v = (c : ℂ) • v) (s : ℕ) :
    shell A s v = (((if ⌊c⌋₊ = s then (1 : ℝ) else 0) : ℝ) : ℂ) • v := Rqc.cfc_apply_of_eigenvector hA hv _

/-- The projections `shell A s` with `s ≤ ‖A‖` add up to the identity. -/
theorem sum_shell (hA : IsSelfAdjoint A) : ∑ s ∈ Finset.range (⌊‖A‖⌋₊ + 1), shell A s = 1 :=
  Rqc.clm_ext_of_eigenvectors hA fun c v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [map_zero, map_zero]
    have h1 : |c| ≤ ‖A‖ := by
      have h2 := A.le_opNorm v
      rw [hv, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h2
      exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 hv0)
    have h2 : ⌊c⌋₊ < ⌊‖A‖⌋₊ + 1 := Nat.lt_succ_of_le (Nat.floor_le_floor ((le_abs_self c).trans h1))
    rw [_root_.sum_apply]
    simp only [shell_apply_of_eigenvector hA hv]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 h2),
      Complex.ofReal_one, one_smul, one_apply_eq_self]

theorem sum_inv_sq_le (K : ℕ) : ∑ s ∈ Finset.range K, (1 / ((s : ℝ) + 1)) ^ 2 ≤ 2 - 2 / ((K : ℝ) + 1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (1 / ((K : ℝ) + 1)) ^ 2 ≤ 2 / ((K : ℝ) + 1) - 2 / ((K : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), _root_.one_div_pow, div_le_div_iff₀
          (by positivity) (by positivity)]
      nlinarith only [hK, mul_nonneg hK (by linarith only [hK] : (0 : ℝ) ≤ K + 1)]
    linarith only [ih, h1]

/-- **The sum over the shells.** If `T` has norm at most `√c (s + 1)^m` on the part of `φ` with `⌊A⌋ = s`, for every
`s`, then `‖T φ‖² ≤ 2 c ⟨φ, (1 + A)^(2m+2) φ⟩`. -/
theorem norm_sq_apply_le_of_shells (hA : 0 ≤ A) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (φ : H)
    (h : ∀ s : ℕ, ‖T (shell A s φ)‖ ^ 2 ≤ c * ((s : ℝ) + 1) ^ (2 * m) * ‖shell A s φ‖ ^ 2) :
    ‖T φ‖ ^ 2 ≤ 2 * c * (⟪φ, shiftRpow 1 A ((2 * m + 2 : ℕ) : ℝ) φ⟫_ℂ).re := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  obtain ⟨K, hK⟩ : ∃ K, K = ⌊‖A‖⌋₊ + 1 := ⟨_, rfl⟩
  have h0 : ∑ s ∈ Finset.range K, shell A s φ = φ := by
    rw [← _root_.sum_apply, hK, sum_shell hsa, one_apply_eq_self]
  have h1 : ‖T φ‖ ≤ ∑ s ∈ Finset.range K, ‖T (shell A s φ)‖ := by
    calc ‖T φ‖ = ‖∑ s ∈ Finset.range K, T (shell A s φ)‖ := by rw [← map_sum, h0]
      _ ≤ _ := norm_sum_le _ _
  have h2 : (∑ s ∈ Finset.range K, ‖T (shell A s φ)‖) ^ 2 ≤ (∑ s ∈ Finset.range K, (1 / ((s : ℝ) + 1)) ^ 2) *
      ∑ s ∈ Finset.range K, (((s : ℝ) + 1) * ‖T (shell A s φ)‖) ^ 2 := by
    refine le_trans (le_of_eq ?_) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : (s : ℝ) + 1 ≠ 0 := by positivity
    rw [← mul_assoc, one_div_mul_cancel h3, one_mul]
  have h3 : ∑ s ∈ Finset.range K, (1 / ((s : ℝ) + 1)) ^ 2 ≤ 2 := by
    have h4 := sum_inv_sq_le K
    have h5 : 0 ≤ 2 / ((K : ℝ) + 1) := by positivity
    linarith only [h4, h5]
  obtain ⟨N, p, l, hp, hl, -, hf, -⟩ := exists_spectral_weights hA φ
  have h4 : ∀ s, ‖shell A s φ‖ ^ 2 = ∑ i, p i * (if ⌊l i⌋₊ = s then (1 : ℝ) else 0) := fun s => by
    have h5 := isStarProjection_shell A s
    rw [Rqc.norm_sq_eq_re_inner_of_isStarProjection h5, ← hf fun x => if ⌊x⌋₊ = s then (1 : ℝ) else 0]
    exact congrArg Complex.re (h5.isSelfAdjoint.isSymmetric φ φ)
  have h5 : (⟪φ, shiftRpow 1 A ((2 * m + 2 : ℕ) : ℝ) φ⟫_ℂ).re = ∑ i, p i * (1 + l i) ^ (2 * m + 2) := by
    have h6 : (⟪φ, shiftRpow 1 A ((2 * m + 2 : ℕ) : ℝ) φ⟫_ℂ).re = ∑ i, p i * (1 + l i) ^ ((2 * m + 2 : ℕ) : ℝ) := hf _
    rw [h6]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.rpow_natCast]
  have h6 : ∑ s ∈ Finset.range K, ((s : ℝ) + 1) ^ (2 * m + 2) * ‖shell A s φ‖ ^ 2 ≤
      ∑ i, p i * (1 + l i) ^ (2 * m + 2) := by
    simp only [h4, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have h7 : ∀ s ∈ Finset.range K, ((s : ℝ) + 1) ^ (2 * m + 2) * (p i * (if ⌊l i⌋₊ = s then (1 : ℝ) else 0)) =
        if ⌊l i⌋₊ = s then ((s : ℝ) + 1) ^ (2 * m + 2) * p i else 0 := fun s _ => by
      split_ifs
      · rw [mul_one]
      · rw [mul_zero, mul_zero]
    rw [Finset.sum_congr rfl h7, Finset.sum_ite_eq]
    have h8 : 0 ≤ p i * (1 + l i) ^ (2 * m + 2) :=
      mul_nonneg (hp i) (pow_nonneg (by linarith only [hl i]) _)
    split_ifs
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (hp i)
      have h9 := Nat.floor_le (hl i)
      linarith only [h9]
    · exact h8
  have h7 : ∑ s ∈ Finset.range K, (((s : ℝ) + 1) * ‖T (shell A s φ)‖) ^ 2 ≤
      c * ∑ s ∈ Finset.range K, ((s : ℝ) + 1) ^ (2 * m + 2) * ‖shell A s φ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (h s) (by positivity)).trans_eq ?_
    generalize (s : ℝ) + 1 = z
    ring
  have h8 : 0 ≤ ∑ s ∈ Finset.range K, (((s : ℝ) + 1) * ‖T (shell A s φ)‖) ^ 2 :=
    Finset.sum_nonneg fun s _ => sq_nonneg _
  rw [h5]
  calc ‖T φ‖ ^ 2 ≤ (∑ s ∈ Finset.range K, ‖T (shell A s φ)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ 2 * ∑ s ∈ Finset.range K, (((s : ℝ) + 1) * ‖T (shell A s φ)‖) ^ 2 := mul_le_mul_of_nonneg_right h3 h8
    _ ≤ 2 * (c * ∑ i, p i * (1 + l i) ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h6 hc)) zero_le_two
    _ = _ := (mul_assoc _ _ _).symm

end Shells

/-! ## Commuting operators on a Hilbert space -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B V W E : H →L[ℂ] H} {L : ℝ}

omit [CompleteSpace H] in
theorem inner_self_eq_ofReal_norm_sq (ψ : H) : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_sq_apply_eq_re_inner (hB : IsSelfAdjoint B) (φ : H) : ‖B φ‖ ^ 2 = (⟪φ, (B * B) φ⟫_ℂ).re := by
  have h1 : ⟪φ, (B * B) φ⟫_ℂ = ⟪B φ, B φ⟫_ℂ := by
    rw [mul_apply_eq_comp]
    exact (hB.isSymmetric φ (B φ)).symm
  rw [h1, inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]

/-- If the average of `R(g) B² R(g)⁻¹` is at most `D`, then the average of `‖B R(g) ψ‖²` is at most `⟨ψ, D ψ⟩`. -/
theorem integral_norm_sq_rotate_le {ι : Type*} [Fintype ι] [DecidableEq ι] (R : UG ι →* unitary (H →L[ℂ] H))
    (hR : Continuous fun g => (R g : H →L[ℂ] H)) (hB : IsSelfAdjoint B) {D : H →L[ℂ] H}
    (hD : ∫ g, (R g : H →L[ℂ] H) * (B * B) * star (R g : H →L[ℂ] H) ∂haarι ι ≤ D) (ψ : H) :
    ∫ g, ‖B ((R g : H →L[ℂ] H) ψ)‖ ^ 2 ∂haarι ι ≤ (⟪ψ, D ψ⟫_ℂ).re := by
  obtain ⟨F, hF⟩ : ∃ F : UG ι → H →L[ℂ] H, F = fun g => (R g : H →L[ℂ] H) * (B * B) * star (R g : H →L[ℂ] H) :=
    ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    exact (hR.mul continuous_const).mul hR.star
  have h2 : ∀ g, ‖B ((R g : H →L[ℂ] H) ψ)‖ ^ 2 = (⟪ψ, F g⁻¹ ψ⟫_ℂ).re := fun g => by
    have e1 : ((R g⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (R g : H →L[ℂ] H) := by
      rw [map_inv]
      rfl
    have e3 : F g⁻¹ = star (R g : H →L[ℂ] H) * (B * B) * (R g : H →L[ℂ] H) := by
      rw [hF]
      change (R g⁻¹ : H →L[ℂ] H) * (B * B) * star (R g⁻¹ : H →L[ℂ] H) = _
      rw [e1, star_star]
    rw [e3, norm_sq_apply_eq_re_inner hB, mul_apply_eq_comp (star _ * _), mul_apply_eq_comp (star _),
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h3 : ∫ g, (⟪ψ, F g⁻¹ ψ⟫_ℂ).re ∂haarι ι = (⟪ψ, (∫ g, F g ∂haarι ι) ψ⟫_ℂ).re := by
    rw [Rqc.re_inner_integral_apply (Rqc.integrable_of_continuous _ hFc)]
    exact integral_inv_eq_self (fun g => (⟪ψ, F g ψ⟫_ℂ).re) (haarι ι)
  rw [← hF] at hD
  rw [integral_congr_ae (.of_forall h2), h3]
  exact Rqc.re_inner_le_of_le hD ψ

theorem isStrictlyPositive_shiftRpow (hL : 0 < L) (hA : 0 ≤ A) (r : ℝ) : IsStrictlyPositive (shiftRpow L A r) := by
  have h1 : ∀ r' : ℝ, shiftRpow L A r' * shiftRpow L A (-r') = 1 := fun r' => by
    rw [← Rqc.shiftRpow_add hL hA, add_neg_cancel, Rqc.shiftRpow_zero hA]
  have h2 := h1 (-r)
  rw [neg_neg] at h2
  exact IsStrictlyPositive.iff_of_unital.2 ⟨cfc_nonneg fun z hz =>
    Real.rpow_nonneg (add_nonneg hL.le (spectrum_nonneg_of_nonneg hA hz)) _, ⟨⟨_, _, h1 r, h2⟩, rfl⟩⟩

/-- `ln(L + A)`. -/
def shiftLog (L : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun z : ℝ => Real.log (L + z)) A

theorem isSelfAdjoint_shiftLog (L : ℝ) (A : H →L[ℂ] H) : IsSelfAdjoint (shiftLog L A) := cfc_predicate _ _

variable [FiniteDimensional ℂ H]

theorem shiftLog_apply_of_eigenvector (hA : IsSelfAdjoint A) {ψ : H} {c : ℝ} (h : A ψ = (c : ℂ) • ψ) (L : ℝ) :
    shiftLog L A ψ = ((Real.log (L + c) : ℝ) : ℂ) • ψ := Rqc.cfc_apply_of_eigenvector hA h _

theorem log_shiftRpow (hL : 0 < L) (hA : 0 ≤ A) (r : ℝ) : CFC.log (shiftRpow L A r) = r • shiftLog L A :=
  Rqc.clm_ext_of_eigenvectors (IsSelfAdjoint.of_nonneg hA) fun c v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [map_zero, map_zero]
    have hc := Rqc.eigenvalue_nonneg_of_nonneg hA hv0 hv
    have h1 : CFC.log (shiftRpow L A r) v = ((Real.log ((L + c) ^ r) : ℝ) : ℂ) • v :=
      Rqc.cfc_apply_of_eigenvector (Rqc.isSelfAdjoint_shiftRpow _ _)
        (Rqc.shiftRpow_apply_of_eigenvector hL hA hv r) _
    rw [h1, Rqc.real_smul_clm_eq, _root_.smul_apply, shiftLog_apply_of_eigenvector (IsSelfAdjoint.of_nonneg hA) hv,
      smul_smul, ← Complex.ofReal_mul, Real.log_rpow (by linarith only [hL, hc])]

/-- The logarithm of `20 (L + W)^(-1/512) (1 + E)^b` for commuting `W` and `E`. -/
theorem log_edge_le (hL : 0 < L) (hW : 0 ≤ W) (hE : 0 ≤ E) (cEW : Commute W E) (b : ℝ) :
    CFC.log ((20 : ℝ) • (shiftRpow L W (-(1 / 512)) * shiftRpow 1 E b)) ≤
      Real.log 20 • (1 : H →L[ℂ] H) + (-(1 / 512) : ℝ) • shiftLog L W + b • shiftLog 1 E := by
  have hWs := IsSelfAdjoint.of_nonneg hW
  have hEs := IsSelfAdjoint.of_nonneg hE
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (20 : ℝ) • (shiftRpow L W (-(1 / 512)) * shiftRpow 1 E b) := ⟨_, rfl⟩
  rw [← hZ]
  have cGW := Rqc.commute_shiftRpow (L := 1) cEW b
  have cWG := (Rqc.commute_shiftRpow (L := L) cGW.symm (-(1 / 512))).symm
  have cWE := (Rqc.commute_shiftRpow (L := L) cEW.symm (-(1 / 512))).symm
  have cWW : Commute (shiftRpow L W (-(1 / 512))) W := (Rqc.commute_shiftRpow (Commute.refl _) _).symm
  have cGE : Commute (shiftRpow 1 E b) E := (Rqc.commute_shiftRpow (Commute.refl _) _).symm
  have hZsa : IsSelfAdjoint Z := by
    rw [hZ]
    exact Rqc.isSelfAdjoint_real_smul _ (((Rqc.isSelfAdjoint_shiftRpow _ _).commute_iff
      (Rqc.isSelfAdjoint_shiftRpow _ _)).1 cWG)
  have cZW : Commute Z W := by
    rw [hZ, Rqc.real_smul_clm_eq]
    exact (cWW.mul_left cGW.symm).smul_left _
  have cZE : Commute Z E := by
    rw [hZ, Rqc.real_smul_clm_eq]
    exact (cWE.mul_left cGE).smul_left _
  have cLW : Commute (shiftLog L W) W := (Commute.refl _).cfc_real _
  have cLE : Commute (shiftLog L W) E := cEW.cfc_real _
  have cEW' : Commute (shiftLog 1 E) W := cEW.symm.cfc_real _
  have cEE : Commute (shiftLog 1 E) E := (Commute.refl _).cfc_real _
  have cB : ∀ {T : H →L[ℂ] H}, Commute (shiftLog L W) T → Commute (shiftLog 1 E) T →
      Commute (Real.log 20 • (1 : H →L[ℂ] H) + (-(1 / 512) : ℝ) • shiftLog L W + b • shiftLog 1 E) T :=
    fun {T} h2 h3 => by
      rw [Rqc.real_smul_clm_eq, Rqc.real_smul_clm_eq, Rqc.real_smul_clm_eq]
      exact (((Commute.one_left T).smul_left _).add_left (h2.smul_left _)).add_left (h3.smul_left _)
  refine Rqc.le_of_joint_eigenvectors (V := W) (W := E) (cfc_predicate (p := IsSelfAdjoint) Real.log Z)
    (((Rqc.isSelfAdjoint_real_smul _ (IsSelfAdjoint.one _)).add
      (Rqc.isSelfAdjoint_real_smul _ (isSelfAdjoint_shiftLog _ _))).add
        (Rqc.isSelfAdjoint_real_smul _ (isSelfAdjoint_shiftLog _ _)))
    hWs hEs cEW (cZW.cfc_real _) (cZE.cfc_real _) (cB cLW cEW') (cB cLE cEE) fun w l ψ hψ hw hl => ?_
  have hw0 := Rqc.eigenvalue_nonneg_of_nonneg hW hψ hw
  have hl0 := Rqc.eigenvalue_nonneg_of_nonneg hE hψ hl
  have hLw : 0 < L + w := by linarith only [hL, hw0]
  have h1l : 0 < 1 + l := by linarith only [hl0]
  have h3 : Z ψ = ((20 * ((L + w) ^ (-(1 / 512) : ℝ) * (1 + l) ^ b) : ℝ) : ℂ) • ψ := by
    rw [hZ, Rqc.real_smul_clm_eq, _root_.smul_apply, mul_apply_eq_comp,
      Rqc.shiftRpow_apply_of_eigenvector zero_lt_one hE hl, map_smul, Rqc.shiftRpow_apply_of_eigenvector hL hW hw,
      smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    ring
  have h4 : CFC.log Z ψ = ((Real.log (20 * ((L + w) ^ (-(1 / 512) : ℝ) * (1 + l) ^ b)) : ℝ) : ℂ) • ψ :=
    Rqc.cfc_apply_of_eigenvector hZsa h3 _
  have h5 : Real.log (20 * ((L + w) ^ (-(1 / 512) : ℝ) * (1 + l) ^ b)) =
      Real.log 20 + -(1 / 512) * Real.log (L + w) + b * Real.log (1 + l) := by
    rw [Real.log_mul (by norm_num) (mul_pos (Real.rpow_pos_of_pos hLw _) (Real.rpow_pos_of_pos h1l _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hLw _).ne' (Real.rpow_pos_of_pos h1l _).ne', Real.log_rpow hLw,
      Real.log_rpow h1l, add_assoc]
  refine le_of_eq ?_
  rw [h4, h5, Rqc.real_smul_clm_eq, Rqc.real_smul_clm_eq, Rqc.real_smul_clm_eq, _root_.add_apply, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, one_apply_eq_self, shiftLog_apply_of_eigenvector hWs hw,
    shiftLog_apply_of_eigenvector hEs hl, smul_smul, smul_smul, ← add_smul, ← add_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]

/-- The logarithm of the inequality for powers. -/
theorem shiftLog_le_of_shiftRpow_le (hL : 0 < L) (hV : 0 ≤ V) (hW : 0 ≤ W) (hE : 0 ≤ E) (cEW : Commute W E) {b : ℝ}
    (h : shiftRpow L V (-(1 / 512)) ≤ (20 : ℝ) • (shiftRpow L W (-(1 / 512)) * shiftRpow 1 E b)) :
    shiftLog L W ≤ shiftLog L V + (512 * b) • shiftLog 1 E + (512 * Real.log 20) • (1 : H →L[ℂ] H) := by
  have h3 := (CFC.log_le_log h (isStrictlyPositive_shiftRpow hL hV _)).trans (log_edge_le hL hW hE cEW b)
  rw [log_shiftRpow hL hV, ← sub_nonneg] at h3
  rw [← sub_nonneg]
  refine (smul_nonneg (by norm_num : (0 : ℝ) ≤ 512) h3).trans_eq ?_
  module

/-- **From one shell to all.** On the part of an eigenvector of `W` with `⌊E⌋ = s` let `(L + V)^(-1/512)` be at most
`10 (s + 1)^(2m)` times `(L + W)^(-1/512)`. Then it is at most `20 (L + W)^(-1/512) (1 + E)^(2m+2)`. -/
theorem shiftRpow_le_of_shells (hL : 0 < L) (hV : 0 ≤ V) (hW : 0 ≤ W) (hE : 0 ≤ E) (cVW : Commute W V)
    (cEW : Commute W E) (m : ℕ) (h : ∀ (w : ℝ) (φ : H), W φ = (w : ℂ) • φ → ∀ s : ℕ,
      ‖shiftRpow L V (-(1 / 1024)) (shell E s φ)‖ ^ 2 ≤
        10 * (L + w) ^ (-(1 / 512) : ℝ) * ((s : ℝ) + 1) ^ (2 * m) * ‖shell E s φ‖ ^ 2) :
    shiftRpow L V (-(1 / 512)) ≤
      (20 : ℝ) • (shiftRpow L W (-(1 / 512)) * shiftRpow 1 E ((2 * m + 2 : ℕ) : ℝ)) := by
  have hWs := IsSelfAdjoint.of_nonneg hW
  have cGW := Rqc.commute_shiftRpow (L := 1) cEW ((2 * m + 2 : ℕ) : ℝ)
  have cWG := (Rqc.commute_shiftRpow (L := L) cGW.symm (-(1 / 512))).symm
  have cWW : Commute W (shiftRpow L W (-(1 / 512))) := Rqc.commute_shiftRpow (Commute.refl _) _
  have cA := (Rqc.commute_shiftRpow (L := L) cVW (-(1 / 512))).symm
  have cB : Commute ((20 : ℝ) • (shiftRpow L W (-(1 / 512)) * shiftRpow 1 E ((2 * m + 2 : ℕ) : ℝ))) W := by
    rw [Rqc.real_smul_clm_eq]
    exact (cWW.symm.mul_left cGW.symm).smul_left _
  refine Rqc.le_of_joint_eigenvectors (V := W) (W := W) (Rqc.isSelfAdjoint_shiftRpow _ _)
    (Rqc.isSelfAdjoint_real_smul _ (((Rqc.isSelfAdjoint_shiftRpow _ _).commute_iff
      (Rqc.isSelfAdjoint_shiftRpow _ _)).1 cWG))
    hWs hWs (Commute.refl _) cA cA cB cB fun w _ φ hφ0 hw _ => ?_
  have hw0 := Rqc.eigenvalue_nonneg_of_nonneg hW hφ0 hw
  obtain ⟨a, ha⟩ : ∃ a, a = (L + w) ^ (-(1 / 512) : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact Real.rpow_nonneg (by linarith only [hL, hw0]) _
  -- the left side is a norm
  have h1 : (⟪φ, shiftRpow L V (-(1 / 512)) φ⟫_ℂ).re = ‖shiftRpow L V (-(1 / 1024)) φ‖ ^ 2 := by
    have e2 : shiftRpow L V (-(1 / 512)) = shiftRpow L V (-(1 / 1024)) * shiftRpow L V (-(1 / 1024)) := by
      rw [← Rqc.shiftRpow_add hL hV]
      norm_num
    rw [e2, norm_sq_apply_eq_re_inner (Rqc.isSelfAdjoint_shiftRpow _ _)]
  have h2 := h w φ hw
  rw [← ha] at h2
  have h3 := norm_sq_apply_le_of_shells hE (mul_nonneg (by norm_num) ha0) m φ h2
  rw [h1]
  refine h3.trans_eq ?_
  rw [Rqc.real_smul_clm_eq, _root_.smul_apply, cWG.eq, mul_apply_eq_comp, Rqc.shiftRpow_apply_of_eigenvector hL hW hw,
    map_smul, inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← ha]
  ring

end Abstract

/-! ## The number of functions of a given degree -/

theorem add_choose_le (m s : ℕ) : (m + s).choose m ≤ (s + 1) ^ m := by
  induction m with
  | zero => rw [Nat.choose_zero_right, pow_zero]
  | succ m ih =>
    have h1 := Nat.add_one_mul_choose_eq (m + s) m
    rw [show m + s + 1 = m + 1 + s by omega] at h1
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [← h1]
    calc (m + 1 + s) * (m + s).choose m ≤ ((s + 1) * (m + 1)) * (s + 1) ^ m := by
          refine Nat.mul_le_mul ?_ ih
          nlinarith only [Nat.zero_le (s * m)]
      _ = (s + 1) ^ (m + 1) * (m + 1) := by ring

/-- The dimension of the functions of degree `s` on `U(ι)` is at most `(s + 1)^(2 |ι|²)`. -/
theorem finrank_degreeFun_le (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ℕ) :
    (Module.finrank ℂ (Rqc.degreeFun ι s) : ℝ) ≤ ((s : ℝ) + 1) ^ (2 * Fintype.card ι ^ 2) := by
  have h1 : Module.finrank ℂ (Rqc.degreeFun ι s) ≤ (s + 1) ^ (2 * Fintype.card ι ^ 2) := by
    refine (Rqc.finrank_degreeFun_le_choose (ι := ι) (k := s)).trans ?_
    rw [mul_comm 2, pow_mul]
    refine Nat.pow_le_pow_left ?_ 2
    refine (Nat.choose_le_choose s (Nat.sub_le _ 1)).trans ?_
    rw [← Nat.choose_symm_add]
    exact add_choose_le _ s
  exact_mod_cast h1

/-! ## Vectors of low degree on a region -/

section LowDegree

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {S : Finset (Fin n)}

/-- The eigenvalues of `regionV` are nonnegative. -/
theorem eigenvalue_regionV_nonneg {ψ : OpSpace n q t α} (hψ : ψ ≠ 0) {c : ℝ}
    (h : regionV q t α S ψ = (c : ℂ) • ψ) : 0 ≤ c := Rqc.eigenvalue_nonneg_of_nonneg (regionV_nonneg S) hψ h

theorem continuous_R_region (S : Finset (Fin n)) : Continuous fun g : UG (↥S → Fin q) =>
    ((refAction n q t α).R (embFstU (splitReg S q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α) :=
  (refAction n q t α).continuous_R.comp (continuous_embFstU (splitReg S q))

/-- A vector of degree at most `s` on `S` is an average of its images under the unitaries on `S`. -/
theorem vecE_eq_integral_of_regionLow {s : ℕ} {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hX : regionLow s t S α X = X) :
    (vecE X : OpSpace n q t α) = ∫ g, star (Rqc.degreeKernel (↥S → Fin q) s g) •
      ((refAction n q t α).R (embFstU (splitReg S q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α) (vecE X)
        ∂haarι (↥S → Fin q) := by
  have hi : Integrable (fun g => star (Rqc.degreeKernel (↥S → Fin q) s g) •
      ((refAction n q t α).R (embFstU (splitReg S q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α) (vecE X))
        (haarι (↥S → Fin q)) :=
    Rqc.integrable_of_continuous _ ((Rqc.degreeKernel (↥S → Fin q) s).continuous.star.smul
      ((continuous_R_region S).clm_apply continuous_const))
  refine PiLp.ext fun p => ?_
  have h := (EuclideanSpace.proj p : OpSpace n q t α →L[ℂ] ℂ).integral_comp_comm hi
  refine Eq.trans ?_ h
  have h2 : ∫ g, star (Rqc.degreeKernel (↥S → Fin q) s g) *
      (((parRepA t 0 α).comp (regionRep S) g : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) * X *
        ((parRepA t 0 α).comp (regionRep S) g : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)ᴴ) p.1 p.2
          ∂haarι (↥S → Fin q) = X p.1 p.2 := congrFun (congrFun hX p.1) p.2
  refine h2.symm.trans (integral_congr_ae (.of_forall fun g => ?_))
  change _ = star (Rqc.degreeKernel (↥S → Fin q) s g) *
    (((refAction n q t α).R (embFstU (splitReg S q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α) (vecE X)).ofLp p
  rw [refAction_R_vecE]
  rfl

/-- **An operator on a vector of low degree** is bounded by its average over the unitaries on the region, times the
number of functions of this degree. -/
theorem norm_sq_apply_le_of_regionLow {s : ℕ} {ψ : OpSpace n q t α} (hψ : hsCLM (regionLow s t S α) ψ = ψ)
    (T : OpSpace n q t α →L[ℂ] OpSpace n q t α) :
    ‖T ψ‖ ^ 2 ≤ ((s : ℝ) + 1) ^ (2 * (q ^ S.card) ^ 2) * ∫ g, ‖T (((refAction n q t α).R (embFstU (splitReg S q) g) :
      OpSpace n q t α →L[ℂ] OpSpace n q t α) ψ)‖ ^ 2 ∂haarι (↥S → Fin q) := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective ψ
  rw [Rqc.hsCLM_vecE] at hψ
  have hX : regionLow s t S α X = X := vecE.injective hψ
  have e1 := vecE_eq_integral_of_regionLow hX
  set κ := Rqc.degreeKernel (↥S → Fin q) s with hκ
  obtain ⟨w, hw⟩ : ∃ w : UG (↥S → Fin q) → OpSpace n q t α, w = fun g =>
    ((refAction n q t α).R (embFstU (splitReg S q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α) (vecE X) := ⟨_, rfl⟩
  have hwc : Continuous w := by
    rw [hw]
    exact (continuous_R_region S).clm_apply continuous_const
  have hTw : Continuous fun g => ‖T (w g)‖ := (T.continuous.comp hwc).norm
  have hκc : Continuous fun g => ‖κ g‖ := κ.continuous.norm
  have hi : Integrable (fun g => star (κ g) • w g) (haarι (↥S → Fin q)) :=
    Rqc.integrable_of_continuous _ (κ.continuous.star.smul hwc)
  have e2 : (vecE X : OpSpace n q t α) = ∫ g, star (κ g) • w g ∂haarι (↥S → Fin q) := by
    rw [hw]
    exact e1
  have e3 : T (vecE X) = ∫ g, star (κ g) • T (w g) ∂haarι (↥S → Fin q) :=
    calc T (vecE X) = T (∫ g, star (κ g) • w g ∂haarι (↥S → Fin q)) := congrArg T e2
      _ = ∫ g, T (star (κ g) • w g) ∂haarι (↥S → Fin q) := (T.integral_comp_comm hi).symm
      _ = _ := integral_congr_ae (.of_forall fun g => map_smul T _ _)
  have h1 : ‖T (vecE X)‖ ≤ ∫ g, ‖κ g‖ * ‖T (w g)‖ ∂haarι (↥S → Fin q) := by
    rw [e3]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun g => ?_))
    change ‖star (κ g) • T (w g)‖ = ‖κ g‖ * ‖T (w g)‖
    rw [norm_smul, norm_star]
  have h2 := (Rqc.cauchy_schwarz_nonneg (μ := haarι (↥S → Fin q)) (fun g => ‖κ g‖) (fun g => ‖T (w g)‖)
    (Rqc.integrable_of_continuous _ hκc).aestronglyMeasurable (Rqc.integrable_of_continuous _ hTw).aestronglyMeasurable
    (fun g => norm_nonneg _) (fun g => norm_nonneg _) (Rqc.integrable_of_continuous _ (hκc.pow 2))
    (Rqc.integrable_of_continuous _ (hTw.pow 2))).2
  have h3 : ∫ g, ‖κ g‖ ^ 2 ∂haarι (↥S → Fin q) ≤ ((s : ℝ) + 1) ^ (2 * (q ^ S.card) ^ 2) := by
    rw [← Rqc.HaarFun.norm_sq_eq κ]
    refine (Rqc.norm_degreeKernel_sq_le (ι := ↥S → Fin q) (s := s)).trans ?_
    have h4 := finrank_degreeFun_le (↥S → Fin q) s
    have h5 : Fintype.card (↥S → Fin q) = q ^ S.card := Rqc.card_SiteReg S q
    rwa [h5] at h4
  have h4 : 0 ≤ ∫ g, ‖κ g‖ ^ 2 ∂haarι (↥S → Fin q) := integral_nonneg fun g => sq_nonneg _
  have h5 : 0 ≤ ∫ g, ‖T (w g)‖ ^ 2 ∂haarι (↥S → Fin q) := integral_nonneg fun g => sq_nonneg _
  have h6 : ‖T (vecE X)‖ ^ 2 ≤ (∫ g, ‖κ g‖ ^ 2 ∂haarι (↥S → Fin q)) * ∫ g, ‖T (w g)‖ ^ 2 ∂haarι (↥S → Fin q) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt h4, Real.sq_sqrt h5]
  have h7 := h6.trans (mul_le_mul_of_nonneg_right h3 h5)
  rwa [hw] at h7

/-- The part of a vector on which `regionV S` has integer part `s` has degree at most `s`. -/
theorem regionLow_shell (hq : 1 ≤ q) (S : Finset (Fin n)) (s : ℕ) (φ : OpSpace n q t α) :
    hsCLM (regionLow s t S α) (shell (regionV q t α S) s φ) = shell (regionV q t α S) s φ := by
  obtain ⟨V, hV⟩ : ∃ V, V = regionV q t α S := ⟨_, rfl⟩
  have hVs : IsSelfAdjoint V := by
    rw [hV]
    exact isSelfAdjoint_regionV S
  rw [← hV]
  have h : hsCLM (regionLow s t S α) * shell V s = shell V s := Rqc.clm_ext_of_eigenvectors hVs fun c v hv => by
    rw [mul_apply_eq_comp, shell_apply_of_eigenvector hVs hv, map_smul]
    split_ifs with h1
    · obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
      have h2 : c < s + 1 := by
        have h3 := Nat.lt_floor_add_one c
        rwa [h1] at h3
      rw [hV] at hv
      rw [Rqc.hsCLM_vecE, regionLow_eq_self_of_eigenvector hq hv h2]
    · rw [Complex.ofReal_zero, zero_smul, zero_smul]
  exact DFunLike.congr_fun h φ

end LowDegree

/-! ## One gate and a vector of any degree on the gate -/

section OneEdge

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {R : Finset (Fin n)} {x y : Fin n} {L : ℝ}

/-- The average of `‖(L + V_(R ∪ x))^(-1/1024) R(g) ψ‖²` over the unitaries on the edge, for an eigenvector `ψ` of
`V_(R ∪ {x, y})`. -/
theorem integral_norm_sq_gate_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1)
    (hR : Disjoint R ({x} ∪ {y})) (hxy : Disjoint ({x} : Finset (Fin n)) {y}) {ψ : OpSpace n q t α} {w : ℝ}
    (hψ : regionV q t α (R ∪ ({x} ∪ {y})) ψ = (w : ℂ) • ψ) :
    ∫ g, ‖shiftRpow L (regionV q t α (R ∪ {x})) (-(1 / 1024))
      (((refAction n q t α).R (embFstU (splitReg ({x} ∪ {y}) q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α) ψ)‖ ^ 2
        ∂haarι (↥({x} ∪ {y} : Finset (Fin n)) → Fin q) ≤ 10 * ((L + w) ^ (-(1 / 512) : ℝ) * ‖ψ‖ ^ 2) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  rcases eq_or_ne ψ 0 with hψ0 | hψ0
  · simp only [hψ0, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
      mul_zero, le_refl]
  have hw := eigenvalue_regionV_nonneg hψ0 hψ
  obtain ⟨B, hB⟩ : ∃ B, B = shiftRpow L (regionV q t α (R ∪ {x})) (-(1 / 1024)) := ⟨_, rfl⟩
  have hBsa : IsSelfAdjoint B := by
    rw [hB]
    exact Rqc.isSelfAdjoint_shiftRpow _ _
  have e2 : shiftRpow L (regionV q t α (R ∪ {x})) (-(1 / 512)) = B * B := by
    rw [hB, ← Rqc.shiftRpow_add hL0 (regionV_nonneg _)]
    norm_num
  have h0 := integral_gate_shiftRpow_le (refAction n q t α) hq hb hR hxy
  have h1 : ∫ g, ((refAction n q t α).R (embFstU (splitReg ({x} ∪ {y}) q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α) *
      shiftRpow L (regionV q t α (R ∪ {x})) (-(1 / 512)) * star ((refAction n q t α).R
        (embFstU (splitReg ({x} ∪ {y}) q) g) : OpSpace n q t α →L[ℂ] OpSpace n q t α)
          ∂haarι (↥({x} ∪ {y} : Finset (Fin n)) → Fin q) ≤
      (1 / 10 : ℝ) ^ (-(1 / 512) : ℝ) • shiftRpow L (regionV q t α (R ∪ ({x} ∪ {y}))) (-(1 / 512)) :=
    (Rqc.integral_reindexUG (twoSites hxy q).symm _).symm.trans_le h0
  rw [e2] at h1
  have h2 := integral_norm_sq_rotate_le ((refAction n q t α).R.comp (embFstU (splitReg ({x} ∪ {y}) q)))
    (continuous_R_region ({x} ∪ {y})) hBsa h1 ψ
  rw [← hB]
  refine h2.trans ?_
  rw [Rqc.real_smul_clm_eq, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul,
    Rqc.shiftRpow_apply_of_eigenvector hL0 (regionV_nonneg _) hψ, inner_smul_right, inner_self_eq_ofReal_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right tenth_rpow_le
    (mul_nonneg (Real.rpow_nonneg (by linarith only [hL0, hw]) _) (sq_nonneg _))

/-- **The inequality for powers**: `(L + V_(R ∪ x))^(-1/512) ≤ 20 (L + V_(R ∪ {x, y}))^(-1/512) (1 + V_{x,y})^b` with
`b = 2 q⁴ + 2`. -/
theorem shiftRpow_edge_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1)
    (hR : Disjoint R ({x} ∪ {y})) (hxy : Disjoint ({x} : Finset (Fin n)) {y}) :
    shiftRpow L (regionV q t α (R ∪ {x})) (-(1 / 512)) ≤
      (20 : ℝ) • (shiftRpow L (regionV q t α (R ∪ ({x} ∪ {y}))) (-(1 / 512)) *
        shiftRpow 1 (regionV q t α ({x} ∪ {y})) ((2 * (q ^ 2) ^ 2 + 2 : ℕ) : ℝ)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hcard : ({x} ∪ {y} : Finset (Fin n)).card = 2 := by
    rw [Finset.card_union_of_disjoint hxy, Finset.card_singleton, Finset.card_singleton]
  have cUW : Commute (regionV q t α (R ∪ ({x} ∪ {y}))) (regionV q t α (R ∪ {x})) :=
    commute_regionV (Or.inr (Or.inl (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)))
  have cEW : Commute (regionV q t α (R ∪ ({x} ∪ {y}))) (regionV q t α ({x} ∪ {y})) :=
    commute_regionV (Or.inr (Or.inl Finset.subset_union_right))
  refine shiftRpow_le_of_shells hL0 (regionV_nonneg _) (regionV_nonneg _) (regionV_nonneg _) cUW cEW ((q ^ 2) ^ 2)
    fun w φ hw s => ?_
  have h3 := norm_sq_apply_le_of_regionLow (regionLow_shell (t := t) (α := α) hq ({x} ∪ {y}) s φ)
    (shiftRpow L (regionV q t α (R ∪ {x})) (-(1 / 1024)))
  rw [hcard] at h3
  have h4 : regionV q t α (R ∪ ({x} ∪ {y})) (shell (regionV q t α ({x} ∪ {y})) s φ) =
      (w : ℂ) • shell (regionV q t α ({x} ∪ {y})) s φ :=
    Rqc.apply_eigenvector_of_commute (cEW.symm.cfc_real _) hw
  have h5 := integral_norm_sq_gate_le hq hL hb hR hxy h4
  refine (h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))).trans_eq ?_
  generalize ‖shell (regionV q t α ({x} ∪ {y})) s φ‖ = z
  ring

end OneEdge

/-! ## The logarithm -/

section Log

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {U A : Finset (Fin n)} {x y : Fin n} {L : ℝ}

variable (q t α) in
/-- `ln(L + V_S)` for the normalized Casimir operator `V_S` of the region `S`. -/
def regionLog (L : ℝ) (S : Finset (Fin n)) : OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  shiftLog L (regionV q t α S)

theorem isSelfAdjoint_regionLog (L : ℝ) (S : Finset (Fin n)) : IsSelfAdjoint (regionLog q t α L S) :=
  isSelfAdjoint_shiftLog _ _

theorem regionLog_apply_of_eigenvector {S : Finset (Fin n)} {ψ : OpSpace n q t α} {c : ℝ}
    (h : regionV q t α S ψ = (c : ℂ) • ψ) (L : ℝ) : regionLog q t α L S ψ = ((Real.log (L + c) : ℝ) : ℂ) • ψ :=
  shiftLog_apply_of_eigenvector (isSelfAdjoint_regionV S) h _

/-- **Lemma 1 with given constants**: the logarithm of the Casimir operator is subadditive along an edge. -/
theorem regionLog_insert_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hx : x ∈ U)
    (hy : y ∉ U) :
    regionLog q t α L (insert y U) ≤ regionLog q t α L U + (1024 * ((q : ℝ) ^ 4 + 1)) • regionLog q t α 1 {x, y} +
      (512 * Real.log 20) • (1 : OpSpace n q t α →L[ℂ] OpSpace n q t α) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hxy : Disjoint ({x} : Finset (Fin n)) {y} := Finset.disjoint_singleton.2 fun h => hy (h ▸ hx)
  have hR : Disjoint (U.erase x) ({x} ∪ {y}) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right, Finset.disjoint_singleton_right]
    exact ⟨Finset.notMem_erase x U, fun h => hy (Finset.mem_of_mem_erase h)⟩
  have e1 : U.erase x ∪ {x} = U := by rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hx]
  have e2 : U.erase x ∪ ({x} ∪ {y}) = insert y U := by
    rw [← Finset.union_assoc, e1, Finset.union_comm, ← Finset.insert_eq]
  have e3 : ({x, y} : Finset (Fin n)) = {x} ∪ {y} := Finset.insert_eq x {y}
  have h1 := shiftRpow_edge_le (t := t) (α := α) hq hL hb hR hxy
  rw [e1, e2, ← e3] at h1
  have hsub : ({x, y} : Finset (Fin n)) ⊆ insert y U := by
    rw [e3, ← e2]
    exact Finset.subset_union_right
  have hb' : 512 * ((2 * (q ^ 2) ^ 2 + 2 : ℕ) : ℝ) = 1024 * ((q : ℝ) ^ 4 + 1) := by
    push_cast
    ring
  have h2 := shiftLog_le_of_shiftRpow_le hL0 (regionV_nonneg U) (regionV_nonneg (insert y U)) (regionV_nonneg {x, y})
    (commute_regionV (Or.inr (Or.inl hsub))) h1
  rwa [hb'] at h2

/-- **An averaged block**: for a vector `Y` that is invariant under the unitaries on a block `A` that meets `U`, the
mean of the logarithm grows by at most a constant when `A` is added to `U`. -/
theorem mean_regionLog_block_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1)
    (hAU : (A ∩ U).Nonempty)
    {Y : OpSpace n q t α} (hY : hsCLM (regionCE t 0 α A) Y = Y) :
    (⟪Y, regionLog q t α L (U ∪ A) Y⟫_ℂ).re ≤
      (⟪Y, regionLog q t α L U Y⟫_ℂ).re + 4096 * (9 + 86 * (q : ℝ) ^ 6) * ‖Y‖ ^ 2 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨K, hK⟩ : ∃ K, K = 9 + 86 * (q : ℝ) ^ 6 := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨E, hE⟩ : ∃ E : OpSpace n q t α →L[ℂ] OpSpace n q t α, E = hsCLM (regionCE t 0 α A) := ⟨_, rfl⟩
  rw [← hE] at hY
  have hEp : IsStarProjection E := by
    rw [hE]
    exact isStarProjection_regionCE _
  have hsym : ∀ u w : OpSpace n q t α, ⟪u, E w⟫_ℂ = ⟪E u, w⟫_ℂ := fun u w => (hEp.isSelfAdjoint.isSymmetric u w).symm
  have hpow := averaged_block_le (t := t) (α := α) hq hL hb hAU
  rw [← hK, ← hE] at hpow
  have cEW : Commute E (regionV q t α (U ∪ A)) := by
    rw [hE]
    exact (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm
  have cUW : Commute (regionV q t α U) (regionV q t α (U ∪ A)) := commute_regionV (Or.inl Finset.subset_union_left)
  have cLU : Commute (regionLog q t α L U) (regionV q t α (U ∪ A)) := cUW.cfc_real _
  have cLW : Commute (regionLog q t α L (U ∪ A)) (regionV q t α (U ∪ A)) := (Commute.refl _).cfc_real _
  have hconj : ∀ {T : OpSpace n q t α →L[ℂ] OpSpace n q t α}, IsSelfAdjoint T → IsSelfAdjoint (E * T * E) :=
    fun {T} hT => by
    have h := hT.conjugate E
    rwa [hEp.isSelfAdjoint.star_eq] at h
  have key : E * regionLog q t α L (U ∪ A) * E ≤ E * regionLog q t α L U * E + (4096 * K) • E := by
    refine Rqc.le_of_joint_eigenvectors (V := regionV q t α (U ∪ A)) (W := regionV q t α (U ∪ A))
      (hconj (isSelfAdjoint_regionLog _ _)) ((hconj (isSelfAdjoint_regionLog _ _)).add
        (Rqc.isSelfAdjoint_real_smul _ hEp.isSelfAdjoint)) (isSelfAdjoint_regionV _) (isSelfAdjoint_regionV _)
      (Commute.refl _) ((cEW.mul_left cLW).mul_left cEW) ((cEW.mul_left cLW).mul_left cEW) ?_ ?_ fun v _ ψ hψ hv _ => ?_
    · rw [Rqc.real_smul_clm_eq]
      exact ((cEW.mul_left cLU).mul_left cEW).add_left (cEW.smul_left _)
    · rw [Rqc.real_smul_clm_eq]
      exact ((cEW.mul_left cLU).mul_left cEW).add_left (cEW.smul_left _)
    have hv0 := eigenvalue_regionV_nonneg hψ hv
    have hLv : 0 < L + v := by linarith only [hL0, hv0]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = E ψ := ⟨_, rfl⟩
    have hEZ : E Z = Z := by rw [hZ, ← mul_apply_eq_comp, hEp.isIdempotentElem.eq]
    have hvZ : regionV q t α (U ∪ A) Z = (v : ℂ) • Z := by
      rw [hZ]
      exact Rqc.apply_eigenvector_of_commute cEW hv
    have hZZ : ⟪Z, Z⟫_ℂ = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have e1 : ∀ T : OpSpace n q t α →L[ℂ] OpSpace n q t α, ⟪ψ, (E * T * E) ψ⟫_ℂ = ⟪Z, T Z⟫_ℂ := fun T => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hsym, ← hZ]
    have e2 : ⟪ψ, Z⟫_ℂ = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by rw [← hZZ, ← hEZ, hsym, ← hZ, hEZ]
    have e3 : (⟪ψ, ((4096 * K) • E) ψ⟫_ℂ).re = 4096 * K * ‖Z‖ ^ 2 := by
      rw [Rqc.real_smul_clm_eq, _root_.smul_apply, inner_smul_right, ← hZ, e2, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [_root_.add_apply, inner_add_right, Complex.add_re, e1, e1, e3, regionLog_apply_of_eigenvector hvZ,
      inner_smul_right,
      hZZ, ← Complex.ofReal_mul, Complex.ofReal_re]
    -- the distribution of the Casimir operator of `U` in `Z`
    obtain ⟨N, p, l, hp, hl, hsum, hf, -⟩ := exists_spectral_weights (regionV_nonneg (q := q) (t := t) (α := α) U) Z
    have h1 : (⟪Z, regionLog q t α L U Z⟫_ℂ).re = ∑ i, p i * Real.log (L + l i) := hf _
    have h2 : (⟪Z, shiftRpow L (regionV q t α U) (-(1 / 1024)) Z⟫_ℂ).re =
      ∑ i, p i * (L + l i) ^ (-(1 / 1024) : ℝ) := hf _
    have h3 : ∑ i, p i * (L + l i) ^ (-(1 / 1024) : ℝ) ≤
        Real.exp (4 * K) * ((L + v) ^ (-(1 / 1024) : ℝ) * ‖Z‖ ^ 2) := by
      have h4 := Rqc.re_inner_le_of_le hpow Z
      have e4 : ∀ T : OpSpace n q t α →L[ℂ] OpSpace n q t α, ⟪Z, (E * T * E) Z⟫_ℂ = ⟪Z, T Z⟫_ℂ := fun T => by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hsym, hEZ]
      rw [Rqc.real_smul_clm_eq, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul, e4, e4, h2,
        Rqc.shiftRpow_apply_of_eigenvector hL0 (regionV_nonneg _) hvZ, inner_smul_right, hZZ, ← Complex.ofReal_mul,
        Complex.ofReal_re] at h4
      exact h4
    obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (4 * K) * (L + v) ^ (-(1 / 1024) : ℝ) := ⟨_, rfl⟩
    have hr0 : 0 < (L + v) ^ (-(1 / 1024) : ℝ) := Real.rpow_pos_of_pos hLv _
    have ha0 : 0 < a := by
      rw [ha]
      exact mul_pos (Real.exp_pos _) hr0
    have hla : Real.log a = 4 * K + -(1 / 1024) * Real.log (L + v) := by
      rw [ha, Real.log_mul (Real.exp_pos _).ne' hr0.ne', Real.log_exp, Real.log_rpow hLv]
    -- `ln u ≤ u - 1`
    have h4 : ∀ i, p i * (-(1 / 1024) * Real.log (L + l i) - Real.log a) ≤
        p i * (L + l i) ^ (-(1 / 1024) : ℝ) * a⁻¹ - p i := fun i => by
      have hLl : 0 < L + l i := by linarith only [hL0, hl i]
      have h5 : 0 < (L + l i) ^ (-(1 / 1024) : ℝ) := Real.rpow_pos_of_pos hLl _
      have h6 := Real.log_le_sub_one_of_pos (div_pos h5 ha0)
      rw [Real.log_div h5.ne' ha0.ne', Real.log_rpow hLl] at h6
      refine (mul_le_mul_of_nonneg_left h6 (hp i)).trans_eq ?_
      rw [mul_sub, mul_one, ← mul_div_assoc, ← div_eq_mul_inv]
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
    have h6 : ∑ i, p i * (-(1 / 1024) * Real.log (L + l i) - Real.log a) =
        -(1 / 1024) * (∑ i, p i * Real.log (L + l i)) - Real.log a * ‖Z‖ ^ 2 := by
      rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h7 : ∑ i, (p i * (L + l i) ^ (-(1 / 1024) : ℝ) * a⁻¹ - p i) ≤ 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, sub_nonpos, ← div_eq_mul_inv, div_le_iff₀ ha0]
      refine h3.trans_eq ?_
      rw [ha]
      ring
    rw [h6, hla] at h5
    rw [h1]
    linarith only [h5, h7]
  have h1 := Rqc.re_inner_le_of_le key Y
  have e1 : ∀ T : OpSpace n q t α →L[ℂ] OpSpace n q t α, ⟪Y, (E * T * E) Y⟫_ℂ = ⟪Y, T Y⟫_ℂ := fun T => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hsym, hY]
  have e2 : (⟪Y, ((4096 * K) • E) Y⟫_ℂ).re = 4096 * K * ‖Y‖ ^ 2 := by
    rw [Rqc.real_smul_clm_eq, _root_.smul_apply, inner_smul_right, hY, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  rwa [_root_.add_apply, inner_add_right, Complex.add_re, e1, e1, e2] at h1

/-- The term of the edge vanishes on a vector that is invariant under the unitaries on the edge. -/
theorem regionLog_one_apply_eq_zero {S : Finset (Fin n)} {Y : OpSpace n q t α} (hY : hsCLM (regionCE t 0 α S) Y = Y) :
    regionLog q t α 1 S Y = 0 := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective Y
  rw [Rqc.hsCLM_vecE] at hY
  have h1 : regionV q t α S (vecE X) = ((0 : ℝ) : ℂ) • vecE X := by
    rw [regionV_vecE_eq_zero (vecE.injective hY), Complex.ofReal_zero, zero_smul]
  rw [regionLog_apply_of_eigenvector h1, add_zero, Real.log_one, Complex.ofReal_zero, zero_smul]

end Log

/-- The factor of the term of the edge in `regionLog_insert_le`. -/
def edgeConst (q : ℕ) : ℝ := 1024 * ((q : ℝ) ^ 4 + 1)

theorem edgeConst_nonneg (q : ℕ) : 0 ≤ edgeConst q := by
  unfold edgeConst
  positivity

/-- The additive constant in `mean_regionLog_le`. -/
def logConst (q : ℕ) : ℝ := 512 * Real.log 20 + 4096 * (9 + 86 * (q : ℝ) ^ 6)

theorem logConst_nonneg (q : ℕ) : 0 ≤ logConst q := by
  have h1 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  unfold logConst
  positivity

section Mean

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {U A : Finset (Fin n)} {x y : Fin n} {L : ℝ}

/-- **Mean values of the logarithm**, one more site `y`, joined to `U` by the edge `{x, y}`. The vector `Y` need not be
normalized. -/
theorem mean_regionLog_insert_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hx : x ∈ U)
    (hy : y ∉ U) (Y : OpSpace n q t α) : (⟪Y, regionLog q t α L (insert y U) Y⟫_ℂ).re ≤
      (⟪Y, regionLog q t α L U Y⟫_ℂ).re + edgeConst q * (⟪Y, regionLog q t α 1 {x, y} Y⟫_ℂ).re +
        logConst q * ‖Y‖ ^ 2 := by
  have h3 := Rqc.re_inner_le_of_le (regionLog_insert_le (t := t) (α := α) (by omega) hL hb hx hy) Y
  have h4 : (⟪Y, Y⟫_ℂ).re = ‖Y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [Rqc.real_smul_clm_eq, Rqc.real_smul_clm_eq, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, one_apply_eq_self, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h4] at h3
  have h5 : 0 ≤ 4096 * (9 + 86 * (q : ℝ) ^ 6) * ‖Y‖ ^ 2 := by positivity
  unfold edgeConst logConst
  linarith only [h3, h5]

/-- **Mean values of the logarithm** in a vector `Y`, which need not be normalized.
(a) One more site `y`, joined to `U` by the edge `{x, y}`; without the term of the edge if `Y` is invariant under the
unitaries on the edge.
(b) A block `A` of any size that meets `U`, if `Y` is invariant under the unitaries on `A`. -/
theorem mean_regionLog_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (Y : OpSpace n q t α) :
    (∀ {x y : Fin n}, x ∈ U → y ∉ U → (⟪Y, regionLog q t α L (insert y U) Y⟫_ℂ).re ≤
      (⟪Y, regionLog q t α L U Y⟫_ℂ).re + edgeConst q * (⟪Y, regionLog q t α 1 {x, y} Y⟫_ℂ).re +
        logConst q * ‖Y‖ ^ 2) ∧
    (∀ {x y : Fin n}, x ∈ U → y ∉ U → hsCLM (regionCE t 0 α {x, y}) Y = Y →
      (⟪Y, regionLog q t α L (insert y U) Y⟫_ℂ).re ≤ (⟪Y, regionLog q t α L U Y⟫_ℂ).re + logConst q * ‖Y‖ ^ 2) ∧
    ∀ {A : Finset (Fin n)}, (A ∩ U).Nonempty → hsCLM (regionCE t 0 α A) Y = Y →
      (⟪Y, regionLog q t α L (U ∪ A) Y⟫_ℂ).re ≤ (⟪Y, regionLog q t α L U Y⟫_ℂ).re + logConst q * ‖Y‖ ^ 2 := by
  refine ⟨fun hx hy => mean_regionLog_insert_le hq hL hb hx hy Y, fun {x y} hx hy hY => ?_, fun {A} hAU hY => ?_⟩
  · have h3 := mean_regionLog_insert_le hq hL hb hx hy Y
    rwa [regionLog_one_apply_eq_zero hY, inner_zero_right, Complex.zero_re, mul_zero, add_zero] at h3
  · have h3 := mean_regionLog_block_le hq hL hb hAU hY
    have h4 : 0 ≤ 512 * Real.log 20 * ‖Y‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (sq_nonneg _)
    unfold logConst
    linarith only [h3, h4]

end Mean

/-- `mean_regionLog_le` for the shift `gateL q`. -/
theorem exists_mean_regionLog_le {q : ℕ} (hq : 2 ≤ q) : ∃ L a₀ C₀ : ℝ, 1 ≤ L ∧ 0 ≤ a₀ ∧ 0 ≤ C₀ ∧ ∀ {n t : ℕ} (α : Type)
    [Fintype α] [DecidableEq α] {U : Finset (Fin n)} (Y : OpSpace n q t α),
      (∀ {x y : Fin n}, x ∈ U → y ∉ U → (⟪Y, regionLog q t α L (insert y U) Y⟫_ℂ).re ≤
        (⟪Y, regionLog q t α L U Y⟫_ℂ).re + a₀ * (⟪Y, regionLog q t α 1 {x, y} Y⟫_ℂ).re + C₀ * ‖Y‖ ^ 2) ∧
      (∀ {x y : Fin n}, x ∈ U → y ∉ U → hsCLM (regionCE t 0 α {x, y}) Y = Y →
        (⟪Y, regionLog q t α L (insert y U) Y⟫_ℂ).re ≤ (⟪Y, regionLog q t α L U Y⟫_ℂ).re + C₀ * ‖Y‖ ^ 2) ∧
      ∀ {A : Finset (Fin n)}, (A ∩ U).Nonempty → hsCLM (regionCE t 0 α A) Y = Y →
        (⟪Y, regionLog q t α L (U ∪ A) Y⟫_ℂ).re ≤ (⟪Y, regionLog q t α L U Y⟫_ℂ).re + C₀ * ‖Y‖ ^ 2 :=
  ⟨gateL q, edgeConst q, logConst q, one_le_gateL (by omega), edgeConst_nonneg q, logConst_nonneg q,
    fun {_ _} _ _ _ {_} Y => mean_regionLog_le hq (one_le_gateL (by omega)) (gateAverageBound_gateL hq) Y⟩

end StrongKDesign

end
