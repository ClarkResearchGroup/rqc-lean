import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Matrix.Basic
import Mathlib.Analysis.Convex.Function

/-!
# The negative trace `tr₋`

For a Hermitian matrix `X`, `tr₋ X` is the sum of the absolute values of the negative eigenvalues of `X`,
equivalently `(‖X‖₁ − tr X)/2`. These are the inputs of Frenkel's integral formula for the relative entropy
(arXiv 2208.12194, section 2 and Lemma 8). All statements are for `Matrix ι ι ℂ`, `ι` any finite index type.

* **Definition.** `negTrace X` is the least value of `re tr N` over all certificates `N ⪰ 0` with `X + N ⪰ 0`
  (`negTrace_le`). For a matrix that is not Hermitian there is no certificate and `negTrace X = 0`.
* **Spectral form.** `matNegPart hX = V diag(max(−λᵢ, 0)) Vᴴ`, `matPosPart hX = V diag(max(λᵢ, 0)) Vᴴ`
  (`posSemidef_matNegPart`, `posSemidef_matPosPart`, `matPosPart_sub_matNegPart : X = X₊ − X₋`), and
  `negTrace_eq_re_trace_matNegPart`, `negTrace_eq_sum : tr₋ X = Σᵢ max(−λᵢ, 0)`,
  `negTrace_eq_half : tr₋ X = (Σᵢ |λᵢ| − re tr X)/2`, `negTrace_neg_eq_sum : tr₋(−X) = Σᵢ max(λᵢ, 0)`,
  `negTrace_neg_sub_negTrace : tr₋(−X) − tr₋ X = re tr X`.
* **Variational form.** `neg_re_trace_mul_le_negTrace : −re tr(P X) ≤ tr₋ X` for `0 ⪯ P ⪯ 1`, with equality
  for the spectral projection `negSpecProj hX` onto the negative eigenspace (`negTrace_eq_neg_re_trace_negSpecProj`).
* **Basic properties.** `negTrace_nonneg`, `negTrace_of_posSemidef`, `negTrace_eq_zero_iff`, antitonicity
  `negTrace_le_of_le` (`X ⪯ Y ⇒ tr₋ Y ≤ tr₋ X`), subadditivity `negTrace_add_le`, positive homogeneity
  `negTrace_smul`.
* **Convexity.** `convexOn_negTrace : ConvexOn ℝ {X | X.IsHermitian} negTrace` (`convex_isHermitian`).
* **Monotonicity under positive maps** (Frenkel, Lemma 8(a)). `negTrace_map_le : tr₋(Φ X) ≤ tr₋ X` for a positive,
  trace-nonincreasing linear map `Φ` (complete positivity is not needed), and `negTrace_map_le_of_tp` for
  trace-preserving `Φ`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Definition and certificate bound -/

/-- The **negative trace** `tr₋ X`: the least `re tr N` over certificates `N ⪰ 0` with `X + N ⪰ 0`. For Hermitian
`X` it is the sum of the absolute values of the negative eigenvalues (`negTrace_eq_sum`); for a matrix that is not
Hermitian the set of certificates is empty and the value is `0`. -/
def negTrace (X : Mat) : ℝ :=
  sInf {t : ℝ | ∃ N : Mat, N.PosSemidef ∧ (X + N).PosSemidef ∧ N.trace.re = t}

omit [DecidableEq ι] in
theorem bddBelow_negTrace_set (X : Mat) :
    BddBelow {t : ℝ | ∃ N : Mat, N.PosSemidef ∧ (X + N).PosSemidef ∧ N.trace.re = t} := by
  refine ⟨0, ?_⟩
  rintro t ⟨N, hN, -, rfl⟩
  exact (Complex.nonneg_iff.mp hN.trace_nonneg).1

omit [DecidableEq ι] in
/-- `tr₋ X ≥ 0` -/
theorem negTrace_nonneg (X : Mat) : 0 ≤ negTrace X := by
  refine Real.sInf_nonneg ?_
  rintro t ⟨N, hN, -, rfl⟩
  exact (Complex.nonneg_iff.mp hN.trace_nonneg).1

omit [DecidableEq ι] in
/-- **Certificate bound**: `tr₋ X ≤ re tr N` whenever `N ⪰ 0` and `X + N ⪰ 0`. -/
theorem negTrace_le {X N : Mat} (hN : N.PosSemidef) (hXN : (X + N).PosSemidef) :
    negTrace X ≤ N.trace.re :=
  csInf_le (bddBelow_negTrace_set X) ⟨N, hN, hXN, rfl⟩

omit [DecidableEq ι] in
/-- `tr₋ X = 0` for `X ⪰ 0` -/
theorem negTrace_of_posSemidef {X : Mat} (hX : X.PosSemidef) : negTrace X = 0 := by
  refine le_antisymm ?_ (negTrace_nonneg X)
  have h := negTrace_le (X := X) PosSemidef.zero (by simpa using hX)
  simpa using h

omit [DecidableEq ι] in
@[simp] theorem negTrace_zero : negTrace (0 : Mat) = 0 := negTrace_of_posSemidef PosSemidef.zero

/-- **Variational lower bound**: `−re tr(P X) ≤ re tr N` for `0 ⪯ P ⪯ 1` and every certificate `N` of `X`. -/
theorem neg_re_trace_mul_le_of_cert {X N P : Mat} (hN : N.PosSemidef) (hXN : (X + N).PosSemidef)
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) : -(P * X).trace.re ≤ N.trace.re := by
  have h1 := re_trace_mul_nonneg hP hXN
  have h2 := re_trace_mul_nonneg hP1 hN
  rw [Matrix.mul_add, trace_add, Complex.add_re] at h1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h2
  linarith

/-! ## Spectral form -/

/-- `U diag(x) Uᴴ ⪰ 0` for `x ≥ 0` -/
theorem posSemidef_conjDiag (U : Mat) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : (conjDiag U x).PosSemidef := by
  unfold conjDiag
  refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  exact posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hx i)

/-- `U diag(x) Uᴴ − U diag(y) Uᴴ = U diag(x − y) Uᴴ` -/
theorem conjDiag_sub (U : Mat) (x y : ι → ℝ) :
    conjDiag U x - conjDiag U y = conjDiag U (fun i => x i - y i) := by
  unfold conjDiag
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 3; funext i; push_cast; rfl

/-- the negative part `X₋ = V diag(max(−λᵢ, 0)) Vᴴ` of a Hermitian matrix -/
def matNegPart {X : Mat} (hX : X.IsHermitian) : Mat :=
  conjDiag (hX.eigenvectorUnitary : Mat) (fun i => max (-hX.eigenvalues i) 0)

/-- the positive part `X₊ = V diag(max(λᵢ, 0)) Vᴴ` of a Hermitian matrix -/
def matPosPart {X : Mat} (hX : X.IsHermitian) : Mat :=
  conjDiag (hX.eigenvectorUnitary : Mat) (fun i => max (hX.eigenvalues i) 0)

/-- the spectral projection `V diag(1[λᵢ < 0]) Vᴴ` onto the negative eigenspace -/
def negSpecProj {X : Mat} (hX : X.IsHermitian) : Mat :=
  conjDiag (hX.eigenvectorUnitary : Mat) (fun i => if hX.eigenvalues i < 0 then 1 else 0)

theorem posSemidef_matNegPart {X : Mat} (hX : X.IsHermitian) : (matNegPart hX).PosSemidef :=
  posSemidef_conjDiag _ fun _ => le_max_right _ _

theorem posSemidef_matPosPart {X : Mat} (hX : X.IsHermitian) : (matPosPart hX).PosSemidef :=
  posSemidef_conjDiag _ fun _ => le_max_right _ _

/-- `X = X₊ − X₋` -/
theorem matPosPart_sub_matNegPart {X : Mat} (hX : X.IsHermitian) : matPosPart hX - matNegPart hX = X := by
  unfold matPosPart matNegPart
  rw [conjDiag_sub]
  have e : (fun i => max (hX.eigenvalues i) 0 - max (-hX.eigenvalues i) 0) = hX.eigenvalues := by
    funext i
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [e]
  exact (spec_eq hX).symm

/-- `X + X₋ = X₊` -/
theorem add_matNegPart {X : Mat} (hX : X.IsHermitian) : X + matNegPart hX = matPosPart hX :=
  (sub_eq_iff_eq_add.mp (matPosPart_sub_matNegPart hX)).symm

/-- `−X + X₊ = X₋` -/
theorem neg_add_matPosPart {X : Mat} (hX : X.IsHermitian) : -X + matPosPart hX = matNegPart hX := by
  calc -X + matPosPart hX = -(matPosPart hX - matNegPart hX) + matPosPart hX := by
        rw [matPosPart_sub_matNegPart hX]
    _ = matNegPart hX := by abel

theorem re_trace_matNegPart {X : Mat} (hX : X.IsHermitian) :
    (matNegPart hX).trace.re = ∑ i, max (-hX.eigenvalues i) 0 := by
  unfold matNegPart
  rw [trace_conjDiag hX.eigenvectorUnitary.2, Complex.ofReal_re]

theorem re_trace_matPosPart {X : Mat} (hX : X.IsHermitian) :
    (matPosPart hX).trace.re = ∑ i, max (hX.eigenvalues i) 0 := by
  unfold matPosPart
  rw [trace_conjDiag hX.eigenvectorUnitary.2, Complex.ofReal_re]

theorem posSemidef_negSpecProj {X : Mat} (hX : X.IsHermitian) : (negSpecProj hX).PosSemidef :=
  posSemidef_conjDiag _ fun i => by split_ifs <;> norm_num

theorem posSemidef_one_sub_negSpecProj {X : Mat} (hX : X.IsHermitian) : (1 - negSpecProj hX).PosSemidef := by
  unfold negSpecProj
  rw [← conjDiag_one hX.eigenvectorUnitary.2, conjDiag_sub]
  exact posSemidef_conjDiag _ fun i => by split_ifs <;> norm_num

/-- `re tr X = Σᵢ λᵢ` -/
theorem re_trace_eq_sum_eigenvalues {X : Mat} (hX : X.IsHermitian) : X.trace.re = ∑ i, hX.eigenvalues i := by
  have h := trace_mul_conjDiag hX.eigenvectorUnitary.2 (lam := hX.eigenvalues) (c := fun _ => 1) (spec_eq hX)
  rw [conjDiag_one hX.eigenvectorUnitary.2, Matrix.mul_one] at h
  rw [h, Complex.ofReal_re]
  simp only [mul_one]

/-- `re tr(P₋ X) = −Σᵢ max(−λᵢ, 0)` -/
theorem re_trace_negSpecProj_mul {X : Mat} (hX : X.IsHermitian) :
    (negSpecProj hX * X).trace.re = -∑ i, max (-hX.eigenvalues i) 0 := by
  unfold negSpecProj
  rw [trace_mul_comm, trace_mul_conjDiag hX.eigenvectorUnitary.2 (lam := hX.eigenvalues) (spec_eq hX),
    Complex.ofReal_re,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith [not_lt.mp h])]; ring

/-- `re tr((1 − P₋) X) = Σᵢ max(λᵢ, 0)` -/
theorem re_trace_one_sub_negSpecProj_mul {X : Mat} (hX : X.IsHermitian) :
    ((1 - negSpecProj hX) * X).trace.re = ∑ i, max (hX.eigenvalues i) 0 := by
  unfold negSpecProj
  rw [← conjDiag_one hX.eigenvectorUnitary.2, conjDiag_sub, trace_mul_comm,
    trace_mul_conjDiag hX.eigenvectorUnitary.2 (lam := hX.eigenvalues) (spec_eq hX), Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith [not_lt.mp h])]; ring

/-- **Spectral form**: `tr₋ X = re tr X₋` -/
theorem negTrace_eq_re_trace_matNegPart {X : Mat} (hX : X.IsHermitian) :
    negTrace X = (matNegPart hX).trace.re := by
  refine le_antisymm (negTrace_le (posSemidef_matNegPart hX) ?_) ?_
  · rw [add_matNegPart]; exact posSemidef_matPosPart hX
  · refine le_csInf ⟨_, matNegPart hX, posSemidef_matNegPart hX, ?_, rfl⟩ ?_
    · rw [add_matNegPart]; exact posSemidef_matPosPart hX
    · rintro t ⟨N, hN, hXN, rfl⟩
      have h := neg_re_trace_mul_le_of_cert hN hXN (posSemidef_negSpecProj hX)
        (posSemidef_one_sub_negSpecProj hX)
      rw [re_trace_negSpecProj_mul, neg_neg, ← re_trace_matNegPart] at h
      exact h

/-- **Spectral form**: `tr₋ X = Σᵢ max(−λᵢ, 0)`, the sum of the absolute values of the negative eigenvalues -/
theorem negTrace_eq_sum {X : Mat} (hX : X.IsHermitian) :
    negTrace X = ∑ i, max (-hX.eigenvalues i) 0 := by
  rw [negTrace_eq_re_trace_matNegPart hX, re_trace_matNegPart]

/-- `tr₋ X = (‖X‖₁ − re tr X)/2`, with `‖X‖₁ = Σᵢ |λᵢ|` -/
theorem negTrace_eq_half {X : Mat} (hX : X.IsHermitian) :
    negTrace X = (∑ i, |hX.eigenvalues i| - X.trace.re) / 2 := by
  rw [negTrace_eq_sum hX, re_trace_eq_sum_eigenvalues hX, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total 0 (hX.eigenvalues i) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring

/-- **Variational form**: `−re tr(P X) ≤ tr₋ X` for `0 ⪯ P ⪯ 1` -/
theorem neg_re_trace_mul_le_negTrace {X P : Mat} (hX : X.IsHermitian) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) : -(P * X).trace.re ≤ negTrace X := by
  rw [negTrace_eq_re_trace_matNegPart hX]
  refine neg_re_trace_mul_le_of_cert (posSemidef_matNegPart hX) ?_ hP hP1
  rw [add_matNegPart]; exact posSemidef_matPosPart hX

/-- the maximum in the variational form is attained at the negative spectral projection -/
theorem negTrace_eq_neg_re_trace_negSpecProj {X : Mat} (hX : X.IsHermitian) :
    negTrace X = -(negSpecProj hX * X).trace.re := by
  rw [re_trace_negSpecProj_mul, neg_neg, negTrace_eq_sum hX]

/-- `tr₊ X = tr₋(−X) = Σᵢ max(λᵢ, 0) = re tr X₊` -/
theorem negTrace_neg_eq_sum {X : Mat} (hX : X.IsHermitian) :
    negTrace (-X) = ∑ i, max (hX.eigenvalues i) 0 := by
  refine le_antisymm ?_ ?_
  · rw [← re_trace_matPosPart hX]
    refine negTrace_le (posSemidef_matPosPart hX) ?_
    rw [neg_add_matPosPart]; exact posSemidef_matNegPart hX
  · have h := neg_re_trace_mul_le_negTrace hX.neg (posSemidef_one_sub_negSpecProj hX)
      (by rw [sub_sub_cancel]; exact posSemidef_negSpecProj hX)
    rw [Matrix.mul_neg, trace_neg, Complex.neg_re, neg_neg, re_trace_one_sub_negSpecProj_mul] at h
    exact h

/-- `tr₊ X − tr₋ X = re tr X` -/
theorem negTrace_neg_sub_negTrace {X : Mat} (hX : X.IsHermitian) :
    negTrace (-X) - negTrace X = X.trace.re := by
  rw [negTrace_neg_eq_sum hX, negTrace_eq_sum hX, ← Finset.sum_sub_distrib, re_trace_eq_sum_eigenvalues hX]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total 0 (hX.eigenvalues i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- `tr₋ X = 0` iff `X ⪰ 0` (for Hermitian `X`) -/
theorem negTrace_eq_zero_iff {X : Mat} (hX : X.IsHermitian) : negTrace X = 0 ↔ X.PosSemidef := by
  refine ⟨fun h => ?_, negTrace_of_posSemidef⟩
  rw [negTrace_eq_sum hX, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_right _ _)] at h
  refine hX.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
  have hi := h i (Finset.mem_univ i)
  have : -hX.eigenvalues i ≤ 0 := by rw [← hi]; exact le_max_left _ _
  show 0 ≤ hX.eigenvalues i
  linarith

/-! ## Order properties and convexity -/

/-- **Antitone**: `X ⪯ Y ⇒ tr₋ Y ≤ tr₋ X` -/
theorem negTrace_le_of_le {X Y : Mat} (hX : X.IsHermitian) (hXY : (Y - X).PosSemidef) :
    negTrace Y ≤ negTrace X := by
  rw [negTrace_eq_re_trace_matNegPart hX]
  refine negTrace_le (posSemidef_matNegPart hX) ?_
  have e : Y + matNegPart hX = (Y - X) + (X + matNegPart hX) := by abel
  rw [e, add_matNegPart]
  exact hXY.add (posSemidef_matPosPart hX)

/-- **Subadditivity**: `tr₋(X + Y) ≤ tr₋ X + tr₋ Y` -/
theorem negTrace_add_le {X Y : Mat} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    negTrace (X + Y) ≤ negTrace X + negTrace Y := by
  rw [negTrace_eq_re_trace_matNegPart hX, negTrace_eq_re_trace_matNegPart hY, ← Complex.add_re, ← trace_add]
  refine negTrace_le ((posSemidef_matNegPart hX).add (posSemidef_matNegPart hY)) ?_
  have e : X + Y + (matNegPart hX + matNegPart hY) = (X + matNegPart hX) + (Y + matNegPart hY) := by abel
  rw [e, add_matNegPart, add_matNegPart]
  exact (posSemidef_matPosPart hX).add (posSemidef_matPosPart hY)

/-- `tr₋(c X) ≤ c tr₋ X` for `c ≥ 0` -/
theorem negTrace_smul_le {X : Mat} (hX : X.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    negTrace (c • X) ≤ c * negTrace X := by
  rw [negTrace_eq_re_trace_matNegPart hX]
  have h := negTrace_le (X := c • X) ((posSemidef_matNegPart hX).smul hc) (by
    rw [← smul_add, add_matNegPart]; exact (posSemidef_matPosPart hX).smul hc)
  rwa [trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at h

/-- **Positive homogeneity**: `tr₋(c X) = c tr₋ X` for `c ≥ 0` -/
theorem negTrace_smul {X : Mat} (hX : X.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    negTrace (c • X) = c * negTrace X := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp
  refine le_antisymm (negTrace_smul_le hX hc) ?_
  have hcX : (c • X).IsHermitian := hX.smul (IsSelfAdjoint.all c)
  have h := negTrace_smul_le hcX (inv_nonneg.mpr hc)
  rw [smul_smul, inv_mul_cancel₀ hc'.ne', one_smul] at h
  have := mul_le_mul_of_nonneg_left h hc
  rwa [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul] at this

omit [Fintype ι] [DecidableEq ι] in
/-- the Hermitian matrices form a convex set -/
theorem convex_isHermitian : Convex ℝ {X : Mat | X.IsHermitian} := by
  intro X hX Y hY a b _ _ _
  exact (IsHermitian.smul hX (IsSelfAdjoint.all a)).add (IsHermitian.smul hY (IsSelfAdjoint.all b))

/-- **Convexity** of `tr₋` on Hermitian matrices (Frenkel, eq. (4)) -/
theorem convexOn_negTrace : ConvexOn ℝ {X : Mat | X.IsHermitian} negTrace := by
  refine ⟨convex_isHermitian, fun X hX Y hY a b ha hb _ => ?_⟩
  have hX' : X.IsHermitian := hX
  have hY' : Y.IsHermitian := hY
  simp only [smul_eq_mul]
  calc negTrace (a • X + b • Y) ≤ negTrace (a • X) + negTrace (b • Y) :=
        negTrace_add_le (hX'.smul (IsSelfAdjoint.all a)) (hY'.smul (IsSelfAdjoint.all b))
    _ ≤ a * negTrace X + b * negTrace Y := add_le_add (negTrace_smul_le hX' ha) (negTrace_smul_le hY' hb)

/-! ## Monotonicity under positive maps -/

/-- **Monotonicity** (Frenkel, Lemma 8(a)): `tr₋(Φ X) ≤ tr₋ X` for a positive, trace-nonincreasing linear map
`Φ` and Hermitian `X`. Complete positivity is not needed. -/
theorem negTrace_map_le {κ : Type*} [Fintype κ]
    (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ) (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef)
    (htr : ∀ X : Mat, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re) {X : Mat} (hX : X.IsHermitian) :
    negTrace (Φ X) ≤ negTrace X := by
  rw [negTrace_eq_re_trace_matNegPart hX]
  refine (negTrace_le (hpos _ (posSemidef_matNegPart hX)) ?_).trans (htr _ (posSemidef_matNegPart hX))
  rw [← map_add, add_matNegPart]
  exact hpos _ (posSemidef_matPosPart hX)

/-- **Monotonicity** for a positive trace-preserving linear map: `tr₋(Φ X) ≤ tr₋ X` -/
theorem negTrace_map_le_of_tp {κ : Type*} [Fintype κ]
    (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ) (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef)
    (htp : ∀ X : Mat, (Φ X).trace = X.trace) {X : Mat} (hX : X.IsHermitian) :
    negTrace (Φ X) ≤ negTrace X :=
  negTrace_map_le Φ hpos (fun X _ => by rw [htp]) hX

end Rqc
