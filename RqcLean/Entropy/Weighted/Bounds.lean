import RqcLean.Entropy.Tangent
import RqcLean.Entropy.Weighted.Hellinger
import RqcLean.Matrix.Functions.SquareRoot

/-!
# Bounds for weighted divergences under an order bound

For a weight `K²` with `K = Kᴴ` commuting with `y`, and positive definite `x, y`; `f = drelDens`.

## Main results

* `re_trace_mul_drelDens_le`:
  `re tr(K² f(x, y)) ≤ log s · re tr(K x K) + s⁻¹ re tr(K x² K y⁻¹) − re tr(K x K) + re tr(K K y)` for `s > 0`, from
  the double eigenbasis expansion and the scalar bound `relEntFn_le_log_add`;
* `re_trace_sandwich_le`: `re tr(K x² K y⁻¹) ≤ re tr(x y⁻¹ x)` for `K² ⪯ 1`;
* `re_trace_mul_inv_mul_le`: `re tr(x y⁻¹ x) ≤ c re tr x` for `x ⪯ c y`;
* `whell_eq`: `tr(W (√x − √y)²) = tr(W x) + tr(W y) − 2 re tr(W √x √y)` for `W` commuting with `√y`;
* `IsCondExp.map_mul_comm`: a matrix that commutes with all fixed points of a conditional expectation `E` can be moved
  cyclically under `E`.

On the way: `inv_eq_conjDiag` and `commute_inv_of_commute` for the inverse of a matrix.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

/-- `a log a − a log b − a + b ≤ a log s + s⁻¹ a² b⁻¹ − a + b` for `a, b, s > 0`. -/
theorem relEntFn_le_log_add {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    relEntFn a b ≤ a * Real.log s + s⁻¹ * (a * a * b⁻¹) - a + b := by
  have hl : Real.log (a / (b * s)) = Real.log a - Real.log b - Real.log s := by
    rw [Real.log_div ha.ne' (by positivity), Real.log_mul hb.ne' hs.ne']
    ring
  have h := Real.log_le_sub_one_of_pos (show 0 < a / (b * s) by positivity)
  rw [hl] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (a / (b * s) - 1) = s⁻¹ * (a * a * b⁻¹) - a := by
    have := hb.ne'
    have := hs.ne'
    field_simp
  rw [e] at h2
  unfold relEntFn
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The inverse of a positive definite matrix in its eigenbasis. -/
theorem inv_eq_conjDiag {y : Mat} (hy : y.PosDef) :
    y⁻¹ = (hy.isHermitian.eigenvectorUnitary : Mat) *
      diagonal (fun j => (((hy.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ)) *
        (hy.isHermitian.eigenvectorUnitary : Mat)ᴴ := by
  apply Matrix.inv_eq_right_inv
  have h := conjDiag_mul_conjDiag_real hy.isHermitian hy.isHermitian.eigenvalues
    (fun j => (hy.isHermitian.eigenvalues j)⁻¹)
  rw [← spec_eq hy.isHermitian] at h
  rw [h]
  have e : (fun i => ((hy.isHermitian.eigenvalues i * (hy.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) =
      fun _ => ((1 : ℝ) : ℂ) :=
    funext fun i => by rw [mul_inv_cancel₀ (hy.eigenvalues_pos i).ne']
  rw [e, ← one_eq_conjDiag_real]

theorem commute_inv_of_commute {K y : Mat} (hy : IsUnit y.det) (h : Commute K y) : Commute K y⁻¹ := by
  show K * y⁻¹ = y⁻¹ * K
  calc K * y⁻¹ = y⁻¹ * y * K * y⁻¹ := by rw [nonsing_inv_mul _ hy, Matrix.one_mul]
    _ = y⁻¹ * (y * K) * y⁻¹ := by simp only [Matrix.mul_assoc]
    _ = y⁻¹ * (K * y) * y⁻¹ := by rw [h.eq]
    _ = y⁻¹ * K * (y * y⁻¹) := by simp only [Matrix.mul_assoc]
    _ = y⁻¹ * K := by rw [mul_nonsing_inv _ hy, Matrix.mul_one]

/-- **Spectral bound for a weighted divergence.** For positive definite `x, y`, `K = Kᴴ` commuting with `y` and
`s > 0`: `re tr(K² f(x, y)) ≤ log s · re tr(K x K) + s⁻¹ re tr(K x² K y⁻¹) − re tr(K x K) + re tr(K K y)`. -/
theorem re_trace_mul_drelDens_le {K x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (hK : Kᴴ = K)
    (hKy : Commute K y) {s : ℝ} (hs : 0 < s) :
    (K * K * drelDens x y).trace.re ≤ Real.log s * (Kᴴ * x * K * 1).trace.re +
      s⁻¹ * (Kᴴ * (x * x) * K * y⁻¹).trace.re - (Kᴴ * x * K * 1).trace.re + (Kᴴ * 1 * K * y).trace.re := by
  have S1 : (Kᴴ * x * K * 1).trace.re = ∑ i, ∑ j, hx.isHermitian.eigenvalues i * 1 *
      Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j) := by
    conv_lhs => rw [spec_eq hx.isHermitian, one_eq_conjDiag_real hy.isHermitian]
    exact re_trace_sandwich_eq_sum hx.isHermitian hy.isHermitian K _ (fun _ => 1)
  have S2 : (Kᴴ * (x * x) * K * y⁻¹).trace.re = ∑ i, ∑ j,
      (hx.isHermitian.eigenvalues i * hx.isHermitian.eigenvalues i) * (hy.isHermitian.eigenvalues j)⁻¹ *
        Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j) := by
    conv_lhs => rw [spec_eq hx.isHermitian, conjDiag_mul_conjDiag_real hx.isHermitian
      hx.isHermitian.eigenvalues hx.isHermitian.eigenvalues, inv_eq_conjDiag hy]
    exact re_trace_sandwich_eq_sum hx.isHermitian hy.isHermitian K _ _
  have S3 : (Kᴴ * 1 * K * y).trace.re = ∑ i, ∑ j, 1 * hy.isHermitian.eigenvalues j *
      Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j) := by
    conv_lhs => rw [one_eq_conjDiag_real hx.isHermitian, spec_eq hy.isHermitian]
    exact re_trace_sandwich_eq_sum hx.isHermitian hy.isHermitian K (fun _ => 1) _
  have hR : Real.log s * (Kᴴ * x * K * 1).trace.re + s⁻¹ * (Kᴴ * (x * x) * K * y⁻¹).trace.re -
      (Kᴴ * x * K * 1).trace.re + (Kᴴ * 1 * K * y).trace.re =
        ∑ i, ∑ j, (hx.isHermitian.eigenvalues i * Real.log s +
          s⁻¹ * (hx.isHermitian.eigenvalues i * hx.isHermitian.eigenvalues i *
            (hy.isHermitian.eigenvalues j)⁻¹) - hx.isHermitian.eigenvalues i + hy.isHermitian.eigenvalues j) *
          Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j) := by
    rw [S1, S2, S3]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hR, re_trace_mul_drelDens_eq_sum hx.isHermitian hy.isHermitian hK hKy]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (relEntFn_le_log_add (hx.eigenvalues_pos i) (hy.eigenvalues_pos j) hs) (Complex.normSq_nonneg _)

/-- `re tr(x y⁻¹ x) ≤ c re tr x` for positive definite `x, y` with `x ⪯ c y`, `c > 0`. -/
theorem re_trace_mul_inv_mul_le {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : (c • y - x).PosSemidef) : (x * y⁻¹ * x).trace.re ≤ c * x.trace.re := by
  have hxu : IsUnit x.det := (Matrix.isUnit_iff_isUnit_det x).mp hx.isUnit
  have hyu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  have hinv := posSemidef_inv_sub_inv hx hle
  have hcy : (c • y)⁻¹ = c⁻¹ • y⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv _ hyu]
  rw [hcy] at hinv
  have h2 := hinv.conjTranspose_mul_mul_same x
  rw [hx.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hxu, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul] at h2
  have h3 := (Complex.nonneg_iff.mp h2.trace_nonneg).1
  rw [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h3
  have h4 : c⁻¹ * (x * y⁻¹ * x).trace.re ≤ x.trace.re := by linarith
  calc (x * y⁻¹ * x).trace.re = c * (c⁻¹ * (x * y⁻¹ * x).trace.re) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ c * x.trace.re := mul_le_mul_of_nonneg_left h4 hc.le

/-- `re tr(K x² K y⁻¹) ≤ re tr(x y⁻¹ x)` for Hermitian `x`, `K = Kᴴ` commuting with the positive definite `y`,
`K² ⪯ 1`. -/
theorem re_trace_sandwich_le {K x y : Mat} (hy : y.PosDef) (hK : Kᴴ = K) (hK1 : (1 - K * K).PosSemidef)
    (hKy : Commute K y) (hx : xᴴ = x) : (Kᴴ * (x * x) * K * y⁻¹).trace.re ≤ (x * y⁻¹ * x).trace.re := by
  have hyu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  have hyi : (y⁻¹).PosSemidef := hy.inv.posSemidef
  have hKyi : Commute K y⁻¹ := commute_inv_of_commute hyu hKy
  set S := msqrt y⁻¹ with hSdef
  have hS2 : S * S = y⁻¹ := msqrt_mul_msqrt_of_posSemidef hyi
  have hSh : Sᴴ = S := msqrt_conjTranspose _
  have hKS : Commute K S := commute_msqrt hKyi
  have hK2S : Commute (K * K) S := hKS.mul_left hKS
  have hSS : Commute K (S * S) := hKS.mul_right hKS
  have e : Sᴴ * (1 - K * K) * S = y⁻¹ - K * y⁻¹ * K := by
    rw [hSh, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← hS2]
    congr 1
    calc S * (K * K) * S = K * K * (S * S) := by
          rw [← hK2S.eq]
          simp only [Matrix.mul_assoc]
      _ = K * (S * S) * K := by
          rw [Matrix.mul_assoc K (S * S) K, ← hSS.eq]
          simp only [Matrix.mul_assoc]
  have hP : (y⁻¹ - K * y⁻¹ * K).PosSemidef := by
    rw [← e]
    exact hK1.conjTranspose_mul_mul_same S
  have h2 := hP.conjTranspose_mul_mul_same x
  rw [hx, Matrix.mul_sub, Matrix.sub_mul] at h2
  have h3 := (Complex.nonneg_iff.mp h2.trace_nonneg).1
  rw [trace_sub, Complex.sub_re] at h3
  have e2 : (Kᴴ * (x * x) * K * y⁻¹).trace = (x * (K * y⁻¹ * K) * x).trace := by
    rw [hK]
    calc (K * (x * x) * K * y⁻¹).trace = ((K * x) * (x * K * y⁻¹)).trace := by simp only [Matrix.mul_assoc]
      _ = ((x * K * y⁻¹) * (K * x)).trace := trace_mul_comm _ _
      _ = (x * (K * y⁻¹ * K) * x).trace := by simp only [Matrix.mul_assoc]
  rw [e2]
  linarith

/-- **(cyc)** If `a` commutes with every fixed point of the conditional expectation `E`, then
`E(a b) = E(b a)`. -/
theorem IsCondExp.map_mul_comm {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {a : Mat}
    (ha : ∀ Y : Mat, E Y = Y → Commute a Y) (b : Mat) : E (a * b) = E (b * a) := by
  have key : ∀ Y : Mat, ((E (a * b) - E (b * a)) * Y).trace = 0 := by
    intro Y
    have hY : E (E Y) = E Y := hE.idem Y
    rw [Matrix.sub_mul, trace_sub, hE.trace_mul, hE.trace_mul, sub_eq_zero]
    calc (a * b * E Y).trace = (b * E Y * a).trace := by
          rw [Matrix.mul_assoc a b (E Y), trace_mul_comm a (b * E Y)]
      _ = (b * a * E Y).trace := by rw [Matrix.mul_assoc b (E Y) a, ← (ha _ hY).eq, ← Matrix.mul_assoc]
  have h := key (E (a * b) - E (b * a))ᴴ
  rw [Matrix.trace_mul_conjTranspose_self_eq_zero_iff, sub_eq_zero] at h
  exact h

/-- Expansion of the weighted Hellinger distance: for `x, y ⪰ 0` and `W` commuting with `√y`,
`tr(W (√x − √y)²) = tr(W x) + tr(W y) − 2 re tr(W √x √y)`. -/
theorem whell_eq {W x y : Mat} (hx : x.PosSemidef) (hy : y.PosSemidef) (hW : Commute W (msqrt y)) :
    whell W x y = (W * x).trace.re + (W * y).trace.re - 2 * (W * msqrt x * msqrt y).trace.re := by
  have e : (W * msqrt y * msqrt x).trace = (W * msqrt x * msqrt y).trace := by
    calc (W * msqrt y * msqrt x).trace = (msqrt y * W * msqrt x).trace := by rw [hW.eq]
      _ = (W * msqrt x * msqrt y).trace := by
          rw [Matrix.mul_assoc (msqrt y) W (msqrt x), trace_mul_comm (msqrt y) (W * msqrt x)]
  have hx2 := msqrt_mul_msqrt_of_posSemidef hx
  have hy2 := msqrt_mul_msqrt_of_posSemidef hy
  unfold whell
  rw [sq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [hx2, hy2, ← Matrix.mul_assoc W (msqrt y) (msqrt x), e, ← Matrix.mul_assoc W (msqrt x) (msqrt y)]
  ring

end Rqc
