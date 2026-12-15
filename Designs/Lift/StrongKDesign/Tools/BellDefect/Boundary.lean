import StrongKDesign.Tools.BellDefect.Optimizer
import RqcLean.Entropy.Tangent

/-!
# Boundary values of the Bell-weighted defects

Sector `(r + 1, r' + 1)`, a set `A`, `F = F_A`, `K = K_A`, `u = u_A`, `X = F ρ`, and the index constant
`c = (q^{|A|})^{2((r+1)+(r'+1))}` (so `ρ ⪯ c X`). For `ρ ≻ 0` with `re tr ρ = 1`, `m = re tr(K ρ)` and `R ≥ 0`:

* `bellH_le_boundary`: `h_A(ρ) ≤ m log(c/u) + 2u + R u log c`;
* `whell_le_boundary`: `g_A(ρ) = tr(K (√ρ − √X)²) ≤ 2 (m + u)`.

The first bound tests `h_A` with the reference `τ = X`. The term `R u D̃(ρ‖X) = R u D(ρ‖X)` is at most
`R u log c` by the index bound. For the `K` part, the double eigenbasis expansion
`re tr(K f(ρ, X)) = Σ_{ij} ω_ij φ(a_i, b_j)` (`re_trace_mul_drelDens_eq_sum`, `ω_ij ≥ 0`) and the scalar bound
`a log(a/b) ≤ a log s + s⁻¹ a²/b` (`relEntFn_le_log_add`) give
`re tr(K f(ρ, X)) ≤ m log s + s⁻¹ re tr(√K ρ² √K X⁻¹) − m + u` (`re_trace_mul_drelDens_le`), and
`re tr(√K ρ² √K X⁻¹) ≤ re tr(ρ X⁻¹ ρ) ≤ c` (`re_trace_sandwich_le`, using `K ⪯ 1`, and
`re_trace_mul_inv_mul_le`, using `X⁻¹ ⪯ c ρ⁻¹`); take `s = c/u`.

Generic tools (namespace `Rqc`): `relEntFn_le_log_add`, `inv_eq_conjDiag`, `commute_inv_of_commute`,
`re_trace_mul_drelDens_le`, `re_trace_mul_inv_mul_le`, `re_trace_sandwich_le`.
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

end Rqc

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

section Boundary

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ
local notation "𝔽" => latIndepCE (q := q) (r + 1) (r' + 1) α

/-- `re tr(K F ρ) = u` for `re tr ρ = 1`. -/
theorem re_trace_bellK_mul_latIndepCE (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (htr : ρ.trace.re = 1) :
    (bellK α A * 𝔽 A ρ).trace.re = bellU q A := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  rw [trace_bellK_mul_fixed hq (hF.idem ρ), Complex.re_ofReal_mul, hF.trace, htr, mul_one]

/-- **Boundary value of `h_A`**: for `ρ ≻ 0` with `re tr ρ = 1`, `m = re tr(K ρ)` and the index constant
`c = (q^{|A|})^{2((r+1)+(r'+1))}`: `h_A(ρ) ≤ m log(c/u) + 2u + R u log c`. -/
theorem bellH_le_boundary (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    bellH α R A ρ ≤ (bellK α A * ρ).trace.re *
        Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q A) + 2 * bellU q A +
      R * bellU q A * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hu := bellU_pos hq A
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : (0 : ℝ) < ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) := pow_pos (pow_pos hq0 _) _
  have hidx : ∀ Y : LatM, Y.PosSemidef →
      ((((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) • 𝔽 A Y - Y).PosSemidef :=
    fun Y hY => posSemidef_smul_latIndepCE_sub' A hY
  have hXpd : (𝔽 A ρ).PosDef := hF.posDef hρ
  have hXF : 𝔽 A (𝔽 A ρ) = 𝔽 A ρ := hF.idem ρ
  have hH := bellH_le hq hR hρ (⟨hXpd, hXF⟩ : 𝔽 A ρ ∈ bellAdm α A)
  rw [bellV_eq_bellK] at hH
  -- the `R` part
  have hDrel := hF.Drel_le_trace_mul_log hρ hc hidx
  rw [htr, one_mul] at hDrel
  have hdrelU : drelU ρ (𝔽 A ρ) ≤ Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) := by
    unfold drelU
    rw [hF.trace]
    linarith
  have hRpart := mul_le_mul_of_nonneg_left hdrelU (mul_nonneg hR hu.le)
  -- the `K` part
  have hK'h : (msqrt (bellK α A) : LatM)ᴴ = msqrt (bellK α A) := msqrt_conjTranspose _
  have hK'X : Commute (msqrt (bellK α A) : LatM) (𝔽 A ρ) := commute_msqrt_bellK hq hXF
  have hA := re_trace_mul_drelDens_le hρ hXpd hK'h hK'X
    (div_pos hc hu : 0 < ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q A)
  rw [msqrt_bellK_mul_self hq A] at hA
  have hm : ((msqrt (bellK α A) : LatM)ᴴ * ρ * msqrt (bellK α A) * 1).trace.re = (bellK α A * ρ).trace.re := by
    rw [hK'h, Matrix.mul_one, trace_mul_comm (msqrt (bellK α A) * ρ) (msqrt (bellK α A)), ← Matrix.mul_assoc,
      msqrt_bellK_mul_self hq A]
  have hy : ((msqrt (bellK α A) : LatM)ᴴ * 1 * msqrt (bellK α A) * 𝔽 A ρ).trace.re = bellU q A := by
    rw [hK'h, Matrix.mul_one, msqrt_bellK_mul_self hq A, re_trace_bellK_mul_latIndepCE hq A htr]
  have hK1 : (1 - (msqrt (bellK α A) : LatM) * msqrt (bellK α A)).PosSemidef := by
    rw [msqrt_bellK_mul_self hq A]
    exact posSemidef_one_sub_bellK hq A
  have hS := re_trace_sandwich_le hXpd hK'h hK1 hK'X hρ.isHermitian.eq
  have hB := re_trace_mul_inv_mul_le hρ hXpd hc (hidx ρ hρ.posSemidef)
  rw [htr, mul_one] at hB
  rw [hm, hy] at hA
  have hsq : (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q A)⁻¹ *
      ((msqrt (bellK α A) : LatM)ᴴ * (ρ * ρ) * msqrt (bellK α A) * (𝔽 A ρ)⁻¹).trace.re ≤ bellU q A := by
    calc (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q A)⁻¹ *
          ((msqrt (bellK α A) : LatM)ᴴ * (ρ * ρ) * msqrt (bellK α A) * (𝔽 A ρ)⁻¹).trace.re
        ≤ (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q A)⁻¹ *
            ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) :=
          mul_le_mul_of_nonneg_left (hS.trans hB) (inv_nonneg.2 (div_pos hc hu).le)
      _ = bellU q A := by
          have := hc.ne'
          have := hu.ne'
          field_simp
  have hm0 : 0 ≤ (bellK α A * ρ).trace.re := Rqc.re_trace_mul_nonneg (posSemidef_bellK hq A) hρ.posSemidef
  linarith

/-- **Boundary value of `g_A`**: for `ρ ≻ 0` with `re tr ρ = 1`, `tr(K (√ρ − √(F ρ))²) ≤ 2 (re tr(K ρ) + u)`. -/
theorem whell_le_boundary (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    whell (bellK α A) ρ (𝔽 A ρ) ≤ 2 * ((bellK α A * ρ).trace.re + bellU q A) := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hX : (𝔽 A ρ).PosSemidef := (hF.posDef hρ).posSemidef
  have ha2 := msqrt_mul_msqrt_of_posSemidef hρ.posSemidef
  have hb2 := msqrt_mul_msqrt_of_posSemidef hX
  have e : ρ + ρ + 𝔽 A ρ + 𝔽 A ρ - (msqrt ρ - msqrt (𝔽 A ρ)) ^ 2 =
      (msqrt ρ + msqrt (𝔽 A ρ))ᴴ * (msqrt ρ + msqrt (𝔽 A ρ)) := by
    rw [conjTranspose_add, msqrt_conjTranspose, msqrt_conjTranspose, sq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, ha2, hb2]
    abel
  have hP : (ρ + ρ + 𝔽 A ρ + 𝔽 A ρ - (msqrt ρ - msqrt (𝔽 A ρ)) ^ 2).PosSemidef := by
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have h := Rqc.re_trace_mul_nonneg (posSemidef_bellK hq A) hP
  simp only [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, Complex.sub_re, Complex.add_re] at h
  have hu := re_trace_bellK_mul_latIndepCE hq A htr
  unfold whell
  linarith

end Boundary

end StrongKDesign

end
