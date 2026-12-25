import Designs.KCopies.Step6DefectShrinks.Optimizer
import RqcLean.Entropy.Tangent
import RqcLean.Entropy.Weighted.Bounds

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

The facts on matrices used here (`re_trace_mul_drelDens_le` and the lemmas before it) are in
`RqcLean/Entropy/Weighted/Bounds.lean`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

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
