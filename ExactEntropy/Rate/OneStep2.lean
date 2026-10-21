import ExactEntropy.Rate.Defs
import ExactEntropy.Rate.Master1
import RqcLean.Haar.DiagMoments
import ExactEntropy.OneStep.Rel
import RqcLean.Analysis.LogTaylor
import RqcLean.Matrix.Cholesky
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi
import RqcLean.Haar.Twirl3

/-!
# Rate note §5: one step, the values `E[π₁ π_mⁿ]` (Lemmas P1, P2, P3)

`C̃ = U diag(c) U†` (`Rqc.Cubic.Ct`, `CChannel.pivCt`), `u = C̃₁₁` (`CChannel.pm1u c U`),
`π_m(I + C̃) = Rqc.schurPivot m _ (1 + pivCt U c)` (`piv`, 0-indexed `m`), `x_m = π_m − 1`.
Statements are in the Haar/pivot form of the `CChannel` files; bridges connect them to the labels
`labL` of `Rate.Master1` on the process (`A = Bᴴ B`, `c = Setting.stepC B`).

* `P1` (`lem:P1`): `|Ψ₁′ − (3/2) y| ≤ y r₁`, `Ψ₁′ = E[(1+u)² log(1+u)]`;
* `P2` (`lem:P2`): `|Ψ₂′ + (κ/2d)(1 + 3/d)| ≤ (κ/d) r₂`, `Ψ₂′ = E[(1+u) π₂ log π₂]`;
* `P3` (`lem:P3`, first part): `|E[u x_m] + κ/d²| ≤ qκ/(d(d+2)) + ε²/(1−ε) · κ(m−1)/d` (note's `m ≥ 3`);
* `P3_theta` (`lem:P3`, second part, on the process): `θ_m = Ψ_m/ζ_m`,
  `|t log θ_m + τ/d²| ≤ (τ(m−1)/d) ν + (τ/d²) ω` with the evaluated constants `ν ≤ 1.037 ε²`,
  `ω ≤ 1.002 q + 0.008 ε²` (deviation: the note first defines `ν`, `ω` as expressions and then
  evaluates them; only the evaluated bounds are used downstream);
* bridges `hasDerivAt_Psi1'`, `hasDerivAt_Psi2'`, `Psi_eq_integral`, `zeta_eq_integral`,
  and `zeta_bounds` (`ζ_* ≤ ζ_m ≤ 1`, `1 − ζ_m ≤ 1.04 κ(m−1)/d`, from `OneStep.rel`);
* `ρ₁P_term_q`: the `q`-form of `CChannel.ρ₁P_term` (`τ(d−1)ρ₁/(2d²) ≤ τq/(3d²) + τε²/(10d)`), used in
  `Δ_IV` and in the mean channel of Theorem A (the existing `ρ₁P_term` has `τε/d²` instead of `τq/(3d²)`).
-/

open Rqc.DiagMoments (E_diag_mul_diag E_u_colAbove abs_g3_h3_le yP)
open MeasureTheory Matrix Rqc
open Rqc.Spherical (staircase shift)

noncomputable section

namespace Rate

variable {d : ℕ}

/-- the pivot `π_m(I + C̃)` of `I + U diag(c) U†` (0-indexed `m`) -/
abbrev piv (c : Fin d → ℝ) (m : ℕ) (hm : m < d) (U : UG d) : ℝ :=
  Rqc.schurPivot m hm (1 + CChannel.pivCt U c)

/-- `U ↦ π_m(I + C̃)` is continuous -/
private theorem os2_continuous_piv (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c < 1) (m : ℕ) (hm : m < d) :
    Continuous (piv c m hm) := by
  have := CChannel.pivA_continuous_schurPivot c (Rqc.PowerSums.abs_le_eps c) hε m hm
  simp only [CChannel.pivA_cj_one_add] at this
  exact this

/-! ## Lemma P1 (label `δ + (n+1)e₁`) -/

/-! ### Taylor bound for `(1+u)² log(1+u)` -/

/-- the order-3 Taylor remainder of `(1+u)² log(1+u)` at `0` -/
private def os2F (u : ℝ) : ℝ := (1 + u) ^ 2 * Real.log (1 + u) - u - 3 / 2 * u ^ 2 - u ^ 3 / 3

/-- derivative of `log(1+u)` -/
private theorem os2_hasDerivAt_log {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + u)) u := by
  have := ((hasDerivAt_id u).const_add 1).log hu.ne'
  simpa using this

/-- `F′(u) = 2(1+u) log(1+u) − 2u − u²` -/
private theorem os2F_hasDerivAt {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt os2F (2 * (1 + u) * Real.log (1 + u) - 2 * u - u ^ 2) u := by
  have hl := os2_hasDerivAt_log hu
  have h1 : HasDerivAt (fun y => (1 + y) ^ 2) (2 * (1 + u)) u := by
    have := ((hasDerivAt_id' u).const_add 1).pow 2
    convert this using 1
    norm_num
  have := (((h1.mul hl).sub (hasDerivAt_id u)).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2))).sub
    ((hasDerivAt_pow 3 u).div_const 3)
  convert this using 1
  · funext y; simp [os2F]
  · field_simp
    ring

/-- `F″(u) = 2 log(1+u) − 2u` -/
private theorem os2F1_hasDerivAt {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (fun u => 2 * (1 + u) * Real.log (1 + u) - 2 * u - u ^ 2)
      (2 * Real.log (1 + u) - 2 * u) u := by
  have hl := os2_hasDerivAt_log hu
  have h1 : HasDerivAt (fun y => 2 * (1 + y)) 2 u := by
    have := ((hasDerivAt_id' u).const_add 1).const_mul 2
    convert this using 1
    ring
  have := ((h1.mul hl).sub ((hasDerivAt_id' u).const_mul 2)).sub (hasDerivAt_pow 2 u)
  convert this using 1
  field_simp
  norm_num
  ring

/-- `u − log(1+u) ≤ u²/(2(1−e)²)` for `u ≥ −e` -/
private theorem os2_sub_log_le {e u : ℝ} (he : e < 1) (he0 : 0 ≤ e) (hu : -e ≤ u) :
    u - Real.log (1 + u) ≤ u ^ 2 / (2 * (1 - e) ^ 2) := by
  have h1e : 0 < 1 - e := by linarith
  have hpos : ∀ x, -e ≤ x → 0 < 1 + x := fun x hx => by linarith
  set K : ℝ := 1 / (1 - e) ^ 2 with hK
  have key : 0 ≤ K / 2 * u ^ 2 - u + Real.log (1 + u) := by
    refine CChannel.pm1_nonneg_of_deriv2 (a := -e) (by linarith)
      (f := fun x => K / 2 * x ^ 2 - x + Real.log (1 + x))
      (f1 := fun x => K * x - 1 + 1 / (1 + x))
      (f2 := fun x => K - 1 / (1 + x) ^ 2) ?_ ?_ ?_ (by simp) (by simp) hu
    · intro x hx
      have := (((hasDerivAt_pow 2 x).const_mul (K / 2)).sub (hasDerivAt_id' x)).add
        (os2_hasDerivAt_log (hpos x hx))
      convert this using 1
      norm_num
      ring
    · intro x hx
      have h1 : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
      have := (((hasDerivAt_id' x).const_mul K).sub_const 1).add (h1.inv (hpos x hx).ne')
      convert this using 1
      · funext y; simp [one_div]
      · ring
    · intro x hx
      have h1x : 1 - e < 1 + x := by linarith
      have : 1 / (1 + x) ^ 2 ≤ K := by
        rw [hK]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1e.le h1x.le 2)
      linarith
  have : K / 2 * u ^ 2 = u ^ 2 / (2 * (1 - e) ^ 2) := by rw [hK]; field_simp
  linarith

/-- `−u⁴/(12(1−e)²) ≤ F(u) ≤ 0` for `|u| ≤ e < 1` (`F⁗ = −2(1+u)⁻²`) -/
private theorem os2F_bounds {e u : ℝ} (he : e < 1) (hu : |u| ≤ e) :
    -(u ^ 4 / (12 * (1 - e) ^ 2)) ≤ os2F u ∧ os2F u ≤ 0 := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have hue : -e ≤ u := (abs_le.1 hu).1
  have hpos : ∀ x, -e ≤ x → 0 < 1 + x := fun x hx => by linarith
  have h1e : 0 < 1 - e := by linarith
  constructor
  · set K : ℝ := 1 / (12 * (1 - e) ^ 2) with hK
    have key : 0 ≤ K * u ^ 4 + os2F u := by
      refine CChannel.pm1_nonneg_of_deriv2 (a := -e) (by linarith)
        (f := fun x => K * x ^ 4 + os2F x)
        (f1 := fun x => K * (4 * x ^ 3) + (2 * (1 + x) * Real.log (1 + x) - 2 * x - x ^ 2))
        (f2 := fun x => K * (4 * (3 * x ^ 2)) + (2 * Real.log (1 + x) - 2 * x)) ?_ ?_ ?_
        (by simp [os2F]) (by simp) hue
      · intro x hx
        exact ((hasDerivAt_pow 4 x).const_mul K).add (os2F_hasDerivAt (hpos x hx)) |>.congr_deriv
          (by simp)
      · intro x hx
        exact (((hasDerivAt_pow 3 x).const_mul 4).const_mul K).add (os2F1_hasDerivAt (hpos x hx))
          |>.congr_deriv (by simp)
      · intro x hx
        have := os2_sub_log_le he he0 hx.le
        have : K * (4 * (3 * x ^ 2)) = x ^ 2 / (1 - e) ^ 2 := by
          rw [hK]; field_simp; ring
        have : x ^ 2 / (2 * (1 - e) ^ 2) = x ^ 2 / (1 - e) ^ 2 / 2 := by field_simp
        linarith
    have : K * u ^ 4 = u ^ 4 / (12 * (1 - e) ^ 2) := by rw [hK]; field_simp
    linarith
  · have key : 0 ≤ -os2F u := by
      refine CChannel.pm1_nonneg_of_deriv2 (a := -e) (by linarith)
        (f := fun x => -os2F x)
        (f1 := fun x => -(2 * (1 + x) * Real.log (1 + x) - 2 * x - x ^ 2))
        (f2 := fun x => -(2 * Real.log (1 + x) - 2 * x)) ?_ ?_ ?_
        (by simp [os2F]) (by simp) hue
      · intro x hx
        exact (os2F_hasDerivAt (hpos x hx)).neg
      · intro x hx
        exact (os2F1_hasDerivAt (hpos x hx)).neg
      · intro x hx
        have := Real.log_le_sub_one_of_pos (hpos x hx.le)
        linarith
    linarith

/-- **Lemma P1**: `|E[(1+u)² log(1+u)] − (3/2) y| ≤ y r₁`, `y = p₂/(d(d+1))`,
`r₁ = 2q/(3(d+2)) + ε²/(12(1−ε)²)`. Proof: Taylor to order 3 with the remainder
`|R| ≤ u⁴/(12(1−ε)²)`, `E u = 0`, `E u² = y`, `E u³ = h₃` (template: `CChannel.m1P_rel`). -/
theorem P1 {k : ℕ} (hd : 3 ≤ k + 1) (c : Fin (k + 1) → ℝ) (hc0 : ∑ i, c i = 0)
    (hε : Rqc.PowerSums.ε c ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    |∫ U, (1 + CChannel.pm1u c U) ^ 2 * Real.log (1 + CChannel.pm1u c U) ∂haarU
        - 3 / 2 * yP (k + 1) c|
      ≤ yP (k + 1) c * r1 ((k + 1 : ℕ) : ℝ) (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) (Rqc.PowerSums.ε c) := by
  set D : ℝ := ((k + 1 : ℕ) : ℝ) with hD
  have hD3 : (3 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd
  set e := Rqc.PowerSums.ε c with he
  have he0 : 0 ≤ e := norm_nonneg c
  have he1 : e < 1 := by linarith
  set u := CChannel.pm1u c with hu
  have hc1 : Continuous u := CChannel.pm1u_continuous c
  have hub : ∀ U, |u U| ≤ e := CChannel.pm1u_abs_le c
  have hy : yP (k + 1) c = Rqc.PowerSums.p c 2 / (D * (D + 1)) := rfl
  have hypos : 0 < yP (k + 1) c := by rw [hy]; positivity
  have hE1 : ∫ U, u U ∂haarU = 0 := Rqc.Cubic.E_diag hc0 0
  have hE2 : ∫ U, u U ^ 2 ∂haarU = yP (k + 1) c := by
    rw [hy, hD]; exact Rqc.Cubic.E_diag_sq hc0 (by omega) 0
  have hE3 : ∫ U, u U ^ 3 ∂haarU = 2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) :=
    Rqc.Cubic.E_diag_cube hc0 hd 0
  set K : ℝ := e ^ 2 / (12 * (1 - e) ^ 2) with hK
  have hFb : ∀ U, -(K * u U ^ 2) ≤ os2F (u U) ∧ os2F (u U) ≤ 0 := by
    intro U
    obtain ⟨h1, h2⟩ := os2F_bounds he1 (hub U)
    refine ⟨le_trans ?_ h1, h2⟩
    have hu2 : u U ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hub U) 2
    have h4 : u U ^ 4 ≤ e ^ 2 * u U ^ 2 := by
      have := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (u U)); nlinarith
    have : u U ^ 4 / (12 * (1 - e) ^ 2) ≤ K * u U ^ 2 := by
      rw [hK, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    linarith
  have hwpos : ∀ U, 0 < 1 + u U := fun U => by linarith [(abs_le.1 (hub U)).1]
  have hFc : Continuous fun U => os2F (u U) := by
    unfold os2F
    have hw : Continuous fun U => 1 + u U := continuous_const.add hc1
    exact ((((hw.pow 2).mul (hw.log fun U => (hwpos U).ne')).sub hc1).sub
      (continuous_const.mul (hc1.pow 2))).sub ((hc1.pow 3).div_const 3)
  have iF := CChannel.pm1_integrable_of_continuous hFc
  set R : ℝ := ∫ U, os2F (u U) ∂haarU with hR
  have hR0 : R ≤ 0 := integral_nonpos fun U => (hFb U).2
  have hR1 : -(K * yP (k + 1) c) ≤ R := by
    rw [← hE2, ← integral_const_mul, ← integral_neg]
    exact integral_mono (CChannel.pm1_integrable_of_continuous
      (continuous_const.mul (hc1.pow 2))).neg iF fun U => (hFb U).1
  have hg : ∫ U, (1 + u U) ^ 2 * Real.log (1 + u U) ∂haarU
      = 3 / 2 * yP (k + 1) c + 2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 3 + R := by
    have hpt : ∀ U, (1 + u U) ^ 2 * Real.log (1 + u U)
        = u U + (3 / 2) * u U ^ 2 + (1 / 3) * u U ^ 3 + os2F (u U) := by
      intro U; simp only [os2F]; ring
    simp_rw [hpt]
    have i1 : Integrable (fun U => u U) haarU := CChannel.pm1_integrable_of_continuous hc1
    have i2 : Integrable (fun U => (3 / 2 : ℝ) * u U ^ 2) haarU :=
      CChannel.pm1_integrable_of_continuous (continuous_const.mul (hc1.pow 2))
    have i3 : Integrable (fun U => (1 / 3 : ℝ) * u U ^ 3) haarU :=
      CChannel.pm1_integrable_of_continuous (continuous_const.mul (hc1.pow 3))
    have i12 : Integrable (fun U => u U + (3 / 2 : ℝ) * u U ^ 2) haarU := i1.add i2
    have i123 : Integrable (fun U => u U + (3 / 2 : ℝ) * u U ^ 2 + (1 / 3 : ℝ) * u U ^ 3) haarU :=
      i12.add i3
    rw [integral_add i123 iF, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, hE1, hE2, hE3, ← hR]
    ring
  rw [hg]
  have hq : |2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 3|
      = yP (k + 1) c * (2 * (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) / (3 * (D + 2))) := by
    rw [hy, abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < D * (D + 1) * (D + 2)),
      abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    field_simp
  have hRabs : |R| ≤ yP (k + 1) c * (e ^ 2 / (12 * (1 - e) ^ 2)) := by
    rw [abs_of_nonpos hR0]; rw [hK] at hR1; linarith
  unfold r1
  calc |3 / 2 * yP (k + 1) c + 2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 3 + R
        - 3 / 2 * yP (k + 1) c|
      = |2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 3 + R| := by ring_nf
    _ ≤ |2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 3| + |R| := abs_add_le _ _
    _ ≤ _ := by rw [hq]; linarith

/-! ## Lemma P2 (label `δ + e₁ + n e₂`) -/

/-- the second pivot explicitly: `π₂(M) = Re(M₂₂ − conj(M₁₂) M₀₀⁻¹ M₁₂)` -/
private theorem os2_schurPivot_one {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) :
    Rqc.schurPivot 1 (by omega) M = (M 1 1 - star (M 0 1) * (M 0 0)⁻¹ * M 0 1).re := by
  unfold Rqc.schurPivot
  have hinv : (Rqc.topLeft 1 (by omega) M)⁻¹ = (M 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv']
    rfl
  rw [hinv]
  simp [dotProduct, Rqc.colAbove, Matrix.smul_mulVec, mul_assoc]

/-- `π₂(I + C̃) = 1 + w − |c|²/(1+u)` (`x = w − |c|²/(1+u)`) -/
private theorem os2_piv_one {k : ℕ} (c : Fin (k + 2) → ℝ) (U : UG (k + 2)) :
    piv c 1 (by omega) U = 1 + (Rqc.Cubic.Ct c U 1 1).re
      - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re) := by
  unfold piv
  rw [os2_schurPivot_one]
  have h00 : (1 + CChannel.pivCt U c) 0 0 = (((1 + (Rqc.Cubic.Ct c U 0 0).re : ℝ)) : ℂ) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Complex.ofReal_add, Complex.ofReal_one,
      Rqc.Cubic.Ct_diag_real]
  have h01 : (1 + CChannel.pivCt U c) 0 1 = Rqc.Cubic.Ct c U 0 1 := by
    rw [Matrix.add_apply, Matrix.one_apply_ne (by simp), zero_add]
  have h11 : (1 + CChannel.pivCt U c) 1 1 = 1 + Rqc.Cubic.Ct c U 1 1 := by
    rw [Matrix.add_apply, Matrix.one_apply_eq]
  rw [h00, h01, h11]
  have hs : star (Rqc.Cubic.Ct c U 0 1) * (((1 + (Rqc.Cubic.Ct c U 0 0).re : ℝ)) : ℂ)⁻¹
      * Rqc.Cubic.Ct c U 0 1
      = ((‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re) : ℝ) : ℂ) := by
    rw [mul_comm (star _) _, mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_div,
      Complex.ofReal_pow, div_eq_inv_mul]
  rw [hs, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]

/-- pointwise remainder of Lemma P2: `(1+u)(1+x)log(1+x) = M + ρ` with `|ρ| ≤ ε²(2|c|² + w²)`,
where `M = w + uw − |c|² + w²/2 + uw²/2 − w³/6 − w|c|²` has an explicit mean -/
private theorem os2_P2_pt {e u w C : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e)
    (hC0 : 0 ≤ C) (hC : C ≤ e ^ 2) :
    |(1 + u) * ((1 + (w - C / (1 + u))) * Real.log (1 + (w - C / (1 + u))))
        - (w + u * w - C + w ^ 2 / 2 + u * w ^ 2 / 2 - w ^ 3 / 6 - w * C)|
      ≤ e ^ 2 * (2 * C + w ^ 2) := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have h1u : 0 < 1 + u := by linarith
  have hC' : C ≤ e / 33 := by
    have := mul_le_mul_of_nonneg_left he he0; nlinarith
  set s := C / (1 + u) with hs
  have hsC : C = (1 + u) * s := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := div_nonneg hC0 h1u.le
  have hs1 : s ≤ 33 / 32 * C := by
    rw [hs, div_le_iff₀ h1u]; nlinarith [mul_nonneg hC0 (by linarith : 0 ≤ 1 + u - 32 / 33)]
  set x := w - s with hx
  have hx1 : x ≤ e := by linarith
  have hx2 : -(2 * e) ≤ x := by linarith
  have hxa : |x| ≤ 2 * e := abs_le.2 ⟨hx2, by linarith⟩
  obtain ⟨hF0, hF1⟩ := CChannel.pm1F_bounds (by linarith : 2 * e < 1) hxa
  set F := CChannel.pm1F x with hF
  have hlog : (1 + x) * Real.log (1 + x) = x + x ^ 2 / 2 - x ^ 3 / 6 + F := by
    rw [hF, CChannel.pm1F]; ring
  rw [hlog]
  have hid : (1 + u) * (x + x ^ 2 / 2 - x ^ 3 / 6 + F)
        - (w + u * w - C + w ^ 2 / 2 + u * w ^ 2 / 2 - w ^ 3 / 6 - w * C)
      = C * s / 2 + s * (x ^ 2 + x * w + w ^ 2) / 6 - u * x ^ 3 / 6 + (1 + u) * F := by
    rw [hx]; linear_combination (1 + w - s / 2) * hsC
  rw [hid]
  -- the four pieces
  have hx2sq : x ^ 2 ≤ 4 * e ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hxa 2
    rw [sq_abs] at this; linarith
  have hxw : |x * w| ≤ 2 * e * e := by
    rw [abs_mul]; exact mul_le_mul hxa hw (abs_nonneg _) (by positivity)
  have hw2 : w ^ 2 ≤ e ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg w) hw 2
    rwa [sq_abs] at this
  have hP : 0 ≤ x ^ 2 + x * w + w ^ 2 := by nlinarith [sq_nonneg (x + w / 2), sq_nonneg w]
  have hP7 : x ^ 2 + x * w + w ^ 2 ≤ 7 * e ^ 2 := by linarith [(abs_le.1 hxw).2]
  have hCC : C * C ≤ e ^ 2 * C := mul_le_mul_of_nonneg_right hC hC0
  have t1 : 0 ≤ C * s / 2 ∧ C * s / 2 ≤ 33 / 64 * (e ^ 2 * C) := by
    constructor
    · positivity
    · have : C * s ≤ C * (33 / 32 * C) := mul_le_mul_of_nonneg_left hs1 hC0
      linarith
  have t2 : 0 ≤ s * (x ^ 2 + x * w + w ^ 2) / 6 ∧
      s * (x ^ 2 + x * w + w ^ 2) / 6 ≤ 77 / 64 * (e ^ 2 * C) := by
    constructor
    · positivity
    · have : s * (x ^ 2 + x * w + w ^ 2) ≤ (33 / 32 * C) * (7 * e ^ 2) :=
        mul_le_mul hs1 hP7 hP (by positivity)
      linarith
  have t3 : |u * x ^ 3 / 6| ≤ (e ^ 2 * x ^ 2) / 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), show x ^ 3 = x * x ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg x)]
    have : |u| * (|x| * x ^ 2) ≤ e * (2 * e * x ^ 2) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_right hxa (sq_nonneg x)) (by positivity) he0
    have e1 : e * (2 * e * x ^ 2) = 2 * (e ^ 2 * x ^ 2) := by ring
    linarith
  have t4 : 0 ≤ (1 + u) * F ∧ (1 + u) * F ≤ 136 / 372 * (e ^ 2 * x ^ 2) := by
    refine ⟨mul_nonneg h1u.le hF0, ?_⟩
    have hx4 : x ^ 4 ≤ 4 * e ^ 2 * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right hx2sq (sq_nonneg x)
      have e1 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      linarith
    have h12 : 12 * (31 / 33 : ℝ) ≤ 12 * (1 - 2 * e) := by linarith
    have hF2 : F ≤ 4 * e ^ 2 * x ^ 2 / (12 * (31 / 33)) :=
      hF1.trans (div_le_div₀ (by positivity) hx4 (by norm_num) h12)
    have : (1 + u) * F ≤ 34 / 33 * (4 * e ^ 2 * x ^ 2 / (12 * (31 / 33))) :=
      mul_le_mul (by linarith) hF2 hF0 (by norm_num)
    have e1 : 34 / 33 * (4 * e ^ 2 * x ^ 2 / (12 * (31 / 33))) = 136 / 372 * (e ^ 2 * x ^ 2) := by
      ring
    linarith
  have hxsq : x ^ 2 ≤ w ^ 2 + 0.064 * C := by
    have h1 : -(2 * (w * s)) ≤ 2 * (e * (33 / 32 * C)) := by
      have : |w * s| ≤ e * (33 / 32 * C) := by
        rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hw hs1 hs0 he0
      linarith [(abs_le.1 this).1]
    have h2 : s ^ 2 ≤ (33 / 32) ^ 2 * (C * C) := by
      have : s ^ 2 ≤ (33 / 32 * C) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
      linarith
    have h3 : e * C ≤ C / 33 := by
      have := mul_le_mul_of_nonneg_right he hC0; linarith
    have h4 : C * C ≤ C * (1 / 1089) := by
      have : C ≤ 1 / 1089 := by
        have := mul_le_mul_of_nonneg_left he he0
        have : e ^ 2 ≤ 1 / 1089 := by nlinarith
        linarith
      exact mul_le_mul_of_nonneg_left this hC0
    have h6 : e * (33 / 32 * C) = 33 / 32 * (e * C) := by ring
    have : x ^ 2 = w ^ 2 - 2 * (w * s) + s ^ 2 := by rw [hx]; ring
    linarith
  have hex := mul_le_mul_of_nonneg_left hxsq (sq_nonneg e)
  have habs := abs_le.1 t3
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma P2**: `|E[(1+u) π₂ log π₂] + (κ/(2d))(1 + 3/d)| ≤ (κ/d) r₂`, `r₂ = 3.41ε² + 1.4q/d`
(`d ≥ 16`, `ε ≤ 1/33`). Main terms cancel exactly: `E x + E[ux] = −κ/d − κ/d²`
(`CChannel.pivot_rel`-type integration of `pivA_pivot_identity` at `k = 1`, `E₃(2) = g₃`). -/
theorem P2 {k : ℕ} (hd : 16 ≤ k + 2) (c : Fin (k + 2) → ℝ) (hc0 : ∑ i, c i = 0)
    (hε : Rqc.PowerSums.ε c ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    |∫ U, (1 + CChannel.pm1u c U) * (piv c 1 (by omega) U * Real.log (piv c 1 (by omega) U)) ∂haarU
        + Rqc.PowerSums.κ (k + 2) c / (2 * ((k + 2 : ℕ) : ℝ)) * (1 + 3 / ((k + 2 : ℕ) : ℝ))|
      ≤ Rqc.PowerSums.κ (k + 2) c / ((k + 2 : ℕ) : ℝ)
          * r2 ((k + 2 : ℕ) : ℝ) (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) (Rqc.PowerSums.ε c) := by
  have hεc := Rqc.PowerSums.abs_le_eps c
  have hε0 := Rqc.PowerSums.eps_nonneg c
  have hε1 : Rqc.PowerSums.ε c < 1 := by linarith
  set e := Rqc.PowerSums.ε c with he
  set D : ℝ := ((k + 2 : ℕ) : ℝ) with hD
  have hD16 : (16 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  set u : UG (k + 2) → ℝ := fun U => (Rqc.Cubic.Ct c U 0 0).re with hu
  set w : UG (k + 2) → ℝ := fun U => (Rqc.Cubic.Ct c U 1 1).re with hw
  set C : UG (k + 2) → ℝ := fun U => ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 with hC
  set π : UG (k + 2) → ℝ := piv c 1 (by omega) with hπ
  have huc : Continuous u := Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c 0 0)
  have hwc : Continuous w := Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c 1 1)
  have hCc : Continuous C := (Rqc.Cubic.continuous_Ct_apply c 0 1).norm.pow 2
  have hπc : Continuous π := os2_continuous_piv c hε1 1 (by omega)
  have hπpos : ∀ U, 0 < π U := fun U => by
    have := (CChannel.pivA_schurPivot_mem U c hεc (by linarith) 1 (by omega)).1
    change 1 - 2 * e ≤ π U at this
    linarith
  have hub : ∀ U, |u U| ≤ e := fun U => CChannel.pivA_diag_re_le U c hεc 0
  have hwb : ∀ U, |w U| ≤ e := fun U => CChannel.pivA_diag_re_le U c hεc 1
  have hCb : ∀ U, C U ≤ e ^ 2 := fun U => by
    have := CChannel.pivA_colAbove_normSq_le U c hεc 1 (by omega)
    simpa [Rqc.colAbove] using this
  have hC0 : ∀ U, 0 ≤ C U := fun U => sq_nonneg _
  -- the integrand, the main part, the remainder
  set f : UG (k + 2) → ℝ := fun U => (1 + u U) * (π U * Real.log (π U)) with hf
  set M : UG (k + 2) → ℝ := fun U => w U + u U * w U - C U + w U ^ 2 / 2 + u U * w U ^ 2 / 2
    - w U ^ 3 / 6 - w U * C U with hM
  have hfc : Continuous f :=
    (continuous_const.add huc).mul (hπc.mul (hπc.log fun U => (hπpos U).ne'))
  have hMc : Continuous M := by simp only [hM]; fun_prop
  have hρb : ∀ U, |f U - M U| ≤ e ^ 2 * (2 * C U + w U ^ 2) := by
    intro U
    have hpv : π U = 1 + (w U - C U / (1 + u U)) := by
      simp only [hπ, hw, hC, hu]; rw [os2_piv_one]; ring
    simp only [hf, hM]
    rw [hpv]
    exact os2_P2_pt hε0 hε (hub U) (hwb U) (hC0 U) (hCb U)
  have iρ := CChannel.pivR_integrable_of_continuous (hfc.sub hMc)
  have iB : Integrable (fun U => e ^ 2 * (2 * C U + w U ^ 2)) haarU :=
    CChannel.pivR_integrable_of_continuous (by fun_prop)
  -- moments
  have Ew : ∫ U, w U ∂haarU = 0 := Rqc.Cubic.E_diag hc0 1
  have Euw : ∫ U, u U * w U ∂haarU = -(Rqc.PowerSums.p c 2 / (D * (D ^ 2 - 1))) :=
    E_diag_mul_diag hc0 (by omega) h01
  have EC : ∫ U, C U ∂haarU = Rqc.PowerSums.p c 2 / (D ^ 2 - 1) := Rqc.Cubic.E_offdiag_sq hc0 (by omega) h01
  have Ew2 : ∫ U, w U ^ 2 ∂haarU = Rqc.PowerSums.p c 2 / (D * (D + 1)) := Rqc.Cubic.E_diag_sq hc0 (by omega) 1
  have Euw2 : ∫ U, u U * w U ^ 2 ∂haarU
      = -(2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2) * (D - 1))) := Rqc.DiagMoments.E_k3_closed hc0 (by omega) h01
  have Ew3 : ∫ U, w U ^ 3 ∂haarU = 2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) :=
    Rqc.Cubic.E_diag_cube hc0 (by omega) 1
  have EwC : ∫ U, w U * C U ∂haarU = Rqc.PowerSums.p c 3 / ((D ^ 2 - 1) * (D + 2)) := by
    have h := Rqc.DiagMoments.E_g3_closed hc0 (by omega) h01.symm (c := c)
    have e1 : ∀ U, ‖Rqc.Cubic.Ct c U 1 0‖ = ‖Rqc.Cubic.Ct c U 0 1‖ := fun U => by
      rw [← Rqc.Cubic.Ct_star c U 0 1, norm_star]
    simp only [e1] at h
    exact h
  have i1 : Integrable w haarU := CChannel.pivR_integrable_of_continuous hwc
  have i2 : Integrable (fun U => u U * w U) haarU := CChannel.pivR_integrable_of_continuous (by fun_prop)
  have i3 : Integrable C haarU := CChannel.pivR_integrable_of_continuous hCc
  have i4 : Integrable (fun U => w U ^ 2 / 2) haarU := CChannel.pivR_integrable_of_continuous (by fun_prop)
  have i5 : Integrable (fun U => u U * w U ^ 2 / 2) haarU :=
    CChannel.pivR_integrable_of_continuous (by fun_prop)
  have i6 : Integrable (fun U => w U ^ 3 / 6) haarU := CChannel.pivR_integrable_of_continuous (by fun_prop)
  have i7 : Integrable (fun U => w U * C U) haarU := CChannel.pivR_integrable_of_continuous (by fun_prop)
  have EM : ∫ U, M U ∂haarU = 0 + -(Rqc.PowerSums.p c 2 / (D * (D ^ 2 - 1))) - Rqc.PowerSums.p c 2 / (D ^ 2 - 1)
      + Rqc.PowerSums.p c 2 / (D * (D + 1)) / 2 + -(2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2) * (D - 1))) / 2
      - 2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 6 - Rqc.PowerSums.p c 3 / ((D ^ 2 - 1) * (D + 2)) := by
    have j12 : Integrable (fun U => w U + u U * w U) haarU := i1.add i2
    have j3 : Integrable (fun U => w U + u U * w U - C U) haarU := j12.sub i3
    have j4 : Integrable (fun U => w U + u U * w U - C U + w U ^ 2 / 2) haarU := j3.add i4
    have j5 : Integrable (fun U => w U + u U * w U - C U + w U ^ 2 / 2 + u U * w U ^ 2 / 2) haarU :=
      j4.add i5
    have j6 : Integrable (fun U => w U + u U * w U - C U + w U ^ 2 / 2 + u U * w U ^ 2 / 2
        - w U ^ 3 / 6) haarU := j5.sub i6
    simp only [hM]
    rw [integral_sub j6 i7, integral_sub j5 i6, integral_add j4 i5, integral_add j3 i4,
      integral_sub j12 i3, integral_add i1 i2, integral_div, integral_div, integral_div,
      Ew, Euw, EC, Ew2, Euw2, Ew3, EwC]
  have Eρ : |∫ U, (f U - M U) ∂haarU| ≤ e ^ 2 * (2 * (Rqc.PowerSums.p c 2 / (D ^ 2 - 1))
      + Rqc.PowerSums.p c 2 / (D * (D + 1))) := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono iρ.abs iB hρb).trans (le_of_eq ?_))
    have k1 : Integrable (fun U => 2 * C U) haarU := i3.const_mul 2
    have k2 : Integrable (fun U => w U ^ 2) haarU := CChannel.pivR_integrable_of_continuous (by fun_prop)
    rw [integral_const_mul, integral_add k1 k2, integral_const_mul, EC, Ew2]
  have hsplit : ∫ U, f U ∂haarU = ∫ U, M U ∂haarU + ∫ U, (f U - M U) ∂haarU := by
    rw [integral_sub (CChannel.pivR_integrable_of_continuous hfc)
      (CChannel.pivR_integrable_of_continuous hMc)]
    ring
  change |∫ U, f U ∂haarU + _| ≤ _
  rw [hsplit, EM]
  -- scalar part
  have hκ : Rqc.PowerSums.κ (k + 2) c = D * Rqc.PowerSums.p c 2 / (D ^ 2 - 1) := rfl
  have hD1 : (0 : ℝ) < D - 1 := by linarith
  have hD21 : (0 : ℝ) < D ^ 2 - 1 := by
    have : D ^ 2 - 1 = (D - 1) * (D + 1) := by ring
    rw [this]; exact mul_pos hD1 (by linarith)
  set K := Rqc.PowerSums.p c 2 / (D ^ 2 - 1) with hK
  have hK0 : 0 < K := div_pos hp2 hD21
  have hQid : 0 + -(Rqc.PowerSums.p c 2 / (D * (D ^ 2 - 1))) - K
      + Rqc.PowerSums.p c 2 / (D * (D + 1)) / 2 + -(2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2) * (D - 1))) / 2
      - 2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 6 - Rqc.PowerSums.p c 3 / ((D ^ 2 - 1) * (D + 2))
      + Rqc.PowerSums.κ (k + 2) c / (2 * D) * (1 + 3 / D)
      = -(Rqc.PowerSums.p c 3 * (2 * (2 * D + 1) / (3 * (D + 2))) * (K / Rqc.PowerSums.p c 2) / D) := by
    rw [hκ, hK]
    have : D ≠ 0 := by positivity
    have : D - 1 ≠ 0 := hD1.ne'
    have : D + 1 ≠ 0 := by positivity
    have : D + 2 ≠ 0 := by positivity
    have : D ^ 2 - 1 ≠ 0 := hD21.ne'
    have : Rqc.PowerSums.p c 2 ≠ 0 := hp2.ne'
    field_simp
    ring
  have hQb : |Rqc.PowerSums.p c 3 * (2 * (2 * D + 1) / (3 * (D + 2))) * (K / Rqc.PowerSums.p c 2) / D|
      ≤ K * (1.4 * (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) / D) := by
    have hfac : 2 * (2 * D + 1) / (3 * (D + 2)) ≤ 1.4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hfac0 : 0 ≤ 2 * (2 * D + 1) / (3 * (D + 2)) := by positivity
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hfac0, abs_of_pos (by positivity : 0 < K / Rqc.PowerSums.p c 2),
      abs_of_pos (by positivity : (0 : ℝ) < D)]
    have e1 : K * (1.4 * (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) / D)
        = |Rqc.PowerSums.p c 3| * 1.4 * (K / Rqc.PowerSums.p c 2) / D := by ring
    rw [e1]
    gcongr
  have hy : Rqc.PowerSums.p c 2 / (D * (D + 1)) ≤ K := by
    rw [hK]
    have : D * (D + 1) = (D ^ 2 - 1) + (D + 1) := by ring
    exact div_le_div_of_nonneg_left hp2.le hD21 (by linarith)
  have he2 : 0 ≤ e ^ 2 := sq_nonneg e
  have hρ3 : e ^ 2 * (2 * K + Rqc.PowerSums.p c 2 / (D * (D + 1))) ≤ 3 * e ^ 2 * K := by
    have := mul_le_mul_of_nonneg_left hy he2
    linarith
  have hrhs : Rqc.PowerSums.κ (k + 2) c / D * r2 D (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) e
      = K * (3.41 * e ^ 2) + K * (1.4 * (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) / D) := by
    rw [hκ, r2, hK]; field_simp
  rw [hrhs]
  set Z := ∫ U, (f U - M U) ∂haarU
  have : 0 + -(Rqc.PowerSums.p c 2 / (D * (D ^ 2 - 1))) - K
      + Rqc.PowerSums.p c 2 / (D * (D + 1)) / 2 + -(2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2) * (D - 1))) / 2
      - 2 * Rqc.PowerSums.p c 3 / (D * (D + 1) * (D + 2)) / 6 - Rqc.PowerSums.p c 3 / ((D ^ 2 - 1) * (D + 2))
      + Z + Rqc.PowerSums.κ (k + 2) c / (2 * D) * (1 + 3 / D)
      = -(Rqc.PowerSums.p c 3 * (2 * (2 * D + 1) / (3 * (D + 2))) * (K / Rqc.PowerSums.p c 2) / D) + Z := by
    rw [← hQid]; ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have : K * (3 * e ^ 2) ≤ K * (3.41 * e ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
  linarith

/-! ## Lemma P3 (labels `δ + e₁ + e_m`, `m ≥ 3`) -/

/-- **Lemma P3**, first part: for the note's `m ≥ 3` (Lean `2 ≤ m < d`),
`E[u x_m] = −κ/d² + e_m` with `|e_m| ≤ qκ/(d(d+2)) + ε²/(1−ε) · κ(m−1)/d` (Lean: `κ m/d`).
Uses `E[u C̃_mm] = −κ/d²` (`E_diag_mul_diag`), `E[u|b_m|²] = g₃ + (m−2)l₃` (`E_u_colAbove`),
`|u b†C′b| ≤ ε²|b|²`, `|u R| ≤ ε³/(1−ε) |b|²` (`CChannel.pivA_pivot_identity`, `pivA_R_bounds`). -/
theorem P3 (c : Fin d → ℝ) (hd : 3 ≤ d) (hc0 : ∑ i, c i = 0) (hε : Rqc.PowerSums.ε c ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p c 2) (m : ℕ) (hm : 2 ≤ m) (hmd : m < d) :
    |∫ U, (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re * (piv c m hmd U - 1) ∂haarU
        + Rqc.PowerSums.κ d c / (d : ℝ) ^ 2|
      ≤ |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
        + Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c) * (Rqc.PowerSums.κ d c * m / d) := by
  have hεc := Rqc.PowerSums.abs_le_eps c
  have hε0 := Rqc.PowerSums.eps_nonneg c
  have hε1 : Rqc.PowerSums.ε c < 1 := by linarith
  set e := Rqc.PowerSums.ε c with he
  set K := e ^ 2 / (1 - e) with hK
  have hK0 : 0 ≤ K := div_nonneg (sq_nonneg _) (by linarith)
  have hD3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmd' : (m : ℝ) + 1 ≤ d := by exact_mod_cast hmd
  set z : Fin d := ⟨0, by omega⟩ with hz
  set M : Fin d := ⟨m, hmd⟩ with hM
  have hzM : z ≠ M := by simp [hz, hM, Fin.ext_iff]; omega
  set u : UG d → ℝ := fun U => (Rqc.Cubic.Ct c U z z).re with hu
  set a : UG d → ℝ := fun U => (Rqc.Cubic.Ct c U M M).re with ha
  set B : UG d → ℝ := fun U => ∑ i, ‖Rqc.colAbove m hmd (Rqc.Cubic.Ct c U) i‖ ^ 2 with hB
  set π : UG d → ℝ := piv c m hmd with hπ
  have huc : Continuous u := Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c z z)
  have hac : Continuous a := Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c M M)
  have hBc : Continuous B := continuous_finsetSum _ fun i _ =>
    (Rqc.Cubic.continuous_Ct_apply c _ _).norm.pow 2
  have hπc : Continuous π := os2_continuous_piv c hε1 m hmd
  set g : UG d → ℝ := fun U => u U * (π U - 1) - u U * a U + u U * B U with hg
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  -- pointwise bound
  have hgb : ∀ U, |g U| ≤ K * B U := by
    intro U
    have hid := CChannel.pivA_pivot_identity U c hεc hε1 m hmd
    obtain ⟨hR0, hR1⟩ := CChannel.pivA_R_bounds U c hεc hε1 m hmd
    have hQ := CChannel.pivA_topLeft_quad_re_le U c m hmd.le hεc
      (Rqc.colAbove m hmd (CChannel.pivCt U c))
    have hu1 : |u U| ≤ e := CChannel.pivA_diag_re_le U c hεc z
    have hB0 : 0 ≤ B U := Rqc.pivA_normSq_nonneg _
    set Q := (star (Rqc.colAbove m hmd (CChannel.pivCt U c)) ⬝ᵥ
      Rqc.topLeft m hmd.le (CChannel.pivCt U c) *ᵥ Rqc.colAbove m hmd (CChannel.pivCt U c)).re
    set R := (star (Rqc.colAbove m hmd (CChannel.pivCt U c)) ⬝ᵥ
      (Rqc.topLeft m hmd.le (CChannel.pivCt U c) * Rqc.topLeft m hmd.le (CChannel.pivCt U c) *
        (1 + Rqc.topLeft m hmd.le (CChannel.pivCt U c))⁻¹) *ᵥ
        Rqc.colAbove m hmd (CChannel.pivCt U c)).re
    have hid' : π U - 1 = a U - B U + Q - R := hid
    have hQ' : |Q| ≤ e * B U := hQ
    have hR1' : R ≤ e ^ 2 / (1 - e) * B U := hR1
    have hgU : g U = u U * Q - u U * R := by
      simp only [hg]
      rw [hid']
      ring
    rw [hgU]
    have h1 : |u U * Q| ≤ e * (e * B U) := by
      rw [abs_mul]; exact mul_le_mul hu1 hQ' (abs_nonneg _) hε0
    have h2 : |u U * R| ≤ e * (e ^ 2 / (1 - e) * B U) := by
      rw [abs_mul, abs_of_nonneg hR0]; exact mul_le_mul hu1 hR1' hR0 hε0
    have h3 : e * (e * B U) + e * (e ^ 2 / (1 - e) * B U) = K * B U := by
      have : (1 - e) ≠ 0 := by linarith
      rw [hK]; field_simp; ring
    calc |u U * Q - u U * R| ≤ |u U * Q| + |u U * R| := abs_sub _ _
      _ ≤ _ := by linarith
  -- integrals
  have Eua : ∫ U, u U * a U ∂haarU = -(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) :=
    E_diag_mul_diag hc0 (by omega) hzM
  have EuB : ∫ U, u U * B U ∂haarU = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
        - ((m : ℝ) - 1) * (2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) :=
    E_u_colAbove hc0 hd m (by omega) hmd
  have EB : ∫ U, B U ∂haarU = m * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) :=
    Rqc.Cubic.E_colAbove_normSq hc0 m hmd
  have iu : Integrable (fun U => u U * a U) haarU :=
    CChannel.pivR_integrable_of_continuous (huc.mul hac)
  have iuB : Integrable (fun U => u U * B U) haarU :=
    CChannel.pivR_integrable_of_continuous (huc.mul hBc)
  have ig := CChannel.pivR_integrable_of_continuous hgc
  have iB := CChannel.pivR_integrable_of_continuous hBc
  have hsplit : ∫ U, u U * (π U - 1) ∂haarU
      = (∫ U, u U * a U ∂haarU) - (∫ U, u U * B U ∂haarU) + ∫ U, g U ∂haarU := by
    have hpt : ∀ U, u U * (π U - 1) = (u U * a U - u U * B U) + g U := fun U => by
      simp only [hg]; ring
    simp_rw [hpt]
    have i2 : Integrable (fun U => u U * a U - u U * B U) haarU := iu.sub iuB
    rw [integral_add i2 ig, integral_sub iu iuB]
  have hEg : |∫ U, g U ∂haarU| ≤ K * (m * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1)) := by
    rw [← EB, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono ig.abs (iB.const_mul K) hgb
  -- the scalar part
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hκ : Rqc.PowerSums.κ d c = (d : ℝ) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := rfl
  have e1 : -(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) + Rqc.PowerSums.κ d c / (d : ℝ) ^ 2 = 0 := by
    rw [hκ]; field_simp; ring
  have e2 : Rqc.PowerSums.κ d c * m / d = m * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := by
    rw [hκ]; field_simp
  set G := Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) with hG
  have hV : Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
        - ((m : ℝ) - 1) * (2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)))
      = G * (1 - 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2)) := by
    rw [hG]; field_simp
  have hfac : |1 - 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2)| ≤ 1 := by
    rw [abs_le]; constructor
    · have : 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2) ≤ 2 := by
        rw [div_le_iff₀ hd2]; linarith
      linarith
    · have : 0 ≤ 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2) := div_nonneg (by linarith) hd2.le
      linarith
  have hGb := (abs_g3_h3_le (c := c) (by omega) hp2).1
  have hVb : |G * (1 - 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2))| ≤ |G| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hfac
  change |∫ U, u U * (π U - 1) ∂haarU + Rqc.PowerSums.κ d c / (d : ℝ) ^ 2| ≤ _
  rw [hsplit, Eua, EuB, hV, e2]
  have : -(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) - G * (1 - 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2))
        + ∫ U, g U ∂haarU + Rqc.PowerSums.κ d c / (d : ℝ) ^ 2
      = -(G * (1 - 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2))) + ∫ U, g U ∂haarU := by linarith
  rw [this]
  calc _ ≤ |-(G * (1 - 2 * ((m : ℝ) - 1) / ((d : ℝ) - 2)))| + |∫ U, g U ∂haarU| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

/-! ## Bridges to the process -/

section process

variable (B : Matrix (Fin d) (Fin d) ℂ)

/-- `diag(y_A) = diag(1 + c)` -/
private theorem os2_diag_stepEig :
    (diagonal fun i => (Setting.stepEig B i : ℂ))
      = diagonal fun i => ((1 + Setting.stepC B i : ℝ) : ℂ) := by
  congr 1
  funext i
  simp [Setting.stepC]

/-- `U diag(y_A) U† = I + C̃` -/
private theorem os2_cj_stepEig (V : UG d) :
    cj V (diagonal fun i => (Setting.stepEig B i : ℂ)) = 1 + CChannel.pivCt V (Setting.stepC B) := by
  rw [os2_diag_stepEig, CChannel.pivA_cj_one_add]

/-- `ζ_m = E π_{m−1}(I + C̃)` for `1 ≤ m ≤ d` (1-indexed; `OneStep.zeta_eq_zetaP`,
`CChannel.zetaP_eq_one_add`) -/
theorem zeta_eq_integral (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    OneStep.zeta B m = ∫ U, piv (Setting.stepC B) (m - 1) (by omega) U ∂haarU := by
  rw [OneStep.zeta_eq_zetaP, CChannel.zetaP_eq_one_add _ _ (by omega)]
  rfl

/-- `Ψ_m = E[(1+u) π_{m−1}(I + C̃)]` for `2 ≤ m ≤ d` (1-indexed; `psi_labL_eq`, `Setting.psi_stepMat`) -/
theorem Psi_eq_integral (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    Psi B m = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * piv (Setting.stepC B) (m - 1) (by omega) U ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h : m - 1 < k + 1 := by omega
  unfold Psi
  simp only [h, ↓reduceDIte]
  have hne : (⟨m - 1, h⟩ : Fin (k + 1)) ≠ 0 := by
    intro h'; have := congrArg Fin.val h'; simp at this; omega
  have e1 := Setting.psi_stepMat B (labL (k + 1) ⟨m - 1, h⟩ 1)
  simp only [Setting.stepMat] at e1
  rw [e1, psi_labL_eq _ _ hne]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Real.rpow_one]
  rw [os2_cj_stepEig]
  congr 1
  · rw [show (0 : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ from rfl, Walk.pivots_zero]
    simp [Rqc.Cubic.Ct, Rqc.Cubic.Dm, CChannel.pivCt]

/-- the one-step bounds on `ζ_m` used in §6 (from `OneStep.rel`): for `2 ≤ m ≤ d`,
`1 − 1.04κ ≤ ζ_m ≤ 1` and `1 − ζ_m ≤ 1.04 κ(m−1)/d` -/
theorem zeta_bounds (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    1 - 1.04 * Rqc.PowerSums.κ d (Setting.stepC B) ≤ OneStep.zeta B m ∧ OneStep.zeta B m ≤ 1 ∧
      1 - OneStep.zeta B m ≤ 1.04 * Rqc.PowerSums.κ d (Setting.stepC B) * ((m : ℝ) - 1) / d := by
  obtain ⟨η', hη', hz⟩ := OneStep.rel B htr hd m hm hmd hε hp2
  have hρ := CChannel.ρmP_le hd m hm hmd (Setting.stepC B)
  have hε0 : 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) := norm_nonneg _
  have hK : Rqc.PowerSums.ε (Setting.stepC B) ^ 2 / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hη := abs_le.1 (hη'.trans (hρ.trans (by linarith : _ ≤ (0.04 : ℝ))))
  have hκ := (Rqc.PowerSums.κ_pos (by omega) _ hp2).le
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  set κ := Rqc.PowerSums.κ d (Setting.stepC B)
  set A := κ * ((m : ℝ) - 1) / d with hA
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg hκ (by linarith)) (by linarith)
  have hAκ : A ≤ κ := by
    rw [hA, div_le_iff₀ (by linarith)]; nlinarith
  have e : 1.04 * κ * ((m : ℝ) - 1) / d = 1.04 * A := by rw [hA]; ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hη.1, hη.2]

end process

section process1

variable {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

/-- `Ψ₁′ = E[(1+u)² log(1+u)]` for the step matrix -/
def Psi1' : ℝ :=
  ∫ U, (1 + CChannel.pm1u (Setting.stepC B) U) ^ 2 * Real.log (1 + CChannel.pm1u (Setting.stepC B) U)
    ∂haarU

/-- `g₁ = E[(1+u) log(1+u)]` for the step matrix (`OneStep.g1_hasDerivAt`) -/
def g1 : ℝ :=
  ∫ U, (1 + CChannel.pm1u (Setting.stepC B) U) * Real.log (1 + CChannel.pm1u (Setting.stepC B) U)
    ∂haarU

/-- `∂_n ψ_{δ+(n+1)e₁}(A)|_{n=1} = Ψ₁′` (`hasDerivAt_psi_labL_zero`, `OneStep.g1_hasDerivAt`) -/
theorem hasDerivAt_Psi1' (hB : IsUnit B.det) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 1) 0 n) (Setting.stepMat B)) (Psi1' B) 1 := by
  have h := hasDerivAt_psi_labL_zero (Rqc.Spectral.diagonal_posDef (Setting.stepEig_pos B hB))
  have e : (fun n => Rqc.Spectral.psi (labL (k + 1) 0 n) (Setting.stepMat B))
      = fun n => Rqc.Spectral.psi (labL (k + 1) 0 n) (diagonal fun i => (Setting.stepEig B i : ℂ)) :=
    funext fun n => Setting.psi_stepMat B _
  rw [e]
  have hp : ∀ V : UG (k + 1), Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) 0
      = 1 + CChannel.pm1u (Setting.stepC B) V := fun V => by
    rw [show (0 : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ from rfl, Walk.pivots_zero]
    exact OneStep.entry_eq_one_add_u B V
  simp_rw [hp] at h
  exact h

end process1

section process2

variable {k : ℕ} (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)

/-- `Ψ₂′ = E[(1+u) π₂ log π₂]` for the step matrix (`π₂` = Lean pivot `1`) -/
def Psi2' : ℝ :=
  ∫ U, (1 + CChannel.pm1u (Setting.stepC B) U)
      * (piv (Setting.stepC B) 1 (by omega) U * Real.log (piv (Setting.stepC B) 1 (by omega) U)) ∂haarU

/-- `∂_n ψ_{δ+e₁+ne₂}(A)|_{n=1} = Ψ₂′` (`hasDerivAt_psi_labL`, `Setting.psi_stepMat`) -/
theorem hasDerivAt_Psi2' (hB : IsUnit B.det) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 2) 1 n) (Setting.stepMat B)) (Psi2' B) 1 := by
  have h := hasDerivAt_psi_labL (Rqc.Spectral.diagonal_posDef (Setting.stepEig_pos B hB)) 1
    (by simp)
  have e : (fun n => Rqc.Spectral.psi (labL (k + 2) 1 n) (Setting.stepMat B))
      = fun n => Rqc.Spectral.psi (labL (k + 2) 1 n) (diagonal fun i => (Setting.stepEig B i : ℂ)) :=
    funext fun n => Setting.psi_stepMat B _
  rw [e]
  have hp : ∀ V : UG (k + 2), Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) 0
      = 1 + CChannel.pm1u (Setting.stepC B) V := fun V => by
    rw [show (0 : Fin (k + 2)) = ⟨0, Nat.succ_pos (k + 1)⟩ from rfl, Walk.pivots_zero]
    exact OneStep.entry_eq_one_add_u B V
  have hp1 : ∀ V : UG (k + 2), Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) 1
      = piv (Setting.stepC B) 1 (by omega) V := fun V => by
    rw [os2_cj_stepEig]
    rfl
  simp_rw [hp, hp1] at h
  exact h

end process2

/-! ## Lemma P3, second part, on the process -/

/-- scalar core of Lemma P3 (second part), in `a = κ/d²`, `N = κ(m−1)/d`, `P = qκ/(d(d+2))`,
`R = ε²/(1−ε)·N` -/
private theorem os2_theta_core {a N P R e q ζ z : ℝ} (he2 : e ^ 2 ≤ 1 / 1089) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ 1.004 * e ^ 2 / 256) (hN0 : 0 ≤ N)
    (hN : N ≤ 1.004 / 1089) (hP0 : 0 ≤ P) (hP : P ≤ q * a) (hR0 : 0 ≤ R)
    (hR : R ≤ 33 / 32 * e ^ 2 * N) (hζ4 : 0.99904 ≤ ζ) (hζ2 : ζ ≤ 1) (hζN : 1 - ζ ≤ 1.04 * N)
    (hz : |z + a| ≤ P + R) :
    0 < ζ + z ∧ |Real.log ((ζ + z) / ζ) + a| ≤ N * (1.037 * e ^ 2) + a * (1.002 * q + 0.008 * e ^ 2) := by
  have he20 : 0 ≤ e ^ 2 := sq_nonneg e
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨iz, hiz⟩ : ∃ iz, iz = 1 / ζ := ⟨_, rfl⟩
  have hizζ : ζ * iz = 1 := by rw [hiz]; field_simp
  have hiz1 : 1 ≤ iz := by rw [hiz, le_div_iff₀ hζ0]; linarith
  have hiz2 : iz ≤ 1001 / 1000 := by rw [hiz, div_le_iff₀ hζ0]; linarith
  obtain ⟨E, hE_def⟩ : ∃ E, E = z + a := ⟨_, rfl⟩
  have hE : |E| ≤ P + R := by rw [hE_def]; exact hz
  have hzE : z = E - a := by rw [hE_def]; ring
  -- sizes
  have heN : e ^ 2 * N ≤ 1 / 1089 * (1.004 / 1089) := mul_le_mul he2 hN hN0 (by norm_num)
  have hRs : R ≤ 0.00002 := by linarith
  have has : a ≤ 0.00001 := by linarith
  have hqa : q * a ≤ a := mul_le_of_le_one_left ha0 hq1
  have hzs : |z| ≤ 0.00004 := by
    rw [hzE]; refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg ha0]; linarith
  obtain ⟨y, hy_def⟩ : ∃ y, y = z * iz := ⟨_, rfl⟩
  have hys : |y| ≤ 1 / 2 := by
    rw [hy_def, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < iz)]
    have := mul_le_mul hzs hiz2 (by linarith) (by norm_num)
    linarith
  have hpos : 0 < ζ + z := by linarith [(abs_le.1 hzs).1]
  refine ⟨hpos, ?_⟩
  have hθ : (ζ + z) / ζ = 1 + y := by
    rw [hy_def, hiz]; field_simp
  rw [hθ]
  have hr := Rqc.abs_r_le_sq y (by linarith [(abs_le.1 hys).1])
  -- the linear part
  have hlin : y + a = E * iz - a * (1 - ζ) * iz := by
    rw [hy_def, hE_def]
    have : a * ζ * iz = a := by rw [mul_assoc, hizζ, mul_one]
    linear_combination -this
  have hl1 : |E * iz| ≤ (P + R) * (1001 / 1000) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < iz)]
    exact mul_le_mul hE hiz2 (by linarith) (add_nonneg hP0 hR0)
  have h1ζ : 0 ≤ 1 - ζ := by linarith
  have hl20 : 0 ≤ a * (1 - ζ) * iz := mul_nonneg (mul_nonneg ha0 h1ζ) (by linarith)
  have hl2 : a * (1 - ζ) * iz ≤ a * (1.04 * N) * (1001 / 1000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hζN ha0) hiz2 (by linarith)
      (mul_nonneg ha0 (by linarith))
  have hlin' : |y + a| ≤ (P + R) * (1001 / 1000) + a * (1.04 * N) * (1001 / 1000) := by
    rw [hlin]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hl20]; linarith
  -- the quadratic part
  have hy2 : y ^ 2 ≤ 1.002001 * z ^ 2 := by
    rw [hy_def, mul_pow]
    have : iz ^ 2 ≤ (1001 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) hiz2 2
    have := mul_le_mul_of_nonneg_left this (sq_nonneg z)
    have e1 : ((1001 : ℝ) / 1000) ^ 2 = 1.002001 := by norm_num
    rw [e1] at this
    linarith
  have hE2 : E ^ 2 ≤ 2 * P ^ 2 + 2 * R ^ 2 := by
    have : E ^ 2 ≤ (P + R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    have e1 : 2 * P ^ 2 + 2 * R ^ 2 - (P + R) ^ 2 = (P - R) ^ 2 := by ring
    linarith [sq_nonneg (P - R)]
  have hz2 : z ^ 2 ≤ 2 * a ^ 2 + 4 * P ^ 2 + 4 * R ^ 2 := by
    have e1 : 2 * E ^ 2 + 2 * a ^ 2 - (E - a) ^ 2 = (E + a) ^ 2 := by ring
    rw [hzE]; linarith [sq_nonneg (E + a)]
  have hP2 : P ^ 2 ≤ 0.00001 * (q * a) := by
    have h1 : P ^ 2 ≤ (q * a) ^ 2 := pow_le_pow_left₀ hP0 hP 2
    have h2 : (q * a) ^ 2 ≤ (q * a) * 0.00001 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hqa.trans has) (mul_nonneg hq0 ha0)
    linarith
  have hR2 : R ^ 2 ≤ 0.000002 * (e ^ 2 * N) := by
    have h1 : R ^ 2 ≤ (33 / 32 * e ^ 2 * N) ^ 2 := pow_le_pow_left₀ hR0 hR 2
    have h2 : (33 / 32 * e ^ 2 * N) ^ 2 = (e ^ 2 * N) * ((33 / 32) ^ 2 * (e ^ 2 * N)) := by ring
    have h3 : (33 / 32) ^ 2 * (e ^ 2 * N) ≤ 0.000002 := by linarith
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg he20 hN0)
    linarith
  have ha2 : a ^ 2 ≤ a * (1.004 * e ^ 2 / 256) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left ha ha0
  have haN : a * N ≤ N * (1.004 * e ^ 2 / 256) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha hN0
  -- assemble
  have hsplit : Real.log (1 + y) + a = (Real.log (1 + y) - y) + (y + a) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have k1 : |Real.log (1 + y) - y| ≤ 1.002001 * (2 * (a * (1.004 * e ^ 2 / 256))
      + 4 * (0.00001 * (q * a)) + 4 * (0.000002 * (e ^ 2 * N))) := by
    have : z ^ 2 ≤ 2 * (a * (1.004 * e ^ 2 / 256)) + 4 * (0.00001 * (q * a))
        + 4 * (0.000002 * (e ^ 2 * N)) := by linarith
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1.002001)
    linarith
  have k2 : |y + a| ≤ (q * a + 33 / 32 * e ^ 2 * N) * (1001 / 1000)
      + 1.04 * (N * (1.004 * e ^ 2 / 256)) * (1001 / 1000) := by
    have : (P + R) * (1001 / 1000) ≤ (q * a + 33 / 32 * e ^ 2 * N) * (1001 / 1000) := by
      have := add_le_add hP hR; linarith
    have e1 : a * (1.04 * N) * (1001 / 1000) = 1.04 * (a * N) * (1001 / 1000) := by ring
    linarith
  have n1 : 0 ≤ e ^ 2 * N := mul_nonneg he20 hN0
  have n2 : 0 ≤ q * a := mul_nonneg hq0 ha0
  have n3 : 0 ≤ a * e ^ 2 := mul_nonneg ha0 he20
  linarith only [k1, k2, n1, n2, n3]

/-- **Lemma P3**, second part: for `3 ≤ m ≤ d` (1-indexed), `Ψ_m, ζ_m > 0` and `θ_m = Ψ_m/ζ_m`
satisfies `|t log θ_m + τ/d²| ≤ (τ(m−1)/d)·1.037ε² + (τ/d²)(1.002q + 0.008ε²)`
(`d ≥ 16`, `ε ≤ 1/33`; `Ψ_m = ζ_m + E[u x_m]`, `P3`, `zeta_bounds`, `|log θ − (θ−1)| ≤ (θ−1)²` for
`|θ − 1| ≤ 1/2`). -/
theorem P3_theta (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (m : ℕ) (hm : 3 ≤ m) (hmd : m ≤ d) :
    let κ := Rqc.PowerSums.κ d (Setting.stepC B)
    let τ := κ * t
    let ε := Rqc.PowerSums.ε (Setting.stepC B)
    let q := |Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2
    0 < Psi B m ∧ 0 < OneStep.zeta B m ∧
      |t * Real.log (Psi B m / OneStep.zeta B m) + τ / (d : ℝ) ^ 2|
        ≤ τ * ((m : ℝ) - 1) / d * (1.037 * ε ^ 2) + τ / (d : ℝ) ^ 2 * (1.002 * q + 0.008 * ε ^ 2) := by
  intro κ τ ε q
  clear hB
  set c := Setting.stepC B with hc
  have hc0 : ∑ i, c i = 0 := Setting.sum_stepC B htr
  have hε0 : 0 ≤ ε := norm_nonneg c
  have hε1 : ε < 1 := by linarith
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  have hqe : q ≤ ε := by
    rw [div_le_iff₀ hp2]; exact Rqc.PowerSums.abs_p3_le c
  have hκ0 : 0 ≤ κ := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hκ : κ ≤ 1.004 * ε ^ 2 := Rqc.PowerSums.κ_le_eps hd c
  have he2 : ε ^ 2 ≤ 1 / 1089 := by
    have := mul_le_mul hε hε hε0 (by norm_num); nlinarith
  have hD : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  obtain ⟨hz1, hz2, hz3⟩ := zeta_bounds B htr (by omega) hε hp2 m (by omega) hmd
  -- `Ψ_m = ζ_m + E[u x_m]`
  obtain ⟨z, hz⟩ : ∃ z, z = ∫ U, (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re
      * (piv c (m - 1) (by omega) U - 1) ∂haarU := ⟨_, rfl⟩
  have hP3 := P3 c (by omega) hc0 hε hp2 (m - 1) (by omega) (by omega)
  rw [← hz] at hP3
  have hΨ : Psi B m = OneStep.zeta B m + z := by
    have huc : Continuous fun U : UG d => (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re :=
      Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c _ _)
    have hπc := os2_continuous_piv c hε1 (m - 1) (by omega)
    have Eu : ∫ U, (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re ∂haarU = 0 :=
      Rqc.Cubic.E_diag hc0 _
    have i1 : Integrable (fun U => piv c (m - 1) (by omega) U) haarU :=
      CChannel.pivR_integrable_of_continuous hπc
    have i2 : Integrable (fun U => (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re
        * (piv c (m - 1) (by omega) U - 1)) haarU :=
      CChannel.pivR_integrable_of_continuous (huc.mul (hπc.sub continuous_const))
    have i3 : Integrable (fun U => (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re) haarU :=
      CChannel.pivR_integrable_of_continuous huc
    have i12 : Integrable (fun U => piv c (m - 1) (by omega) U
        + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re * (piv c (m - 1) (by omega) U - 1)) haarU :=
      i1.add i2
    calc Psi B m = ∫ U, (1 + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
          * piv c (m - 1) (by omega) U ∂haarU := Psi_eq_integral B m (by omega) hmd
      _ = ∫ U, ((piv c (m - 1) (by omega) U + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re
          * (piv c (m - 1) (by omega) U - 1)) + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
            ∂haarU := integral_congr_ae (ae_of_all _ fun U => by ring)
      _ = OneStep.zeta B m + z := by
        rw [integral_add i12 i3, integral_add i1 i2, Eu, add_zero, hz,
          zeta_eq_integral B m (by omega) hmd]
  -- the scalar core
  have hcast : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hP3
  have hMD : (m : ℝ) - 1 ≤ d := by linarith
  have hN : κ * ((m : ℝ) - 1) / d ≤ κ := by
    rw [div_le_iff₀ hD0]; exact mul_le_mul_of_nonneg_left hMD hκ0
  obtain ⟨h0, hcore⟩ := os2_theta_core (a := κ / (d : ℝ) ^ 2) (N := κ * ((m : ℝ) - 1) / d)
    (P := q * κ / ((d : ℝ) * ((d : ℝ) + 2))) (R := ε ^ 2 / (1 - ε) * (κ * ((m : ℝ) - 1) / d))
    (ζ := OneStep.zeta B m) (z := z) he2 hq0 (by linarith) (by positivity)
    (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (256 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith)
    (by have : 0 ≤ (m : ℝ) - 1 := by linarith
        positivity)
    (hN.trans (hκ.trans (by linarith))) (by positivity)
    (by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hq0
      exact div_le_div_of_nonneg_left hκ0 (by positivity) (by nlinarith))
    (by
      have : 0 < 1 - ε := by linarith
      have : 0 ≤ (m : ℝ) - 1 := by linarith
      positivity)
    (by
      have h1 : ε ^ 2 / (1 - ε) ≤ 33 / 32 * ε ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have : 0 ≤ κ * ((m : ℝ) - 1) / d := by
        have : 0 ≤ (m : ℝ) - 1 := by linarith
        positivity
      have := mul_le_mul_of_nonneg_right h1 this
      linarith)
    (by linarith) hz2
    (by linarith [show 1.04 * κ * ((m : ℝ) - 1) / d = 1.04 * (κ * ((m : ℝ) - 1) / d) by ring])
    hP3
  have hζ0 : 0 < OneStep.zeta B m := by linarith
  refine ⟨by rw [hΨ]; exact h0, hζ0, ?_⟩
  rw [hΨ]
  have hτ : τ = κ * t := rfl
  have e1 : (t : ℝ) * Real.log ((OneStep.zeta B m + z) / OneStep.zeta B m) + τ / (d : ℝ) ^ 2
      = t * (Real.log ((OneStep.zeta B m + z) / OneStep.zeta B m) + κ / (d : ℝ) ^ 2) := by
    rw [hτ]; ring
  have e2 : τ * ((m : ℝ) - 1) / d * (1.037 * ε ^ 2) + τ / (d : ℝ) ^ 2 * (1.002 * q + 0.008 * ε ^ 2)
      = t * (κ * ((m : ℝ) - 1) / d * (1.037 * ε ^ 2)
          + κ / (d : ℝ) ^ 2 * (1.002 * q + 0.008 * ε ^ 2)) := by
    rw [hτ]; ring
  rw [e1, e2, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg t)

/-! ## The `m = 1` term in `q`-form -/

/-- `τ(d−1)ρ₁/(2d²) ≤ τq/(3d²) + τε²/(10d)` (`ρ₁ = CChannel.ρ₁P`; `ε ≤ 1/33`) -/
theorem ρ₁P_term_q (hd : 1 ≤ d) (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p c 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ * ((d : ℝ) - 1) * CChannel.ρ₁P d c / (2 * (d : ℝ) ^ 2)
      ≤ τ * (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) / (3 * (d : ℝ) ^ 2)
        + τ * Rqc.PowerSums.ε c ^ 2 / (10 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ Rqc.PowerSums.ε c := norm_nonneg c
  set e := Rqc.PowerSums.ε c with he
  set q : ℝ := |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 with hq
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  set a : ℝ := 2 * q / (3 * (d + 2)) with ha
  set X : ℝ := e ^ 2 / (6 * (1 - e) ^ 3) with hX
  have hρ : CChannel.ρ₁P d c = a + X := rfl
  have h1e : (32 / 33 : ℝ) ≤ 1 - e := by linarith
  have hX5 : X ≤ e ^ 2 / 5 := by
    rw [hX]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    have : (32 / 33 : ℝ) ^ 3 ≤ (1 - e) ^ 3 := pow_le_pow_left₀ (by norm_num) h1e 3
    nlinarith
  have hX0 : 0 ≤ X := by
    rw [hX]; have : 0 < 1 - e := by linarith
    positivity
  rw [hρ]
  have hd0 : (0 : ℝ) < d := by linarith
  have e1 : τ * ((d : ℝ) - 1) * (a + X) / (2 * (d : ℝ) ^ 2)
      = τ * (((d : ℝ) - 1) * a) / (2 * (d : ℝ) ^ 2) + τ * (((d : ℝ) - 1) * X) / (2 * (d : ℝ) ^ 2) := by
    ring
  rw [e1]
  have hda : ((d : ℝ) - 1) * a ≤ 2 * q / 3 := by
    rw [ha, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have t1 : τ * (((d : ℝ) - 1) * a) / (2 * (d : ℝ) ^ 2) ≤ τ * q / (3 * (d : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hda hτ
    nlinarith [sq_nonneg (d : ℝ)]
  have t2 : τ * (((d : ℝ) - 1) * X) / (2 * (d : ℝ) ^ 2) ≤ τ * e ^ 2 / (10 * d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((d : ℝ) - 1) * X ≤ d * (e ^ 2 / 5) :=
      mul_le_mul (by linarith) hX5 hX0 hd0.le
    have h2 := mul_le_mul_of_nonneg_left h1 hτ
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 10 * d)
    nlinarith
  linarith

end Rate
