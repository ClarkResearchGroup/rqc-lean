import ExactEntropy.Rate2.Deriv3a
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments
import RqcLean.Haar.Twirl3

/-!
# Helpers for `Rate2/Deriv3.lean`, part b: Haar integration (Lemma 5.3 of rate_note2, l. 510–582)

For `c : Fin (k+3) → ℝ` with `Σ c = 0`, `ε ≤ 1/33`, `C̃ = Rqc.Cubic.Ct c U`, `π_m = Rate.piv c m`:
* infrastructure: `d3_assemble` (`|∫f − ∫P| ≤ ∫Q` from `|f − P| ≤ Q`), column norms `d3_col`
  (`C̃_jj² + |C̃_ij|² ≤ ε²`), `d3_diag`, continuity of pivots `d3_cont_piv`, the second pivot
  `d3_piv_one` (`π₁ = 1 + w − |c|²/(1+u)`), `d3_D_pivot` (`π₂ = 1 + (s − b + Q − R)`, pivot identity);
* the five integral bounds `d3_asmA`, `d3_asmB`, `d3_asmC`, `d3_asmD`, `d3_asmE`: the pointwise bounds
  of `Deriv3a` integrated against the degree-`≤ 3` moments of `HaarMoments3` (`E_h3`, `E_k3`, `E_g3`,
  `E_uw`, `E_offdiag`, `E_det3`). `d3_asmD` uses `OneStep3.piv_prod_three`
  (`Δ₂x₂ = Δ₃ − Δ₂`).
-/

open Rqc.DiagMoments (E_det3 E_g3 E_h3 E_k3 E_offdiag E_uw det3 g3 h3 k3 omg)
open MeasureTheory Matrix Rqc Real

noncomputable section

namespace Rate2

/-! ## Haar integration: infrastructure -/

section haar

variable {k : ℕ}

theorem d3_int {f : UG (k + 3) → ℝ} (hf : Continuous f) : Integrable f haarU :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `|∫f − ∫P| ≤ ∫Q` from `|f − P| ≤ Q` pointwise -/
theorem d3_assemble {f P Q : UG (k + 3) → ℝ} (hf : Continuous f) (hP : Continuous P)
    (hQ : Continuous Q) (h : ∀ U, |f U - P U| ≤ Q U) :
    |∫ U, f U ∂haarU - ∫ U, P U ∂haarU| ≤ ∫ U, Q U ∂haarU := by
  rw [← integral_sub (d3_int hf) (d3_int hP)]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (d3_int (hf.sub hP)).abs (d3_int hQ) h)

/-- two-sided version -/
theorem d3_assemble2 {f P Q : UG (k + 3) → ℝ} (hf : Continuous f) (hP : Continuous P)
    (hQ : Continuous Q) (h0 : ∀ U, 0 ≤ f U - P U) (h1 : ∀ U, f U - P U ≤ Q U) :
    0 ≤ ∫ U, f U ∂haarU - ∫ U, P U ∂haarU ∧ ∫ U, f U ∂haarU - ∫ U, P U ∂haarU ≤ ∫ U, Q U ∂haarU := by
  rw [← integral_sub (d3_int hf) (d3_int hP)]
  exact ⟨integral_nonneg h0, integral_mono (d3_int (hf.sub hP)) (d3_int hQ) h1⟩

variable (c : Fin (k + 3) → ℝ)

theorem d3_diag (U : UG (k + 3)) (j : Fin (k + 3)) : |(Rqc.Cubic.Ct c U j j).re| ≤ Rqc.PowerSums.ε c :=
  CChannel.pivA_diag_re_le U c (Rqc.PowerSums.abs_le_eps c) j

theorem d3_norm_symm (U : UG (k + 3)) (i j : Fin (k + 3)) :
    ‖Rqc.Cubic.Ct c U i j‖ = ‖Rqc.Cubic.Ct c U j i‖ := by
  rw [← Rqc.Cubic.Ct_star c U i j, norm_star]

/-- column norms: `C̃_jj² + |C̃_ij|² ≤ ε²` for `i ≠ j` -/
theorem d3_col (U : UG (k + 3)) {i j : Fin (k + 3)} (hij : i ≠ j) :
    (Rqc.Cubic.Ct c U j j).re ^ 2 + ‖Rqc.Cubic.Ct c U i j‖ ^ 2 ≤ Rqc.PowerSums.ε c ^ 2 := by
  have h := CChannel.pivA_mulVec_normSq_le U c (Rqc.PowerSums.abs_le_eps c) (Pi.single j 1)
  have hs : ∑ l, ‖(Pi.single j (1 : ℂ) : Fin (k + 3) → ℂ) l‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp
  rw [hs, mul_one, Matrix.mulVec_single_one] at h
  have hsub : ‖Rqc.Cubic.Ct c U j j‖ ^ 2 + ‖Rqc.Cubic.Ct c U i j‖ ^ 2
      ≤ ∑ l, ‖(CChannel.pivCt U c).col j l‖ ^ 2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, i})
      (f := fun l => ‖(CChannel.pivCt U c).col j l‖ ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair (Ne.symm hij)] at this
    exact this
  have hjj : ‖Rqc.Cubic.Ct c U j j‖ ^ 2 = (Rqc.Cubic.Ct c U j j).re ^ 2 := by
    conv_lhs => rw [← Rqc.Cubic.Ct_diag_real (c := c) U j]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

theorem d3_cont_piv (hε : Rqc.PowerSums.ε c < 1) (m : ℕ) (hm : m < k + 3) :
    Continuous (Rate.piv c m hm) := by
  have := CChannel.pivA_continuous_schurPivot c (Rqc.PowerSums.abs_le_eps c) hε m hm
  simp only [CChannel.pivA_cj_one_add] at this
  exact this

theorem d3_cont_re (i j : Fin (k + 3)) : Continuous fun U : UG (k + 3) => (Rqc.Cubic.Ct c U i j).re :=
  Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c i j)

theorem d3_cont_nsq (i j : Fin (k + 3)) :
    Continuous fun U : UG (k + 3) => ‖Rqc.Cubic.Ct c U i j‖ ^ 2 :=
  (continuous_norm.comp (Rqc.Cubic.continuous_Ct_apply c i j)).pow 2

/-- the second pivot explicitly: `π₂(M) = Re(M₂₂ − conj(M₁₂) M₀₀⁻¹ M₁₂)` -/
private theorem d3_schurPivot_one (M : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ) :
    Rqc.schurPivot 1 (by omega) M = (M 1 1 - star (M 0 1) * (M 0 0)⁻¹ * M 0 1).re := by
  unfold Rqc.schurPivot
  have hinv : (Rqc.topLeft 1 (by omega) M)⁻¹ = (M 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv']
    rfl
  rw [hinv]
  simp [dotProduct, Rqc.colAbove, Matrix.smul_mulVec, mul_assoc]

/-- `π₂(I + C̃) = 1 + w − |c|²/(1+u)` -/
theorem d3_piv_one (U : UG (k + 3)) :
    Rate.piv c 1 (by omega) U = 1 + (Rqc.Cubic.Ct c U 1 1).re
      - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re) := by
  unfold Rate.piv
  rw [d3_schurPivot_one]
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

end haar

section asm
variable {k : ℕ} (c : Fin (k + 3) → ℝ)

/-- `κ ℓ_a = (5/2) y` etc. -/
theorem d3_yP : Rqc.DiagMoments.yP (k + 3) c = Rqc.PowerSums.κ (k + 3) c * (((k + 3 : ℕ) : ℝ) - 1) / ((k + 3 : ℕ) : ℝ) ^ 2 := by
  unfold Rqc.DiagMoments.yP Rqc.PowerSums.κ
  have hD : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 : ((k + 3 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((k + 3 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem d3_asmA (hc0 : ∑ i, c i = 0) (hε : Rqc.PowerSums.ε c ≤ 1 / 33) :
    0 ≤ (∫ U, (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 3 * Real.log (1 + (Rqc.Cubic.Ct c U 0 0).re) ∂haarU)
        - Rqc.PowerSums.κ (k + 3) c * ellA ((k + 3 : ℕ) : ℝ) - 11 / 6 * h3 (k + 3) c
      ∧ (∫ U, (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 3 * Real.log (1 + (Rqc.Cubic.Ct c U 0 0).re) ∂haarU)
          - Rqc.PowerSums.κ (k + 3) c * ellA ((k + 3 : ℕ) : ℝ) - 11 / 6 * h3 (k + 3) c
        ≤ Rqc.PowerSums.ε c ^ 2 / (4 * (1 - Rqc.PowerSums.ε c)) * Rqc.DiagMoments.yP (k + 3) c := by
  set e := Rqc.PowerSums.ε c with he
  have hu : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 0 0).re| ≤ e := fun U => d3_diag c U 0
  have hpos : ∀ U : UG (k + 3), 0 < 1 + (Rqc.Cubic.Ct c U 0 0).re := fun U => by
    linarith [(abs_le.1 (hu U)).1]
  have hcu := d3_cont_re c 0 0
  have hf : Continuous fun U : UG (k + 3) =>
      (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 3 * Real.log (1 + (Rqc.Cubic.Ct c U 0 0).re) :=
    ((continuous_const.add hcu).pow 3).mul ((continuous_const.add hcu).log fun U => (hpos U).ne')
  have h := d3_assemble2 hf
    (P := fun U => (Rqc.Cubic.Ct c U 0 0).re + 5 / 2 * (Rqc.Cubic.Ct c U 0 0).re ^ 2
      + 11 / 6 * (Rqc.Cubic.Ct c U 0 0).re ^ 3)
    (Q := fun U => e ^ 2 / (4 * (1 - e)) * (Rqc.Cubic.Ct c U 0 0).re ^ 2) (by fun_prop) (by fun_prop)
    (fun U => (d3_ptA hε (hu U)).1) (fun U => (d3_ptA hε (hu U)).2)
  have hd3 : 3 ≤ k + 3 := by omega
  have hP : ∫ U, ((Rqc.Cubic.Ct c U 0 0).re + 5 / 2 * (Rqc.Cubic.Ct c U 0 0).re ^ 2
      + 11 / 6 * (Rqc.Cubic.Ct c U 0 0).re ^ 3) ∂haarU
      = 5 / 2 * Rqc.DiagMoments.yP (k + 3) c + 11 / 6 * h3 (k + 3) c := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_const_mul]
    rw [Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag_sq hc0 (by omega), E_h3 hc0 hd3]
    unfold Rqc.DiagMoments.yP; ring
  have hQ : ∫ U, e ^ 2 / (4 * (1 - e)) * (Rqc.Cubic.Ct c U 0 0).re ^ 2 ∂haarU
      = e ^ 2 / (4 * (1 - e)) * Rqc.DiagMoments.yP (k + 3) c := by
    rw [integral_const_mul, Rqc.Cubic.E_diag_sq hc0 (by omega)]; rfl
  have hκ : Rqc.PowerSums.κ (k + 3) c * ellA ((k + 3 : ℕ) : ℝ) = 5 / 2 * Rqc.DiagMoments.yP (k + 3) c := by
    rw [d3_yP]; unfold ellA
    have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hP, hQ] at h
  rw [hκ]
  constructor <;> linarith [h.1, h.2]

theorem d3_Eg3' (hc0 : ∑ i, c i = 0) {a b : Fin (k + 3)} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U b b).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2 ∂haarU = g3 (k + 3) c := by
  rw [← E_g3 hc0 (by omega) hab.symm]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  rw [d3_norm_symm c U a b]

theorem d3_y_le : Rqc.DiagMoments.yP (k + 3) c ≤ omg (k + 3) c := by
  unfold Rqc.DiagMoments.yP omg Rqc.PowerSums.κ
  have hp := Rqc.PowerSums.p2_nonneg c
  have hD : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [div_div, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith

theorem d3_omg_nonneg : 0 ≤ omg (k + 3) c := by
  unfold omg Rqc.PowerSums.κ
  have hp := Rqc.PowerSums.p2_nonneg c
  have hD : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have : 0 ≤ ((k + 3 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  positivity

private theorem d3_h01 : (0 : Fin (k + 3)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp at this
private theorem d3_h02 : (0 : Fin (k + 3)) ≠ 2 := by
  intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 2 < k + 3)] at this
private theorem d3_h12 : (1 : Fin (k + 3)) ≠ 2 := by
  intro h; have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 2 < k + 3), Nat.mod_eq_of_lt (by omega : 1 < k + 3)] at this

/-- `E[u w] = −κ/d²` written with `ω`-free constants -/
theorem d3_asmC (hc0 : ∑ i, c i = 0) (hε : Rqc.PowerSums.ε c ≤ 1 / 33) :
    |(∫ U, (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2 * Rate.piv c 1 (by omega) U
        * Real.log (1 + (Rqc.Cubic.Ct c U 0 0).re) ∂haarU)
        - Rqc.PowerSums.κ (k + 3) c * ellC ((k + 3 : ℕ) : ℝ)
        - (h3 (k + 3) c / 3 + 3 / 2 * k3 (k + 3) c - g3 (k + 3) c)|
      ≤ 0.93 * Rqc.PowerSums.ε c ^ 2 * omg (k + 3) c := by
  set e := Rqc.PowerSums.ε c with he
  have hd3 : 3 ≤ k + 3 := by omega
  have hu : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 0 0).re| ≤ e := fun U => d3_diag c U 0
  have hw : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 1 1).re| ≤ e := fun U => d3_diag c U 1
  have hpos : ∀ U : UG (k + 3), 0 < 1 + (Rqc.Cubic.Ct c U 0 0).re := fun U => by
    linarith [(abs_le.1 (hu U)).1]
  have hcu := d3_cont_re c 0 0
  have hcw := d3_cont_re c 1 1
  have hca := d3_cont_nsq c 0 1
  have hfe : (fun U => (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2 * Rate.piv c 1 (by omega) U
        * Real.log (1 + (Rqc.Cubic.Ct c U 0 0).re))
      = fun U => (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2 * (1 + (Rqc.Cubic.Ct c U 1 1).re
        - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re))
        * Real.log (1 + (Rqc.Cubic.Ct c U 0 0).re) := by
    funext U; rw [d3_piv_one]
  rw [hfe]
  have hf : Continuous fun U : UG (k + 3) => (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2
      * (1 + (Rqc.Cubic.Ct c U 1 1).re
        - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re))
      * Real.log (1 + (Rqc.Cubic.Ct c U 0 0).re) :=
    (((continuous_const.add hcu).pow 2).mul ((continuous_const.add hcw).sub
      (hca.div (continuous_const.add hcu) fun U => (hpos U).ne'))).mul
      ((continuous_const.add hcu).log fun U => (hpos U).ne')
  have h := d3_assemble hf
    (P := fun U => (Rqc.Cubic.Ct c U 0 0).re + 3 / 2 * (Rqc.Cubic.Ct c U 0 0).re ^ 2
      + (Rqc.Cubic.Ct c U 0 0).re ^ 3 / 3
      + (Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re
      + 3 / 2 * ((Rqc.Cubic.Ct c U 0 0).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re)
      - (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2)
    (Q := fun U => e ^ 2 * (0.4247 * (Rqc.Cubic.Ct c U 0 0).re ^ 2
      + 0.5052 * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2)) (by fun_prop) (by fun_prop)
    (fun U => d3_ptC hε (hu U) (hw U) (sq_nonneg _))
  have hP : ∫ U, ((Rqc.Cubic.Ct c U 0 0).re + 3 / 2 * (Rqc.Cubic.Ct c U 0 0).re ^ 2
      + (Rqc.Cubic.Ct c U 0 0).re ^ 3 / 3
      + (Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re
      + 3 / 2 * ((Rqc.Cubic.Ct c U 0 0).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re)
      - (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2) ∂haarU
      = 3 / 2 * Rqc.DiagMoments.yP (k + 3) c + h3 (k + 3) c / 3 - Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2
        + 3 / 2 * k3 (k + 3) c - g3 (k + 3) c := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_sub,
      integral_const_mul, integral_div]
    rw [Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag_sq hc0 (by omega), E_h3 hc0 hd3,
      E_uw hc0 (by omega) d3_h01, E_k3 hc0 hd3 d3_h01, E_g3 hc0 hd3 d3_h01]
    unfold Rqc.DiagMoments.yP; ring
  have hQ : ∫ U, e ^ 2 * (0.4247 * (Rqc.Cubic.Ct c U 0 0).re ^ 2
      + 0.5052 * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2) ∂haarU
      = e ^ 2 * (0.4247 * Rqc.DiagMoments.yP (k + 3) c + 0.5052 * omg (k + 3) c) := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_const_mul]
    rw [Rqc.Cubic.E_diag_sq hc0 (by omega), E_offdiag hc0 (by omega) d3_h01]; rfl
  have hκ : Rqc.PowerSums.κ (k + 3) c * ellC ((k + 3 : ℕ) : ℝ)
      = 3 / 2 * Rqc.DiagMoments.yP (k + 3) c - Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2 := by
    rw [d3_yP]; unfold ellC
    have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hP, hQ] at h
  rw [hκ]
  have hy := d3_y_le c
  have hy0 : 0 ≤ Rqc.DiagMoments.yP (k + 3) c := by
    unfold Rqc.DiagMoments.yP; have := Rqc.PowerSums.p2_nonneg c; positivity
  have hfin : e ^ 2 * (0.4247 * Rqc.DiagMoments.yP (k + 3) c + 0.5052 * omg (k + 3) c)
      ≤ 0.93 * e ^ 2 * omg (k + 3) c := by
    have := mul_le_mul_of_nonneg_left hy (sq_nonneg e)
    nlinarith [mul_nonneg (sq_nonneg e) (d3_omg_nonneg c)]
  refine le_trans (le_of_eq ?_) (h.trans hfin)
  congr 1; ring

theorem d3_asmB (hc0 : ∑ i, c i = 0) (hε : Rqc.PowerSums.ε c ≤ 1 / 33) :
    |(∫ U, (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2
        * (Rate.piv c 1 (by omega) U * Real.log (Rate.piv c 1 (by omega) U)) ∂haarU)
        - Rqc.PowerSums.κ (k + 3) c * ellB ((k + 3 : ℕ) : ℝ)
        - (-2 * g3 (k + 3) c + 2 * k3 (k + 3) c - h3 (k + 3) c / 6)|
      ≤ 2.5 * Rqc.PowerSums.ε c ^ 2 * omg (k + 3) c := by
  set e := Rqc.PowerSums.ε c with he
  have hd3 : 3 ≤ k + 3 := by omega
  have hu : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 0 0).re| ≤ e := fun U => d3_diag c U 0
  have hw : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 1 1).re| ≤ e := fun U => d3_diag c U 1
  have hua : ∀ U : UG (k + 3), (Rqc.Cubic.Ct c U 0 0).re ^ 2 + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 ≤ e ^ 2 :=
    fun U => by rw [d3_norm_symm c U 0 1]; exact d3_col c U d3_h01.symm
  have hwa : ∀ U : UG (k + 3), (Rqc.Cubic.Ct c U 1 1).re ^ 2 + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 ≤ e ^ 2 :=
    fun U => d3_col c U d3_h01
  have hcp := d3_cont_piv c (by linarith) 1 (by omega)
  have hppos : ∀ U : UG (k + 3), 0 < Rate.piv c 1 (by omega) U := fun U =>
    by linarith [(CChannel.pivA_schurPivot_mem U c (Rqc.PowerSums.abs_le_eps c)
      (by linarith : Rqc.PowerSums.ε c ≤ 1 / 4) 1 (by omega)).1]
  have hf : Continuous fun U : UG (k + 3) => (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2
      * (Rate.piv c 1 (by omega) U * Real.log (Rate.piv c 1 (by omega) U)) :=
    ((continuous_const.add (d3_cont_re c 0 0)).pow 2).mul (hcp.mul (hcp.log fun U => (hppos U).ne'))
  have h := d3_assemble hf
    (P := fun U => (Rqc.Cubic.Ct c U 1 1).re + 2 * ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re)
      - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 + (Rqc.Cubic.Ct c U 0 0).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re
      - (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2 / 2
      + (Rqc.Cubic.Ct c U 1 1).re ^ 2 * (Rqc.Cubic.Ct c U 0 0).re
      - (Rqc.Cubic.Ct c U 1 1).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 - (Rqc.Cubic.Ct c U 1 1).re ^ 3 / 6)
    (Q := fun U => e ^ 2 * (1.048 * (((Rqc.Cubic.Ct c U 0 0).re ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2) / 2
      + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2) + 0.367 * (Rqc.Cubic.Ct c U 1 1).re ^ 2)) (by fun_prop)
      (by fun_prop)
    (fun U => by rw [d3_piv_one]; exact d3_ptB hε (hu U) (hw U) (sq_nonneg _) (hua U) (hwa U))
  have hP : ∫ U, ((Rqc.Cubic.Ct c U 1 1).re + 2 * ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re)
      - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 + (Rqc.Cubic.Ct c U 0 0).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re
      - (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2 / 2
      + (Rqc.Cubic.Ct c U 1 1).re ^ 2 * (Rqc.Cubic.Ct c U 0 0).re
      - (Rqc.Cubic.Ct c U 1 1).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 - (Rqc.Cubic.Ct c U 1 1).re ^ 3 / 6) ∂haarU
      = -2 * (Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2) - omg (k + 3) c + Rqc.DiagMoments.yP (k + 3) c / 2
        + (-2 * g3 (k + 3) c + 2 * k3 (k + 3) c - h3 (k + 3) c / 6) := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_sub,
      integral_const_mul, integral_div]
    rw [Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag_sq hc0 (by omega), E_h3 hc0 hd3,
      E_uw hc0 (by omega) d3_h01, E_k3 hc0 hd3 d3_h01, E_k3 hc0 hd3 d3_h01.symm,
      E_g3 hc0 hd3 d3_h01, d3_Eg3' c hc0 d3_h01, E_offdiag hc0 (by omega) d3_h01]
    unfold Rqc.DiagMoments.yP; ring
  have hQ : ∫ U, e ^ 2 * (1.048 * (((Rqc.Cubic.Ct c U 0 0).re ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2) / 2
      + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2) + 0.367 * (Rqc.Cubic.Ct c U 1 1).re ^ 2) ∂haarU
      = e ^ 2 * (1.048 * ((Rqc.DiagMoments.yP (k + 3) c + Rqc.DiagMoments.yP (k + 3) c) / 2 + omg (k + 3) c)
        + 0.367 * Rqc.DiagMoments.yP (k + 3) c) := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_const_mul,
      integral_div]
    rw [Rqc.Cubic.E_diag_sq hc0 (by omega), Rqc.Cubic.E_diag_sq hc0 (by omega),
      E_offdiag hc0 (by omega) d3_h01]; rfl
  have hκ : Rqc.PowerSums.κ (k + 3) c * ellB ((k + 3 : ℕ) : ℝ)
      = -2 * (Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2) - omg (k + 3) c
        + Rqc.DiagMoments.yP (k + 3) c / 2 := by
    rw [d3_yP]; unfold ellB omg
    have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hP, hQ] at h
  rw [hκ]
  have hy := d3_y_le c
  have hfin : e ^ 2 * (1.048 * ((Rqc.DiagMoments.yP (k + 3) c + Rqc.DiagMoments.yP (k + 3) c) / 2 + omg (k + 3) c)
        + 0.367 * Rqc.DiagMoments.yP (k + 3) c) ≤ 2.5 * e ^ 2 * omg (k + 3) c := by
    have := mul_le_mul_of_nonneg_left hy (sq_nonneg e)
    nlinarith [mul_nonneg (sq_nonneg e) (d3_omg_nonneg c)]
  refine le_trans (le_of_eq ?_) (h.trans hfin)
  congr 1; ring

theorem d3_asmE (hc0 : ∑ i, c i = 0) (hε : Rqc.PowerSums.ε c ≤ 1 / 33) :
    |(∫ U, (1 + (Rqc.Cubic.Ct c U 0 0).re) * Rate.piv c 1 (by omega) U ^ 2 ∂haarU)
        - (1 + Rqc.PowerSums.κ (k + 3) c * LamE ((k + 3 : ℕ) : ℝ))
        - (k3 (k + 3) c - 2 * g3 (k + 3) c)|
      ≤ 7.4 * Rqc.PowerSums.ε c ^ 2 * omg (k + 3) c := by
  set e := Rqc.PowerSums.ε c with he
  have hd3 : 3 ≤ k + 3 := by omega
  have hu : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 0 0).re| ≤ e := fun U => d3_diag c U 0
  have hw : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 1 1).re| ≤ e := fun U => d3_diag c U 1
  have hua : ∀ U : UG (k + 3), (Rqc.Cubic.Ct c U 0 0).re ^ 2 + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 ≤ e ^ 2 :=
    fun U => by rw [d3_norm_symm c U 0 1]; exact d3_col c U d3_h01.symm
  have hwa : ∀ U : UG (k + 3), (Rqc.Cubic.Ct c U 1 1).re ^ 2 + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 ≤ e ^ 2 :=
    fun U => d3_col c U d3_h01
  have hcp := d3_cont_piv c (by linarith) 1 (by omega)
  have hf : Continuous fun U : UG (k + 3) =>
      (1 + (Rqc.Cubic.Ct c U 0 0).re) * Rate.piv c 1 (by omega) U ^ 2 :=
    (continuous_const.add (d3_cont_re c 0 0)).mul (hcp.pow 2)
  have h := d3_assemble hf
    (P := fun U => 1 + (Rqc.Cubic.Ct c U 0 0).re + 2 * (Rqc.Cubic.Ct c U 1 1).re
      + 2 * ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re) - 2 * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2
      + (Rqc.Cubic.Ct c U 1 1).re ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2 * (Rqc.Cubic.Ct c U 0 0).re
      - 2 * ((Rqc.Cubic.Ct c U 1 1).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2))
    (Q := fun U => e ^ 2 * (3.094 * (((Rqc.Cubic.Ct c U 0 0).re ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2) / 2
      + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2) + 1.032 * (Rqc.Cubic.Ct c U 1 1).re ^ 2)) (by fun_prop)
      (by fun_prop)
    (fun U => by
      rw [d3_piv_one, sq, ← mul_assoc]
      exact d3_ptE hε (hu U) (hw U) (sq_nonneg _) (hua U) (hwa U))
  have hP : ∫ U, (1 + (Rqc.Cubic.Ct c U 0 0).re + 2 * (Rqc.Cubic.Ct c U 1 1).re
      + 2 * ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re) - 2 * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2
      + (Rqc.Cubic.Ct c U 1 1).re ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2 * (Rqc.Cubic.Ct c U 0 0).re
      - 2 * ((Rqc.Cubic.Ct c U 1 1).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2)) ∂haarU
      = 1 - 2 * (Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2) - 2 * omg (k + 3) c
        + Rqc.DiagMoments.yP (k + 3) c + (k3 (k + 3) c - 2 * g3 (k + 3) c) := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_sub,
      integral_const_mul, integral_const]
    rw [Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag_sq hc0 (by omega),
      E_uw hc0 (by omega) d3_h01, E_k3 hc0 hd3 d3_h01.symm,
      d3_Eg3' c hc0 d3_h01, E_offdiag hc0 (by omega) d3_h01]
    have hU : (haarU (d := k + 3)).real Set.univ = 1 := by simp [Measure.real, measure_univ]
    simp only [hU, smul_eq_mul, mul_one]
    unfold Rqc.DiagMoments.yP; ring
  have hQ : ∫ U, e ^ 2 * (3.094 * (((Rqc.Cubic.Ct c U 0 0).re ^ 2 + (Rqc.Cubic.Ct c U 1 1).re ^ 2) / 2
      + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2) + 1.032 * (Rqc.Cubic.Ct c U 1 1).re ^ 2) ∂haarU
      = e ^ 2 * (3.094 * ((Rqc.DiagMoments.yP (k + 3) c + Rqc.DiagMoments.yP (k + 3) c) / 2 + omg (k + 3) c)
        + 1.032 * Rqc.DiagMoments.yP (k + 3) c) := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_const_mul,
      integral_div]
    rw [Rqc.Cubic.E_diag_sq hc0 (by omega), Rqc.Cubic.E_diag_sq hc0 (by omega),
      E_offdiag hc0 (by omega) d3_h01]; rfl
  have hκ : 1 + Rqc.PowerSums.κ (k + 3) c * LamE ((k + 3 : ℕ) : ℝ)
      = 1 - 2 * (Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2) - 2 * omg (k + 3) c
        + Rqc.DiagMoments.yP (k + 3) c := by
    rw [d3_yP]; unfold LamE omg
    have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hP, hQ] at h
  rw [hκ]
  have hy := d3_y_le c
  have hfin : e ^ 2 * (3.094 * ((Rqc.DiagMoments.yP (k + 3) c + Rqc.DiagMoments.yP (k + 3) c) / 2 + omg (k + 3) c)
        + 1.032 * Rqc.DiagMoments.yP (k + 3) c) ≤ 7.4 * e ^ 2 * omg (k + 3) c := by
    have := mul_le_mul_of_nonneg_left hy (sq_nonneg e)
    nlinarith [mul_nonneg (sq_nonneg e) (d3_omg_nonneg c)]
  refine le_trans (le_of_eq ?_) (h.trans hfin)
  congr 1; ring

/-- `π₀ = 1 + u` -/
theorem d3_piv0 (U : UG (k + 3)) : Rate.piv c 0 (by omega) U = 1 + (Rqc.Cubic.Ct c U 0 0).re := by
  show Rqc.schurPivot 0 _ (1 + CChannel.pivCt U c) = _
  simp [Rqc.schurPivot, dotProduct]

/-- pointwise data of `Φ_d`: `π₂ = 1 + (s − b + Q − R)` (pivot identity) with the bounds on `Q`, `R`,
and `Δ₂ x₂ = s + us + ws − |C̃₀₂|² − |C̃₁₂|² + det C̃_{[3]}` -/
theorem d3_D_pivot (hε : Rqc.PowerSums.ε c ≤ 1 / 33) (U : UG (k + 3)) :
    ∃ Q R : ℝ, |Q| ≤ Rqc.PowerSums.ε c * (‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 + ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2)
      ∧ 0 ≤ R ∧ R ≤ Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c)
          * (‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 + ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2)
      ∧ Rate.piv c 2 (by omega) U = 1 + ((Rqc.Cubic.Ct c U 2 2).re
          - (‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 + ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2) + Q - R) := by
  have hε1 : Rqc.PowerSums.ε c < 1 := by linarith
  have hk : 2 < k + 3 := by omega
  have hid := CChannel.pivA_pivot_identity U c (Rqc.PowerSums.abs_le_eps c) hε1 2 hk
  have hQ := CChannel.pivA_topLeft_quad_re_le U c 2 hk.le (Rqc.PowerSums.abs_le_eps c)
    (Rqc.colAbove 2 hk (CChannel.pivCt U c))
  obtain ⟨hR0, hR1⟩ := CChannel.pivA_R_bounds U c (Rqc.PowerSums.abs_le_eps c) hε1 2 hk
  have hb : ∑ i, ‖Rqc.colAbove 2 hk (CChannel.pivCt U c) i‖ ^ 2
      = ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 + ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2 := by
    rw [Fin.sum_univ_two]; rfl
  rw [hb] at hid hQ hR1
  refine ⟨_, _, hQ, hR0, hR1, ?_⟩
  have hs : (CChannel.pivCt U c ⟨2, hk⟩ ⟨2, hk⟩).re = (Rqc.Cubic.Ct c U 2 2).re := rfl
  rw [hs] at hid
  show Rqc.schurPivot 2 hk (1 + CChannel.pivCt U c) = _
  linarith

theorem d3_asmD (hc0 : ∑ i, c i = 0) (hε : Rqc.PowerSums.ε c ≤ 1 / 33) :
    |(∫ U, (1 + (Rqc.Cubic.Ct c U 0 0).re) * Rate.piv c 1 (by omega) U
        * (Rate.piv c 2 (by omega) U * Real.log (Rate.piv c 2 (by omega) U)) ∂haarU)
        - Rqc.PowerSums.κ (k + 3) c * ellD ((k + 3 : ℕ) : ℝ)
        - (2 * Rqc.PowerSums.p c 3 / (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2))
          + k3 (k + 3) c - 2 * g3 (k + 3) c - h3 (k + 3) c / 6)|
      ≤ 9.9 * Rqc.PowerSums.ε c ^ 2 * omg (k + 3) c := by
  set e := Rqc.PowerSums.ε c with he
  have hd3 : 3 ≤ k + 3 := by omega
  have hε1 : e < 1 := by linarith
  have hu : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 0 0).re| ≤ e := fun U => d3_diag c U 0
  have hw : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 1 1).re| ≤ e := fun U => d3_diag c U 1
  have hs : ∀ U : UG (k + 3), |(Rqc.Cubic.Ct c U 2 2).re| ≤ e := fun U => d3_diag c U 2
  have hua : ∀ U : UG (k + 3), (Rqc.Cubic.Ct c U 0 0).re ^ 2 + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 ≤ e ^ 2 :=
    fun U => by rw [d3_norm_symm c U 0 1]; exact d3_col c U d3_h01.symm
  have hwa : ∀ U : UG (k + 3), (Rqc.Cubic.Ct c U 1 1).re ^ 2 + ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 ≤ e ^ 2 :=
    fun U => d3_col c U d3_h01
  have hbe : ∀ U : UG (k + 3), ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 + ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2 ≤ e ^ 2 := by
    intro U
    have := CChannel.pivA_colAbove_normSq_le U c (Rqc.PowerSums.abs_le_eps c) 2 (by omega)
    rw [Fin.sum_univ_two] at this
    exact this
  have hpos : ∀ U : UG (k + 3), 0 < 1 + (Rqc.Cubic.Ct c U 0 0).re := fun U => by
    linarith [(abs_le.1 (hu U)).1]
  have hcp1 := d3_cont_piv c hε1 1 (by omega)
  have hcp2 := d3_cont_piv c hε1 2 (by omega)
  have hppos : ∀ U : UG (k + 3), 0 < Rate.piv c 2 (by omega) U := fun U =>
    by linarith [(CChannel.pivA_schurPivot_mem U c (Rqc.PowerSums.abs_le_eps c)
      (by linarith : Rqc.PowerSums.ε c ≤ 1 / 4) 2 (by omega)).1]
  have hf : Continuous fun U : UG (k + 3) => (1 + (Rqc.Cubic.Ct c U 0 0).re) * Rate.piv c 1 (by omega) U
      * (Rate.piv c 2 (by omega) U * Real.log (Rate.piv c 2 (by omega) U)) :=
    ((continuous_const.add (d3_cont_re c 0 0)).mul hcp1).mul
      (hcp2.mul (hcp2.log fun U => (hppos U).ne'))
  have hpt : ∀ U : UG (k + 3),
      |(1 + (Rqc.Cubic.Ct c U 0 0).re) * Rate.piv c 1 (by omega) U
          * (Rate.piv c 2 (by omega) U * Real.log (Rate.piv c 2 (by omega) U))
        - ((Rqc.Cubic.Ct c U 2 2).re + (Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 2 2).re
          + (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re
          - ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 - ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2 + det3 c U
          + (Rqc.Cubic.Ct c U 2 2).re ^ 2 / 2
          - (Rqc.Cubic.Ct c U 2 2).re * ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2
          - (Rqc.Cubic.Ct c U 2 2).re * ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2
          + ((Rqc.Cubic.Ct c U 2 2).re ^ 2 * (Rqc.Cubic.Ct c U 0 0).re
            + (Rqc.Cubic.Ct c U 2 2).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re) / 2
          - (Rqc.Cubic.Ct c U 2 2).re ^ 3 / 6)|
      ≤ e ^ 2 * (4.27 * (‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 + ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2)
          + 0.95 * (Rqc.Cubic.Ct c U 2 2).re ^ 2) := by
    intro U
    obtain ⟨Q, R, hQ, hR0, hR1, hπ2⟩ := d3_D_pivot c hε U
    have hD2 : (1 + (Rqc.Cubic.Ct c U 0 0).re) * Rate.piv c 1 (by omega) U
        = (1 + (Rqc.Cubic.Ct c U 0 0).re) * (1 + (Rqc.Cubic.Ct c U 1 1).re)
          - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 := by
      rw [d3_piv_one]; have := (hpos U).ne'; field_simp
    have h3 := piv_prod_three c U hε1
    rw [d3_piv0, hD2, hπ2] at h3
    have key := d3_ptD hε (hu U) (hw U) (hs U) (sq_nonneg _) (hua U) (hwa U) (by positivity) (hbe U)
      hQ hR0 hR1
    rw [hD2, hπ2]
    refine le_of_eq_of_le (congrArg abs ?_) key
    linear_combination h3
  have h := d3_assemble hf (by unfold det3; fun_prop) (by fun_prop) hpt
  have hP : ∫ U, ((Rqc.Cubic.Ct c U 2 2).re + (Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 2 2).re
          + (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re
          - ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 - ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2 + det3 c U
          + (Rqc.Cubic.Ct c U 2 2).re ^ 2 / 2
          - (Rqc.Cubic.Ct c U 2 2).re * ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2
          - (Rqc.Cubic.Ct c U 2 2).re * ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2
          + ((Rqc.Cubic.Ct c U 2 2).re ^ 2 * (Rqc.Cubic.Ct c U 0 0).re
            + (Rqc.Cubic.Ct c U 2 2).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re) / 2
          - (Rqc.Cubic.Ct c U 2 2).re ^ 3 / 6) ∂haarU
      = -2 * (Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2) - 2 * omg (k + 3) c
        + Rqc.DiagMoments.yP (k + 3) c / 2
        + (2 * Rqc.PowerSums.p c 3 / (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2))
          + k3 (k + 3) c - 2 * g3 (k + 3) c - h3 (k + 3) c / 6) := by
    have hdet : Continuous fun U : UG (k + 3) => det3 c U := by unfold det3; fun_prop
    simp (disch := first | exact d3_int hdet | exact d3_int (by fun_prop) | exact d3_int (by unfold det3; fun_prop)) only [integral_add,
      integral_sub, integral_const_mul, integral_div]
    rw [Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag_sq hc0 (by omega), E_h3 hc0 hd3,
      E_uw hc0 (by omega) d3_h02, E_uw hc0 (by omega) d3_h12, E_k3 hc0 hd3 d3_h02.symm,
      E_k3 hc0 hd3 d3_h12.symm, d3_Eg3' c hc0 d3_h02, d3_Eg3' c hc0 d3_h12,
      E_offdiag hc0 (by omega) d3_h02, E_offdiag hc0 (by omega) d3_h12, E_det3 hc0]
    unfold Rqc.DiagMoments.yP; ring
  have hQ : ∫ U, e ^ 2 * (4.27 * (‖Rqc.Cubic.Ct c U 0 2‖ ^ 2 + ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2)
          + 0.95 * (Rqc.Cubic.Ct c U 2 2).re ^ 2) ∂haarU
      = e ^ 2 * (4.27 * (omg (k + 3) c + omg (k + 3) c) + 0.95 * Rqc.DiagMoments.yP (k + 3) c) := by
    simp (disch := exact d3_int (by fun_prop)) only [integral_add, integral_const_mul]
    rw [Rqc.Cubic.E_diag_sq hc0 (by omega), E_offdiag hc0 (by omega) d3_h02,
      E_offdiag hc0 (by omega) d3_h12]; rfl
  have hκ : Rqc.PowerSums.κ (k + 3) c * ellD ((k + 3 : ℕ) : ℝ)
      = -2 * (Rqc.PowerSums.κ (k + 3) c / ((k + 3 : ℕ) : ℝ) ^ 2) - 2 * omg (k + 3) c
        + Rqc.DiagMoments.yP (k + 3) c / 2 := by
    rw [d3_yP]; unfold ellD omg
    have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hP, hQ] at h
  rw [hκ]
  have hy := d3_y_le c
  have hfin : e ^ 2 * (4.27 * (omg (k + 3) c + omg (k + 3) c) + 0.95 * Rqc.DiagMoments.yP (k + 3) c)
      ≤ 9.9 * e ^ 2 * omg (k + 3) c := by
    have := mul_le_mul_of_nonneg_left hy (sq_nonneg e)
    nlinarith [mul_nonneg (sq_nonneg e) (d3_omg_nonneg c)]
  refine le_trans (le_of_eq ?_) (h.trans hfin)
  congr 1; ring

end asm
end Rate2
