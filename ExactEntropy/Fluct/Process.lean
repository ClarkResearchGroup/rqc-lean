import ExactEntropy.Setting
import ExactEntropy.Fluct.Scalar
import RqcLean.Probability.ChebSplit
import ExactEntropy.EntropyIdentity
import RqcLean.Analysis.LogTaylor
import ExactEntropy.CChannel.Em2SqAlg
import ExactEntropy.CChannel.Zeta4
import RqcLean.Matrix.SpecSum
import ExactEntropy.Walk.Process
import RqcLean.Matrix.Cholesky
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.CharFormula
import RqcLean.Spectral.Labels
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi

/-!
# The fluctuation channel on the concrete process (blueprint §6)

The random variables of `Rqc.ChebSplit.fluct` are instantiated on the monitored process
`X_t = W_t† W_t` (`Walk/Process.lean`) under the path measure `Walk.P t`:
`Z = tr X_t/d`, `D̂ = tr X_t log X_t/d`, `m̂₂ = tr X_t²/d` (`Walk/Moments.lean`) and the entropy
`S = −Σᵢ (λᵢ/Σλ) log(λᵢ/Σλ)` of `ρ = X_t/tr X_t` (`Fluct.S`, via the eigenvalues `Fluct.eig`).

* `entropy_identity` (`thm:entropy`): `S = log d + log Z − D̂/Z` pointwise;
* `det_floor`, `Λ0_nonneg` (`lem:det-floor`): `Z ≥ z₀ = (det A)^{t/d}` surely, `Λ₀ = −log z₀ ≥ 0`;
* `abs_Dhat_le`, `abs_Dhat_le_LA` (`lem:LA`): `|D̂| ≤ m̂₂ + e⁻¹`, and `|D̂| ≤ L_𝒜 Z` on `{Z < 1/2}`;
* `zeta4_psi` (`thm:ax5` for `A = B†B`): the five AX5 values of `ζ_μ = ψ_{δ+μ}(A)` —
  transported from the alternant form (`CChannel.Zeta4Facts`) by Harish-Chandra at simple spectrum
  and extended by continuity, so **no simple-spectrum hypothesis on `A`** is needed;
* `Em2sq_le_process` (`lem:m2`): `E m̂₂² ≤ ℳ = FluctSimple.Mb d τ ε`;
* `core` (`prop:fluct` / `thm:core`): `|E S − (log d − E D̂)| ≤ 2√V(√ℳ+e⁻¹) + (5+4Λ₀+4L_𝒜)V`,
  with `V = Var Z` in closed form (`cor:VarZ`);
* `core_simple` (`cor:Phiflsimple`): the explicit fluctuation terms of eq:mainsimple for `d ≥ 16`,
  `ε ≤ 1/33`, `τ ≤ d/8`.

Hypotheses are only `Rqc.Spectral.HarishChandra d`, `CChannel.Zeta4Facts d`, `B` invertible,
`tr A = d` and scalar conditions on `c = y_A − 1` (`Setting.stepC B`).
-/

open MeasureTheory ProbabilityTheory Matrix Real
open Setting
open scoped ComplexOrder

noncomputable section

namespace Fluct

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-! ## Eigenvalues of `X_t` and the entropy -/

theorem isHermitian_X (t : ℕ) (U : Fin t → Rqc.UG d) : (Walk.X B t U).IsHermitian := by
  unfold Walk.X
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- the eigenvalues of `X_t` -/
def eig (t : ℕ) (U : Fin t → Rqc.UG d) : Fin d → ℝ := (isHermitian_X B t U).eigenvalues

/-- the von Neumann entropy `S_t = −tr ρ log ρ` of `ρ = X_t / tr X_t` -/
def S (t : ℕ) (U : Fin t → Rqc.UG d) : ℝ :=
  -∑ i, (eig B t U i / ∑ j, eig B t U j) * Real.log (eig B t U i / ∑ j, eig B t U j)

theorem eig_pos (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) (i : Fin d) :
    0 < eig B t U i :=
  (Walk.X_posDef B hB t U).eigenvalues_pos i

theorem specSum_X (f : ℝ → ℝ) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Rqc.specSum f (Walk.X B t U) = ∑ i, f (eig B t U i) :=
  Rqc.specSum_of_isHermitian (isHermitian_X B t U)

theorem Z_eq (t : ℕ) (U : Fin t → Rqc.UG d) :
    Walk.Z B t U = (∑ i, eig B t U i) / d := by
  rw [Walk.Z, specSum_X]; rfl

theorem Dhat_eq (t : ℕ) (U : Fin t → Rqc.UG d) :
    Walk.Dhat B t U = (∑ i, eig B t U i * Real.log (eig B t U i)) / d := by
  rw [Walk.Dhat, specSum_X]

theorem m2_eq (t : ℕ) (U : Fin t → Rqc.UG d) :
    Walk.m2 B t U = (∑ i, eig B t U i ^ 2) / d := by
  rw [Walk.m2, specSum_X]

/-- `Σ log λᵢ(X_t) = t log det A` (`lem:det`) -/
theorem sum_log_eig (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    ∑ i, Real.log (eig B t U i) = t * Real.log (stepMat B).det.re := by
  rw [← specSum_X, Walk.log_det_X B hB t U]

/-- **Entropy identity** (`thm:entropy`): `S = log d + log Z − D̂/Z`. -/
theorem entropy_identity (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    S B t U = Real.log d + Real.log (Walk.Z B t U) - Walk.Dhat B t U / Walk.Z B t U := by
  rw [Z_eq, Dhat_eq, S]
  exact EntropyIdentity.entropy_identity hd _ (eig_pos B hB t U)

/-! ## Determinant floor and the log-ratio bound -/

/-- **Determinant floor** (`lem:det-floor`): `Z ≥ z₀ = (det A)^{t/d} = exp((t/d) log det A)`
surely (AM–GM on the eigenvalues of `X_t`). -/
theorem det_floor (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Real.exp ((t : ℝ) / d * Real.log (stepMat B).det.re) ≤ Walk.Z B t U := by
  have hpos := eig_pos B hB t U
  have hprod : 0 < ∏ i, eig B t U i := Finset.prod_pos fun i _ => hpos i
  have h := Core.geom_le_arith hd (eig B t U) fun i => (hpos i).le
  rw [Z_eq]
  refine le_trans (le_of_eq ?_) h
  rw [Real.rpow_def_of_pos hprod, Real.log_prod (fun i _ => (hpos i).ne'), sum_log_eig B hB]
  congr 1
  ring

/-- `Z_t > 0` (from the determinant floor) -/
theorem Z_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    0 < Walk.Z B t U :=
  lt_of_lt_of_le (Real.exp_pos _) (det_floor B hd hB t U)

/-- `Λ₀ = −(t/d) log det A ≥ 0`: from `Z ≥ z₀` surely and `E Z = 1`. -/
theorem Λ0_nonneg (hd : 0 < d) (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (t : ℕ) :
    0 ≤ -((t : ℝ) / d * Real.log (stepMat B).det.re) := by
  have h1 : ∫ _U, Real.exp ((t : ℝ) / d * Real.log (stepMat B).det.re) ∂(Walk.P (d := d) t)
      ≤ ∫ U, Walk.Z B t U ∂Walk.P t :=
    integral_mono (integrable_const _) (Walk.integrable_Z B hB t) (det_floor B hd hB t)
  rw [Walk.EZ B hd hB htr t] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have := Real.exp_le_one_iff.1 h1
  linarith

/-- `|D̂| ≤ m̂₂ + e⁻¹` pointwise -/
theorem abs_Dhat_le (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    |Walk.Dhat B t U| ≤ Walk.m2 B t U + Real.exp (-1) := by
  rw [Dhat_eq, m2_eq]
  exact EntropyIdentity.abs_D_le hd _ (eig_pos B hB t U)

/-- **Log-ratio bound on `𝒜`** (`lem:LA`): on `{Z < 1/2}`, `|D̂| ≤ L_𝒜 Z` with
`L_𝒜 = dΛ₀ + (d−1) log(d/2)`, `Λ₀ = −(t/d) log det A`. -/
theorem abs_Dhat_le_LA (hd : 2 ≤ d) (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d)
    (t : ℕ) (U : Fin t → Rqc.UG d) (hZ : Walk.Z B t U < 1 / 2) :
    |Walk.Dhat B t U|
      ≤ ((d : ℝ) * -((t : ℝ) / d * Real.log (stepMat B).det.re) + ((d : ℝ) - 1) * Real.log (d / 2))
        * Walk.Z B t U := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hΛ := Λ0_nonneg B (by omega) hB htr t
  rw [Z_eq] at hZ ⊢
  rw [Dhat_eq]
  have hsum : ∑ i, eig B t U i < d / 2 := by
    rw [div_lt_iff₀ hd0] at hZ; linarith
  have hdet : -((d : ℝ) * -((t : ℝ) / d * Real.log (stepMat B).det.re))
      ≤ ∑ i, Real.log (eig B t U i) := by
    rw [sum_log_eig B hB]
    field_simp
    rfl
  have h := Rqc.LogRatioBound.logratio_bound hd (eig B t U) (eig_pos B hB t U) _ hΛ hdet hsum
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  calc _ ≤ _ := h
    _ = _ := by field_simp

/-! ## AX5 for `A = B†B`: transport from the alternant form, extension by continuity -/

/-- centring `c ↦ c − (Σ c)/d` -/
def cbar (c : Fin d → ℝ) : Fin d → ℝ := fun i => c i - (∑ j, c j) / d

omit B in
theorem continuous_cbar : Continuous (cbar (d := d)) := by
  unfold cbar; fun_prop

omit B in
theorem cbar_sum (hd : 0 < d) (c : Fin d → ℝ) : ∑ i, cbar c i = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [cbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

omit B in
theorem cbar_injective {c : Fin d → ℝ} (hc : Function.Injective c) :
    Function.Injective (cbar c) := fun i j h => hc (by simpa [cbar] using h)

omit B in
theorem cbar_of_sum_zero {c : Fin d → ℝ} (h : ∑ i, c i = 0) : cbar c = c := by
  funext i; simp [cbar, h]

omit B in
/-- two functions continuous on an open set `W` that agree at its simple points agree on `W` -/
theorem eqOn_open {W : Set (Fin d → ℝ)} (hW : IsOpen W) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W)
    (h : ∀ y ∈ W, Function.Injective y → f y = g y) : ∀ y ∈ W, f y = g y :=
  Set.EqOn.of_subset_closure (s := W ∩ {y : Fin d → ℝ | Function.Injective y})
    (fun y hy => h y hy.1 hy.2) hf hg Set.inter_subset_left
    (Rqc.Spectral.dense_injective.open_subset_closure_inter hW)

omit B in
/-- **Transport of an alternant identity.** If the alternant form `Rqc.Spherical.psi α (1 + c)` equals a
continuous `F c` for every injective traceless `c` with `‖c‖ < 1`, then the pivot transform
`ψ_α(diag(1 + c)) = F c` for **every** traceless `c` with `‖c‖ < 1` (Harish-Chandra at simple
spectrum, then continuity along the centred perturbations `c ↦ c − (Σc)/d`). -/
theorem psi_diag_eq (H : Rqc.Spectral.HarishChandra d) (hd : 0 < d) {α : Fin d → ℝ}
    (hα : Function.Injective α) (F : (Fin d → ℝ) → ℝ)
    (hAX : ∀ c : Fin d → ℝ, Function.Injective c → ‖c‖ < 1 → ∑ i, c i = 0 →
      Rqc.Spherical.psi α (fun i => 1 + c i) = F c)
    (hF : Continuous F) {c : Fin d → ℝ} (hc1 : ‖c‖ < 1) (hc0 : ∑ i, c i = 0) :
    Rqc.Spectral.psi α (diagonal fun i => ((1 + c i : ℝ) : ℂ)) = F c := by
  set W : Set (Fin d → ℝ) := {c | ‖cbar c‖ < 1} with hWdef
  have hW : IsOpen W := isOpen_lt (continuous_norm.comp continuous_cbar) continuous_const
  have hpos : ∀ c ∈ W, ∀ i, 0 < 1 + cbar c i := fun c hc i => by
    have h1 := norm_le_pi_norm (cbar c) i
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖cbar c‖ < 1 := hc
    linarith [(abs_le.1 (h1.trans h2.le)).1, neg_abs_le (cbar c i)]
  have hφ : Continuous fun c : Fin d → ℝ => fun i => 1 + cbar c i :=
    continuous_pi fun i => continuous_const.add ((continuous_apply i).comp continuous_cbar)
  have hf : ContinuousOn
      (fun c : Fin d → ℝ => Rqc.Spectral.psi α (diagonal fun i => ((1 + cbar c i : ℝ) : ℂ))) W :=
    (Rqc.Spectral.continuousOn_psi_diag α).comp hφ.continuousOn fun c hc => hpos c hc
  have hg : ContinuousOn (fun c => F (cbar c)) W := (hF.comp continuous_cbar).continuousOn
  have key := eqOn_open hW hf hg fun c hc hinj => by
    have hinj' : Function.Injective fun i => 1 + cbar c i :=
      fun i j h => cbar_injective hinj (add_left_cancel h)
    rw [← H.formula _ (hpos c hc) hinj' α hα]
    exact hAX _ (cbar_injective hinj) hc (cbar_sum hd c)
  have hcW : c ∈ W := by
    show ‖cbar c‖ < 1
    rw [cbar_of_sum_zero hc0]; exact hc1
  have := key c hcW
  simp only [cbar_of_sum_zero hc0] at this
  exact this

/-- `Σ c_i = 0` for `c = y_A − 1` when `tr A = d` -/
theorem sum_stepC (htr : (stepMat B).trace.re = d) : ∑ i, stepC B i = 0 := by
  have h := (stepMat_isHermitian B).trace_eq_sum_eigenvalues
  have h2 : ∑ i, stepEig B i = d := by
    rw [← htr, h]
    simp [stepEig]
  simp only [stepC, Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self]

/-- `ψ_α(A) = ψ_α(diag(1 + c))`, `c = y_A − 1` (unitary invariance) -/
theorem psi_stepMat (α : Fin d → ℝ) :
    Rqc.Spectral.psi α (stepMat B) = Rqc.Spectral.psi α (diagonal fun i => ((1 + stepC B i : ℝ) : ℂ)) := by
  have e : (fun i => ((1 + stepC B i : ℝ) : ℂ)) = fun i => ((stepEig B i : ℝ) : ℂ) := by
    funext i; simp [stepC]
  rw [e]
  have h := (stepMat_isHermitian B).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  exact Rqc.Spectral.psi_conj α _ _

theorem psi_stepMat_eq (H : Rqc.Spectral.HarishChandra d) (hd : 0 < d) {α : Fin d → ℝ}
    (hα : Function.Injective α) (F : (Fin d → ℝ) → ℝ)
    (hAX : ∀ c : Fin d → ℝ, Function.Injective c → ‖c‖ < 1 → ∑ i, c i = 0 →
      Rqc.Spherical.psi α (fun i => 1 + c i) = F c)
    (hF : Continuous F) (htr : (stepMat B).trace.re = d) (hn : ‖stepC B‖ < 1) :
    Rqc.Spectral.psi α (stepMat B) = F (stepC B) := by
  rw [psi_stepMat]
  exact psi_diag_eq H hd hα F hAX hF hn (sum_stepC B htr)

omit B in
theorem injective_of_vand {α : Fin d → ℝ} (hv : Rqc.Spherical.vand α ≠ 0) : Function.Injective α :=
  Matrix.det_vandermonde_ne_zero_iff.1 hv

/-- **AX5 for the step matrix** (`thm:ax5`, all five values): for `A = B†B` with `tr A = d`,
`‖c‖ < 1` (`c = y_A − 1`), `d ≥ 4`, the spherical functions `ζ_μ = ψ_{δ+μ}(A)` (pivot transform)
take the AX5 values. No simple-spectrum hypothesis on `A`. -/
theorem zeta4_psi (H : Rqc.Spectral.HarishChandra d) (H4 : CChannel.Zeta4Facts d) (hd : 4 ≤ d)
    (htr : (stepMat B).trace.re = d) (hn : ‖stepC B‖ < 1) :
    Rqc.Spectral.psi (Rqc.partLabel d [4]) (stepMat B)
        = 1 + 12 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d + 1))
          + 24 * (Rqc.PowerSums.p (stepC B) 3 / 3) / (d * (d + 1) * (d + 2))
          + 24 * (Rqc.PowerSums.p (stepC B) 4 / 4 + Rqc.PowerSums.p (stepC B) 2 ^ 2 / 8)
            / (d * (d + 1) * (d + 2) * (d + 3)) ∧
    Rqc.Spectral.psi (Rqc.partLabel d [3, 1]) (stepMat B)
        = 1 + 8 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d + 1))
          - 4 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d - 1))
          + 8 * (Rqc.PowerSums.p (stepC B) 3 / 3) / (d * (d + 1) * (d + 2))
          - 8 * (Rqc.PowerSums.p (stepC B) 3 / 3) / ((d - 1) * d * (d + 1))
          - 8 * (Rqc.PowerSums.p (stepC B) 4 / 4 + Rqc.PowerSums.p (stepC B) 2 ^ 2 / 8)
            / ((d - 1) * d * (d + 1) * (d + 2)) ∧
    Rqc.Spectral.psi (Rqc.partLabel d [2, 2]) (stepMat B)
        = 1 + 6 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d + 1))
          - 6 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d - 1))
          - 12 * (Rqc.PowerSums.p (stepC B) 3 / 3) / ((d - 1) * d * (d + 1))
          + 12 * (Rqc.PowerSums.p (stepC B) 2 ^ 2 / 4) / ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) ∧
    Rqc.Spectral.psi (Rqc.partLabel d [2, 1, 1]) (stepMat B)
        = 1 + 4 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d + 1))
          - 8 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d - 1))
          - 8 * (Rqc.PowerSums.p (stepC B) 3 / 3) / ((d - 1) * d * (d + 1))
          + 8 * (Rqc.PowerSums.p (stepC B) 3 / 3) / (d * (d - 1) * (d - 2))
          + 8 * (Rqc.PowerSums.p (stepC B) 4 / 4 - Rqc.PowerSums.p (stepC B) 2 ^ 2 / 8)
            / ((d - 2) * (d - 1) * d * (d + 1)) ∧
    Rqc.Spectral.psi (Rqc.partLabel d [1, 1, 1, 1]) (stepMat B)
        = 1 - 12 * (Rqc.PowerSums.p (stepC B) 2 / 2) / (d * (d - 1))
          + 24 * (Rqc.PowerSums.p (stepC B) 3 / 3) / (d * (d - 1) * (d - 2))
          + 24 * (-(Rqc.PowerSums.p (stepC B) 4 / 4) + Rqc.PowerSums.p (stepC B) 2 ^ 2 / 8)
            / (d * (d - 1) * (d - 2) * (d - 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  have hd0 : 0 < k + 4 := by omega
  have i4 : Function.Injective (Rqc.partLabel (k + 4) [4]) := by
    rw [Rqc.Spectral.partLabel_four]; exact injective_of_vand Rqc.CharFormula.vand_lab4_ne
  have i31 : Function.Injective (Rqc.partLabel (k + 4) [3, 1]) := by
    rw [Rqc.Spectral.partLabel_three_one]; exact injective_of_vand Rqc.CharFormula.vand_lab31_ne
  have i22 : Function.Injective (Rqc.partLabel (k + 4) [2, 2]) := by
    rw [Rqc.Spectral.partLabel_two_two]; exact injective_of_vand Rqc.CharFormula.vand_lab22_ne
  have i211 : Function.Injective (Rqc.partLabel (k + 4) [2, 1, 1]) := by
    rw [Rqc.Spectral.partLabel_two_one_one]; exact injective_of_vand Rqc.CharFormula.vand_lab211_ne
  have i1111 : Function.Injective (Rqc.partLabel (k + 4) [1, 1, 1, 1]) := by
    rw [Rqc.Spectral.partLabel_one_one_one_one]; exact injective_of_vand Rqc.CharFormula.vand_lab1111_ne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact psi_stepMat_eq B H hd0 i4 _ (fun c hc hn hc0 => H4.zeta_4 c hd hc hn hc0)
      (by unfold Rqc.PowerSums.p; fun_prop) htr hn
  · exact psi_stepMat_eq B H hd0 i31 _ (fun c hc hn hc0 => H4.zeta_31 c hd hc hn hc0)
      (by unfold Rqc.PowerSums.p; fun_prop) htr hn
  · exact psi_stepMat_eq B H hd0 i22 _ (fun c hc hn hc0 => H4.zeta_22 c hd hc hn hc0)
      (by unfold Rqc.PowerSums.p; fun_prop) htr hn
  · exact psi_stepMat_eq B H hd0 i211 _ (fun c hc hn hc0 => H4.zeta_211 c hd hc hn hc0)
      (by unfold Rqc.PowerSums.p; fun_prop) htr hn
  · exact psi_stepMat_eq B H hd0 i1111 _ (fun c hc hn hc0 => H4.zeta_1111 c hd hc hn hc0)
      (by unfold Rqc.PowerSums.p; fun_prop) htr hn

/-! ## Lemma m2 on the process -/

/-- **Lemma m2, eq. (Em2sq), on the process** (`lem:m2`): for `d ≥ 9`, `tr A = d`, `ε ≤ 1/33`,
`E m̂₂² ≤ ℳ = FluctSimple.Mb d τ ε`, `τ = κ t`. (Exact formula `Walk.Em2sq_exact`, AX5 values
`zeta4_psi`, scalar Steps 1–3 `CChannel.zeta_hat_close`, `CChannel.Em2sq_bound`.) -/
theorem Em2sq_le_process (H : Rqc.Spectral.HarishChandra d) (H4 : CChannel.Zeta4Facts d) (hd : 9 ≤ d)
    (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ U, Walk.m2 B t U ^ 2 ∂Walk.P t
      ≤ FluctSimple.Mb d (Rqc.PowerSums.κ d (stepC B) * t) (Rqc.PowerSums.ε (stepC B)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  have hc0 : ∑ i, stepC B i = 0 := sum_stepC B htr
  have hε0 : 0 ≤ Rqc.PowerSums.ε (stepC B) := norm_nonneg _
  have hn1 : ‖stepC B‖ < 1 := lt_of_le_of_lt hε (by norm_num)
  obtain ⟨e4, e31, e22, e211, e1111⟩ := zeta4_psi B H H4 (by omega) htr hn1
  set c := stepC B with hc
  set D : ℝ := ((k + 4 : ℕ) : ℝ) with hD
  have hDk : D = (k : ℝ) + 4 := by rw [hD]; push_cast; ring
  have hD9 : 9 ≤ D := by rw [hD]; exact_mod_cast hd
  have hD8 : 8 ≤ D := by linarith
  have hκ : Rqc.PowerSums.κ (k + 4) c = D * Rqc.PowerSums.p c 2 / (D ^ 2 - 1) := rfl
  have hκε : Rqc.PowerSums.κ (k + 4) c ≤ (4 / 3) * Rqc.PowerSums.ε c ^ 2 :=
    CChannel.kappa_le D (Rqc.PowerSums.p c 2) (Rqc.PowerSums.ε c) (Rqc.PowerSums.κ (k + 4) c) (by linarith)
      (Rqc.PowerSums.p2_le c) hκ
  have hκ0 : 0 ≤ Rqc.PowerSums.κ (k + 4) c := by
    rw [hκ]
    have : 0 < D ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by linarith) (Rqc.PowerSums.p2_nonneg c)) this.le
  have hκ1 : Rqc.PowerSums.κ (k + 4) c ≤ 1 := by
    have : Rqc.PowerSums.ε c ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    linarith
  -- Step 1: the five `ζ_μ` are close to `ζ̂_μ`
  obtain ⟨h4, h31, h22, h211, h1111⟩ :=
    CChannel.zeta_hat_close D hD8 (Rqc.PowerSums.p c 2) (Rqc.PowerSums.p c 3) (Rqc.PowerSums.p c 4)
      (Rqc.PowerSums.ε c) (Rqc.PowerSums.κ (k + 4) c) hε0 hε (Rqc.PowerSums.p2_nonneg c)
      (Rqc.PowerSums.p2_le c) (Rqc.PowerSums.abs_p3_le c) (Rqc.PowerSums.abs_p4_le c) hκ
  have e1111' : Rqc.Spectral.psi (Rqc.partLabel (k + 4) [1, 1, 1, 1]) (stepMat B)
      = 1 - 12 * (Rqc.PowerSums.p c 2 / 2) / (D * (D - 1))
          + 24 * (Rqc.PowerSums.p c 3 / 3) / (D * (D - 1) * (D - 2))
          + 24 * (-Rqc.PowerSums.p c 4 / 4 + Rqc.PowerSums.p c 2 ^ 2 / 8) / (D * (D - 1) * (D - 2) * (D - 3)) := by
    rw [e1111]; ring
  rw [← e4] at h4
  rw [← e31] at h31
  rw [← e22] at h22
  rw [← e211] at h211
  rw [← e1111'] at h1111
  -- positivity of the five `ζ_μ`
  have hz4 := CChannel.zeta_nonneg_of_close D _ _ _ 6 hD9 hκ0 hκ1 hε0 hε (by norm_num) h4
  have hz31 := CChannel.zeta_nonneg_of_close D _ _ _ 2 hD9 hκ0 hκ1 hε0 hε (by norm_num) h31
  have hz22 := CChannel.zeta_nonneg_of_close D _ _ _ 0 hD9 hκ0 hκ1 hε0 hε (by norm_num) h22
  have hz211 := CChannel.zeta_nonneg_of_close D _ _ _ (-2) hD9 hκ0 hκ1 hε0 hε (by norm_num) h211
  have hz1111 := CChannel.zeta_nonneg_of_close D _ _ _ (-6) hD9 hκ0 hκ1 hε0 hε (by norm_num) h1111
  -- Steps 1–3 assembled
  have hbound := CChannel.Em2sq_bound D hD9 (Rqc.PowerSums.κ (k + 4) c) (Rqc.PowerSums.ε c) hκ0 hε0 hε hκε t
    _ _ _ _ _ ⟨hz4, hz31, hz22, hz211, hz1111⟩ ⟨h4, h31, h22, h211, h1111⟩
  -- the exact formula
  rw [Walk.Em2sq_exact B H hB t]
  obtain ⟨hn4, hn31, hn22, hn211, hn1111⟩ := Rqc.CharFormula.nμ_closed_forms (k := k)
  rw [hn4, hn31, hn22, hn211, hn1111]
  rw [hDk] at hbound
  rw [hDk]
  exact hbound

/-! ## Proposition fluct / Theorem 3 on the process -/

/-- **Proposition fluct / Theorem 3 (probabilistic core)** on the concrete process
(`prop:fluct`, `thm:core`): for `d ≥ 2`, `B` invertible, `tr A = d`, every `t` and every
`ℳ ≥ E m̂₂²`,
`|E S_t − (log d − E D̂_t)| ≤ 2√V(√ℳ + e⁻¹) + (5 + 4Λ₀ + 4L_𝒜) V`
with `V = Var Z = (d+1)/(2d) ζ_{(2)}^t + (d−1)/(2d) ζ_{(1,1)}^t − 1` (`cor:moments`(iii)),
`Λ₀ = −(t/d) log det A`, `L_𝒜 = dΛ₀ + (d−1) log(d/2)`. -/
theorem core (H : Rqc.Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) (t : ℕ) (ℳ : ℝ)
    (hℳ : ∫ U, Walk.m2 B t U ^ 2 ∂Walk.P t ≤ ℳ) :
    let V : ℝ := ((d : ℝ) + 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [2]) (stepMat B) ^ t
        + ((d : ℝ) - 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [1, 1]) (stepMat B) ^ t - 1
    let Λ0 : ℝ := -((t : ℝ) / d * Real.log (stepMat B).det.re)
    let L : ℝ := d * Λ0 + (d - 1) * Real.log (d / 2)
    |(∫ U, S B t U ∂Walk.P t) - (Real.log d - ∫ U, Walk.Dhat B t U ∂Walk.P t)|
      ≤ 2 * √V * (√ℳ + Real.exp (-1)) + (5 + 4 * Λ0 + 4 * L) * V := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  intro V Λ0 L
  have hd0 : 0 < k + 2 := by omega
  have hZm := Walk.measurable_Z B hB t
  have hDm := Walk.measurable_Dhat B hB t
  have hm2m := Walk.measurable_m2 B hB t
  have hZ : MemLp (Walk.Z B t) 2 (Walk.P t) :=
    (Walk.continuous_Z B hB t).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD : MemLp (Walk.Dhat B t) 2 (Walk.P t) :=
    (Walk.continuous_Dhat B hB t).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm2 : MemLp (Walk.m2 B t) 2 (Walk.P t) :=
    (Walk.continuous_m2 B hB t).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ U, Walk.Z B t U ∂Walk.P t = 1 := Walk.EZ B hd0 hB htr t
  -- `Var Z` in closed form
  have hvar : variance (Walk.Z B t) (Walk.P t) = V := by
    rw [variance_eq_sub hZ, hmean, one_pow]
    have e : (∫ U, (Walk.Z B t ^ 2) U ∂Walk.P t) = ∫ U, Walk.Z B t U ^ 2 ∂Walk.P t := rfl
    rw [e, Walk.EZsq B H hB t]
    simp only [V]
    push_cast
    ring
  -- the determinant floor
  set z0 : ℝ := Real.exp (-Λ0) with hz0def
  have hz0 : 0 < z0 := Real.exp_pos _
  have hZlow : ∀ U, z0 ≤ Walk.Z B t U := fun U => by
    simp only [hz0def, Λ0, neg_neg]
    exact det_floor B hd0 hB t U
  have hΛ0 : 0 ≤ Λ0 := Λ0_nonneg B hd0 hB htr t
  have hz1 : z0 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hlogz0 : -Real.log z0 = Λ0 := by rw [hz0def, Real.log_exp, neg_neg]
  have hdR : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hd
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ Real.log (((k + 2 : ℕ) : ℝ) / 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ ((k + 2 : ℕ) : ℝ) * Λ0 := mul_nonneg (by linarith) hΛ0
    have h3 : 0 ≤ (((k + 2 : ℕ) : ℝ) - 1) * Real.log (((k + 2 : ℕ) : ℝ) / 2) :=
      mul_nonneg (by linarith) h1
    simp only [L]; linarith
  have hL : ∀ U, Walk.Z B t U < 1 / 2 → |Walk.Dhat B t U| ≤ L * Walk.Z B t U :=
    fun U hU => abs_Dhat_le_LA B hd hB htr t U hU
  have hDm2 : ∀ U, |Walk.Dhat B t U| ≤ Walk.m2 B t U + Real.exp (-1) :=
    abs_Dhat_le B hd0 hB t
  have hS : ∀ U, S B t U = Real.log ((k + 2 : ℕ) : ℝ) + Real.log (Walk.Z B t U)
      - Walk.Dhat B t U / Walk.Z B t U := entropy_identity B hd0 hB t
  have h := Rqc.ChebSplit.fluct (μ := Walk.P t) (Walk.Z B t) (Walk.Dhat B t) (Walk.m2 B t) (S B t)
    hZm hDm hm2m hZ hD hm2 hmean z0 hz0 hz1 hZlow L hL0 hL hDm2 ℳ hℳ _ hS
  rw [hvar, hlogz0] at h
  exact h

/-! ## Scalar glue: `cor:VarZ`, `lem:det-floor` at the `c`-level, `cor:Phiflsimple` -/

/-- `tr A² = d + p₂` (`c = y_A − 1`, `tr A = d`) -/
theorem trace_sq_stepMat (htr : (stepMat B).trace.re = d) :
    ((Bᴴ * B) ^ 2).trace.re = d + Rqc.PowerSums.p (stepC B) 2 := by
  have h := Rqc.specSum_pow (stepMat_isHermitian B) 2
  rw [Rqc.specSum_of_isHermitian (stepMat_isHermitian B)] at h
  rw [← h]
  have hc0 := sum_stepC B htr
  have e : ∀ i, (stepMat_isHermitian B).eigenvalues i ^ 2 = 1 + 2 * stepC B i + stepC B i ^ 2 :=
    fun i => by simp only [stepC, stepEig]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hc0, Rqc.PowerSums.p, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `ζ_{(2)} = 1 + p₂/(d(d+1))` -/
theorem zeta2_stepMat (H : Rqc.Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) :
    Rqc.Spectral.psi (Rqc.partLabel d [2]) (stepMat B)
      = 1 + Rqc.PowerSums.p (stepC B) 2 / (d * (d + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h := Walk.zeta2_eq B H hB
  have h2 := trace_sq_stepMat B htr
  simp only [Walk.zeta2] at h
  rw [h, h2, htr]
  push_cast
  field_simp
  ring

/-- `ζ_{(1,1)} = 1 − p₂/(d(d−1))` -/
theorem zeta11_stepMat (H : Rqc.Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) :
    Rqc.Spectral.psi (Rqc.partLabel d [1, 1]) (stepMat B)
      = 1 - Rqc.PowerSums.p (stepC B) 2 / (d * (d - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h := Walk.zeta11_eq B H hB
  have h2 := trace_sq_stepMat B htr
  simp only [Walk.zeta11] at h
  rw [h, h2, htr]
  push_cast
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  have : (k : ℝ) + 2 ≠ 0 := by positivity
  have e : (k : ℝ) + 2 - 1 = (k : ℝ) + 1 := by ring
  rw [e]
  field_simp
  ring

/-- **Corollary VarZ on the process** (`cor:VarZ`): `Var Z ≤ V = FluctSimple.Vb d τ`,
`τ = κ t`, for `d ≥ 2`, `ε ≤ 1`. -/
theorem varZ_le (H : Rqc.Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (stepC B) ≤ 1) (t : ℕ) :
    ((d : ℝ) + 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [2]) (stepMat B) ^ t
        + ((d : ℝ) - 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [1, 1]) (stepMat B) ^ t - 1
      ≤ FluctSimple.Vb d (Rqc.PowerSums.κ d (stepC B) * t) := by
  rw [zeta2_stepMat B H hd hB htr, zeta11_stepMat B H hd hB htr]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ Rqc.PowerSums.ε (stepC B) := norm_nonneg _
  have hp0 := Rqc.PowerSums.p2_nonneg (stepC B)
  have hp1 : Rqc.PowerSums.p (stepC B) 2 ≤ d * Rqc.PowerSums.ε (stepC B) ^ 2 := Rqc.PowerSums.p2_le _
  have hε2 : Rqc.PowerSums.ε (stepC B) ^ 2 ≤ 1 := by nlinarith
  have hp : Rqc.PowerSums.p (stepC B) 2 ≤ d * (d - 1) := by nlinarith
  have h := VarZBound.varZ_bound d hdR _ hp0 hp t
  simp only at h
  have hτ : Rqc.PowerSums.κ d (stepC B) * t = (t : ℝ) * d * Rqc.PowerSums.p (stepC B) 2 / ((d : ℝ) ^ 2 - 1) := by
    unfold Rqc.PowerSums.κ; ring
  rw [hτ]
  exact h

/-- `log det A = Σ log(1 + c_i)` -/
theorem log_det_stepMat (hB : IsUnit B.det) :
    Real.log (stepMat B).det.re = ∑ i, Real.log (1 + stepC B i) := by
  have hA : (stepMat B).PosDef := Rqc.posDef_conjTranspose_mul_self_of_isUnit hB
  rw [← Rqc.specSum_log hA, Rqc.specSum_of_isHermitian (stepMat_isHermitian B)]
  simp [stepC, stepEig]

/-- **Determinant floor, `c`-level** (`lem:det-floor`): `Λ₀ = −(t/d) log det A ≤ 0.511 τ` for
`d ≥ 2`, `tr A = d`, `ε ≤ 1/33`. -/
theorem Λ0_le_process (hd : 2 ≤ d) (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (t : ℕ) :
    -((t : ℝ) / d * Real.log (stepMat B).det.re) ≤ 0.511 * (Rqc.PowerSums.κ d (stepC B) * t) := by
  have h := FluctGlue.Λ0_le hd (stepC B) (sum_stepC B htr) hε t
  rw [log_det_stepMat B hB]
  unfold Rqc.PowerSums.κ Rqc.PowerSums.p
  linarith

/-- **Theorem 3 with the simplified fluctuation bound** (`thm:core` + `cor:Phiflsimple`, the
fluctuation terms of eq:mainsimple): for `d ≥ 16`, `B` invertible, `tr A = d`, `ε ≤ 1/33` and
`τ = κ t ≤ d/8`,
`|E S_t − (log d − E D̂_t)| ≤ [τ(2.75+2.61τ) + τ²(1.16τ + 2.27 log(d/2))]/d + 2.84τ²(1+0.41τ)/d²`. -/
theorem core_simple (H : Rqc.Spectral.HarishChandra d) (H4 : CChannel.Zeta4Facts d) (hd : 16 ≤ d)
    (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (t : ℕ)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let τ := Rqc.PowerSums.κ d (stepC B) * (t : ℝ)
    |(∫ U, S B t U ∂Walk.P t) - (Real.log d - ∫ U, Walk.Dhat B t U ∂Walk.P t)|
      ≤ (τ * (2.75 + 2.61 * τ) + τ ^ 2 * (1.16 * τ + 2.27 * Real.log (d / 2))) / d
          + 2.84 * τ ^ 2 * (1 + 0.41 * τ) / d ^ 2 := by
  intro τ
  have hd2 : 2 ≤ d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hε0 : 0 ≤ Rqc.PowerSums.ε (stepC B) := norm_nonneg _
  have hℳ := Em2sq_le_process B H H4 (by omega) hB htr hε t
  have hcore := core B H hd2 hB htr t _ hℳ
  simp only at hcore
  have hV := varZ_le B H hd2 hB htr (by linarith) t
  have hΛ := Λ0_le_process B hd2 hB htr hε t
  have hΛ0 := Λ0_nonneg B (by omega) hB htr t
  have hτdef : Rqc.PowerSums.κ d (stepC B) * (t : ℝ) = τ := rfl
  rw [hτdef] at hV hΛ hcore hτd
  have hτnn : 0 ≤ τ := by
    have hκ : 0 ≤ Rqc.PowerSums.κ d (stepC B) := by
      unfold Rqc.PowerSums.κ
      have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      exact div_nonneg (mul_nonneg hd0.le (Rqc.PowerSums.p2_nonneg _)) this
    exact mul_nonneg hκ (Nat.cast_nonneg t)
  set V : ℝ := ((d : ℝ) + 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [2]) (stepMat B) ^ t
      + ((d : ℝ) - 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [1, 1]) (stepMat B) ^ t - 1
    with hVdef
  set Λ0 : ℝ := -((t : ℝ) / d * Real.log (stepMat B).det.re) with hΛ0def
  set L : ℝ := (d : ℝ) * Λ0 + ((d : ℝ) - 1) * Real.log ((d : ℝ) / 2) with hLdef
  set ε := Rqc.PowerSums.ε (stepC B) with hεdef
  refine hcore.trans ?_
  clear_value V Λ0 L τ ε
  clear hcore hℳ
  have hlogd2 : 0 ≤ Real.log ((d : ℝ) / 2) := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    have h1 : 0 ≤ (d : ℝ) * Λ0 := mul_nonneg hd0.le hΛ0
    have h2 : 0 ≤ ((d : ℝ) - 1) * Real.log ((d : ℝ) / 2) := mul_nonneg (by linarith) hlogd2
    linarith
  have hLraw : L ≤ FluctSimple.LA d (0.511 * τ) := by
    rw [hLdef]
    unfold FluctSimple.LA
    have : (d : ℝ) * Λ0 ≤ d * (0.511 * τ) := mul_le_mul_of_nonneg_left hΛ hd0.le
    linarith
  have hVb0 : 0 ≤ FluctSimple.Vb d τ := by
    unfold FluctSimple.Vb
    have h1 : 0 ≤ 1 - 1 / (d : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    positivity
  have hsqM0 : 0 ≤ √(FluctSimple.Mb d τ ε) + Real.exp (-1) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hsV : √V ≤ √(FluctSimple.Vb d τ) := Real.sqrt_le_sqrt hV
  have hcoef0 : (0 : ℝ) ≤ 5 + 4 * Λ0 + 4 * L := by linarith
  have hcoefle : 5 + 4 * Λ0 + 4 * L ≤ 5 + 4 * (0.511 * τ) + 4 * FluctSimple.LA d (0.511 * τ) := by
    linarith
  have htermA : 2 * √V * (√(FluctSimple.Mb d τ ε) + Real.exp (-1))
      ≤ 2 * √(FluctSimple.Vb d τ) * (√(FluctSimple.Mb d τ ε) + Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsV (by norm_num)) hsqM0
  have htermB : (5 + 4 * Λ0 + 4 * L) * V
      ≤ (5 + 4 * (0.511 * τ) + 4 * FluctSimple.LA d (0.511 * τ)) * FluctSimple.Vb d τ :=
    calc (5 + 4 * Λ0 + 4 * L) * V ≤ (5 + 4 * Λ0 + 4 * L) * FluctSimple.Vb d τ :=
          mul_le_mul_of_nonneg_left hV hcoef0
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoefle hVb0
  refine (add_le_add htermA htermB).trans ?_
  exact FluctSimple.Phifl_simple d τ ε (0.511 * τ) hdR hτnn hτd hε0 hε (by linarith) le_rfl

end Fluct

#print axioms Fluct.entropy_identity
#print axioms Fluct.det_floor
#print axioms Fluct.Λ0_nonneg
#print axioms Fluct.abs_Dhat_le_LA
#print axioms Fluct.zeta4_psi
#print axioms Fluct.Em2sq_le_process
#print axioms Fluct.varZ_le
#print axioms Fluct.Λ0_le_process
#print axioms Fluct.core
#print axioms Fluct.core_simple
