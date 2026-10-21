import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.Spectrum
import ExactEntropy.Rate.ZStep
import RqcLean.Matrix.SpecSum
import RqcLean.Spectral.PowerSums

/-!
# Rate note 4, Lemma 3.1 (one step of `Z`, l. 183–195): `|ξ| ≤ ε` and `E_u ξ² ≤ κ/d`

In the Lean idiom of `Rate/ZStep.lean` (Fubini peeling the oldest coordinate): `Z_{t+1}(cons u V) =
Z_t(V)(1 + ξ(u, X_t V))` (`Rate.Z_cons`), `ξ(u, M) = tr((BB† − 1)u†Mu)/tr M` (`Rate.xi`), `E_u ξ = 0` and
`Z² E_u ξ² = (κ/d²) μ₂` (`Rate.Zstep`). New here:
* `eps_conjTranspose`: `ε(stepC Bᴴ) = ε(stepC B)` (`BB†` and `B†B` have the same characteristic polynomial,
  `Matrix.charpoly_mul_comm`; eigenvalues = roots, `Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`);
* `xi_abs_le` (the `|ξ_s| ≤ ε` of Lemma 3.1, not formalised in `Rate/ZStep.lean`): for `M ⪰ 0` with `tr M > 0`,
  `|tr(K N)| ≤ ‖K‖ tr N` for `N = u†Mu ⪰ 0`, `K = BB† − 1` Hermitian with spectrum `stepC Bᴴ`;
* `mu2_le_purity`: `μ₂ ≤ (d − 1)Z²` (eigenvalues `≥ 0`: `Σλᵢ² ≤ (Σλᵢ)²`);
* `xi_sq_int_le`: `E_u ξ(u, X_t V)² ≤ κ(d−1)/d² ≤ κ/d` (from `Rate.Zstep` and `mu2_le_purity`).
-/

open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace Rate4

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- one direction of `eps_conjTranspose`: every eigenvalue of `stepMat Bᴴ` is one of `stepMat B`
(same characteristic polynomial) -/
theorem xib_eps_le : Rqc.PowerSums.ε (Setting.stepC Bᴴ) ≤ Rqc.PowerSums.ε (Setting.stepC B) := by
  unfold Rqc.PowerSums.ε
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => ?_)
  have h1 := (Setting.stepMat_isHermitian Bᴴ).roots_charpoly_eq_eigenvalues
  have h2 := (Setting.stepMat_isHermitian B).roots_charpoly_eq_eigenvalues
  have hcp : (Setting.stepMat Bᴴ).charpoly = (Setting.stepMat B).charpoly := by
    show (Bᴴᴴ * Bᴴ).charpoly = (Bᴴ * B).charpoly
    rw [Matrix.charpoly_mul_comm, Matrix.conjTranspose_conjTranspose]
  have hmem : ((Setting.stepEig Bᴴ i : ℝ) : ℂ) ∈ (Setting.stepMat B).charpoly.roots := by
    rw [← hcp, h1]
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, rfl⟩
  rw [h2] at hmem
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hmem
  have hj' : Setting.stepEig B j = Setting.stepEig Bᴴ i := by
    have : ((Setting.stepEig B j : ℝ) : ℂ) = ((Setting.stepEig Bᴴ i : ℝ) : ℂ) := hj
    exact_mod_cast this
  have := norm_le_pi_norm (Setting.stepC B) j
  simpa [Setting.stepC, hj'] using this

/-- `BB† − 1` and `B†B − 1` have the same sup-norm of eigenvalues -/
theorem eps_conjTranspose : Rqc.PowerSums.ε (Setting.stepC Bᴴ) = Rqc.PowerSums.ε (Setting.stepC B) := by
  refine le_antisymm (xib_eps_le B) ?_
  simpa using xib_eps_le Bᴴ

/-- `|ξ(u, M)| ≤ ε` for `M ⪰ 0`, `tr M > 0` -/
theorem xi_abs_le {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) (hM0 : 0 < M.trace.re)
    (u : UG d) : |Rate.xi B u M| ≤ Rqc.PowerSums.ε (Setting.stepC B) := by
  rw [← eps_conjTranspose B]
  set c := Setting.stepC Bᴴ with hc
  have hH := Setting.stepMat_isHermitian Bᴴ
  set W : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hW
  have hspec : Setting.stepMat Bᴴ
      = W * diagonal (fun i => (Setting.stepEig Bᴴ i : ℂ)) * star W := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hWW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hK : B * Bᴴ - 1 = W * diagonal (fun i => (c i : ℂ)) * star W := by
    have e1 : B * Bᴴ = Setting.stepMat Bᴴ := by
      show B * Bᴴ = Bᴴᴴ * Bᴴ
      rw [Matrix.conjTranspose_conjTranspose]
    have e2 : diagonal (fun i => (c i : ℂ))
        = diagonal (fun i => (Setting.stepEig Bᴴ i : ℂ)) - 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hc, Setting.stepC]
      · simp [hij]
    rw [e1, hspec, e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWW]
  set N : Matrix (Fin d) (Fin d) ℂ :=
    star (u : Matrix (Fin d) (Fin d) ℂ) * M * (u : Matrix (Fin d) (Fin d) ℂ) with hN
  set P : Matrix (Fin d) (Fin d) ℂ := star W * N * W with hP
  have hPpsd : P.PosSemidef := by
    have h := (hM.conjTranspose_mul_mul_same (u : Matrix (Fin d) (Fin d) ℂ)).conjTranspose_mul_mul_same W
    simpa [hP, hN, Matrix.star_eq_conjTranspose] using h
  have htrKN : ((B * Bᴴ - 1) * N).trace = ∑ j, P j j * (c j : ℂ) := by
    rw [hK, ← Rate.trace_mul_diagonal]
    have : W * diagonal (fun i => (c i : ℂ)) * star W * N
        = W * diagonal (fun i => (c i : ℂ)) * (star W * N) := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_cycle, hP, Matrix.mul_assoc (star W * N)]
  have htrP : P.trace = M.trace := by
    rw [hP, Matrix.trace_mul_cycle, hWW, Matrix.one_mul, hN, Matrix.trace_mul_cycle,
      Matrix.mem_unitaryGroup_iff.mp u.2, Matrix.one_mul]
  have hPre : ∀ j, 0 ≤ (P j j).re := fun j => (Complex.nonneg_iff.1 hPpsd.diag_nonneg).1
  have hnum : ((B * Bᴴ - 1) * N).trace.re = ∑ j, (P j j).re * c j := by
    rw [htrKN, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Complex.mul_re]
  have hden : M.trace.re = ∑ j, (P j j).re := by
    rw [← htrP, Matrix.trace, Complex.re_sum]; rfl
  have hxi : Rate.xi B u M = ((B * Bᴴ - 1) * N).trace.re / M.trace.re := rfl
  rw [hxi, abs_div, abs_of_pos hM0, div_le_iff₀ hM0, hnum, hden, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul, abs_of_nonneg (hPre j), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hPre j)
  have := norm_le_pi_norm c j
  simpa [Rqc.PowerSums.ε, Real.norm_eq_abs] using this

/-- `tr X_t > 0` -/
theorem xib_trace_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) :
    0 < (Walk.X B t V).trace.re := by
  have hPD := Walk.X_posDef B hB t V
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [hPD.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_pos (fun i _ => by simpa using hPD.eigenvalues_pos i) Finset.univ_nonempty

/-- `Z_t > 0` -/
theorem xib_Z_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) :
    0 < Walk.Z B t V := by
  have hPD := Walk.X_posDef B hB t V
  unfold Walk.Z
  rw [Rqc.specSum_id hPD.1]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos (xib_trace_pos B hd hB t V) hd'

/-- process form: `|ξ(u, X_t V)| ≤ ε` -/
theorem xi_abs_le_X (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) (u : UG d) :
    |Rate.xi B u (Walk.X B t V)| ≤ Rqc.PowerSums.ε (Setting.stepC B) :=
  xi_abs_le B (Walk.X_posDef B hB t V).posSemidef (xib_trace_pos B hd hB t V) u

/-- `μ₂ ≤ (d − 1) Z²` (purity bound, l. 193–194) -/
theorem mu2_le_purity (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → UG d) :
    Rate.mu2 B t U ≤ ((d : ℝ) - 1) * Walk.Z B t U ^ 2 := by
  have hPD := Walk.X_posDef B hB t U
  have hZ : Walk.Z B t U = (∑ i, hPD.1.eigenvalues i) / d := by
    unfold Walk.Z
    rw [Rqc.specSum_of_isHermitian hPD.1]
    rfl
  have hm2 : Walk.m2 B t U = (∑ i, hPD.1.eigenvalues i ^ 2) / d := by
    unfold Walk.m2
    rw [Rqc.specSum_of_isHermitian hPD.1]
  have hsq : ∑ i, hPD.1.eigenvalues i ^ 2 ≤ (∑ i, hPD.1.eigenvalues i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => (hPD.eigenvalues_pos i).le)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold Rate.mu2
  rw [hm2, hZ]
  have key : (∑ i, hPD.1.eigenvalues i ^ 2) / d ≤ (d : ℝ) * ((∑ i, hPD.1.eigenvalues i) / d) ^ 2 := by
    have e : (d : ℝ) * ((∑ i, hPD.1.eigenvalues i) / d) ^ 2 = (∑ i, hPD.1.eigenvalues i) ^ 2 / d := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hsq hd'.le
  nlinarith [key]

/-- `E_u ξ(u, X_t V)² ≤ κ/d` -/
theorem xi_sq_int_le (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (t : ℕ) (V : Fin t → UG d) :
    ∫ u, Rate.xi B u (Walk.X B t V) ^ 2 ∂haarU ≤ Rqc.PowerSums.κ d (Setting.stepC B) / d := by
  have hd0 : 0 < d := by omega
  have hZ := xib_Z_pos B hd0 hB t V
  have hstep := (Rate.Zstep B hd hB htr t V).2.1
  have hpur := mu2_le_purity B hd0 hB t V
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
    unfold Rqc.PowerSums.κ
    exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) (by nlinarith)
  set I := ∫ u, Rate.xi B u (Walk.X B t V) ^ 2 ∂haarU
  set κ := Rqc.PowerSums.κ d (Setting.stepC B)
  set Z := Walk.Z B t V
  have hZ2 : 0 < Z ^ 2 := by positivity
  -- `Z² I = κ/d² μ₂ ≤ κ/d² (d−1) Z² ≤ Z² κ/d`
  have h1 : Z ^ 2 * I ≤ Z ^ 2 * (κ / d) := by
    rw [hstep]
    have h2 : κ / (d : ℝ) ^ 2 * Rate.mu2 B t V ≤ κ / (d : ℝ) ^ 2 * (((d : ℝ) - 1) * Z ^ 2) :=
      mul_le_mul_of_nonneg_left hpur (by positivity)
    refine h2.trans (le_of_sub_nonneg ?_)
    have : Z ^ 2 * (κ / d) - κ / (d : ℝ) ^ 2 * (((d : ℝ) - 1) * Z ^ 2) = κ * Z ^ 2 / (d : ℝ) ^ 2 := by
      field_simp; ring
    rw [this]; positivity
  exact le_of_mul_le_mul_left h1 hZ2

end Rate4
