import ExactEntropy.Route2.MatLog
import ExactEntropy.Route2.LogIntegral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# The linear resolvent path (route2 plan, row `ResolventPath`; `route2_alt.tex` Lemma ftc, Prop log step 1)

* `res H u = (H + u • 1)⁻¹`; `res_eig`: eigen form `V diag((μ+u)⁻¹) Vᴴ` for Hermitian `H`;
* `hasDerivAt_resolvent` (matrix-valued, stated under the scoped `L2Operator` norm) and the
  instance-free `hasDerivAt_re_trace_resolvent`: `d/ds re tr(N R_s) = −re tr(N R_s Δ R_s)`;
* `re_trace_mlog_eq_integral : re tr(Y log A) = ∫₀^∞ re tr(Y((1+u)⁻¹ − (A+u)⁻¹)) du` (`A ≻ 0`);
* `resolvent_ftc`, `norm_phi_le` (`|φ(s,u)| ≤ K/(c+u)²` with the explicit entrywise
  `K = d²·(Σ|Nᵢⱼ|)(Σ|Δₖₗ|)`), `integrable_phi`, and
  `log_diff_eq_iint : re tr(N(log(Ω₀+Δ) − log Ω₀)) = ∫₀¹ ∫₀^∞ re tr(N R Δ R) du ds`,
  `R = (Ω₀ + sΔ + u)⁻¹`, under `Ω₀ + sΔ ⪰ c·1` on `[0,1]`, `c > 0`.
  (For the note's `re tr(Y·Mᴴ(log Ω₁ − log Ω₀)M)` take `N = M Y Mᴴ`: `log_diff_eq_iint_conj`.)
-/

open Matrix MeasureTheory Set
open scoped ComplexOrder

noncomputable section

namespace Route2

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- the resolvent `(H + u)⁻¹` -/
def res (H : Mat) (u : ℝ) : Mat := (H + u • (1 : Mat))⁻¹

/-- `H - c ⪰ 0 ⇒` all eigenvalues `≥ c` -/
theorem le_eigenvalues {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : (H - c • (1 : Mat)).PosSemidef) (k : Fin d) : c ≤ hH.eigenvalues k := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have h1 := h.conjTranspose_mul_mul_same V
  have e : Vᴴ * (H - c • (1 : Mat)) * V
      = diagonal (fun i => (hH.eigenvalues i : ℂ)) - c • (1 : Mat) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, eig_conj_self hH, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, eig_unitary hH]
  rw [e] at h1
  have := h1.diag_nonneg (i := k)
  simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq] at this
  have := Complex.nonneg_iff.mp this
  simp at this
  exact this

/-- `H - c ⪰ 0`, `c + u > 0 ⇒ H + u ≻ 0` -/
theorem posDef_shift {H : Mat} {c u : ℝ} (h : (H - c • (1 : Mat)).PosSemidef) (hcu : 0 < c + u) :
    (H + u • (1 : Mat)).PosDef := by
  have e : H + u • (1 : Mat) = (H - c • (1 : Mat)) + (c + u) • (1 : Mat) := by
    rw [add_smul]; abel
  rw [e]
  exact PosDef.posSemidef_add h (PosDef.one.smul hcu)

/-- eigen form of the resolvent -/
theorem res_eig {H : Mat} (hH : H.IsHermitian) (u : ℝ) (hu : ∀ k, hH.eigenvalues k + u ≠ 0) :
    res H u = (hH.eigenvectorUnitary : Mat) *
      diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) * (hH.eigenvectorUnitary : Mat)ᴴ := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hVH : H + u • (1 : Mat) = V * diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ)) * Vᴴ := by
    have hdiag : diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ))
        = Vᴴ * (H + u • (1 : Mat)) * V := by
      rw [Matrix.mul_add, Matrix.add_mul, eig_conj_self hH, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, eig_unitary hH]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eig_unitary' hH, Matrix.one_mul,
      Matrix.mul_assoc, eig_unitary' hH, Matrix.mul_one]
  unfold res
  refine Matrix.inv_eq_right_inv ?_
  rw [hVH]
  have : V * diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ)) * Vᴴ *
      (V * diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) * Vᴴ)
      = V * (diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ)) * (Vᴴ * V) *
        diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))) * Vᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, eig_unitary hH, Matrix.mul_one, diagonal_mul_diagonal]
  have hd : diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ) *
      (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← diagonal_one]; congr 1; funext k
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hu k), Complex.ofReal_one]
  rw [hd, Matrix.mul_one, eig_unitary' hH]

/-! ## Entrywise bounds -/

/-- entries of `(H + u)⁻¹` are at most `d/(c+u)` when `H ⪰ c`, `c > 0`, `u ≥ 0` -/
theorem norm_res_apply_le {H : Mat} (hH : H.IsHermitian) {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (h : (H - c • (1 : Mat)).PosSemidef) (i j : Fin d) :
    ‖res H u i j‖ ≤ d * (c + u)⁻¹ := by
  have hge := le_eigenvalues hH h
  have hpos : ∀ k, 0 < hH.eigenvalues k + u := fun k => by linarith [hge k]
  rw [res_eig hH u (fun k => (hpos k).ne')]
  have hU := hH.eigenvectorUnitary.2
  rw [Matrix.mul_apply]
  calc ‖∑ k, ((hH.eigenvectorUnitary : Mat) *
          diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))) i k *
          ((hH.eigenvectorUnitary : Mat))ᴴ k j‖
      ≤ ∑ k, ‖((hH.eigenvectorUnitary : Mat) *
          diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))) i k *
          ((hH.eigenvectorUnitary : Mat))ᴴ k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, (c + u)⁻¹ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.mul_diagonal, conjTranspose_apply, norm_mul, norm_mul, norm_star,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos k))]
        have h1 := entry_norm_bound_of_unitary hU i k
        have h2 := entry_norm_bound_of_unitary hU j k
        have h3 : (hH.eigenvalues k + u)⁻¹ ≤ (c + u)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith [hge k])
        calc ‖(hH.eigenvectorUnitary : Mat) i k‖ * (hH.eigenvalues k + u)⁻¹ *
              ‖(hH.eigenvectorUnitary : Mat) j k‖
            ≤ 1 * (c + u)⁻¹ * 1 := by have := (inv_pos.2 (hpos k)).le; gcongr
          _ = (c + u)⁻¹ := by ring
    _ = d * (c + u)⁻¹ := by simp

/-- `|tr(N R Δ S)| ≤ γ²(Σ|N|)(Σ|Δ|)` for entrywise-bounded `R`, `S` -/
theorem norm_trace_mul4_le (N R Δ S : Mat) {γ : ℝ} (hR : ∀ i j, ‖R i j‖ ≤ γ)
    (hS : ∀ i j, ‖S i j‖ ≤ γ) :
    ‖(N * (R * Δ * S)).trace‖ ≤ γ ^ 2 * ((∑ i, ∑ j, ‖N i j‖) * ∑ k, ∑ l, ‖Δ k l‖) := by
  have h1 : ∀ j i, ‖(R * Δ * S) j i‖ ≤ γ ^ 2 * ∑ k, ∑ l, ‖Δ k l‖ := by
    intro j i
    have hγ : 0 ≤ γ := (norm_nonneg _).trans (hR j i)
    simp only [Matrix.mul_apply]
    calc ‖∑ l, (∑ k, R j k * Δ k l) * S l i‖
        ≤ ∑ l, ‖(∑ k, R j k * Δ k l) * S l i‖ := norm_sum_le _ _
      _ ≤ ∑ l, (∑ k, γ * ‖Δ k l‖) * γ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul]
          refine mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (hS l i)
            (norm_nonneg _) (Finset.sum_nonneg fun k _ => by positivity)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hR j k) (norm_nonneg _)
      _ = γ ^ 2 * ∑ k, ∑ l, ‖Δ k l‖ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e : (N * (R * Δ * S)).trace = ∑ i, ∑ j, N i j * (R * Δ * S) j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [e]
  calc ‖∑ i, ∑ j, N i j * (R * Δ * S) j i‖
      ≤ ∑ i, ∑ j, ‖N i j‖ * (γ ^ 2 * ∑ k, ∑ l, ‖Δ k l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h1 j i) (norm_nonneg _)
    _ = γ ^ 2 * ((∑ i, ∑ j, ‖N i j‖) * ∑ k, ∑ l, ‖Δ k l‖) := by
        simp_rw [← Finset.sum_mul]; ring

/-! ## Derivative along the line (scoped `L2Operator` norm confined to this section) -/

section Deriv
open scoped Matrix.Norms.L2Operator

/-- `d/ds (A + sΔ + u)⁻¹ = −R Δ R` (matrix-valued, `L2Operator` norm) -/
theorem hasDerivAt_resolvent (A Δ : Mat) (u s : ℝ) (h : (A + s • Δ + u • (1 : Mat)).PosDef) :
    HasDerivAt (fun t : ℝ => res (A + t • Δ) u)
      (-(res (A + s • Δ) u * Δ * res (A + s • Δ) u)) s := by
  have hU : IsUnit (A + s • Δ + u • (1 : Mat)) := h.isUnit
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit
  have h2 : HasDerivAt (fun t : ℝ => A + t • Δ + u • (1 : Mat)) Δ s := by
    simpa using (((hasDerivAt_id s).smul_const Δ).const_add A).add_const (u • (1 : Mat))
  have := h1.comp_hasDerivAt s h2
  have e : (fun t : ℝ => res (A + t • Δ) u) = Ring.inverse ∘ (fun t : ℝ => A + t • Δ + u • (1 : Mat)) :=
    funext fun t => Matrix.nonsing_inv_eq_ringInverse _
  rw [e]
  convert this using 1
  simp [res, Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_assoc]

/-- instance-free trace form: `d/ds re tr(N R_s) = −re tr(N R_s Δ R_s)` -/
theorem hasDerivAt_re_trace_resolvent (N A Δ : Mat) (u s : ℝ)
    (h : (A + s • Δ + u • (1 : Mat)).PosDef) :
    HasDerivAt (fun t : ℝ => (N * res (A + t • Δ) u).trace.re)
      (-(N * (res (A + s • Δ) u * Δ * res (A + s • Δ) u)).trace.re) s := by
  let L : Mat →ₗ[ℝ] ℝ :=
    { toFun := fun X => (N * X).trace.re
      map_add' := fun X Y => by simp [Matrix.mul_add]
      map_smul' := fun r X => by simp }
  have := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_resolvent A Δ u s h)
  convert this using 1
  · rfl
  · simp [L, LinearMap.coe_toContinuousLinearMap']

end Deriv

/-! ## The resolvent integral for `re tr(Y log A)` -/

private lemma integrableOn_inv_sq {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun u : ℝ => ((m + u) ^ 2)⁻¹) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_sq_resolvent m hm).const_mul (m ^ 2)⁻¹)
    (fun u _ => ?_) measurableSet_Ioi
  have : m ^ 2 ≠ 0 := by positivity
  field_simp

private lemma integrableOn_logres {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (x + u)⁻¹) (Ioi 0) := by
  set m := min 1 x
  have hm : 0 < m := lt_min one_pos hx
  refine Integrable.mono' ((integrableOn_inv_sq hm).const_mul |x - 1|) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu : (0:ℝ) < u := hu
    exact ((continuousAt_const.add continuousAt_id).inv₀ (by simp only [Pi.add_apply, id]; linarith)).sub
      ((continuousAt_const.add continuousAt_id).inv₀ (by simp only [Pi.add_apply, id]; linarith)) |>.continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
    have hu : (0:ℝ) < u := hu
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ x := min_le_right _ _
    have e : (1 + u)⁻¹ - (x + u)⁻¹ = (x - 1) * ((1 + u) * (x + u))⁻¹ := by
      field_simp; ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < ((1 + u) * (x + u))⁻¹)]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (abs_nonneg _)
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- pointwise eigen form of `re tr(Y((1+u)⁻¹ − (A+u)⁻¹))` -/
theorem re_trace_mul_logres (Y : Mat) {A : Mat} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (Y * ((1 + u)⁻¹ • (1 : Mat) - res A u)).trace.re
      = ∑ j, (((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
          (hA.isHermitian.eigenvectorUnitary : Mat)) j j).re *
          ((1 + u)⁻¹ - (hA.isHermitian.eigenvalues j + u)⁻¹) := by
  set hH := hA.isHermitian
  have hpos : ∀ k, 0 < hH.eigenvalues k + u := fun k => by linarith [hA.eigenvalues_pos k]
  have e : (1 + u)⁻¹ • (1 : Mat) - res A u = (hH.eigenvectorUnitary : Mat) *
      diagonal (fun k => (((1 + u)⁻¹ - (hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Mat)ᴴ := by
    have hd : diagonal (fun k => (((1 + u)⁻¹ - (hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))
        = (1 + u)⁻¹ • (1 : Mat) - diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    rw [res_eig hH u (fun k => (hpos k).ne'), hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, eig_unitary' hH]
  rw [e]
  exact re_trace_mul_conj_diagonal _ _ _

theorem integrableOn_re_trace_logres (Y : Mat) {A : Mat} (hA : A.PosDef) :
    IntegrableOn (fun u : ℝ => (Y * ((1 + u)⁻¹ • (1 : Mat) - res A u)).trace.re) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun j _ =>
    (integrableOn_logres (hA.eigenvalues_pos j)).const_mul
      (((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
        (hA.isHermitian.eigenvectorUnitary : Mat)) j j).re) (fun u hu => ?_)
    measurableSet_Ioi
  exact (re_trace_mul_logres Y hA (le_of_lt hu)).symm

/-- `re tr(Y log A) = ∫₀^∞ re tr(Y((1+u)⁻¹ − (A+u)⁻¹)) du` for `A ≻ 0` -/
theorem re_trace_mlog_eq_integral (Y : Mat) {A : Mat} (hA : A.PosDef) :
    (Y * mlog A).trace.re
      = ∫ u in Ioi (0:ℝ), (Y * ((1 + u)⁻¹ • (1 : Mat) - res A u)).trace.re := by
  rw [re_trace_mul_mlog Y hA.isHermitian,
    sum_mul_log_eq_integral _ _ _ hA.eigenvalues_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  exact (re_trace_mul_logres Y hA (le_of_lt hu)).symm

/-! ## The path `Ω_s = Ω₀ + sΔ`: FTC, domination, Fubini -/

/-- the integrand `φ(s,u) = re tr(N R Δ R)`, `R = (Ω₀ + sΔ + u)⁻¹` -/
def phi (N Ω₀ Δ : Mat) (s u : ℝ) : ℝ :=
  (N * (res (Ω₀ + s • Δ) u * Δ * res (Ω₀ + s • Δ) u)).trace.re

/-- the explicit domination constant `K = d²·(Σ|Nᵢⱼ|)(Σ|Δₖₗ|)` -/
def phiK (N Δ : Mat) : ℝ := (d : ℝ) ^ 2 * ((∑ i, ∑ j, ‖N i j‖) * ∑ k, ∑ l, ‖Δ k l‖)

theorem isHermitian_of_shift {H : Mat} {c : ℝ} (h : (H - c • (1 : Mat)).PosSemidef) :
    H.IsHermitian := by
  simpa using h.1.add (isHermitian_real_smul_one (d := d) c)

variable {N Ω₀ Δ : Matrix (Fin d) (Fin d) ℂ} {c : ℝ}

theorem continuousOn_phi (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    ContinuousOn (fun p : ℝ × ℝ => phi N Ω₀ Δ p.1 p.2) (Icc 0 1 ×ˢ Ici 0) := by
  intro p hp
  obtain ⟨hs, hu⟩ := hp
  have hu : (0:ℝ) ≤ p.2 := hu
  have hPD := posDef_shift (hΩ p.1 hs) (u := p.2) (by linarith)
  have hdet : (Ω₀ + p.1 • Δ + p.2 • (1 : Mat)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit).ne_zero
  have hinv : ContinuousAt Inv.inv (Ω₀ + p.1 • Δ + p.2 • (1 : Mat)) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hg : Continuous (fun q : ℝ × ℝ => Ω₀ + q.1 • Δ + q.2 • (1 : Mat)) := by fun_prop
  have hR : ContinuousAt (fun q : ℝ × ℝ => res (Ω₀ + q.1 • Δ) q.2) p :=
    hinv.comp (f := fun q : ℝ × ℝ => Ω₀ + q.1 • Δ + q.2 • (1 : Mat)) hg.continuousAt
  have hF : Continuous (fun X : Mat => (N * (X * Δ * X)).trace.re) := by fun_prop
  exact (hF.continuousAt.comp hR).continuousWithinAt

/-- `|φ(s,u)| ≤ K/(c+u)²` on `[0,1] × [0,∞)` -/
theorem norm_phi_le (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef)
    {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) :
    ‖phi N Ω₀ Δ s u‖ ≤ phiK N Δ * ((c + u) ^ 2)⁻¹ := by
  have hb := norm_res_apply_le (isHermitian_of_shift (hΩ s hs)) hc hu (hΩ s hs)
  have := norm_trace_mul4_le N _ Δ _ hb hb
  rw [phi, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans (this.trans (le_of_eq ?_))
  rw [phiK, mul_pow, inv_pow]; ring

theorem integrable_phi (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    Integrable (fun p : ℝ × ℝ => phi N Ω₀ Δ p.1 p.2)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hmeas : MeasurableSet (Ioc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) := measurableSet_Ioc.prod measurableSet_Ioi
  have hsub : Ioc (0:ℝ) 1 ×ˢ Ioi (0:ℝ) ⊆ Icc 0 1 ×ˢ Ici 0 :=
    prod_mono Ioc_subset_Icc_self Ioi_subset_Ici_self
  have hK : Integrable (fun _ : ℝ => phiK N Δ) (volume.restrict (Ioc (0:ℝ) 1)) :=
    integrableOn_const (by simp)
  refine Integrable.mono' (hK.mul_prod (integrableOn_inv_sq hc)) ?_ ?_
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((continuousOn_phi hc hΩ).mono hsub).aestronglyMeasurable hmeas
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun p hp => ?_)
    obtain ⟨hs, hu⟩ := hsub hp
    exact norm_phi_le hc hΩ hs hu

/-- fundamental theorem of calculus along the path, at fixed `u ≥ 0` -/
theorem resolvent_ftc (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) {u : ℝ} (hu : 0 ≤ u) :
    (N * (res Ω₀ u - res (Ω₀ + Δ) u)).trace.re = ∫ s in (0:ℝ)..1, phi N Ω₀ Δ s u := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (N * res (Ω₀ + t • Δ) u).trace.re)
      (-phi N Ω₀ Δ s u) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact hasDerivAt_re_trace_resolvent N Ω₀ Δ u s (posDef_shift (hΩ s hs) (by linarith))
  have hcont : ContinuousOn (fun s => -phi N Ω₀ Δ s u) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have := (continuousOn_phi (N := N) hc hΩ).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => (⟨hs, (show u ∈ Ici (0:ℝ) from hu)⟩ : (s, u) ∈ Icc (0:ℝ) 1 ×ˢ Ici 0))
    exact this.neg
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at this
  simp only [one_smul, zero_smul, add_zero] at this
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- `re tr(N(log(Ω₀+Δ) − log Ω₀)) = ∫₀¹ ∫₀^∞ re tr(N R Δ R) du ds` -/
theorem log_diff_eq_iint (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    (N * (mlog (Ω₀ + Δ) - mlog Ω₀)).trace.re
      = ∫ s in (0:ℝ)..1, ∫ u in Ioi (0:ℝ), phi N Ω₀ Δ s u := by
  have hPD0 : Ω₀.PosDef := by
    simpa using posDef_shift (hΩ 0 ⟨le_rfl, zero_le_one⟩) (u := 0) (by linarith)
  have hPD1 : (Ω₀ + Δ).PosDef := by
    simpa using posDef_shift (hΩ 1 ⟨zero_le_one, le_rfl⟩) (u := 0) (by linarith)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, re_trace_mlog_eq_integral N hPD1,
    re_trace_mlog_eq_integral N hPD0,
    ← integral_sub (integrableOn_re_trace_logres N hPD1) (integrableOn_re_trace_logres N hPD0),
    intervalIntegral.integral_of_le zero_le_one]
  calc ∫ u in Ioi (0:ℝ), ((N * ((1 + u)⁻¹ • (1 : Mat) - res (Ω₀ + Δ) u)).trace.re
        - (N * ((1 + u)⁻¹ • (1 : Mat) - res Ω₀ u)).trace.re)
      = ∫ u in Ioi (0:ℝ), ∫ s in Ioc (0:ℝ) 1, phi N Ω₀ Δ s u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [← intervalIntegral.integral_of_le zero_le_one, ← resolvent_ftc hc hΩ (le_of_lt hu)]
        simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]; ring
    _ = ∫ s in Ioc (0:ℝ) 1, ∫ u in Ioi (0:ℝ), phi N Ω₀ Δ s u :=
        (integral_integral_swap (f := fun s u => phi N Ω₀ Δ s u) (integrable_phi hc hΩ)).symm

/-- the note's form: `re tr(Y·Mᴴ(log(Ω₀+Δ) − log Ω₀)M) = ∫₀¹∫₀^∞ φ` with `N = M Y Mᴴ` -/
theorem log_diff_eq_iint_conj (Y M : Mat) (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    (Y * (Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀) * M)).trace.re
      = ∫ s in (0:ℝ)..1, ∫ u in Ioi (0:ℝ), phi (M * Y * Mᴴ) Ω₀ Δ s u := by
  rw [← log_diff_eq_iint hc hΩ]
  have e : (Y * (Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀) * M)).trace
      = (M * Y * Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀)).trace := by
    rw [show Y * (Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀) * M)
        = (Y * Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀)) * M by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]

end Route2

#print axioms Route2.hasDerivAt_resolvent
#print axioms Route2.hasDerivAt_re_trace_resolvent
#print axioms Route2.re_trace_mlog_eq_integral
#print axioms Route2.resolvent_ftc
#print axioms Route2.integrable_phi
#print axioms Route2.log_diff_eq_iint
#print axioms Route2.log_diff_eq_iint_conj
