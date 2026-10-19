import ExactEntropy.Walk.GramSchmidt
import ExactEntropy.Walk.Moments
import ExactEntropy.Setting
import ExactEntropy.Rate.Diag4
import ExactEntropy.Rate.Sphere4

/-!
# Rate note §7: one step of `Z` (`lem:Zstep`)

**Which step is peeled.** In Lean `W_{t+1}(U) = W_t(Fin.tail U) · (U 0 · B)` (`Walk.W_succ`): the
coordinate `U 0` is the *first* (oldest) step, applied first, and `X_{t+1}(cons u V) =
B† u† X_t(V) u B = HaarTwirl.step B u (X_t V)` (`X_cons`). Hence
`Z_{t+1}(cons u V) = Z_t(V)(1 + ξ(u, X_t V))`, `ξ(u, M) = tr((BB† − 1) u†Mu)/tr M` (`Z_cons`), and by
Fubini on `Measure.pi` (`integral_cons`, template: the proof of `Walk.mult`) all conditional moments
are Haar integrals over `u` with `M = X_t(V)` frozen. This is the note's martingale step read in
reversed time (the note conditions on `𝓕_{s−1}` and integrates the newest `U_s`; here the fresh
unitary is the oldest one). Only the recursion for `E ζ_s⁴` is used downstream, and that recursion
is the same (the path measure is a product measure), so no filtration is needed.

The step matrix appearing here is `BB† − 1` (spectrum `Setting.stepC Bᴴ`), not `B†B − 1`
(`Setting.stepC B`); the two have the same power sums (`p_stepC_conjTranspose`, trace cyclicity).

* `xi_mean`: `E_u ξ = 0`;
* `xi_sq`: `Z² E_u ξ² = (κ/d²) μ₂`, `μ₂ = m̂₂ − Z²` (`HaarTwirl.integral_trace_conj_sq`);
* `xi_four`: `Z⁴ E_u ξ⁴ ≤ c_b h₄ μ₂²/d²` (diagonalise `M` and `BB† − 1`, Haar invariance on both sides,
  `Rate.diag4` with `K = λ − λ̄`, `Rate.m4diag_eq`, `p_stepC_conjTranspose`);
* process forms `Z_zero`, `Z_cons`, `mu2`, `mu2_nonneg`, `mu2_le_m2`.
Not formalised (not used): the note's `|ξ_s| ≤ ε`.
-/

open MeasureTheory Matrix HaarTwirl
open scoped ComplexOrder

noncomputable section

namespace Rate

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- the one-step increment `ξ(u, M) = tr((BB† − 1) u† M u)/tr M` -/
def xi (u : UG d) (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((B * Bᴴ - 1) * (star (u : Matrix (Fin d) (Fin d) ℂ) * M * (u : Matrix (Fin d) (Fin d) ℂ))).trace.re
    / M.trace.re

/-- the eigenvalue variance `μ₂ = m̂₂ − Z²` of `X_t` -/
def mu2 (t : ℕ) (U : Fin t → UG d) : ℝ := Walk.m2 B t U - Walk.Z B t U ^ 2

/-! ## The recursion and Fubini -/

/-- `Z₀ = 1` -/
theorem Z_zero (hd : 0 < d) (U : Fin 0 → UG d) : Walk.Z B 0 U = 1 := by
  unfold Walk.Z
  rw [Walk.X_zero, Spectral.specSum_id Matrix.isHermitian_one, Matrix.trace_one]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [Fintype.card_fin, Complex.natCast_re]
  field_simp

/-- `X_{t+1}(cons u V) = B† u† X_t(V) u B` -/
theorem X_cons (t : ℕ) (u : UG d) (V : Fin t → UG d) :
    Walk.X B (t + 1) (Fin.cons u V) = HaarTwirl.step B u (Walk.X B t V) := by
  unfold Walk.X HaarTwirl.step
  rw [Walk.W_cons, star_mul, star_mul]
  simp only [Matrix.mul_assoc]

/-- `Z_{t+1}(cons u V) = Z_t(V)(1 + ξ(u, X_t(V)))` -/
theorem Z_cons (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (u : UG d) (V : Fin t → UG d) :
    Walk.Z B (t + 1) (Fin.cons u V) = Walk.Z B t V * (1 + xi B u (Walk.X B t V)) := by
  have hPD := Walk.X_posDef B hB t V
  have hPD1 := Walk.X_posDef B hB (t + 1) (Fin.cons u V)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hMpos : 0 < (Walk.X B t V).trace.re := by
    rw [hPD.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    simpa using hPD.eigenvalues_pos i
  unfold Walk.Z
  rw [Spectral.specSum_id hPD1.1, Spectral.specSum_id hPD.1, X_cons B t u V, HaarTwirl.trace_step]
  set N : Matrix (Fin d) (Fin d) ℂ :=
    star (u : Matrix (Fin d) (Fin d) ℂ) * Walk.X B t V * (u : Matrix (Fin d) (Fin d) ℂ) with hNdef
  have htrN : N.trace = (Walk.X B t V).trace := by
    rw [hNdef, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff.mp u.2, Matrix.one_mul]
  have hsplit : (B * star B * N : Matrix (Fin d) (Fin d) ℂ) = (B * Bᴴ - 1) * N + N := by
    rw [Matrix.star_eq_conjTranspose, Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
  rw [hsplit, Matrix.trace_add, Complex.add_re, htrN]
  have hxi : xi B u (Walk.X B t V) = ((B * Bᴴ - 1) * N).trace.re / (Walk.X B t V).trace.re := rfl
  rw [hxi]
  have hbne : (Walk.X B t V).trace.re ≠ 0 := hMpos.ne'
  field_simp
  ring

omit B in
/-- Fubini on the path measure, peeling the coordinate `0` (`MeasurableEquiv.piFinSuccAbove`,
`measurePreserving_piFinSuccAbove`, `integral_prod_symm`; template: `Walk.mult`) -/
theorem integral_cons (t : ℕ) (f : (Fin (t + 1) → UG d) → ℝ) (hf : Continuous f) :
    ∫ U, f U ∂Walk.P (t + 1) = ∫ V, ∫ u, f (Fin.cons u V) ∂haarU ∂Walk.P t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => UG d) 0
  have hmp : MeasurePreserving e (Walk.P (t + 1)) (haarU.prod (Walk.P t)) :=
    measurePreserving_piFinSuccAbove (fun _ => haarU) 0
  let F : UG d × (Fin t → UG d) → ℝ := fun p => f (Fin.cons p.1 p.2)
  have hF : ∀ U, f U = F (e U) := by
    intro U
    have hU : U = e.symm (e U) := (e.symm_apply_apply U).symm
    conv_lhs => rw [hU]
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [F, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    rw [Fin.insertNth_zero']
  have hFc : Continuous F := hf.comp (Continuous.finCons continuous_fst continuous_snd)
  calc ∫ U, f U ∂Walk.P (t + 1) = ∫ U, F (e U) ∂Walk.P (t + 1) := by simp_rw [hF]
    _ = ∫ p, F p ∂(haarU.prod (Walk.P t)) := hmp.integral_comp e.measurableEmbedding F
    _ = ∫ V, ∫ u, F (u, V) ∂haarU ∂Walk.P t :=
        integral_prod_symm F (Walk.gs_integrable_of_continuous _ hFc)

/-! ## One-step moments of `ξ` for a frozen matrix -/

/-- `Σᵢ (λᵢ − 1)ʲ = tr((X − 1)ʲ).re` for `X` Hermitian with eigenvalues `λ` -/
theorem specSum_sub_one_pow {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) (j : ℕ) :
    Spectral.specSum (fun x => (x - 1) ^ j) Y = ((Y - 1) ^ j).trace.re := by
  have h := Spectral.specSum_polynomial hY ((Polynomial.X - 1 : Polynomial ℝ) ^ j)
  simpa only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    map_pow, map_sub, Polynomial.aeval_X, map_one] using h

/-- the trace of a Hermitian matrix is (the coercion of) its real part -/
theorem trace_eq_ofReal_re {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) :
    Y.trace = (Y.trace.re : ℂ) := by
  rw [hY.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum]

/-- the trace of a product of two Hermitian matrices is (the coercion of) its real part -/
theorem trace_mul_isHermitian_real {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (X * Y).trace = ((X * Y).trace.re : ℂ) := by
  have h : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, hY, Matrix.trace_mul_comm]
  have h' : (starRingEnd ℂ) (X * Y).trace = (X * Y).trace := h
  exact (RCLike.conj_eq_iff_re.mp h').symm

/-- `tr(X · diag(d)) = Σⱼ Xⱼⱼ dⱼ` -/
theorem trace_mul_diagonal (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    (X * Matrix.diagonal v).trace = ∑ j, X j j * v j := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']

/-- `BB†` and `B†B` have the same power sums: `p_j(stepC Bᴴ) = p_j(stepC B)` -/
theorem p_stepC_conjTranspose (j : ℕ) :
    CChannel.p (Setting.stepC Bᴴ) j = CChannel.p (Setting.stepC B) j := by
  have hA' : Setting.stepMat Bᴴ = B * Bᴴ := by
    show (Bᴴ)ᴴ * Bᴴ = B * Bᴴ
    rw [Matrix.conjTranspose_conjTranspose]
  -- rewrite both power sums as real parts of traces of shifted powers
  have hL : CChannel.p (Setting.stepC Bᴴ) j = ((Setting.stepMat Bᴴ - 1) ^ j).trace.re := by
    rw [← specSum_sub_one_pow (Setting.stepMat_isHermitian Bᴴ) j,
      Spectral.specSum_of_isHermitian (Setting.stepMat_isHermitian Bᴴ)]
    simp only [CChannel.p, Setting.stepC, Setting.stepEig]
  have hR : CChannel.p (Setting.stepC B) j = ((Bᴴ * B - 1) ^ j).trace.re := by
    rw [← specSum_sub_one_pow (Setting.stepMat_isHermitian B) j,
      Spectral.specSum_of_isHermitian (Setting.stepMat_isHermitian B)]
    simp only [CChannel.p, Setting.stepC, Setting.stepEig]
  rw [hL, hR, hA']
  -- the intertwining relation `Bᴴ * (B Bᴴ − 1)^k = (Bᴴ B − 1)^k * Bᴴ`
  have hInt1 : Bᴴ * (B * Bᴴ - 1) = (Bᴴ * B - 1) * Bᴴ := by noncomm_ring
  have hInt : ∀ k, Bᴴ * (B * Bᴴ - 1) ^ k = (Bᴴ * B - 1) ^ k * Bᴴ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Bᴴ * (B * Bᴴ - 1) ^ (k + 1) = Bᴴ * (B * Bᴴ - 1) ^ k * (B * Bᴴ - 1) := by
            rw [pow_succ, Matrix.mul_assoc]
        _ = (Bᴴ * B - 1) ^ k * Bᴴ * (B * Bᴴ - 1) := by rw [ih]
        _ = (Bᴴ * B - 1) ^ k * (Bᴴ * (B * Bᴴ - 1)) := by rw [Matrix.mul_assoc]
        _ = (Bᴴ * B - 1) ^ k * ((Bᴴ * B - 1) * Bᴴ) := by rw [hInt1]
        _ = (Bᴴ * B - 1) ^ (k + 1) * Bᴴ := by rw [← Matrix.mul_assoc, ← pow_succ]
  have hAB : ∀ k, (Bᴴ * B - 1) ^ k * (Bᴴ * B) = Bᴴ * (B * Bᴴ - 1) ^ k * B := by
    intro k
    rw [← Matrix.mul_assoc, ← hInt k]
  have hstep : ∀ k, (Bᴴ * B - 1) ^ (k + 1) = Bᴴ * (B * Bᴴ - 1) ^ k * B - (Bᴴ * B - 1) ^ k := by
    intro k
    calc (Bᴴ * B - 1) ^ (k + 1) = (Bᴴ * B - 1) ^ k * (Bᴴ * B - 1) := pow_succ _ _
      _ = (Bᴴ * B - 1) ^ k * (Bᴴ * B) - (Bᴴ * B - 1) ^ k := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Bᴴ * (B * Bᴴ - 1) ^ k * B - (Bᴴ * B - 1) ^ k := by rw [hAB]
  -- the trace recursion `tr((B†B−1)^{k+1}) − tr((BB†−1)^{k+1}) = −(tr((B†B−1)^k) − tr((BB†−1)^k))`
  have hrec : ∀ k, ((Bᴴ * B - 1) ^ (k + 1)).trace - ((B * Bᴴ - 1) ^ (k + 1)).trace
      = -(((Bᴴ * B - 1) ^ k).trace - ((B * Bᴴ - 1) ^ k).trace) := by
    intro k
    have h1 : (Bᴴ * (B * Bᴴ - 1) ^ k * B).trace = (B * Bᴴ * (B * Bᴴ - 1) ^ k).trace :=
      Matrix.trace_mul_cycle Bᴴ ((B * Bᴴ - 1) ^ k) B
    have h2 : B * Bᴴ * (B * Bᴴ - 1) ^ k = (B * Bᴴ - 1) ^ (k + 1) + (B * Bᴴ - 1) ^ k := by
      rw [pow_succ']
      noncomm_ring
    rw [hstep k, Matrix.trace_sub, h1, h2, Matrix.trace_add]
    ring
  -- conclude by induction on `j`
  have main : ∀ k, ((Bᴴ * B - 1) ^ k).trace = ((B * Bᴴ - 1) ^ k).trace := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hrec k
      rw [ih, sub_self, neg_zero] at h
      exact sub_eq_zero.mp h
  exact (congrArg Complex.re (main j)).symm

/-- `E_u ξ(u, M) = 0` (`HaarTwirl.integral_trace_conj`, `tr(BB†) = tr(B†B) = d`) -/
theorem xi_mean (hd : 0 < d) (htr : (Setting.stepMat B).trace.re = d)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ∫ u, xi B u M ∂haarU = 0 := by
  have h1 : (B * Bᴴ).trace = (Bᴴ * B).trace := Matrix.trace_mul_comm B Bᴴ
  have h2 : (Setting.stepMat B).trace = ((d : ℕ) : ℂ) := by
    rw [trace_eq_ofReal_re (Setting.stepMat_isHermitian B), htr]
    norm_cast
  have htrace0 : (B * Bᴴ - 1 : Matrix (Fin d) (Fin d) ℂ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_one, h1, h2]
    simp
  simp only [xi, div_eq_mul_inv]
  rw [integral_mul_const]
  set F : UG d → ℂ := fun u => ((B * Bᴴ - 1) *
      (star (u : Matrix (Fin d) (Fin d) ℂ) * M * (u : Matrix (Fin d) (Fin d) ℂ))).trace with hF
  have hcont : Continuous F :=
    (continuous_const.matrix_mul (HaarTwirl.continuous_V M)).matrix_trace
  have hint : Integrable F haarU := HaarTwirl.integrable_of_continuous _ hcont
  have hre : ∫ u, (F u).re ∂haarU = (∫ u, F u ∂haarU).re := integral_re hint
  have hFeq : ∫ u, F u ∂haarU = (B * Bᴴ - 1).trace * M.trace / d :=
    HaarTwirl.integral_trace_conj (B * Bᴴ - 1) M hd
  rw [hre, hFeq, htrace0]
  simp

/-- `Z² E_u ξ² = (κ/d²) μ₂` with `Z = tr M/d`, `μ₂ = tr M²/d − Z²` (`HaarTwirl.integral_trace_conj_sq`
with `A = BB† − 1`: `tr A = 0`, `tr A² = p₂`) -/
theorem xi_sq (hd : 2 ≤ d) (htr : (Setting.stepMat B).trace.re = d)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (hM0 : 0 < M.trace.re) :
    (M.trace.re / d) ^ 2 * ∫ u, xi B u M ^ 2 ∂haarU
      = CChannel.κ d (Setting.stepC B) / (d : ℝ) ^ 2
        * ((M * M).trace.re / d - (M.trace.re / d) ^ 2) := by
  have h1 : (B * Bᴴ).trace = (Bᴴ * B).trace := Matrix.trace_mul_comm B Bᴴ
  have h2 : (Setting.stepMat B).trace = ((d : ℕ) : ℂ) := by
    rw [trace_eq_ofReal_re (Setting.stepMat_isHermitian B), htr]; norm_cast
  have hAtr0 : (B * Bᴴ - 1 : Matrix (Fin d) (Fin d) ℂ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_one, h1, h2]; simp
  have hA' : Setting.stepMat Bᴴ = B * Bᴴ := by
    show (Bᴴ)ᴴ * Bᴴ = B * Bᴴ; rw [Matrix.conjTranspose_conjTranspose]
  have hAsq : CChannel.p (Setting.stepC B) 2 = ((B * Bᴴ - 1) ^ 2).trace.re := by
    have e1 : CChannel.p (Setting.stepC Bᴴ) 2 = ((B * Bᴴ - 1) ^ 2).trace.re := by
      rw [← hA', ← specSum_sub_one_pow (Setting.stepMat_isHermitian Bᴴ) 2,
        Spectral.specSum_of_isHermitian (Setting.stepMat_isHermitian Bᴴ)]
      simp only [CChannel.p, Setting.stepC, Setting.stepEig]
    rw [← p_stepC_conjTranspose B 2, e1]
  have hAHerm : (B * Bᴴ - 1 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := by
    have hHB : (B * Bᴴ : Matrix (Fin d) (Fin d) ℂ).IsHermitian := by
      rw [← hA']; exact Setting.stepMat_isHermitian Bᴴ
    exact hHB.sub Matrix.isHermitian_one
  have hAAtrace : ((B * Bᴴ - 1) * (B * Bᴴ - 1) : Matrix (Fin d) (Fin d) ℂ).trace
      = (CChannel.p (Setting.stepC B) 2 : ℂ) := by
    rw [← pow_two, trace_eq_ofReal_re (hAHerm.pow 2), ← hAsq]
  have hMMtrace : (M * M).trace = ((M * M).trace.re : ℂ) := trace_mul_isHermitian_real hM hM
  have hMtrace : M.trace = (M.trace.re : ℂ) := trace_eq_ofReal_re hM
  have hconjHerm : ∀ u : UG d,
      (star (u : Matrix (Fin d) (Fin d) ℂ) * M * (u : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    intro u
    show (star (u : Matrix (Fin d) (Fin d) ℂ) * M * (u : Matrix (Fin d) (Fin d) ℂ))ᴴ
        = star (u : Matrix (Fin d) (Fin d) ℂ) * M * (u : Matrix (Fin d) (Fin d) ℂ)
    have hM' : Mᴴ = M := hM
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM', Matrix.mul_assoc]
  set A : Matrix (Fin d) (Fin d) ℂ := B * Bᴴ - 1 with hAdef
  set F : UG d → ℂ := fun u =>
      (A * (star (u : Matrix (Fin d) (Fin d) ℂ) * M * (u : Matrix (Fin d) (Fin d) ℂ))).trace with hF
  have hFreal : ∀ u, F u = ((F u).re : ℂ) := fun u =>
    trace_mul_isHermitian_real hAHerm (hconjHerm u)
  have hxival : ∀ u, xi B u M = (F u).re / M.trace.re := fun _ => rfl
  have hFcont : Continuous F :=
    (continuous_const.matrix_mul (HaarTwirl.continuous_V M)).matrix_trace
  have hFintsq : Integrable (fun u => F u ^ 2) haarU :=
    HaarTwirl.integrable_of_continuous _ (hFcont.pow 2)
  have hFsqeq : ∫ u, F u ^ 2 ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * M.trace ^ 2
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * (M * M).trace :=
    HaarTwirl.integral_trace_conj_sq A M hd
  have hreeq : ∀ u, (F u ^ 2).re = (F u).re ^ 2 := by
    intro u
    conv_lhs => rw [hFreal u]
    norm_cast
  have hreint : ∫ u, (F u ^ 2).re ∂haarU = (∫ u, F u ^ 2 ∂haarU).re := integral_re hFintsq
  have hcomplex : ((d : ℂ) * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1)) * ((M.trace.re : ℂ)) ^ 2
        + ((d : ℂ) * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1)) * ((M * M).trace.re : ℂ)
      = (((CChannel.p (Setting.stepC B) 2) / (d * (d ^ 2 - 1))
          * (d * (M * M).trace.re - M.trace.re ^ 2) : ℝ) : ℂ) := by
    rw [hAtr0, hAAtrace]
    push_cast
    ring
  have hfin : ∫ u, (F u).re ^ 2 ∂haarU
      = (CChannel.p (Setting.stepC B) 2) / (d * (d ^ 2 - 1)) * (d * (M * M).trace.re - M.trace.re ^ 2) := by
    have step1 : ∫ u, (F u).re ^ 2 ∂haarU = ∫ u, (F u ^ 2).re ∂haarU :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => (hreeq u).symm)
    rw [step1, hreint, hFsqeq]
    conv_lhs => rw [hMtrace, hMMtrace]
    rw [hcomplex]
    exact Complex.ofReal_re _
  have hM0' : M.trace.re ≠ 0 := hM0.ne'
  have hxisqint : ∫ u, xi B u M ^ 2 ∂haarU = (∫ u, (F u).re ^ 2 ∂haarU) * (M.trace.re)⁻¹ ^ 2 := by
    simp_rw [hxival, div_pow, div_eq_mul_inv]
    rw [integral_mul_const, inv_pow]
  rw [hxisqint, hfin]
  unfold CChannel.κ
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this.ne'
  have hd1 : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have h2d : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  field_simp

set_option maxHeartbeats 1000000 in
/-- `Z⁴ E_u ξ⁴ ≤ c_b h₄ μ₂²/d²` (Lemma diag4 with `P₂ = Σ(λ_i − λ̄)² = d μ₂`) -/
theorem xi_four (hd : 4 ≤ d) (htr : (Setting.stepMat B).trace.re = d)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (hM0 : 0 < M.trace.re) :
    (M.trace.re / d) ^ 4 * ∫ u, xi B u M ^ 4 ∂haarU
      ≤ cb d * h4 d (Setting.stepC B) * ((M * M).trace.re / d - (M.trace.re / d) ^ 2) ^ 2
          / (d : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h1 : (B * Bᴴ).trace = (Bᴴ * B).trace := Matrix.trace_mul_comm B Bᴴ
  have h2 : (Setting.stepMat B).trace = ((k + 1 : ℕ) : ℂ) := by
    rw [trace_eq_ofReal_re (Setting.stepMat_isHermitian B), htr]; norm_cast
  have hAtr0 : (B * Bᴴ - 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_one, h1, h2]; simp
  have hA' : Setting.stepMat Bᴴ = B * Bᴴ := by
    show (Bᴴ)ᴴ * Bᴴ = B * Bᴴ; rw [Matrix.conjTranspose_conjTranspose]
  have hAHerm : (B * Bᴴ - 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).IsHermitian := by
    have hHB : (B * Bᴴ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).IsHermitian := by
      rw [← hA']; exact Setting.stepMat_isHermitian Bᴴ
    exact hHB.sub Matrix.isHermitian_one
  have hpj : ∀ j : ℕ, CChannel.p (Setting.stepC B) j = ((B * Bᴴ - 1) ^ j).trace.re := by
    intro j
    have e1 : CChannel.p (Setting.stepC Bᴴ) j = ((B * Bᴴ - 1) ^ j).trace.re := by
      rw [← hA', ← specSum_sub_one_pow (Setting.stepMat_isHermitian Bᴴ) j,
        Spectral.specSum_of_isHermitian (Setting.stepMat_isHermitian Bᴴ)]
      simp only [CChannel.p, Setting.stepC, Setting.stepEig]
    rw [← p_stepC_conjTranspose B j, e1]
  have hp2A : CChannel.p hAHerm.eigenvalues 2 = CChannel.p (Setting.stepC B) 2 := by
    rw [hpj 2]
    have e := Spectral.specSum_pow hAHerm 2
    rw [Spectral.specSum_of_isHermitian hAHerm] at e
    unfold CChannel.p
    exact e
  have hp4A : CChannel.p hAHerm.eigenvalues 4 = CChannel.p (Setting.stepC B) 4 := by
    rw [hpj 4]
    have e := Spectral.specSum_pow hAHerm 4
    rw [Spectral.specSum_of_isHermitian hAHerm] at e
    unfold CChannel.p
    exact e
  have hSumA0 : ∑ i, hAHerm.eigenvalues i = 0 := by
    have h : (B * Bᴴ - 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).trace.re
        = ∑ i, hAHerm.eigenvalues i := by
      rw [hAHerm.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
    rw [hAtr0] at h; simpa using h.symm
  have hh4eq : h4 (k + 1) hAHerm.eigenvalues = h4 (k + 1) (Setting.stepC B) := by
    unfold h4
    rw [hp2A, hp4A]
  have hSumM : M.trace.re = ∑ i, hM.eigenvalues i := by
    rw [hM.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  have hSumM2 : (M * M).trace.re = ∑ i, hM.eigenvalues i ^ 2 := by
    have e := Spectral.specSum_pow hM 2
    rw [Spectral.specSum_of_isHermitian hM] at e
    rw [← pow_two]; exact e.symm
  set Zbar : ℝ := M.trace.re / ((k : ℝ) + 1) with hZbar
  set K : Fin (k + 1) → ℝ := fun i => hM.eigenvalues i - Zbar with hKdef
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hSumK0 : ∑ i, K i = 0 := by
    simp only [hKdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hSumM, hZbar]
    push_cast
    field_simp
    ring
  have hSumK2 : ∑ i, K i ^ 2 = ((k : ℝ) + 1) *
      ((M * M).trace.re / ((k : ℝ) + 1) - (M.trace.re / ((k : ℝ) + 1)) ^ 2) := by
    have expand : ∀ i, K i ^ 2
        = hM.eigenvalues i ^ 2 - 2 * Zbar * hM.eigenvalues i + Zbar ^ 2 := by
      intro i; simp only [hKdef]; ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hSumM, hSumM2]
    rw [hZbar]
    push_cast
    field_simp
    ring
  -- diagonalise `M` (unitary `Q`) and `B B† − 1` (unitary `P`)
  set Q := hM.eigenvectorUnitary with hQdef
  set P := hAHerm.eigenvectorUnitary with hPdef
  have hMspec : M = HaarTwirl.cj Q (HaarCubic.Dm hM.eigenvalues) := by
    rw [hQdef]
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hAspec : (B * Bᴴ - 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
      = HaarTwirl.cj P (HaarCubic.Dm hAHerm.eigenvalues) := by
    rw [hPdef]
    have h := hAHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  -- the key trace identity: substituting `w = Q† u P` swaps the roles of `M` and `B B† − 1`
  have htrace_swap : ∀ u : UG (k + 1),
      ((B * Bᴴ - 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
          * (star (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * M
              * (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))).trace
        = (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) * HaarCubic.Dm hM.eigenvalues).trace := by
    intro u
    conv_lhs => rw [hAspec, hMspec]
    have hchunk :
        HaarTwirl.cj P (HaarCubic.Dm hAHerm.eigenvalues)
            * (star (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
                * HaarTwirl.cj Q (HaarCubic.Dm hM.eigenvalues)
                * (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
          = (HaarTwirl.cj P (HaarCubic.Dm hAHerm.eigenvalues)
                * star (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
                * (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * HaarCubic.Dm hM.eigenvalues)
              * (star (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
                  * (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) := by
      simp only [HaarTwirl.cj]; noncomm_ring
    rw [hchunk, Matrix.trace_mul_comm]
    congr 1
    simp only [HaarCubic.Ct, HaarTwirl.cj, Submonoid.coe_mul, star_mul, Unitary.coe_star,
      star_star, mul_assoc]
  -- pointwise: `ξ(u,M)·tr M = Σⱼ Kⱼ (Ct c v)_jj` with `v = Q† u P`, `c = spec(BB†−1)`
  have hxi_eq : ∀ u : UG (k + 1), xi B u M * M.trace.re
      = ∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re := by
    intro u
    have hxidef : xi B u M * M.trace.re
        = ((B * Bᴴ - 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
            * (star (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * M
                * (u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))).trace.re := by
      unfold xi
      exact div_mul_cancel₀ _ hM0.ne'
    rw [hxidef, htrace_swap u,
      trace_mul_diagonal (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P))
        (fun i => (hM.eigenvalues i : ℂ)), Complex.re_sum]
    have hterm : ∀ j, (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j
        * (hM.eigenvalues j : ℂ)).re
        = (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re * hM.eigenvalues j := by
      intro j; simp [Complex.mul_re]
    simp_rw [hterm]
    have hKrw : ∀ j, (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re * hM.eigenvalues j
        = K j * (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re
          + Zbar * (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re := by
      intro j
      have hij : hM.eigenvalues j = K j + Zbar := by simp [hKdef]
      rw [hij]; ring
    simp_rw [hKrw, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ j, (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re = 0 := by
      have hc := HaarCubic.trace_Ct hAHerm.eigenvalues (star Q * u * P) hSumA0
      have hre : (∑ j, HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re = (0 : ℂ).re := by
        rw [hc]
      simpa [Complex.re_sum] using hre
    rw [hzero, mul_zero, add_zero]
  -- assemble: `(∫ ξ⁴)·(tr M)⁴ = ∫ (Σ K (Ct c v)_jj)⁴` and substitute `u ↦ v = Q†uP` (bi-invariance)
  have hint_eq1 : (∫ u, xi B u M ^ 4 ∂haarU) * M.trace.re ^ 4
      = ∫ u, xi B u M ^ 4 * M.trace.re ^ 4 ∂haarU :=
    (integral_mul_const (M.trace.re ^ 4) (fun u => xi B u M ^ 4)).symm
  have hint_eq2 : ∀ u : UG (k + 1), xi B u M ^ 4 * M.trace.re ^ 4
      = (∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re) ^ 4 := by
    intro u; rw [← mul_pow, hxi_eq u]
  have hint_eq : (∫ u, xi B u M ^ 4 ∂haarU) * M.trace.re ^ 4
      = ∫ u, (∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re) ^ 4 ∂haarU := by
    rw [hint_eq1]; exact integral_congr_ae (Filter.Eventually.of_forall hint_eq2)
  have hinv : ∫ u : UG (k + 1),
        (∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues (star Q * u * P) j j).re) ^ 4 ∂haarU
      = ∫ u : UG (k + 1), (∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues u j j).re) ^ 4 ∂haarU := by
    have e1 := integral_mul_left_eq_self (μ := haarU)
      (fun x : UG (k + 1) =>
        (∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues (x * P) j j).re) ^ 4) (star Q)
    have e2 := integral_mul_right_eq_self (μ := haarU)
      (fun x : UG (k + 1) => (∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues x j j).re) ^ 4) P
    exact e1.trans e2
  -- Rate.diag4 + Rate.m4diag_eq + the power-sum bridge `hh4eq`
  have hbound0 := Rate.diag4 hd hSumA0 K hSumK0
  simp only [Fin.mk_zero] at hbound0
  rw [Rate.m4diag_eq k hAHerm.eigenvalues hSumA0, hh4eq] at hbound0
  have hfinal1 : (∫ u, xi B u M ^ 4 ∂haarU) * M.trace.re ^ 4
      ≤ cb ((k + 1 : ℕ) : ℝ) * h4 (k + 1) (Setting.stepC B)
          * (((k : ℝ) + 1) * ((M * M).trace.re / ((k : ℝ) + 1) - (M.trace.re / ((k : ℝ) + 1)) ^ 2)) ^ 2 := by
    calc (∫ u, xi B u M ^ 4 ∂haarU) * M.trace.re ^ 4
        = ∫ u : UG (k + 1), (∑ j, K j * (HaarCubic.Ct hAHerm.eigenvalues u j j).re) ^ 4 ∂haarU := by
          rw [hint_eq, hinv]
      _ ≤ cb ((k + 1 : ℕ) : ℝ) * h4 (k + 1) (Setting.stepC B) * (∑ i, K i ^ 2) ^ 2 := hbound0
      _ = cb ((k + 1 : ℕ) : ℝ) * h4 (k + 1) (Setting.stepC B)
            * (((k : ℝ) + 1) * ((M * M).trace.re / ((k : ℝ) + 1) - (M.trace.re / ((k : ℝ) + 1)) ^ 2)) ^ 2 := by
          rw [hSumK2]
  have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hfinal1 ⊢
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hfinal1 (by positivity : (0:ℝ) ≤ ((k:ℝ) + 1) ^ 2)]

/-! ## On the process (`lem:Zstep`) -/

/-- **Lemma Zstep** on the process: with `M = X_t(V)` frozen, `E_u ξ = 0`,
`Z_t² E_u ξ² = (κ/d²) μ₂(t)`, `Z_t⁴ E_u ξ⁴ ≤ c_b h₄ μ₂(t)²/d²` -/
theorem Zstep (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (t : ℕ) (V : Fin t → UG d) :
    ∫ u, xi B u (Walk.X B t V) ∂haarU = 0 ∧
    Walk.Z B t V ^ 2 * ∫ u, xi B u (Walk.X B t V) ^ 2 ∂haarU
      = CChannel.κ d (Setting.stepC B) / (d : ℝ) ^ 2 * mu2 B t V ∧
    Walk.Z B t V ^ 4 * ∫ u, xi B u (Walk.X B t V) ^ 4 ∂haarU
      ≤ cb d * h4 d (Setting.stepC B) * mu2 B t V ^ 2 / (d : ℝ) ^ 2 := by
  have hd0 : (0:ℕ) < d := by omega
  have hPD := Walk.X_posDef B hB t V
  have hM0 : 0 < (Walk.X B t V).trace.re := by
    have hne : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
    rw [hPD.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_pos (fun i _ => by simpa using hPD.eigenvalues_pos i) Finset.univ_nonempty
  have hZeq : Walk.Z B t V = (Walk.X B t V).trace.re / d := by
    unfold Walk.Z
    rw [Spectral.specSum_id hPD.1]
  have hm2eq : Walk.m2 B t V = (Walk.X B t V * Walk.X B t V).trace.re / d := by
    unfold Walk.m2
    rw [Spectral.specSum_pow hPD.1 2, pow_two]
  have hmu2eq : mu2 B t V
      = (Walk.X B t V * Walk.X B t V).trace.re / d - ((Walk.X B t V).trace.re / d) ^ 2 := by
    unfold mu2
    rw [hm2eq, hZeq]
  refine ⟨xi_mean B hd0 htr (Walk.X B t V), ?_, ?_⟩
  · rw [hZeq, hmu2eq]
    exact xi_sq B (by omega) htr hPD.1 hM0
  · rw [hZeq, hmu2eq]
    exact xi_four B hd htr hPD.1 hM0

/-- `0 ≤ μ₂ ≤ m̂₂` (Cauchy–Schwarz on the eigenvalues; `Z² ≥ 0`) -/
theorem mu2_nonneg_le (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → UG d) :
    0 ≤ mu2 B t U ∧ mu2 B t U ≤ Walk.m2 B t U := by
  have hPD := Walk.X_posDef B hB t U
  have hZ : Walk.Z B t U = (∑ i, hPD.1.eigenvalues i) / d := by
    unfold Walk.Z
    rw [Spectral.specSum_of_isHermitian hPD.1]
    rfl
  have hm2 : Walk.m2 B t U = (∑ i, hPD.1.eigenvalues i ^ 2) / d := by
    unfold Walk.m2
    rw [Spectral.specSum_of_isHermitian hPD.1]
  unfold mu2
  rw [hZ, hm2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1:ℝ)) hPD.1.eigenvalues
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_pow]
    rw [div_le_div_iff₀ (by positivity) hd']
    nlinarith [hcs, mul_le_mul_of_nonneg_right hcs hd'.le]
  · have h0 : (0:ℝ) ≤ ((∑ i, hPD.1.eigenvalues i) / d) ^ 2 := sq_nonneg _
    linarith

theorem continuous_mu2 (hB : IsUnit B.det) (t : ℕ) : Continuous (mu2 B t) := by
  unfold mu2
  exact (Walk.continuous_m2 B hB t).sub ((Walk.continuous_Z B hB t).pow 2)

end Rate
