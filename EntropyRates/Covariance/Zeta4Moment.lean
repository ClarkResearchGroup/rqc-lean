import EntropyRates.Covariance.ZStep
import RqcLean.Spectral.Master
import ExactEntropy.Tools.PowerSumBounds
import ExactEntropy.Fluct.Process
import ExactEntropy.OneStep.Zeta4Proof
import ExactEntropy.OneStep.PivotRel
import RqcLean.Probability.Integrable
import RqcLean.Probability.Path
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments

/-!
# Rate note §7: the fourth moment of `ζ = Z − 1` (`lem:bihari`, `prop:zeta4`)

* `bihari` (`lem:bihari`): `w₀ = 0`, `0 ≤ w_{k+1} ≤ w_k + A√w_k + B` ⇒ `w_k ≤ (Ak/2 + √(√2 B k))²`;
* `zeta4_step`: `u_{s+1} ≤ u_s + (6.5κ/d²) E[ζ_s² μ₂(s)] + (9 c_b h₄/d²) E μ₂(s)²`, `u_s = E ζ_s⁴`
  (Fubini `Rqc.integral_pi_cons`, `Z_cons`, `Zstep`, `4|ζZξ||Z²ξ²| ≤ ½ζ²Z²ξ² + 8Z⁴ξ⁴` pointwise);
* `Mb_mono`, `Emu2sq_le`: `E μ₂(s)² ≤ E m̂₂(s)² ≤ ℳ(κs) ≤ ℳ(κt)` for `s ≤ t` (`Fluct.Em2sq_le_process`);
* `zeta4_rec`: `u_{s+1} ≤ u_s + A√u_s + B`, `A = 6.5κ√ℳ/d²`, `B = 9c_b h₄ ℳ/d²` (Cauchy–Schwarz);
* `zeta4` (`prop:zeta4`): `E ζ_t⁴ ≤ U = (3.25τ + 12.3ε√τ)² ℳ/d⁴` (`Covariance.Ub`).

Deviation: the recursion starts at `s = 0` (`Z₀ = 1`, `Covariance.Z_zero`) with `k = t` Bihari steps; the
note starts at `s = 1` (`Z₁ = 1`) with `k = t − 1` and then bounds `t − 1 ≤ t`. Same final bound.
-/

open Rqc.DiagMoments (fourthMomentConst h4 h4_bounds)
open MeasureTheory Matrix Rqc Real

noncomputable section

namespace Covariance

/-- **Lemma bihari** (discrete Bihari inequality) -/
theorem bihari (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (w : ℕ → ℝ) (h0 : w 0 = 0)
    (hw : ∀ k, 0 ≤ w (k + 1) ∧ w (k + 1) ≤ w k + A * √(w k) + B) (k : ℕ) :
    w k ≤ (A * k / 2 + √(√2 * B * k)) ^ 2 := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hwk_nonneg : 0 ≤ w k := by
      cases k with
      | zero => simp [h0]
      | succ k' => exact (hw k').1
    -- abbreviations
    set a : ℝ := A * (k : ℝ) / 2 with ha_def
    set s : ℝ := √(√2 * B * (k : ℝ)) with hs_def
    set s' : ℝ := √(√2 * B * ((k : ℝ) + 1)) with hs'_def
    have ha0 : 0 ≤ a := by positivity
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs'0 : 0 ≤ s' := Real.sqrt_nonneg _
    have hbound_nonneg : 0 ≤ a + s := by positivity
    -- `√(w k) ≤ a + s` from the inductive hypothesis
    have hsqrt_w : √(w k) ≤ a + s := by
      calc √(w k) ≤ √((a + s) ^ 2) := Real.sqrt_le_sqrt ih
        _ = a + s := Real.sqrt_sq hbound_nonneg
    -- `s ≤ s'`
    have hss' : s ≤ s' := by
      apply Real.sqrt_le_sqrt
      have h2 : (0:ℝ) ≤ √2 * B := by positivity
      nlinarith
    -- `s'^2 = s^2 + √2 * B`
    have hsq2 : s' ^ 2 = s ^ 2 + √2 * B := by
      rw [hs'_def, hs_def, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    -- `1 ≤ √2`
    have h2ge1 : (1:ℝ) ≤ √2 := le_of_lt Real.one_lt_sqrt_two
    have hstep := (hw k).2
    have hfinal : w (k + 1) ≤ (a + A / 2 + s') ^ 2 := by
      calc w (k + 1) ≤ w k + A * √(w k) + B := hstep
        _ ≤ (a + s) ^ 2 + A * (a + s) + B := by nlinarith [hsqrt_w, hA, hwk_nonneg]
        _ ≤ (a + A / 2 + s') ^ 2 := by
            nlinarith [hsq2, hss', ha0, hA, hB, h2ge1, hs0, hs'0,
              mul_nonneg ha0 (sub_nonneg.mpr hss'), mul_nonneg hA (sub_nonneg.mpr hss'),
              mul_nonneg (sub_nonneg.mpr h2ge1) hB, sq_nonneg A]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, show √(√2 * B * ((k : ℝ) + 1)) = s' from hs'_def.symm]
    have heq : A * ((k : ℝ) + 1) / 2 = a + A / 2 := by rw [ha_def]; ring
    rw [heq]
    exact hfinal

/-- `τ ↦ ℳ(τ) = FluctSimple.Mb d τ ε` is monotone on `τ ≥ 0` -/
theorem Mb_mono (d ε : ℝ) (hd : 0 < d) (hε : 0 ≤ ε) :
    MonotoneOn (fun τ => FluctSimple.Mb d τ ε) (Set.Ici 0) := by
  intro τ1 hτ1 τ2 hτ2 hle
  simp only [Set.mem_Ici] at hτ1 hτ2
  unfold FluctSimple.Mb
  have hd2 : (0:ℝ) < d ^ 2 := by positivity
  -- the exponential prefactor is monotone
  have hexp_outer : Real.exp (6 * τ1 / d) ≤ Real.exp (6 * τ2 / d) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith
  -- term 1: `(1+τ)^2`
  have hterm1 : (1 + τ1) ^ 2 ≤ (1 + τ2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- term 2: `8τ³/(3d)`
  have hterm2 : 8 * τ1 ^ 3 / (3 * d) ≤ 8 * τ2 ^ 3 / (3 * d) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : τ1 ^ 3 ≤ τ2 ^ 3 := pow_le_pow_left₀ hτ1 hle 3
    linarith
  -- term 3: `4τ⁴/d²`
  have hterm3 : 4 * τ1 ^ 4 / d ^ 2 ≤ 4 * τ2 ^ 4 / d ^ 2 := by
    apply div_le_div_of_nonneg_right _ hd2.le
    have : τ1 ^ 4 ≤ τ2 ^ 4 := pow_le_pow_left₀ hτ1 hle 4
    linarith
  -- term 4: `(33/5)τε e^{13τε/d²}`
  have hterm4 : (33 / 5) * τ1 * ε * Real.exp (13 * τ1 * ε / d ^ 2)
      ≤ (33 / 5) * τ2 * ε * Real.exp (13 * τ2 * ε / d ^ 2) := by
    have hexp : Real.exp (13 * τ1 * ε / d ^ 2) ≤ Real.exp (13 * τ2 * ε / d ^ 2) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hd2.le
      nlinarith
    have h1 : 0 ≤ (33 / 5 : ℝ) * τ1 * ε := by positivity
    have h2 : (33 / 5 : ℝ) * τ1 * ε ≤ (33 / 5) * τ2 * ε := by nlinarith
    calc (33 / 5 : ℝ) * τ1 * ε * Real.exp (13 * τ1 * ε / d ^ 2)
        ≤ (33 / 5) * τ1 * ε * Real.exp (13 * τ2 * ε / d ^ 2) :=
          mul_le_mul_of_nonneg_left hexp h1
      _ ≤ (33 / 5) * τ2 * ε * Real.exp (13 * τ2 * ε / d ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hbracket : (1 + τ1) ^ 2 + 8 * τ1 ^ 3 / (3 * d) + 4 * τ1 ^ 4 / d ^ 2
        + 33 / 5 * τ1 * ε * Real.exp (13 * τ1 * ε / d ^ 2)
      ≤ (1 + τ2) ^ 2 + 8 * τ2 ^ 3 / (3 * d) + 4 * τ2 ^ 4 / d ^ 2
        + 33 / 5 * τ2 * ε * Real.exp (13 * τ2 * ε / d ^ 2) := by
    have := add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    linarith
  have hbracket_nonneg : 0 ≤ (1 + τ1) ^ 2 + 8 * τ1 ^ 3 / (3 * d) + 4 * τ1 ^ 4 / d ^ 2
      + 33 / 5 * τ1 * ε * Real.exp (13 * τ1 * ε / d ^ 2) := by positivity
  exact mul_le_mul hexp_outer hbracket hbracket_nonneg (Real.exp_pos _).le

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- the pointwise majorant of `(ζ + Zξ)^4` used in `zeta4_step`: `ζ^4 + 4ζ³Zξ + 6.5ζ²Z²ξ² + 9Z⁴ξ⁴`,
with `ζ = Z_s(V) - 1`, `Z = Z_s(V)`, `ξ = ξ(u, X_s(V))` -/
private def rateG (s : ℕ) (p : Rqc.UG d × (Fin s → Rqc.UG d)) : ℝ :=
  (Walk.Z B s p.2 - 1) ^ 4
    + 4 * (Walk.Z B s p.2 - 1) ^ 3 * Walk.Z B s p.2 * xi B p.1 (Walk.X B s p.2)
    + 6.5 * (Walk.Z B s p.2 - 1) ^ 2 * (Walk.Z B s p.2) ^ 2 * xi B p.1 (Walk.X B s p.2) ^ 2
    + 9 * (Walk.Z B s p.2) ^ 4 * xi B p.1 (Walk.X B s p.2) ^ 4

/-- `ξ(·, M)` is continuous, for a fixed matrix `M` with nonzero trace -/
private theorem xi_continuous_fixed {M : Matrix (Fin d) (Fin d) ℂ} (hM0 : M.trace.re ≠ 0) :
    Continuous (fun u : Rqc.UG d => xi B u M) := by
  have hnum : Continuous (fun u : Rqc.UG d =>
      ((B * Bᴴ - 1) * (star (u : Matrix (Fin d) (Fin d) ℂ) * M *
        (u : Matrix (Fin d) (Fin d) ℂ))).trace.re) :=
    Complex.continuous_re.comp
      ((continuous_const.matrix_mul ((Rqc.continuous_coe.matrix_conjTranspose.matrix_mul
        continuous_const).matrix_mul Rqc.continuous_coe)).matrix_trace)
  exact hnum.div continuous_const (fun _ => hM0)

/-- one step of the fourth-moment recursion -/
theorem zeta4_step (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (s : ℕ) :
    ∫ U, (Walk.Z B (s + 1) U - 1) ^ 4 ∂Walk.P (s + 1)
      ≤ ∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s
        + 6.5 * Rqc.PowerSums.κ d (Setting.stepC B) / (d : ℝ) ^ 2
            * ∫ U, (Walk.Z B s U - 1) ^ 2 * mu2 B s U ∂Walk.P s
        + 9 * fourthMomentConst d * h4 d (Setting.stepC B) / (d : ℝ) ^ 2 * ∫ U, mu2 B s U ^ 2 ∂Walk.P s := by
  have hd0 : (0 : ℕ) < d := by omega
  have hne : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  -- positivity of `tr X_s(V)`, for every `V`
  have hMpos : ∀ V : Fin s → Rqc.UG d, 0 < (Walk.X B s V).trace.re := by
    intro V
    have hPD := Walk.X_posDef B hB s V
    rw [hPD.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_pos (fun i _ => by simpa using hPD.eigenvalues_pos i) Finset.univ_nonempty
  -- joint continuity of `ξ`, `Z`
  have hcoe1 : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ)) := Rqc.continuous_coe.comp continuous_fst
  have hX2 : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) => Walk.X B s p.2) :=
    (Walk.continuous_X B s).comp continuous_snd
  have hxi_cont : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
      xi B p.1 (Walk.X B s p.2)) := by
    have hnum : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
        ((B * Bᴴ - 1) * (star (p.1 : Matrix (Fin d) (Fin d) ℂ) * Walk.X B s p.2 *
          (p.1 : Matrix (Fin d) (Fin d) ℂ))).trace.re) :=
      Complex.continuous_re.comp
        ((continuous_const.matrix_mul ((hcoe1.matrix_conjTranspose.matrix_mul hX2).matrix_mul
          hcoe1)).matrix_trace)
    have hden : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
        (Walk.X B s p.2).trace.re) := Complex.continuous_re.comp hX2.matrix_trace
    exact hnum.div hden (fun p => (hMpos p.2).ne')
  have hZ2 : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) => Walk.Z B s p.2) :=
    (Walk.continuous_Z B hB s).comp continuous_snd
  -- `f`, its continuity
  set f : (Fin (s + 1) → Rqc.UG d) → ℝ := fun U => (Walk.Z B (s + 1) U - 1) ^ 4 with hfdef
  have hfcont : Continuous f := ((Walk.continuous_Z B hB (s + 1)).sub continuous_const).pow 4
  have hFcont : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
      f (Fin.cons p.1 p.2)) := hfcont.comp (Continuous.finCons continuous_fst continuous_snd)
  -- continuity of `rateG`
  have hGcont : Continuous (rateG B s) := by
    have h1 : Continuous (fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
        Walk.Z B s p.2 - 1) := hZ2.sub continuous_const
    unfold rateG
    exact (((h1.pow 4).add (((continuous_const.mul (h1.pow 3)).mul hZ2).mul hxi_cont)).add
      (((continuous_const.mul (h1.pow 2)).mul (hZ2.pow 2)).mul (hxi_cont.pow 2))).add
      ((continuous_const.mul (hZ2.pow 4)).mul (hxi_cont.pow 4))
  -- pointwise: `f (cons u V) ≤ rateG B s (u, V)`
  have hFG : ∀ p : Rqc.UG d × (Fin s → Rqc.UG d),
      f (Fin.cons p.1 p.2) ≤ rateG B s p := by
    intro p
    have hfe : f (Fin.cons p.1 p.2)
        = ((Walk.Z B s p.2 - 1) + Walk.Z B s p.2 * xi B p.1 (Walk.X B s p.2)) ^ 4 := by
      rw [hfdef]; show (Walk.Z B (s + 1) (Fin.cons p.1 p.2) - 1) ^ 4 = _
      rw [Z_cons B hd0 hB s p.1 p.2]; ring_nf
    rw [hfe]
    unfold rateG
    have hid : (Walk.Z B s p.2 - 1) ^ 4
        + 4 * (Walk.Z B s p.2 - 1) ^ 3 * Walk.Z B s p.2 * xi B p.1 (Walk.X B s p.2)
        + 6.5 * (Walk.Z B s p.2 - 1) ^ 2 * (Walk.Z B s p.2) ^ 2 * xi B p.1 (Walk.X B s p.2) ^ 2
        + 9 * (Walk.Z B s p.2) ^ 4 * xi B p.1 (Walk.X B s p.2) ^ 4
        - ((Walk.Z B s p.2 - 1) + Walk.Z B s p.2 * xi B p.1 (Walk.X B s p.2)) ^ 4
        = 0.5 * ((Walk.Z B s p.2 - 1) * Walk.Z B s p.2 * xi B p.1 (Walk.X B s p.2)
            - 4 * (Walk.Z B s p.2) ^ 2 * xi B p.1 (Walk.X B s p.2) ^ 2) ^ 2 := by ring
    nlinarith only [sq_nonneg ((Walk.Z B s p.2 - 1) * Walk.Z B s p.2 * xi B p.1 (Walk.X B s p.2)
      - 4 * (Walk.Z B s p.2) ^ 2 * xi B p.1 (Walk.X B s p.2) ^ 2), hid]
  -- integrability on the product
  have hFint : Integrable (fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
      f (Fin.cons p.1 p.2)) (haarU.prod (Walk.P s)) := Rqc.integrable_of_continuous _ hFcont
  have hGint : Integrable (rateG B s) (haarU.prod (Walk.P s)) :=
    Rqc.integrable_of_continuous _ hGcont
  have hFVint : Integrable (fun V => ∫ u, f (Fin.cons u V) ∂haarU) (Walk.P s) :=
    hFint.integral_prod_right
  have hGVint : Integrable (fun V => ∫ u, rateG B s (u, V) ∂haarU) (Walk.P s) :=
    hGint.integral_prod_right
  -- inner (`u`) integral monotonicity, for each `V`
  have hUVineq : ∀ V : Fin s → Rqc.UG d,
      (∫ u, f (Fin.cons u V) ∂haarU) ≤ ∫ u, rateG B s (u, V) ∂haarU := by
    intro V
    have hFcontV : Continuous (fun u : Rqc.UG d => f (Fin.cons u V)) :=
      hfcont.comp (Continuous.finCons continuous_id continuous_const)
    have hxiV : Continuous (fun u : Rqc.UG d => xi B u (Walk.X B s V)) :=
      xi_continuous_fixed B (hMpos V).ne'
    have hGcontV : Continuous (fun u : Rqc.UG d => rateG B s (u, V)) := by
      show Continuous (fun u : Rqc.UG d =>
          (Walk.Z B s V - 1) ^ 4
            + 4 * (Walk.Z B s V - 1) ^ 3 * Walk.Z B s V * xi B u (Walk.X B s V)
            + 6.5 * (Walk.Z B s V - 1) ^ 2 * (Walk.Z B s V) ^ 2 * xi B u (Walk.X B s V) ^ 2
            + 9 * (Walk.Z B s V) ^ 4 * xi B u (Walk.X B s V) ^ 4)
      exact ((continuous_const.add (continuous_const.mul hxiV)).add
        (continuous_const.mul (hxiV.pow 2))).add (continuous_const.mul (hxiV.pow 4))
    exact integral_mono (Rqc.integrable_of_continuous _ hFcontV)
      (Rqc.integrable_of_continuous _ hGcontV) (fun u => hFG (u, V))
  have houter : (∫ V, ∫ u, f (Fin.cons u V) ∂haarU ∂Walk.P s)
      ≤ ∫ V, ∫ u, rateG B s (u, V) ∂haarU ∂Walk.P s := integral_mono hFVint hGVint hUVineq
  -- the per-`V` closed-form / bound on `∫u rateG`
  have hstepV : ∀ V : Fin s → Rqc.UG d,
      (∫ u, rateG B s (u, V) ∂haarU)
        ≤ (Walk.Z B s V - 1) ^ 4 + 6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V)
          + 9 * (fourthMomentConst d * h4 d (Setting.stepC B) * mu2 B s V ^ 2 / (d : ℝ) ^ 2) := by
    intro V
    obtain ⟨hmean, hvar, hfour⟩ := Zstep B hd hB htr s V
    have hxicontV : Continuous (fun u => xi B u (Walk.X B s V)) :=
      xi_continuous_fixed B (hMpos V).ne'
    have hint1 : Integrable (fun u => xi B u (Walk.X B s V)) haarU :=
      Rqc.integrable_of_continuous _ hxicontV
    have hint2 : Integrable (fun u => xi B u (Walk.X B s V) ^ 2) haarU :=
      Rqc.integrable_of_continuous _ (hxicontV.pow 2)
    have hint4 : Integrable (fun u => xi B u (Walk.X B s V) ^ 4) haarU :=
      Rqc.integrable_of_continuous _ (hxicontV.pow 4)
    have hc1 : Integrable (fun _ : Rqc.UG d => (Walk.Z B s V - 1) ^ 4) haarU :=
      integrable_const _
    have hc2 : Integrable (fun u => 4 * (Walk.Z B s V - 1) ^ 3 * Walk.Z B s V
        * xi B u (Walk.X B s V)) haarU := hint1.const_mul _
    have hc3 : Integrable (fun u => 6.5 * (Walk.Z B s V - 1) ^ 2 * (Walk.Z B s V) ^ 2
        * xi B u (Walk.X B s V) ^ 2) haarU := hint2.const_mul _
    have hc4 : Integrable (fun u => 9 * (Walk.Z B s V) ^ 4 * xi B u (Walk.X B s V) ^ 4) haarU :=
      hint4.const_mul _
    have hrateGeq : (fun u => rateG B s (u, V)) = fun u => (Walk.Z B s V - 1) ^ 4
        + 4 * (Walk.Z B s V - 1) ^ 3 * Walk.Z B s V * xi B u (Walk.X B s V)
        + 6.5 * (Walk.Z B s V - 1) ^ 2 * (Walk.Z B s V) ^ 2 * xi B u (Walk.X B s V) ^ 2
        + 9 * (Walk.Z B s V) ^ 4 * xi B u (Walk.X B s V) ^ 4 := rfl
    have hi12 : Integrable (fun u => (Walk.Z B s V - 1) ^ 4
        + 4 * (Walk.Z B s V - 1) ^ 3 * Walk.Z B s V * xi B u (Walk.X B s V)) haarU := hc1.add hc2
    have hi123 : Integrable (fun u => (Walk.Z B s V - 1) ^ 4
        + 4 * (Walk.Z B s V - 1) ^ 3 * Walk.Z B s V * xi B u (Walk.X B s V)
        + 6.5 * (Walk.Z B s V - 1) ^ 2 * (Walk.Z B s V) ^ 2 * xi B u (Walk.X B s V) ^ 2) haarU :=
      hi12.add hc3
    rw [hrateGeq, integral_add hi123 hc4, integral_add hi12 hc3, integral_add hc1 hc2]
    have heq1 : (∫ _u : Rqc.UG d, (Walk.Z B s V - 1) ^ 4 ∂haarU) = (Walk.Z B s V - 1) ^ 4 := by
      simp [integral_const]
    have heq2 : (∫ u, 4 * (Walk.Z B s V - 1) ^ 3 * Walk.Z B s V * xi B u (Walk.X B s V) ∂haarU)
        = 0 := by rw [integral_const_mul, hmean, mul_zero]
    have heq3 : (∫ u, 6.5 * (Walk.Z B s V - 1) ^ 2 * (Walk.Z B s V) ^ 2 * xi B u (Walk.X B s V) ^ 2
        ∂haarU) = 6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V) := by
      rw [integral_const_mul]
      have hvv : (Walk.Z B s V) ^ 2 * ∫ u, xi B u (Walk.X B s V) ^ 2 ∂haarU
          = κ / (d : ℝ) ^ 2 * mu2 B s V := hvar
      nlinarith only [hvar, hvv]
    have heq4 : (∫ u, 9 * (Walk.Z B s V) ^ 4 * xi B u (Walk.X B s V) ^ 4 ∂haarU)
        = 9 * ((Walk.Z B s V) ^ 4 * ∫ u, xi B u (Walk.X B s V) ^ 4 ∂haarU) := by
      rw [integral_const_mul]; ring
    rw [heq1, heq2, heq3, heq4]
    linarith only [hfour, hfour]
  have hbound_int : Integrable (fun V : Fin s → Rqc.UG d =>
      (Walk.Z B s V - 1) ^ 4 + 6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V)
        + 9 * (fourthMomentConst d * h4 d (Setting.stepC B) * mu2 B s V ^ 2 / (d : ℝ) ^ 2)) (Walk.P s) := by
    have h1 : Continuous (fun V : Fin s → Rqc.UG d => (Walk.Z B s V - 1) ^ 4) :=
      ((Walk.continuous_Z B hB s).sub continuous_const).pow 4
    have h2 : Continuous (fun V : Fin s → Rqc.UG d =>
        6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V)) :=
      (continuous_const.mul (((Walk.continuous_Z B hB s).sub continuous_const).pow 2)).mul
        (continuous_const.mul (continuous_mu2 B hB s))
    have h3 : Continuous (fun V : Fin s → Rqc.UG d =>
        9 * (fourthMomentConst d * h4 d (Setting.stepC B) * mu2 B s V ^ 2 / (d : ℝ) ^ 2)) :=
      continuous_const.mul ((continuous_const.mul ((continuous_mu2 B hB s).pow 2)).div_const _)
    exact Rqc.integrable_of_continuous _ ((h1.add h2).add h3)
  have hVeq : ∀ V : Fin s → Rqc.UG d,
      (Walk.Z B s V - 1) ^ 4 + 6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V)
        + 9 * (fourthMomentConst d * h4 d (Setting.stepC B) * mu2 B s V ^ 2 / (d : ℝ) ^ 2)
      = (Walk.Z B s V - 1) ^ 4
        + 6.5 * κ / (d : ℝ) ^ 2 * ((Walk.Z B s V - 1) ^ 2 * mu2 B s V)
        + 9 * fourthMomentConst d * h4 d (Setting.stepC B) / (d : ℝ) ^ 2 * (mu2 B s V ^ 2) := fun V => by ring
  have hfin : (∫ V, ((Walk.Z B s V - 1) ^ 4
        + 6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V)
        + 9 * (fourthMomentConst d * h4 d (Setting.stepC B) * mu2 B s V ^ 2 / (d : ℝ) ^ 2)) ∂Walk.P s)
      = (∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s)
        + 6.5 * κ / (d : ℝ) ^ 2 * ∫ U, (Walk.Z B s U - 1) ^ 2 * mu2 B s U ∂Walk.P s
        + 9 * fourthMomentConst d * h4 d (Setting.stepC B) / (d : ℝ) ^ 2 * ∫ U, mu2 B s U ^ 2 ∂Walk.P s := by
    have hcongr : (fun V : Fin s → Rqc.UG d => (Walk.Z B s V - 1) ^ 4
        + 6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V)
        + 9 * (fourthMomentConst d * h4 d (Setting.stepC B) * mu2 B s V ^ 2 / (d : ℝ) ^ 2))
        = fun V => (Walk.Z B s V - 1) ^ 4
          + 6.5 * κ / (d : ℝ) ^ 2 * ((Walk.Z B s V - 1) ^ 2 * mu2 B s V)
          + 9 * fourthMomentConst d * h4 d (Setting.stepC B) / (d : ℝ) ^ 2 * (mu2 B s V ^ 2) := funext hVeq
    rw [hcongr]
    have hZ4int : Integrable (fun V : Fin s → Rqc.UG d => (Walk.Z B s V - 1) ^ 4)
        (Walk.P s) :=
      Rqc.integrable_of_continuous _ (((Walk.continuous_Z B hB s).sub continuous_const).pow 4)
    have hZmuint : Integrable (fun V : Fin s → Rqc.UG d =>
        6.5 * κ / (d : ℝ) ^ 2 * ((Walk.Z B s V - 1) ^ 2 * mu2 B s V)) (Walk.P s) :=
      Rqc.integrable_of_continuous _
        (continuous_const.mul ((((Walk.continuous_Z B hB s).sub continuous_const).pow 2).mul
          (continuous_mu2 B hB s)))
    have hmu2int : Integrable (fun V : Fin s → Rqc.UG d =>
        9 * fourthMomentConst d * h4 d (Setting.stepC B) / (d : ℝ) ^ 2 * (mu2 B s V ^ 2)) (Walk.P s) :=
      Rqc.integrable_of_continuous _ (continuous_const.mul ((continuous_mu2 B hB s).pow 2))
    have hZZmuint : Integrable (fun V : Fin s → Rqc.UG d => (Walk.Z B s V - 1) ^ 4
        + 6.5 * κ / (d : ℝ) ^ 2 * ((Walk.Z B s V - 1) ^ 2 * mu2 B s V)) (Walk.P s) :=
      hZ4int.add hZmuint
    rw [integral_add hZZmuint hmu2int, integral_add hZ4int hZmuint,
      integral_const_mul, integral_const_mul]
  calc ∫ U, f U ∂Walk.P (s + 1)
      = ∫ V, ∫ u, f (Fin.cons u V) ∂haarU ∂Walk.P s :=
        integral_pi_cons haarU s (integrable_of_continuous _ hfcont)
    _ ≤ ∫ V, ∫ u, rateG B s (u, V) ∂haarU ∂Walk.P s := houter
    _ ≤ ∫ V, ((Walk.Z B s V - 1) ^ 4 + 6.5 * (Walk.Z B s V - 1) ^ 2 * (κ / (d : ℝ) ^ 2 * mu2 B s V)
          + 9 * (fourthMomentConst d * h4 d (Setting.stepC B) * mu2 B s V ^ 2 / (d : ℝ) ^ 2)) ∂Walk.P s :=
        integral_mono hGVint hbound_int hstepV
    _ = _ := hfin

/-- `E μ₂(s)² ≤ ℳ(κ t)` for `s ≤ t` -/
theorem Emu2sq_le (hd : 9 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (s t : ℕ) (hst : s ≤ t) :
    ∫ U, mu2 B s U ^ 2 ∂Walk.P s
      ≤ FluctSimple.Mb d (Rqc.PowerSums.κ d (Setting.stepC B) * t) (Rqc.PowerSums.ε (Setting.stepC B)) := by
  have hd0 : (0:ℕ) < d := by omega
  set c := Setting.stepC B with hcdef
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d c := by
    unfold Rqc.PowerSums.κ
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Rqc.PowerSums.p2_nonneg c))
    have h9 : (9:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  have hstep : ∀ U, mu2 B s U ^ 2 ≤ Walk.m2 B s U ^ 2 := by
    intro U
    obtain ⟨h0, hle⟩ := mu2_nonneg_le B hd0 hB s U
    exact pow_le_pow_left₀ h0 hle 2
  have hintmu2 : Integrable (fun U => mu2 B s U ^ 2) (Walk.P s) :=
    Rqc.integrable_of_continuous _ ((continuous_mu2 B hB s).pow 2)
  have hintm2 : Integrable (fun U => Walk.m2 B s U ^ 2) (Walk.P s) :=
    Rqc.integrable_of_continuous _ ((Walk.continuous_m2 B hB s).pow 2)
  have h1 : (∫ U, mu2 B s U ^ 2 ∂Walk.P s) ≤ ∫ U, Walk.m2 B s U ^ 2 ∂Walk.P s :=
    integral_mono hintmu2 hintm2 hstep
  have h2 : (∫ U, Walk.m2 B s U ^ 2 ∂Walk.P s)
      ≤ FluctSimple.Mb d (Rqc.PowerSums.κ d c * s) (Rqc.PowerSums.ε c) :=
    Fluct.Em2sq_le_process B (OneStep.zeta4Facts d) hd hB htr hε s
  have h3 : FluctSimple.Mb d (Rqc.PowerSums.κ d c * s) (Rqc.PowerSums.ε c)
      ≤ FluctSimple.Mb d (Rqc.PowerSums.κ d c * t) (Rqc.PowerSums.ε c) := by
    have hd0' : (0:ℝ) < d := by exact_mod_cast hd0
    have hst' : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast hst
    exact Mb_mono d (Rqc.PowerSums.ε c) hd0' (norm_nonneg c)
      (Set.mem_Ici.mpr (mul_nonneg hκ0 (Nat.cast_nonneg s)))
      (Set.mem_Ici.mpr (mul_nonneg hκ0 (Nat.cast_nonneg t)))
      (mul_le_mul_of_nonneg_left hst' hκ0)
  exact le_trans (le_trans h1 h2) h3

/-- the recursion in Bihari form: for `s < t`, `u_{s+1} ≤ u_s + A√u_s + B` -/
theorem zeta4_rec (hd : 9 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t s : ℕ) (hst : s < t) :
    let ℳ := FluctSimple.Mb d (Rqc.PowerSums.κ d (Setting.stepC B) * t) (Rqc.PowerSums.ε (Setting.stepC B))
    ∫ U, (Walk.Z B (s + 1) U - 1) ^ 4 ∂Walk.P (s + 1)
      ≤ ∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s
        + 6.5 * Rqc.PowerSums.κ d (Setting.stepC B) * √ℳ / (d : ℝ) ^ 2
            * √(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s)
        + 9 * fourthMomentConst d * h4 d (Setting.stepC B) * ℳ / (d : ℝ) ^ 2 := by
  intro ℳ
  have hd0 : (0:ℕ) < d := by omega
  have hdR : (9:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  set c := Setting.stepC B with hcdef
  set κ := Rqc.PowerSums.κ d c with hκdef
  have hstep := zeta4_step B (by omega : (4:ℕ) ≤ d) hB htr s
  have hκ0 : 0 ≤ κ := by
    rw [hκdef]; unfold Rqc.PowerSums.κ
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Rqc.PowerSums.p2_nonneg c))
    nlinarith
  have hcb0 : 0 ≤ fourthMomentConst d := by
    unfold fourthMomentConst
    apply div_nonneg
    · nlinarith
    · nlinarith
  have hh40 : 0 ≤ h4 d c := (h4_bounds (by omega : (2:ℕ) ≤ d) c).1
  -- Cauchy-Schwarz: `∫ (Z_s-1)^2 * mu2(s) ≤ √(∫(Z_s-1)^4) * √(∫mu2(s)^2)`
  have hmu2nonneg : ∀ U, 0 ≤ mu2 B s U := fun U => (mu2_nonneg_le B hd0 hB s U).1
  have hZ4int : Integrable (fun U => (Walk.Z B s U - 1) ^ 4) (Walk.P s) :=
    Rqc.integrable_of_continuous _ (((Walk.continuous_Z B hB s).sub continuous_const).pow 4)
  have hmu2sqint : Integrable (fun U => mu2 B s U ^ 2) (Walk.P s) :=
    Rqc.integrable_of_continuous _ ((continuous_mu2 B hB s).pow 2)
  have hZcont2 : Continuous (fun U => (Walk.Z B s U - 1) ^ 2) :=
    ((Walk.continuous_Z B hB s).sub continuous_const).pow 2
  have hmu2cont : Continuous (mu2 B s) := continuous_mu2 B hB s
  have hf : MemLp (fun U => (Walk.Z B s U - 1) ^ 2) 2 (Walk.P s) := by
    rw [memLp_two_iff_integrable_sq hZcont2.aestronglyMeasurable]
    exact hZ4int.congr (Filter.Eventually.of_forall fun U => by ring)
  have hg : MemLp (mu2 B s) 2 (Walk.P s) := by
    rw [memLp_two_iff_integrable_sq hmu2cont.aestronglyMeasurable]
    exact hmu2sqint
  have hCS : ∫ U, (Walk.Z B s U - 1) ^ 2 * mu2 B s U ∂Walk.P s
      ≤ √(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s) * √(∫ U, mu2 B s U ^ 2 ∂Walk.P s) := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hf' : MemLp (fun U => (Walk.Z B s U - 1) ^ 2) (ENNReal.ofReal 2) (Walk.P s) := by
      rw [h2]; exact hf
    have hg' : MemLp (mu2 B s) (ENNReal.ofReal 2) (Walk.P s) := by rw [h2]; exact hg
    have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun U => sq_nonneg (Walk.Z B s U - 1))
      (Filter.Eventually.of_forall fun U => hmu2nonneg U) hf' hg'
    have e1 : ∫ U, ((Walk.Z B s U - 1) ^ 2) ^ (2:ℝ) ∂Walk.P s
        = ∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s := by
      congr 1; funext U; rw [Real.rpow_two]; ring
    have e2 : ∫ U, mu2 B s U ^ (2:ℝ) ∂Walk.P s = ∫ U, mu2 B s U ^ 2 ∂Walk.P s := by
      congr 1; funext U; rw [Real.rpow_two]
    rw [e1, e2] at hHold
    rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hEmu2 : ∫ U, mu2 B s U ^ 2 ∂Walk.P s ≤ ℳ :=
    Emu2sq_le B hd hB htr hε s t hst.le
  have hEmu2sqrt : √(∫ U, mu2 B s U ^ 2 ∂Walk.P s) ≤ √ℳ := Real.sqrt_le_sqrt hEmu2
  have hZ4sqrt0 : 0 ≤ √(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s) := Real.sqrt_nonneg _
  have hA0 : 0 ≤ 6.5 * κ / (d : ℝ) ^ 2 := by positivity
  have hC0 : 0 ≤ 9 * fourthMomentConst d * h4 d c / (d : ℝ) ^ 2 := by positivity
  have hstepA : 6.5 * κ / (d : ℝ) ^ 2 * ∫ U, (Walk.Z B s U - 1) ^ 2 * mu2 B s U ∂Walk.P s
      ≤ 6.5 * κ / (d : ℝ) ^ 2
        * (√(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s) * √(∫ U, mu2 B s U ^ 2 ∂Walk.P s)) :=
    mul_le_mul_of_nonneg_left hCS hA0
  have hstepA' : 6.5 * κ / (d : ℝ) ^ 2
        * (√(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s) * √(∫ U, mu2 B s U ^ 2 ∂Walk.P s))
      ≤ 6.5 * κ / (d : ℝ) ^ 2 * (√(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s) * √ℳ) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hEmu2sqrt hZ4sqrt0) hA0
  have hstepC : 9 * fourthMomentConst d * h4 d c / (d : ℝ) ^ 2 * ∫ U, mu2 B s U ^ 2 ∂Walk.P s
      ≤ 9 * fourthMomentConst d * h4 d c / (d : ℝ) ^ 2 * ℳ :=
    mul_le_mul_of_nonneg_left hEmu2 hC0
  have hfin : ∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s
        + 6.5 * κ / (d : ℝ) ^ 2 * ∫ U, (Walk.Z B s U - 1) ^ 2 * mu2 B s U ∂Walk.P s
        + 9 * fourthMomentConst d * h4 d c / (d : ℝ) ^ 2 * ∫ U, mu2 B s U ^ 2 ∂Walk.P s
      ≤ ∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s
        + 6.5 * κ * √ℳ / (d : ℝ) ^ 2 * √(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s)
        + 9 * fourthMomentConst d * h4 d c * ℳ / (d : ℝ) ^ 2 := by
    have hA' : 6.5 * κ / (d : ℝ) ^ 2
        * (√(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s) * √ℳ)
        = 6.5 * κ * √ℳ / (d : ℝ) ^ 2 * √(∫ U, (Walk.Z B s U - 1) ^ 4 ∂Walk.P s) := by ring
    have hC' : 9 * fourthMomentConst d * h4 d c / (d : ℝ) ^ 2 * ℳ
        = 9 * fourthMomentConst d * h4 d c * ℳ / (d : ℝ) ^ 2 := by ring
    rw [← hA', ← hC']
    linarith [hstepA, hstepA', hstepC]
  exact hstep.trans hfin

/-- **Proposition zeta4**: `E ζ⁴ ≤ U = (3.25τ + 12.3ε√τ)² ℳ/d⁴` (`d ≥ 16`, `ε ≤ 1/33`; `bihari` with
`k = t`, `t h₄ ≤ 3.387τε²/d²` from `h4_bounds` and `κ ≤ 1.004ε²`, `√2·9 c_b · 3.387 ≤ 150`,
`cb_le`) -/
theorem zeta4 (hd : 16 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ U, (Walk.Z B t U - 1) ^ 4 ∂Walk.P t
      ≤ Ub d (Rqc.PowerSums.κ d (Setting.stepC B) * t) (Rqc.PowerSums.ε (Setting.stepC B)) := by
  have hd9 : (9:ℕ) ≤ d := by omega
  have hd0 : (0:ℕ) < d := by omega
  have hdR : (16:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hdR0 : (0:ℝ) < (d:ℝ) := by linarith only [hdR]
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
    unfold Rqc.PowerSums.κ
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Rqc.PowerSums.p2_nonneg _))
    nlinarith only [hdR]
  have hε0 : 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) := norm_nonneg _
  have hcb0 : 0 ≤ fourthMomentConst d := by unfold fourthMomentConst; apply div_nonneg <;> nlinarith only [hdR]
  have hcble : fourthMomentConst (d:ℝ) ≤ 3.4781 := (cb_le d hdR).2
  have hh40 : 0 ≤ h4 d (Setting.stepC B) := (h4_bounds (by omega : (2:ℕ) ≤ d) _).1
  have hh4le : h4 d (Setting.stepC B)
      ≤ (3 * Rqc.PowerSums.κ d (Setting.stepC B) ^ 2
          + 6 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 * Rqc.PowerSums.κ d (Setting.stepC B) / (d:ℝ))
        / (d : ℝ) ^ 2 :=
    (h4_bounds (by omega : (2:ℕ) ≤ d) _).2
  have hκε : Rqc.PowerSums.κ d (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 :=
    PowerSums.κ_le_eps hd (Setting.stepC B)
  have hτ0 : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ) :=
    mul_nonneg hκ0 (Nat.cast_nonneg t)
  have hℳ0 : 0 ≤ FluctSimple.Mb d (Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ))
      (Rqc.PowerSums.ε (Setting.stepC B)) := by
    unfold FluctSimple.Mb
    apply mul_nonneg (Real.exp_pos _).le
    have e1 : (0:ℝ) ≤ (1 + Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ)) ^ 2 := sq_nonneg _
    have e2 : (0:ℝ) ≤ 8 * (Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ)) ^ 3 / (3 * (d : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hτ0 3)) (by positivity)
    have e3 : (0:ℝ) ≤ 4 * (Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ)) ^ 4 / (d : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hτ0 4)) (by positivity)
    have e4 : (0:ℝ) ≤ 33 / 5 * (Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ))
        * Rqc.PowerSums.ε (Setting.stepC B)
        * Real.exp (13 * (Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ))
            * Rqc.PowerSums.ε (Setting.stepC B) / (d : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ0) hε0) (Real.exp_pos _).le
    linarith only [e1, e2, e3, e4]
  set A : ℝ := 6.5 * Rqc.PowerSums.κ d (Setting.stepC B)
      * √(FluctSimple.Mb d (Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ)) (Rqc.PowerSums.ε (Setting.stepC B)))
      / (d : ℝ) ^ 2 with hAdef
  set Bc : ℝ := 9 * fourthMomentConst d * h4 d (Setting.stepC B)
      * FluctSimple.Mb d (Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ)) (Rqc.PowerSums.ε (Setting.stepC B))
      / (d : ℝ) ^ 2 with hBcdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hBc0 : 0 ≤ Bc := by
    rw [hBcdef]
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (mul_nonneg (by positivity) hh40) hℳ0
  set w : ℕ → ℝ := fun k => ∫ U, (Walk.Z B (min k t) U - 1) ^ 4 ∂Walk.P (min k t) with hwdef
  have hw0 : w 0 = 0 := by
    show ∫ U, (Walk.Z B (min 0 t) U - 1) ^ 4 ∂Walk.P (min 0 t) = 0
    rw [Nat.zero_min]
    have hZ01 : ∀ U : Fin 0 → Rqc.UG d, (Walk.Z B 0 U - 1) ^ 4 = 0 := by
      intro U; rw [Z_zero B hd0 U]; ring
    simp [hZ01]
  have hwnonneg : ∀ k, 0 ≤ w k := by
    intro k
    show 0 ≤ ∫ U, (Walk.Z B (min k t) U - 1) ^ 4 ∂Walk.P (min k t)
    apply integral_nonneg
    intro U; positivity
  have hwrec : ∀ k, w (k + 1) ≤ w k + A * √(w k) + Bc := by
    intro k
    show ∫ U, (Walk.Z B (min (k + 1) t) U - 1) ^ 4 ∂Walk.P (min (k + 1) t)
        ≤ ∫ U, (Walk.Z B (min k t) U - 1) ^ 4 ∂Walk.P (min k t)
          + A * √(∫ U, (Walk.Z B (min k t) U - 1) ^ 4 ∂Walk.P (min k t)) + Bc
    by_cases hk : k < t
    · have hmin1 : min (k + 1) t = k + 1 := by omega
      have hmin0 : min k t = k := by omega
      have hrec0 := zeta4_rec B hd9 hB htr hε t k hk
      have hrec : ∫ U, (Walk.Z B (k + 1) U - 1) ^ 4 ∂Walk.P (k + 1)
          ≤ ∫ U, (Walk.Z B k U - 1) ^ 4 ∂Walk.P k
            + A * √(∫ U, (Walk.Z B k U - 1) ^ 4 ∂Walk.P k) + Bc := by
        rw [hAdef, hBcdef]; exact hrec0
      rw [hmin1, hmin0]
      exact hrec
    · have hmin1 : min (k + 1) t = t := by omega
      have hmin0 : min k t = t := by omega
      rw [hmin1, hmin0]
      have h0 : 0 ≤ ∫ U, (Walk.Z B t U - 1) ^ 4 ∂Walk.P t := by
        apply integral_nonneg; intro U; positivity
      nlinarith only [hA0, hBc0, Real.sqrt_nonneg (∫ U, (Walk.Z B t U - 1) ^ 4 ∂Walk.P t)]
  have hbihari := bihari A Bc hA0 hBc0 w hw0 (fun k => ⟨hwnonneg (k + 1), hwrec k⟩) t
  have hwt : w t = ∫ U, (Walk.Z B t U - 1) ^ 4 ∂Walk.P t := by
    show ∫ U, (Walk.Z B (min t t) U - 1) ^ 4 ∂Walk.P (min t t)
        = ∫ U, (Walk.Z B t U - 1) ^ 4 ∂Walk.P t
    rw [min_self]
  rw [hwt] at hbihari
  refine hbihari.trans ?_
  -- numeric part: `(A t/2 + √(√2 Bc t))² ≤ Ub d τ ε`
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκd
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεd
  set τ : ℝ := κ * (t : ℝ) with hτd
  set ℳ := FluctSimple.Mb d τ ε with hℳd
  have hX : A * (t : ℝ) / 2 = 3.25 * τ * √ℳ / (d : ℝ) ^ 2 := by
    rw [hAdef, hτd]; ring
  have hXnonneg : 0 ≤ 3.25 * τ * √ℳ / (d : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ0) (Real.sqrt_nonneg _)) (by positivity)
  have hY0 : 0 ≤ 12.3 * ε * √τ * √ℳ / (d : ℝ) ^ 2 :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
      (by positivity)
  have hUbeq : Ub d τ ε = (3.25 * τ * √ℳ / (d : ℝ) ^ 2 + 12.3 * ε * √τ * √ℳ / (d : ℝ) ^ 2) ^ 2 := by
    unfold Ub
    rw [← hℳd]
    have hMsq : √ℳ ^ 2 = ℳ := Real.sq_sqrt hℳ0
    have hτsq : (√τ) ^ 2 = τ := Real.sq_sqrt hτ0
    field_simp
    nlinarith only [hMsq, hMsq, hτsq]
  rw [hUbeq, hX]
  have hkey : √(√2 * Bc * (t : ℝ)) ≤ 12.3 * ε * √τ * √ℳ / (d : ℝ) ^ 2 := by
    have hsqrt2 : Real.sqrt 2 ≤ 1.42 := by
      calc Real.sqrt 2 ≤ Real.sqrt (1.42 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 1.42 := Real.sqrt_sq (by norm_num)
    have hstep1 : h4 d (Setting.stepC B) * (d:ℝ) ^ 2 ≤ 3.387 * ε ^ 2 * κ := by
      have hb1 : 3 * κ ^ 2 ≤ 3.012 * ε ^ 2 * κ := by
        have : κ ^ 2 ≤ 1.004 * ε ^ 2 * κ :=
          by nlinarith only [hκ0, hκε, mul_le_mul_of_nonneg_right hκε hκ0]
        nlinarith only [this, this]
      have hb2 : 6 * ε ^ 2 * κ / (d:ℝ) ≤ 0.375 * ε ^ 2 * κ := by
        rw [div_le_iff₀ hdR0]
        nlinarith only [hdR, hb1, mul_nonneg (mul_nonneg (sq_nonneg ε) hκ0) hdR0.le]
      have hmul : h4 d (Setting.stepC B) * (d:ℝ) ^ 2
          ≤ (3 * κ ^ 2 + 6 * ε ^ 2 * κ / (d:ℝ)) := by
        have := mul_le_mul_of_nonneg_right hh4le (sq_nonneg (d:ℝ))
        rwa [div_mul_cancel₀] at this
        positivity
      linarith only [hb1, hb2, hmul, hmul, hb1, hb2]
    have hkey2 : √2 * 9 * fourthMomentConst d * (d:ℝ) ^ 2 * h4 d (Setting.stepC B) ≤ 151.29 * ε ^ 2 * κ := by
      have hstep2 : 9 * fourthMomentConst d * (h4 d (Setting.stepC B) * (d:ℝ) ^ 2) ≤ 9 * fourthMomentConst d * (3.387 * ε ^ 2 * κ) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
      have hstep3 : (9:ℝ) * fourthMomentConst d * (3.387 * ε ^ 2 * κ) ≤ 9 * 3.4781 * (3.387 * ε ^ 2 * κ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcble (by norm_num))
          (by positivity)
      have hstep4 : Real.sqrt 2 * (9 * fourthMomentConst d * (h4 d (Setting.stepC B) * (d:ℝ) ^ 2))
          ≤ Real.sqrt 2 * (9 * 3.4781 * (3.387 * ε ^ 2 * κ)) :=
        mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (Real.sqrt_nonneg _)
      have hstep5 : Real.sqrt 2 * (9 * 3.4781 * (3.387 * ε ^ 2 * κ))
          ≤ 1.42 * (9 * 3.4781 * (3.387 * ε ^ 2 * κ)) :=
        mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
      nlinarith only [hκ0, hstep4, hstep5, hstep4, hstep5]
    have hkey3 : √2 * 9 * fourthMomentConst d * (d:ℝ) ^ 2 * h4 d (Setting.stepC B) * (t:ℝ)
        ≤ 151.29 * ε ^ 2 * τ := by
      rw [hτd]
      nlinarith only [hkey2, mul_le_mul_of_nonneg_right hkey2 (Nat.cast_nonneg t : (0:ℝ) ≤ (t:ℝ))]
    have heq : √2 * Bc * (t:ℝ)
        = (√2 * 9 * fourthMomentConst d * (d:ℝ) ^ 2 * h4 d (Setting.stepC B) * (t:ℝ)) * ℳ / (d:ℝ) ^ 4 := by
      rw [hBcdef]; field_simp
    have hkeyd4 : √2 * Bc * (t:ℝ) ≤ 151.29 * ε ^ 2 * τ * ℳ / (d:ℝ) ^ 4 := by
      rw [heq]
      gcongr
    have h123sq : (12.3:ℝ) ^ 2 = 151.29 := by norm_num
    have hnum : (12.3 * ε * √τ * √ℳ) ^ 2 = 151.29 * ε ^ 2 * τ * ℳ := by
      have hMsq : √ℳ ^ 2 = ℳ := Real.sq_sqrt hℳ0
      have hτsq : (√τ) ^ 2 = τ := Real.sq_sqrt hτ0
      have hexpand : (12.3 * ε * √τ * √ℳ) ^ 2
          = 12.3 ^ 2 * ε ^ 2 * (√τ) ^ 2 * (√ℳ) ^ 2 := by ring
      rw [hexpand, h123sq, hτsq, hMsq]
    have hYsq : (12.3 * ε * √τ * √ℳ / (d:ℝ) ^ 2) ^ 2 = 151.29 * ε ^ 2 * τ * ℳ / (d:ℝ) ^ 4 := by
      rw [div_pow, hnum]; ring
    calc √(√2 * Bc * (t : ℝ)) ≤ √(151.29 * ε ^ 2 * τ * ℳ / (d:ℝ) ^ 4) :=
          Real.sqrt_le_sqrt hkeyd4
      _ = √((12.3 * ε * √τ * √ℳ / (d:ℝ) ^ 2) ^ 2) := by rw [hYsq]
      _ = 12.3 * ε * √τ * √ℳ / (d:ℝ) ^ 2 := Real.sqrt_sq hY0
  have hinner : 3.25 * τ * √ℳ / (d : ℝ) ^ 2 + √(√2 * Bc * (t : ℝ))
      ≤ 3.25 * τ * √ℳ / (d : ℝ) ^ 2 + 12.3 * ε * √τ * √ℳ / (d : ℝ) ^ 2 := by
    linarith only [hkey, hkey]
  have hLHSnonneg : 0 ≤ 3.25 * τ * √ℳ / (d : ℝ) ^ 2 + √(√2 * Bc * (t : ℝ)) := by
    have := Real.sqrt_nonneg (√2 * Bc * (t : ℝ)); linarith only [hXnonneg, this, hXnonneg]
  exact pow_le_pow_left₀ hLHSnonneg hinner 2

end Covariance
