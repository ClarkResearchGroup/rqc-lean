import ExactEntropy.Od.Moments
import ExactEntropy.Route2.Assembly
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.Klein
import RqcLean.Spectral.PowerSums

/-!
# Od/VarOd: the log-free variance bound (`od_note.tex`, Theorem var)

* `od_scalar`: `g ≤ Γ`, `m ≤ M`, `Γ ≥ 56.44`, `56.44 M ≤ (1-ε)⁻² Γ` ⇒
  `interBound' d τ ε g m ≤ τ Γ (1 + 2.04 ε)²/d²` (`Lam'_mono`, `Scalar.kappa0_le`);
* **`var_S_od`**: for `tr BᴴB = d`, `16 ≤ d`, `ε ≤ 1/33` and every `t`, with `τ = κ t`,
  `Var S_t ≤ τ Γ(τ) (1 + 2.04 ε)²/d²`, `Γ(τ) = 56.44 (1+τ) e^{6.65 τ/d}`.

A copy of `Route2.var_S_route2` with the moment inputs replaced by `Od.EdG_le` and `Od.Em2n_le`.
The ε-constant is `2.04` (not the note's `2.01`), see `od_formal_plan.md` §0.2.
-/

open Rqc
open MeasureTheory Matrix Real
open scoped ComplexOrder

noncomputable section

namespace Od

open Variance Route2

/-- `V_S(τ) = τ Γ(τ) (1 + 2.04 ε)²/d²` -/
def VS3 (d ε τ : ℝ) : ℝ := τ * Gam3 d τ * (1 + 2.04 * ε) ^ 2 / d ^ 2

theorem od_scalar (d τ ε g m Γ M : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) (_hg0 : 0 ≤ g) (hg : g ≤ Γ) (hm : m ≤ M) (hM0 : 0 ≤ M)
    (hΓ : 56.44 ≤ Γ) (hM : M * 56.44 ≤ bEps ε * Γ) :
    interBound' d τ ε g m ≤ τ * Γ * (1 + 2.04 * ε) ^ 2 / d ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hL := Lam'_mono d ε g m Γ M hd0 hε0 hε hg hm
  have hk := kappa0_le d ε Γ M hd hε0 hε hΓ hM0 hM
  have hsg : Real.sqrt g ≤ Real.sqrt Γ := Real.sqrt_le_sqrt hg
  have hL0 := Lam'_nonneg d ε g m hε0 hε
  have h8 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have hX : Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m
      ≤ Real.sqrt Γ * (1 + 2.04 * ε) := by
    have h1 : Real.sqrt 8 * Lam' d ε g m ≤ Real.sqrt 8 * Lam' d ε Γ M :=
      mul_le_mul_of_nonneg_left hL h8
    have h2 : ε * (Real.sqrt 8 * Lam' d ε g m) ≤ ε * (2.04 * Real.sqrt Γ) :=
      mul_le_mul_of_nonneg_left (h1.trans hk) hε0
    nlinarith
  have hX0 : 0 ≤ Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m := by positivity
  have hX2 := pow_le_pow_left₀ hX0 hX 2
  rw [mul_pow, Real.sq_sqrt hΓ0] at hX2
  unfold interBound'
  have : τ / d ^ 2 * (Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m) ^ 2
      ≤ τ / d ^ 2 * (Γ * (1 + 2.04 * ε) ^ 2) :=
    mul_le_mul_of_nonneg_left hX2 (by positivity)
  refine this.trans (le_of_eq ?_)
  ring

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `E m̃₂` bound at `t' ≤ t`, put in the form `M₂ = (1-ε)⁻² (1+τ) e^{6.65 τ/d}`. -/
theorem m2_to_M (d τ' τ ε : ℝ) (hd : 0 < d) (h0 : 0 ≤ τ') (h : τ' ≤ τ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) :
    Real.exp (0.125 * τ' / d) * (1 + τ' / (1 - ε) ^ 2)
      ≤ bEps ε * (1 + τ) * Real.exp (6.65 * τ / d) := by
  have h1 : 0 < 1 - ε := by linarith
  have hb1 : 1 ≤ bEps ε := by
    unfold bEps
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have he : Real.exp (0.125 * τ' / d) ≤ Real.exp (6.65 * τ / d) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hd.le)
  have hq : 1 + τ' / (1 - ε) ^ 2 ≤ bEps ε * (1 + τ) := by
    have e : τ' / (1 - ε) ^ 2 = bEps ε * τ' := by unfold bEps; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ bEps ε)
    nlinarith
  have := mul_le_mul he hq (by positivity) (Real.exp_pos _).le
  linarith

/-- **log-free variance bound**: `Var S_t ≤ τ Γ(τ) (1 + 2.04 ε)²/d²`, `τ = κ t`. -/
theorem var_S_od (hd : 16 ≤ d) (B : Mat)
    (htr : (Bᴴ * B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤
      VS3 d (Rqc.PowerSums.ε (Setting.stepC B)) (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  have hd0 : 0 < d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε1 : ε < 1 := by linarith
  obtain ⟨C, hBB, hC', hC0, hlw, hup, hκC⟩ := setupC B htr hε1
  have hC : Cᴴ = C := hC'
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlw
  have hp2 : (C * C).trace.re = Rqc.PowerSums.p (Setting.stepC B) 2 := by
    have : C = B * Bᴴ - 1 := by rw [hBB]; abel
    rw [this]; exact p2_eq_trace B
  have hS := pvar_le_steps hε0 hε1 hC hup hlw (by omega) hBB hC0 t
  set P := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) with hPdef
  set IG := ∫ V, Rqc.vnGradSq (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIG
  set IL := ∫ V, LamSq ε (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIL
  set Iq := ∫ V, qf (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIq
  have hP0 : 0 ≤ P := by
    have h := Rqc.trace_conjTranspose_mul_self_eq C
    rw [hC] at h
    have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    rw [hPdef, h, Complex.ofReal_re]; exact div_nonneg (Rqc.frobSq_nonneg _) hd1
  have hIG0 : 0 ≤ IG := integral_nonneg fun V => vnGradSq_nonneg _
  have hIq0 : 0 ≤ Iq := integral_nonneg fun V => qf_nonneg (Walk.X_posDef B hB _ V).1
  have hIL0 : 0 ≤ IL := integral_nonneg fun V => sq_nonneg _
  have hLam := int_LamSq_le B hB hd0 hε0 hε1 (t - 1)
  rw [integral_const_mul] at hLam
  have hdel : Real.log ((1 + ε) / (1 - ε)) = deltaEps ε := rfl
  rw [hdel] at hLam
  have hcomb := combine_real d t P IG IL Iq ε hdpos (Nat.cast_nonneg t) hP0 hIG0 hIq0 hIL0 hε0 hε
    hLam
  have hτ : (d : ℝ) * t * P = Rqc.PowerSums.κ d (Setting.stepC B) * t := by
    rw [hPdef, hp2]; unfold Rqc.PowerSums.κ; ring
  rw [hτ] at hcomb
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  set τ := κ * t with hτdef
  have hκ : 0 ≤ κ := Rqc.PowerSums.κ_nonneg (by omega) _
  have hτ0 : 0 ≤ τ := mul_nonneg hκ (Nat.cast_nonneg t)
  have hτ' : κ * ((t - 1 : ℕ) : ℝ) ≤ τ :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le t 1)) hκ
  have hτ'0 : 0 ≤ κ * ((t - 1 : ℕ) : ℝ) := mul_nonneg hκ (Nat.cast_nonneg _)
  have hg : d * IG ≤ Gam3 d τ :=
    (EdG_le B hd htr hε (t - 1)).trans (Gam3_mono d _ _ hdpos hτ'0 hτ')
  have hm : d * Iq ≤ bEps ε * (1 + τ) * Real.exp (6.65 * τ / d) := by
    have h := Em2n_le B hd htr hε (t - 1)
    have e : ∫ V, m2n (Walk.X B (t - 1) V) ∂Walk.P (t - 1) = d * Iq := by
      rw [hIq, ← integral_const_mul]; rfl
    rw [e] at h
    exact h.trans (m2_to_M d _ τ ε hdpos hτ'0 hτ' hε0 hε)
  have hΓ := Gam3_ge d τ hdpos hτ0
  have hM : bEps ε * (1 + τ) * Real.exp (6.65 * τ / d) * 56.44 ≤ bEps ε * Gam3 d τ := by
    unfold Gam3; apply le_of_eq; ring
  have hb0 : 0 ≤ bEps ε := by unfold bEps; positivity
  calc pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤ _ := hS
    _ ≤ interBound' d τ ε (d * IG) (d * Iq) := hcomb
    _ ≤ τ * Gam3 d τ * (1 + 2.04 * ε) ^ 2 / d ^ 2 :=
        od_scalar d τ ε _ _ _ _ hdR hτ0 hε0 hε (by positivity) hg hm (by positivity) hΓ hM
    _ = VS3 d ε τ := rfl

end Od

#print axioms Od.var_S_od
