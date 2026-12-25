import RqcLean.Entropy.JensenShannon.Basic
import RqcLean.Entropy.DPI

/-!
# Comparison of the quantum Jensen–Shannon divergence with the relative entropy

The inequalities are for positive definite `ρ, σ` (Eisert notes (4.12) and its ingredients).

## Main results

* `qjs_map_le_of_unital` (**L3**): `JS(Φρ, Φσ) ≤ JS(ρ, σ)` for a positive, unital, trace-preserving linear `Φ`.
* `Drel_eq_two_mul_qjs_add`: `D(ρ‖σ) = 2 JS(ρ, σ) + 2 D(m‖σ)`, `m = ½(ρ + σ)`.
* `two_mul_qjs_le_Drel` (**L4**): `2 JS(ρ, σ) ≤ D(ρ‖σ)` when `re tr ρ = re tr σ`.
* `Drel_le_mul_qjs` (**L5′**): `D(ρ‖σ) ≤ 8 (c + 1) JS(ρ, σ)` when `re tr ρ = re tr σ`, `ρ ≤ c σ`, `1 ≤ c`.
* `sqrt_qjs_le_sum_Ico`: the triangle inequality of `√JS` (taken as a hypothesis) iterated along a chain.

Helpers: `half_smul_add_eq`, `posDef_half_smul_add`, `Drel_smul_smul_eq`, `Drel_nonneg_of_trace_re_eq`,
`qjs_self_eq_zero`, `qjs_nonneg_of_trace_re_eq`.
-/

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

omit [Fintype ι] [DecidableEq ι] in
/-- The midpoint `½(ρ + σ)` with real coefficients. -/
theorem half_smul_add_eq (ρ σ : Mat) : (1 / 2 : ℂ) • (ρ + σ) = (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • σ := by
  rw [smul_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul, Complex.coe_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- The midpoint of positive definite matrices is positive definite. -/
theorem posDef_half_smul_add {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) : ((1 / 2 : ℂ) • (ρ + σ)).PosDef := by
  rw [half_smul_add_eq]
  exact posDef_convex_comb hρ hσ (by norm_num) (by norm_num) (by norm_num)

omit [DecidableEq ι] in
/-- `re tr ½(ρ + σ) = ½ (re tr ρ + re tr σ)` -/
theorem re_trace_half_smul_add (ρ σ : Mat) :
    ((1 / 2 : ℂ) • (ρ + σ)).trace.re = (ρ.trace.re + σ.trace.re) / 2 := by
  rw [half_smul_add_eq, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `D(aρ‖aσ) = a D(ρ‖σ)` for `a > 0`. -/
theorem Drel_smul_smul_eq {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) {a : ℝ} (ha : 0 < a) :
    Drel (a • ρ) (a • σ) = a * Drel ρ σ := by
  unfold Drel
  rw [mlog_smul hρ ha, mlog_smul hσ ha, add_sub_add_left_eq_sub, smul_mul_assoc, trace_smul, Complex.smul_re,
    smul_eq_mul]

/-- **Nonnegativity of the relative entropy** for positive definite `ρ, σ` with `re tr ρ = re tr σ`. -/
theorem Drel_nonneg_of_trace_re_eq {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re) :
    0 ≤ Drel ρ σ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Drel, Matrix.trace]
  have ht : 0 < ρ.trace.re := (Complex.pos_iff.mp hρ.trace_pos).1
  have hti : 0 < (ρ.trace.re)⁻¹ := inv_pos.2 ht
  have h1 : ((ρ.trace.re)⁻¹ • ρ).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have h2 : ((ρ.trace.re)⁻¹ • σ).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, ← htr, inv_mul_cancel₀ ht.ne']
  have h := Drel_nonneg (hρ.smul hti).posSemidef (hσ.smul hti) h1 h2
  rw [Drel_smul_smul_eq hρ hσ hti] at h
  exact (mul_nonneg_iff_of_pos_left hti).1 h

omit [Fintype ι] [DecidableEq ι] in
theorem half_smul_add_self (ρ : Mat) : (1 / 2 : ℂ) • (ρ + ρ) = ρ := by
  rw [← two_smul ℂ ρ, smul_smul]
  norm_num

/-- `JS(ρ, ρ) = 0` -/
theorem qjs_self_eq_zero (ρ : Mat) : qjs ρ ρ = 0 := by
  unfold qjs
  rw [half_smul_add_self, Drel_self]
  norm_num

/-- `JS(ρ, σ) ≥ 0` for positive definite `ρ, σ` with `re tr ρ = re tr σ`. -/
theorem qjs_nonneg_of_trace_re_eq {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re) :
    0 ≤ qjs ρ σ := by
  have hm := posDef_half_smul_add hρ hσ
  have hmtr := re_trace_half_smul_add ρ σ
  have h1 := Drel_nonneg_of_trace_re_eq hρ hm (by rw [hmtr, htr]; ring)
  have h2 := Drel_nonneg_of_trace_re_eq hσ hm (by rw [hmtr, htr]; ring)
  unfold qjs
  linarith

/-- **L3: data processing for the Jensen–Shannon divergence.** For a positive, unital, trace-preserving linear map
`Φ` and positive definite `ρ, σ`: `JS(Φρ, Φσ) ≤ JS(ρ, σ)`. -/
theorem qjs_map_le_of_unital {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef) (htp : ∀ X : Mat, (Φ X).trace = X.trace)
    (hunit : Φ 1 = 1) {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    qjs (Φ ρ) (Φ σ) ≤ qjs ρ σ := by
  have hm := posDef_half_smul_add hρ hσ
  have e : (1 / 2 : ℂ) • (Φ ρ + Φ σ) = Φ ((1 / 2 : ℂ) • (ρ + σ)) := by rw [map_smul, map_add]
  unfold qjs
  rw [e]
  have h1 := Drel_map_le_of_unital Φ hpos htp hunit hρ hm
  have h2 := Drel_map_le_of_unital Φ hpos htp hunit hσ hm
  linarith

omit [DecidableEq ι] in
theorem re_trace_half_smul_add_mul (ρ σ X : Mat) :
    (((1 / 2 : ℂ) • (ρ + σ)) * X).trace.re = ((ρ * X).trace.re + (σ * X).trace.re) / 2 := by
  rw [half_smul_add_eq, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, trace_add, trace_smul, trace_smul,
    Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  ring

/-- **The identity** `D(ρ‖σ) = 2 JS(ρ, σ) + 2 D(m‖σ)` with `m = ½(ρ + σ)` (no hypotheses). -/
theorem Drel_eq_two_mul_qjs_add (ρ σ : Mat) :
    Drel ρ σ = 2 * qjs ρ σ + 2 * Drel ((1 / 2 : ℂ) • (ρ + σ)) σ := by
  unfold qjs Drel
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re, re_trace_half_smul_add_mul]
  ring

/-- **L4.** `2 JS(ρ, σ) ≤ D(ρ‖σ)` for positive definite `ρ, σ` with `re tr ρ = re tr σ`. -/
theorem two_mul_qjs_le_Drel {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re) :
    2 * qjs ρ σ ≤ Drel ρ σ := by
  have hm := posDef_half_smul_add hρ hσ
  have h := Drel_nonneg_of_trace_re_eq hm hσ (by rw [re_trace_half_smul_add, htr]; ring)
  rw [Drel_eq_two_mul_qjs_add ρ σ]
  linarith

/-- **L5′.** For positive definite `ρ, σ` with `re tr ρ = re tr σ` and `ρ ≤ c σ`, `1 ≤ c`:
`D(ρ‖σ) ≤ 8 (c + 1) JS(ρ, σ)`. Proof: `D(ρ‖σ) ≤ ‖ρ − σ‖²_σ ≤ ½(c + 1) ‖ρ − σ‖²_m` (`m ≤ ½(c + 1) σ`), and
`‖ρ − σ‖²_m = 4 ‖ρ − m‖²_m ≤ 16 D(ρ‖m)` (`ρ ≤ 2m`), likewise with `σ`. -/
theorem Drel_le_mul_qjs {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re) {c : ℝ}
    (hc : 1 ≤ c) (hle : (c • σ - ρ).PosSemidef) : Drel ρ σ ≤ 8 * (c + 1) * qjs ρ σ := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = (1 / 2 : ℂ) • (ρ + σ) := ⟨_, rfl⟩
  have hm : m.PosDef := hmdef ▸ posDef_half_smul_add hρ hσ
  have hmr : m = (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • σ := by rw [hmdef, half_smul_add_eq]
  have hmtr : m.trace.re = (ρ.trace.re + σ.trace.re) / 2 := by rw [hmdef, re_trace_half_smul_add]
  have h1 : Drel ρ σ ≤ bkm σ (ρ - σ) := Drel_le_bkm hρ hσ htr
  have hle2 : (((c + 1) / 2) • σ - m).PosSemidef := by
    have e : ((c + 1) / 2) • σ - m = (1 / 2 : ℝ) • (c • σ - ρ) := by rw [hmr]; module
    rw [e]
    exact hle.smul (by norm_num)
  have h2 : bkm σ (ρ - σ) ≤ (c + 1) / 2 * bkm m (ρ - σ) := bkm_le_mul_of_le hm hσ (by linarith) hle2 _
  have hρm : ((2 : ℝ) • m - ρ).PosSemidef := by
    have e : (2 : ℝ) • m - ρ = σ := by rw [hmr]; module
    rw [e]; exact hσ.posSemidef
  have hσm : ((2 : ℝ) • m - σ).PosSemidef := by
    have e : (2 : ℝ) • m - σ = ρ := by rw [hmr]; module
    rw [e]; exact hρ.posSemidef
  have h3 : bkm m (ρ - m) ≤ 2 * 2 * Drel ρ m :=
    bkm_sub_le_Drel hρ hm (by rw [hmtr, htr]; ring) (by norm_num) hρm
  have h4 : bkm m (σ - m) ≤ 2 * 2 * Drel σ m :=
    bkm_sub_le_Drel hσ hm (by rw [hmtr, htr]; ring) (by norm_num) hσm
  have e3 : bkm m (ρ - m) = (1 / 2 : ℝ) ^ 2 * bkm m (ρ - σ) := by
    rw [← bkm_smul hm]; congr 1; rw [hmr]; module
  have e4 : bkm m (σ - m) = (-1 / 2 : ℝ) ^ 2 * bkm m (ρ - σ) := by
    rw [← bkm_smul hm]; congr 1; rw [hmr]; module
  have hq : qjs ρ σ = (Drel ρ m + Drel σ m) / 2 := by rw [hmdef]; rfl
  have h5 : bkm m (ρ - σ) ≤ 16 * qjs ρ σ := by
    rw [hq]; rw [e3] at h3; rw [e4] at h4; nlinarith
  calc Drel ρ σ ≤ (c + 1) / 2 * bkm m (ρ - σ) := h1.trans h2
    _ ≤ (c + 1) / 2 * (16 * qjs ρ σ) := mul_le_mul_of_nonneg_left h5 (by linarith)
    _ = 8 * (c + 1) * qjs ρ σ := by ring

/-- **The triangle inequality of `√JS` along a chain.** If `√JS` satisfies the triangle inequality on positive
definite matrices and `x_a, …, x_b` are positive definite, then `√JS(x_a, x_b) ≤ Σ_{a ≤ m < b} √JS(x_m, x_{m+1})`. -/
theorem sqrt_qjs_le_sum_Ico
    (hTri : ∀ {ρ σ τ : Mat}, ρ.PosDef → σ.PosDef → τ.PosDef → √(qjs ρ τ) ≤ √(qjs ρ σ) + √(qjs σ τ))
    (x : ℕ → Mat) {a b : ℕ} (hab : a ≤ b) (hx : ∀ m, a ≤ m → m ≤ b → (x m).PosDef) :
    √(qjs (x a) (x b)) ≤ ∑ m ∈ Finset.Ico a b, √(qjs (x m) (x (m + 1))) := by
  induction b, hab using Nat.le_induction with
  | base => simp [qjs_self_eq_zero]
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have ih' := ih fun m h1 h2 => hx m h1 (by omega)
    exact (hTri (hx a le_rfl (by omega)) (hx b hab (by omega)) (hx (b + 1) (by omega) le_rfl)).trans
      (add_le_add ih' le_rfl)

end Rqc
