import RqcLean.Entropy.JensenShannon.Bounds
import RqcLean.Entropy.BkmPath
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Logarithmic comparison of the relative entropy with the Jensen–Shannon divergence

For positive definite `ρ, σ` with `re tr ρ = re tr σ`, `ρ ≤ c σ` and `1 ≤ c`, the relative entropy is bounded by
the Jensen–Shannon divergence with a constant that is logarithmic in `c` (`Drel_le_mul_qjs` of
`RqcLean/Entropy/JensenShannon/Bounds.lean` has the linear constant `8 (c + 1)`).

## Main results

* `Drel_le_log_mul_Drel_mid`: `D(ρ‖σ) ≤ (5 + 26/5 · log c) D(ρ‖m)`, `m = ½(ρ + σ)`;
* `Drel_le_log_mul_qjs`: `D(ρ‖σ) ≤ (10 + 52/5 · log c) JS(ρ, σ)`.

## Proof

Let `δ = ρ − σ`, `b(t) = σ + tδ` and `B(t) = ‖δ‖²_{b(t)}` (`bkm`). The BKM path formula
(`Drel_eq_integral_bkm`) gives `D(ρ‖σ) = ∫₀¹ (1 − t) B(t) dt`, and for the pair `(ρ, m)`, after the substitution
`t = (1 + s)/2`, `J := D(ρ‖m) = ∫_{1/2}^1 (1 − t) B(t) dt` (`Drel_mid_eq_integral_bkm`). Two comparisons of the
BKM norms along the segment:

* `one_sub_mul_bkm_path_le`: `(1 − t) B(t) ≤ c B(u)` for `t, u ∈ [0, 1]` (`b(u) ≤ c σ ≤ (c/(1 − t)) b(t)`);
* `mul_bkm_path_mono`: `t B(t) ≤ u B(u)` for `0 < t ≤ u ≤ 1` (`(t/u) b(u) ≤ b(t)`).

Integrating them against `(1 − u) du` and `(1 − u)/u du` over `[1/2, 1]` gives `(1 − t) B(t) ≤ 8 c J` on `[0, 1]`
and `B(t) ≤ J / ((log 2 − 1/2) t) ≤ (26/5) J / t` on `(0, 1/2]`. Splitting `[0, 1]` at `ε = 1/(2c)` and `1/2`:
`∫₀^ε ≤ 4 J`, `∫_ε^{1/2} ≤ (26/5) J log c`, `∫_{1/2}^1 = J` (`integral_path_le_log_mul`, a statement about real
functions).
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory Set
open scoped ComplexOrder

/-- **The real-variable step.** Let `B ≥ 0` on `[0, 1]` with `(1 − t) B(t)` integrable, `(1 − t) B(t) ≤ c B(u)`
for `t, u ∈ [0, 1]` and `t B(t) ≤ u B(u)` for `0 < t ≤ u ≤ 1`, `c ≥ 1`. Then
`∫₀¹ (1 − t) B(t) dt ≤ (5 + 26/5 · log c) ∫_{1/2}^1 (1 − t) B(t) dt`. -/
theorem integral_path_le_log_mul {B : ℝ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hint : IntervalIntegrable (fun t => (1 - t) * B t) volume 0 1)
    (hB0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ B t)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, (1 - t) * B t ≤ c * B u)
    (h2 : ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ 1 → t * B t ≤ u * B u) :
    ∫ t in (0:ℝ)..1, (1 - t) * B t ≤ (5 + 26 / 5 * Real.log c) * ∫ t in (1 / 2 : ℝ)..1, (1 - t) * B t := by
  have hc0 : 0 < c := by linarith
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun t => (1 - t) * B t) volume a b :=
    fun {a b} ha hab hb => hint.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hb)
  have hintJ : IntervalIntegrable (fun t => (1 - t) * B t) volume (1 / 2) 1 :=
    hsub (by norm_num) (by norm_num) le_rfl
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ t in (1 / 2 : ℝ)..1, (1 - t) * B t := ⟨_, rfl⟩
  rw [← hJ]
  -- `(1 − t) B(t) ≤ 8 c J` on `[0, 1]`
  have hd1 : ∀ t ∈ Icc (0:ℝ) 1, (1 - t) * B t ≤ 8 * c * J := by
    intro t ht
    have hmono : ∫ u in (1 / 2 : ℝ)..1, (1 - t) * B t * (1 - u) ≤ ∫ u in (1 / 2 : ℝ)..1, c * ((1 - u) * B u) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hintJ.const_mul c) fun u hu => ?_
      have h := h1 t ht u ⟨by linarith [hu.1], hu.2⟩
      have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
      calc (1 - t) * B t * (1 - u) ≤ c * B u * (1 - u) := mul_le_mul_of_nonneg_right h hu1
        _ = c * ((1 - u) * B u) := by ring
    have e : ∫ u in (1 / 2 : ℝ)..1, (1 - u) = 1 / 8 := by
      have hid : IntervalIntegrable (fun u : ℝ => u) volume (1 / 2) 1 := continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hid,
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e, ← hJ] at hmono
    linarith
  -- `B(t) ≤ (26/5) J / t` on `(0, 1/2]`
  have hlog : (5 : ℝ) / 26 ≤ Real.log 2 - 1 / 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hd2 : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → B t ≤ 26 / 5 * J * t⁻¹ := by
    intro t ht0 ht
    have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (1 / 2) 1 :=
      intervalIntegrable_inv_iff.2 (Or.inr (by
        rw [uIcc_of_le (by norm_num)]
        intro h
        linarith [h.1]))
    have hmono : ∫ u in (1 / 2 : ℝ)..1, t * B t * (u⁻¹ - 1) ≤ ∫ u in (1 / 2 : ℝ)..1, (1 - u) * B u := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hinv.sub (continuous_const.intervalIntegrable _ _)).const_mul _) hintJ fun u hu => ?_
      have hu0 : 0 < u := by linarith [hu.1]
      have h := h2 t u ht0 (by linarith [hu.1]) hu.2
      have hu1 : 0 ≤ u⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hu0).2 hu.2)
      calc t * B t * (u⁻¹ - 1) ≤ u * B u * (u⁻¹ - 1) := mul_le_mul_of_nonneg_right h hu1
        _ = (1 - u) * B u := by field_simp
    have e : ∫ u in (1 / 2 : ℝ)..1, (u⁻¹ - 1) = Real.log 2 - 1 / 2 := by
      rw [intervalIntegral.integral_sub hinv (continuous_const.intervalIntegrable _ _),
        integral_inv_of_pos (by norm_num) (by norm_num), intervalIntegral.integral_const]
      norm_num
    rw [intervalIntegral.integral_const_mul, e, ← hJ] at hmono
    have hB := hB0 t ⟨ht0.le, by linarith⟩
    have h3 : t * B t * (5 / 26) ≤ J := (mul_le_mul_of_nonneg_left hlog (mul_nonneg ht0.le hB)).trans hmono
    rw [← div_eq_mul_inv, le_div_iff₀ ht0]
    linarith
  -- the three pieces
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * c) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hεc : ε * c = 1 / 2 := by rw [hε]; field_simp
  have hint1 := hsub le_rfl hε0.le (hε2.trans (by norm_num))
  have hint2 := hsub hε0.le hε2 (by norm_num)
  have hsplit : ∫ t in (0:ℝ)..1, (1 - t) * B t
      = (∫ t in (0:ℝ)..ε, (1 - t) * B t) + (∫ t in ε..(1 / 2 : ℝ), (1 - t) * B t) + J := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hJ,
      intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hintJ]
  have hI1 : ∫ t in (0:ℝ)..ε, (1 - t) * B t ≤ 4 * J := by
    calc ∫ t in (0:ℝ)..ε, (1 - t) * B t ≤ ∫ _ in (0:ℝ)..ε, 8 * c * J :=
          intervalIntegral.integral_mono_on hε0.le hint1 (continuous_const.intervalIntegrable _ _)
            fun t ht => hd1 t ⟨ht.1, by linarith [ht.2]⟩
      _ = 4 * J := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          linear_combination 8 * J * hεc
  have hI2 : ∫ t in ε..(1 / 2 : ℝ), (1 - t) * B t ≤ 26 / 5 * J * Real.log c := by
    have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume ε (1 / 2) :=
      intervalIntegrable_inv_iff.2 (Or.inr (by
        rw [uIcc_of_le hε2]
        intro h
        linarith [h.1]))
    calc ∫ t in ε..(1 / 2 : ℝ), (1 - t) * B t ≤ ∫ t in ε..(1 / 2 : ℝ), 26 / 5 * J * t⁻¹ := by
          refine intervalIntegral.integral_mono_on hε2 hint2 (hinv.const_mul _) fun t ht => ?_
          have ht0 : 0 < t := by linarith [ht.1]
          have hB := hB0 t ⟨ht0.le, by linarith [ht.2]⟩
          exact (mul_le_of_le_one_left hB (by linarith)).trans (hd2 t ht0 ht.2)
      _ = 26 / 5 * J * Real.log c := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε0 (by norm_num)]
          congr 2
          rw [hε]
          field_simp
  rw [hsplit]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- For `ρ ≤ c σ` (`c ≥ 1`), `b(t) = σ + t(ρ − σ)` and `t, u ∈ [0, 1]`:
`(1 − t) ‖ρ − σ‖²_{b(t)} ≤ c ‖ρ − σ‖²_{b(u)}`. -/
theorem one_sub_mul_bkm_path_le {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) {c : ℝ} (hc : 1 ≤ c)
    (hle : (c • σ - ρ).PosSemidef) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (1 - t) * bkm (σ + t • (ρ - σ)) (ρ - σ) ≤ c * bkm (σ + u • (ρ - σ)) (ρ - σ) := by
  have hbt := posDef_path hρ hσ ht
  have hbu := posDef_path hρ hσ hu
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1, sub_self, zero_mul]
    exact mul_nonneg (by linarith) (bkm_nonneg hbu _)
  have h1t : 0 < 1 - t := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, c = a * (1 - t) := ⟨c / (1 - t), by field_simp⟩
  subst ha
  have ha0 : 0 < a := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hpsd : (a • (σ + t • (ρ - σ)) - (σ + u • (ρ - σ))).PosSemidef := by
    have e : a • (σ + t • (ρ - σ)) - (σ + u • (ρ - σ))
        = (a * t) • ρ + (u • ((a * (1 - t)) • σ - ρ) + ((a * (1 - t) - 1) * (1 - u)) • σ) := by module
    rw [e]
    exact (hρ.posSemidef.smul (mul_nonneg ha0.le ht.1)).add ((hle.smul hu.1).add
      (hσ.posSemidef.smul (mul_nonneg (by linarith) (by linarith [hu.2]))))
  have h := bkm_le_mul_of_le hbu hbt ha0 hpsd (ρ - σ)
  calc (1 - t) * bkm (σ + t • (ρ - σ)) (ρ - σ) ≤ (1 - t) * (a * bkm (σ + u • (ρ - σ)) (ρ - σ)) :=
        mul_le_mul_of_nonneg_left h h1t.le
    _ = a * (1 - t) * bkm (σ + u • (ρ - σ)) (ρ - σ) := by ring

/-- With `b(t) = σ + t(ρ − σ)`: `t ‖ρ − σ‖²_{b(t)} ≤ u ‖ρ − σ‖²_{b(u)}` for `0 < t ≤ u ≤ 1`. -/
theorem mul_bkm_path_mono {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hu : u ≤ 1) : t * bkm (σ + t • (ρ - σ)) (ρ - σ) ≤ u * bkm (σ + u • (ρ - σ)) (ρ - σ) := by
  have hbt := posDef_path hρ hσ (t := t) ⟨ht.le, htu.trans hu⟩
  have hbu := posDef_path hρ hσ (t := u) ⟨ht.le.trans htu, hu⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, u = r * t := ⟨u / t, by field_simp⟩
  subst hr
  have hr1 : 1 ≤ r := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have hpsd : (r • (σ + t • (ρ - σ)) - (σ + (r * t) • (ρ - σ))).PosSemidef := by
    have e : r • (σ + t • (ρ - σ)) - (σ + (r * t) • (ρ - σ)) = (r - 1) • σ := by module
    rw [e]
    exact hσ.posSemidef.smul (by linarith)
  have h := bkm_le_mul_of_le hbu hbt (by linarith) hpsd (ρ - σ)
  calc t * bkm (σ + t • (ρ - σ)) (ρ - σ) ≤ t * (r * bkm (σ + (r * t) • (ρ - σ)) (ρ - σ)) :=
        mul_le_mul_of_nonneg_left h ht.le
    _ = r * t * bkm (σ + (r * t) • (ρ - σ)) (ρ - σ) := by ring

omit [DecidableEq ι] in
/-- Positive definite matrices with equal real parts of the trace have equal trace. -/
theorem trace_eq_of_re_eq_of_posDef {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re) :
    ρ.trace = σ.trace := by
  refine Complex.ext htr ?_
  rw [← (Complex.nonneg_iff.1 hρ.posSemidef.trace_nonneg).2, ← (Complex.nonneg_iff.1 hσ.posSemidef.trace_nonneg).2]

/-- The relative entropy to the midpoint `m = ½(ρ + σ)` as the upper half of the BKM path integral of the pair
`(ρ, σ)`: `D(ρ‖m) = ∫_{1/2}^1 (1 − t) ‖ρ − σ‖²_{σ + t(ρ−σ)} dt` (`tr ρ = tr σ`). -/
theorem Drel_mid_eq_integral_bkm {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace = σ.trace) :
    Drel ρ ((1 / 2 : ℂ) • (ρ + σ)) = ∫ t in (1 / 2 : ℝ)..1, (1 - t) * bkm (σ + t • (ρ - σ)) (ρ - σ) := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = (1 / 2 : ℂ) • (ρ + σ) := ⟨_, rfl⟩
  rw [← hmdef]
  have hm : m.PosDef := hmdef ▸ posDef_half_smul_add hρ hσ
  have hmr : m = (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • σ := by rw [hmdef, half_smul_add_eq]
  have hmtr : ρ.trace = m.trace := by
    rw [hmr, trace_add, trace_smul, trace_smul, ← htr, ← add_smul]
    norm_num
  rw [(Drel_eq_integral_bkm hρ hm hmtr).2]
  have e1 : (1 / 2 : ℝ) * 0 + 1 / 2 = 1 / 2 := by norm_num
  have e2 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
  have h := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    (fun t => (1 - t) * bkm (σ + t • (ρ - σ)) (ρ - σ)) (1 / 2 : ℝ) (1 / 2 : ℝ)
  rw [e1, e2] at h
  rw [← h, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have ea : m + s • (ρ - m) = σ + (1 / 2 * s + 1 / 2) • (ρ - σ) := by rw [hmr]; module
  have eb : ρ - m = (1 / 2 : ℝ) • (ρ - σ) := by rw [hmr]; module
  rw [ea, eb, bkm_smul (posDef_path hρ hσ ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  ring

/-- **Logarithmic comparison with the relative entropy to the midpoint.** For positive definite `ρ, σ` with
`re tr ρ = re tr σ` and `ρ ≤ c σ`, `1 ≤ c`: `D(ρ‖σ) ≤ (5 + 26/5 · log c) D(ρ‖m)`, `m = ½(ρ + σ)`. -/
theorem Drel_le_log_mul_Drel_mid {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re)
    {c : ℝ} (hc : 1 ≤ c) (hle : (c • σ - ρ).PosSemidef) :
    Drel ρ σ ≤ (5 + 26 / 5 * Real.log c) * Drel ρ ((1 / 2 : ℂ) • (ρ + σ)) := by
  have htrC := trace_eq_of_re_eq_of_posDef hρ hσ htr
  obtain ⟨hF, hD⟩ := Drel_eq_integral_bkm hρ hσ htrC
  rw [hD, Drel_mid_eq_integral_bkm hρ hσ htrC]
  exact integral_path_le_log_mul (B := fun t => bkm (σ + t • (ρ - σ)) (ρ - σ)) hc hF
    (fun t ht => bkm_nonneg (posDef_path hρ hσ ht) _)
    (fun t ht u hu => one_sub_mul_bkm_path_le hρ hσ hc hle ht hu)
    (fun t u ht htu hu => mul_bkm_path_mono hρ hσ ht htu hu)

/-- **Logarithmic comparison with the Jensen–Shannon divergence.** For positive definite `ρ, σ` with
`re tr ρ = re tr σ` and `ρ ≤ c σ`, `1 ≤ c`: `D(ρ‖σ) ≤ (10 + 52/5 · log c) JS(ρ, σ)`. -/
theorem Drel_le_log_mul_qjs {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) (htr : ρ.trace.re = σ.trace.re) {c : ℝ}
    (hc : 1 ≤ c) (hle : (c • σ - ρ).PosSemidef) : Drel ρ σ ≤ (10 + 52 / 5 * Real.log c) * qjs ρ σ := by
  have h := Drel_le_log_mul_Drel_mid hρ hσ htr hc hle
  have h2 := Drel_nonneg_of_trace_re_eq hσ (posDef_half_smul_add hρ hσ) (by rw [re_trace_half_smul_add, htr]; ring)
  have hlog : 0 ≤ 5 + 26 / 5 * Real.log c := by
    have := Real.log_nonneg hc
    linarith
  have hq : qjs ρ σ = (Drel ρ ((1 / 2 : ℂ) • (ρ + σ)) + Drel σ ((1 / 2 : ℂ) • (ρ + σ))) / 2 := rfl
  rw [hq]
  linarith [mul_nonneg hlog h2]

end Rqc

end
