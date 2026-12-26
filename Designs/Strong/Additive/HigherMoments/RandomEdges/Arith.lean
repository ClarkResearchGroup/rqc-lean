import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountArith
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.Growth
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap

/-!
# The number of gates for the spectral gap

`E` is the number of edges, `c` the edge connectivity and `mlGap Δ E c` (`Law/HsGap.lean`) a lower bound on the spectral
gap of one random gate.

## Main results

* `ml_gap_steps`, `ml_gap_steps_le`: the number of gates after which `(1 − mlGap)^s ≤ δ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The spectral gap -/

/-- Gates after which `(1 − mlGap)^s ≤ δ`. -/
def mlS (Δ : ℝ) (E c : ℕ) (δ : ℝ) : ℕ := ⌈Real.log (1 / δ) / mlGap Δ E c⌉₊

theorem ml_gap_steps {E c : ℕ} {δ : ℝ} (hg0 : 0 < mlGap Δ E c) (hg1 : mlGap Δ E c ≤ 1) (hδ : 0 < δ) :
    (1 - mlGap Δ E c) ^ mlS Δ E c δ ≤ δ := by
  have h1 : Real.log (1 / δ) / mlGap Δ E c ≤ mlS Δ E c δ := Nat.le_ceil _
  rw [div_le_iff₀ hg0, one_div, Real.log_inv] at h1
  calc (1 - mlGap Δ E c) ^ mlS Δ E c δ ≤ Real.exp (-mlGap Δ E c) ^ mlS Δ E c δ :=
        pow_le_pow_left₀ (sub_nonneg.2 hg1) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (mlS Δ E c δ * -mlGap Δ E c) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 (by linarith)
    _ = δ := Real.exp_log hδ

theorem ml_gap_steps_le (hΔ : 0 < Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E) {δ x : ℝ} (hx : 0 ≤ x)
    (hδx : Real.log (1 / δ) ≤ x) : (mlS Δ E c δ : ℝ) ≤ 4 / Δ ^ 2 * ((E : ℝ) / c * x) + 1 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hE0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hs := rcSigma_pos c
  refine ma_ceil_le ?_ (by positivity)
  have e : Real.log (1 / δ) / mlGap Δ E c = 2 / Δ ^ 2 * ((E : ℝ) / rcSigma c) * Real.log (1 / δ) := by
    unfold mlGap
    field_simp
  rw [e]
  have h1 := ma_div_rcSigma_le (E := E) hc1
  calc 2 / Δ ^ 2 * ((E : ℝ) / rcSigma c) * Real.log (1 / δ) ≤ 2 / Δ ^ 2 * ((E : ℝ) / rcSigma c) * x := by gcongr
    _ ≤ 2 / Δ ^ 2 * (2 * ((E : ℝ) / c)) * x := by gcongr
    _ = _ := by ring

end StrongKDesign

end
