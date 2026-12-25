import Misc.Designs.BlockEquilibration.RandomEdge.Main

/-!
# Theorem R: depth forms

Proves `TheoremRDepth` and `TheoremRQubit` (`Misc/Designs/BlockEquilibration/RandomEdgeStatement.lean`) from `theoremR`.

With `κ = p' c_G / 2 ∈ (0, 1]` and `Z = 1.72 A_q (q+1) n/((q−1) ε)`, the hypothesis `T ≥ (1/κ) log Z` gives
`(1−κ)^T ≤ e^{−κT} ≤ 1/Z`. Then `δ ≤ ε/(1.72 A_q)` and `(n−1)(1−κ)^T ≤ δ`, so both sides of `theoremR` are within `ε`
of `1`. For `q = 2`, `A_2 (q+1) 1.72 ≤ 17.2` after `2^{−n} ≤ 1/4`.

## Main results

* `theoremRDepth : TheoremRDepth`.
* `theoremRQubit : TheoremRQubit`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

theorem theoremRDepth : TheoremRDepth := by
  intro n q w cG ε hn hq hw hcG hε hε1 T hT σ τ hστ
  obtain ⟨hlo, hhi⟩ := theoremR n q w cG hn hq hw T σ τ hστ
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q + 1 := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA2 := two_le_constA hq n
  set A := constA n q with hAdef
  set κ := kappaR q cG with hκdef
  have hpp : 0 < pPrime q := by unfold pPrime; positivity
  have hκ0 : 0 < κ := by rw [hκdef, kappaR]; positivity
  have hκ1 : κ ≤ 1 := kappaR_le_one hq hw.2.2.1 (SLab.cut_le_one hw hn)
  have hcoef : 2 / (pPrime q * cG) = 1 / κ := by
    rw [hκdef, kappaR]; field_simp
  set K := 1.72 * A * (q + 1) * n / (q - 1) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKe : 1.72 * A * (q + 1) * n / ((q - 1) * ε) = K / ε := by
    rw [hK]; field_simp
  have hKge : ε ≤ K := by
    have h1 : (1 : ℝ) ≤ (q + 1) / (q - 1) := by
      rw [le_div_iff₀ hq1]; linarith
    have : K = 1.72 * A * n * ((q + 1) / (q - 1)) := by rw [hK]; ring
    rw [this]
    nlinarith [mul_pos (by linarith : (0:ℝ) < A) (by linarith : (0:ℝ) < n)]
  have hZ : 1 ≤ K / ε := by rw [le_div_iff₀ hε]; linarith
  have hlog : 0 ≤ Real.log (K / ε) := Real.log_nonneg hZ
  rw [hcoef, hKe] at hT
  have hκT : Real.log (K / ε) ≤ κ * T := by
    have := mul_le_mul_of_nonneg_left hT hκ0.le
    rwa [← mul_assoc, mul_one_div_cancel hκ0.ne', one_mul] at this
  have hr0 : 0 ≤ 1 - κ := by linarith
  have hrT : (1 - κ) ^ T ≤ ε / K := by
    calc (1 - κ) ^ T ≤ Real.exp (-κ) ^ T := by
          gcongr
          linarith [Real.add_one_le_exp (-κ)]
      _ = Real.exp (-(κ * T)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (K / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / K := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hrp : 0 ≤ (1 - κ) ^ T := pow_nonneg hr0 T
  set r := (1 - κ) ^ T with hr
  have hnm : (n : ℝ) - 1 ≤ n := by linarith
  have hδ : deltaR n q cG T = ((n : ℝ) - 1) * ((q + 1) / (q - 1)) * r := rfl
  have hδ0 : 0 ≤ deltaR n q cG T := by
    rw [hδ]
    have : 0 ≤ (q + 1) / (q - 1) := by positivity
    have : (0:ℝ) ≤ (n : ℝ) - 1 := by linarith
    positivity
  have hδle : 1.72 * A * deltaR n q cG T ≤ ε := by
    have h1 : 1.72 * A * deltaR n q cG T ≤ K * r := by
      rw [hδ, hK]
      have h2 : 0 ≤ 1.72 * A * ((q + 1) / (q - 1)) * r := by positivity
      have : 1.72 * A * (q + 1) * n / (q - 1) * r = 1.72 * A * ((q + 1) / (q - 1)) * r * n := by
        field_simp
      rw [this]
      nlinarith
    have h3 : K * r ≤ ε := by
      calc K * r ≤ K * (ε / K) := by gcongr
        _ = ε := by field_simp
    linarith
  have hδ1 : deltaR n q cG T ≤ 1 := by nlinarith
  have hs : (n - 1 : ℝ) * r ≤ deltaR n q cG T := by
    have h1 : (1 : ℝ) ≤ (q + 1) / (q - 1) := by
      rw [le_div_iff₀ hq1]; linarith
    have : (0:ℝ) ≤ ((n : ℝ) - 1) * r := by
      have : (0:ℝ) ≤ (n : ℝ) - 1 := by linarith
      positivity
    rw [hδ]
    nlinarith
  have hup := exp_sub_one_le hδ0 hδ1
  have hδε : deltaR n q cG T ≤ ε := by
    have := mul_nonneg hδ0 (by linarith : (0:ℝ) ≤ 1.72 * A - 1)
    linarith
  have hAup : A * (Real.exp (deltaR n q cG T) - 1) ≤ A * (1.72 * deltaR n q cG T) :=
    mul_le_mul_of_nonneg_left hup (by linarith)
  rw [abs_le]
  constructor
  · linarith
  · linarith

theorem theoremRQubit : TheoremRQubit := by
  intro n w cG ε hn hw hcG hε hε1 T hT σ τ hστ
  refine theoremRDepth n 2 w cG ε hn (by norm_num) hw hcG hε hε1 T ?_ σ τ hστ
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : pPrime 2 = 1 / 9 := by unfold pPrime; norm_num
  have hA : constA n 2 = 8 / 3 * (1 + (2⁻¹ : ℝ) ^ n) := by unfold constA; ring
  have h2n : (2⁻¹ : ℝ) ^ n ≤ 1 / 4 := by
    calc (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 4 := by norm_num
  have hcoef : 2 / (pPrime 2 * cG) = 18 / cG := by rw [hp]; field_simp; norm_num
  rw [hcoef, hA]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
    (by positivity)) hT
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (2⁻¹ : ℝ) ^ n := by positivity
  nlinarith [mul_pos hε (by linarith : (0:ℝ) < n)]

end BlockEquilibration
