import StrongKDesign.LargeQAdaptive
import Misc.Designs.StrongKDesign.LargeQArith

/-!
# Strong `k`-designs at large local dimension: TEX Theorem 11

Notes: TEX Theorem 11 and plan `Notes/plans/ANALYSIS.md` §4(c)1 and E10. Statements in
`Misc/Designs/StrongKDesign/LargeQStatement.lean`; TEX Imported result 5 is the hypothesis `LargeQSandwich n q`.

## Main results

* `sErrLe_of_sandwich`: given `LargeQSandwich n q`, `n ≥ 3`, `2 ≤ q`, `k ≤ q`, `K` windows and
  `δ = (n − 2) th_k^K < 1`, the forward/transpose and all-backward strong `k`-errors of `ν_S` are at most `δ`
  (half norm). For `1 ≤ r ≤ k` the sandwich at `t = r` holds with `(n − 2) th_r^K ≤ δ` (`thK_mono`), and the
  adaptive step (`wordErrLe_of_choi_lower`) turns its lower half into the error bound; words of length `0` have
  error `0`.
* `largeQTradeoff : LargeQTradeoff` (plan E10): `K ≥ log(n/ε)/log(1/th_k)` gives `th_k^K ≤ ε/n`, so `δ < ε`.
* `largeQTheorem : LargeQTheorem` (TEX Theorem 11): `q ≥ 8k(k − 1)` gives `th_k ≤ 1/2` (`thK_le_half`), so
  `K ≥ log₂(4n/ε) ≥ log(4n/ε)/log(1/th_k)` and the trade-off at `ε/4` applies.

The bound `δ` (half norm) is stronger than TEX's `2δ/(1 − δ)` (full norm, i.e. `δ/(1 − δ)` in the half norm): the
lower half of the sandwich alone gives `p_S(o) ≥ (1 − δ) p_H(o)`, and `TV = ∑_o (p_H(o) − p_S(o))⁺ ≤ δ`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

theorem wordErrLe_mono {μ : Avg n q} {r : ℕ} {w : Word r} {ε ε' : ℝ} (h : WordErrLe μ w ε) (hε : ε ≤ ε') :
    WordErrLe μ w ε' := fun α κ Ω _ _ _ _ _ c => (h α κ Ω c).trans hε

theorem sErrLeFT_mono {μ : Avg n q} {k : ℕ} {ε ε' : ℝ} (h : SErrLeFT μ k ε) (hε : ε ≤ ε') : SErrLeFT μ k ε' :=
  fun r hr w hw => wordErrLe_mono (h r hr w hw) hε

theorem sErrLeBwd_mono {μ : Avg n q} {k : ℕ} {ε ε' : ℝ} (h : SErrLeBwd μ k ε) (hε : ε ≤ ε') :
    SErrLeBwd μ k ε' :=
  fun r hr w hw => wordErrLe_mono (h r hr w hw) hε

/-- Words of length `0` have error `0`. -/
theorem wordErrLe_zero {L : ℕ} (S : Fin L → Edge n) (w : Word 0) {ε : ℝ} (hε : 0 ≤ ε) :
    WordErrLe (lawAvg (q := q) S) w ε := by
  intro α κ Ω _ _ _ _ _ c
  simp [wordErr, kProb, kOutput, lawAvg, haarLaw, tv_self, hε]

/-- Imported result 5 and the adaptive step: `δ = (n − 2) th_k^K < 1` bounds the forward/transpose and the
all-backward strong `k`-errors by `δ` (half norm). -/
theorem sErrLe_of_sandwich (hyp : LargeQSandwich n q) (hn : 3 ≤ n) (hq : 2 ≤ q) {k : ℕ} (hkq : k ≤ q) {L K : ℕ}
    (S : Fin L → Edge n) (hW : HasWindows S K IsWindow) (hδ : ((n : ℝ) - 2) * thK q k ^ K < 1) :
    SErrLeFT (lawAvg (q := q) S) k (((n : ℝ) - 2) * thK q k ^ K) ∧
      SErrLeBwd (lawAvg (q := q) S) k (((n : ℝ) - 2) * thK q k ^ K) := by
  have hn2 : (0 : ℝ) ≤ n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : ∀ (fw : Bool) (r : ℕ), r ≤ k → ∀ w : Word r, (∀ j, (w j).forward = fw) →
      WordErrLe (lawAvg (q := q) S) w (((n : ℝ) - 2) * thK q k ^ K) := by
    intro fw r hr w hw
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact wordErrLe_zero S w (mul_nonneg hn2 (pow_nonneg (thK_nonneg (by omega)) K))
    · have hle : ((n : ℝ) - 2) * thK q r ^ K ≤ ((n : ℝ) - 2) * thK q k ^ K :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (thK_nonneg (by omega)) (thK_mono hr (by omega)) K) hn2
      have hs := hyp hn hq r hr0 (hr.trans hkq) L K S hW (lt_of_le_of_lt hle hδ)
      exact wordErrLe_mono (wordErrLe_of_choi_lower S fw w hw
        (mul_nonneg hn2 (pow_nonneg (thK_nonneg (by omega)) K)) hs.1) hle
  exact ⟨fun r hr w hw => key true r hr w hw, fun r hr w hw => key false r hr w hw⟩

/-- Plan E10: any `2 ≤ k ≤ q` with `th_k < 1`, and `K ≥ log(n/ε)/log(1/th_k)` windows, give error `≤ ε`. -/
theorem largeQTradeoff : LargeQTradeoff := by
  intro n q k L K S ε hyp hn hk hkq hth hε hε1 hW hK
  have hth0 : 0 < thK q k := thK_pos hk hkq
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (1 / thK q k) := Real.log_pos (by rw [lt_div_iff₀ hth0]; linarith)
  have hK' : Real.log (n / ε) ≤ K * Real.log (1 / thK q k) := (div_le_iff₀ hl).1 hK
  have hpow : thK q k ^ K ≤ ε / n := by
    rw [← Real.log_le_log_iff (pow_pos hth0 K) (by positivity), Real.log_pow, Real.log_div hε.ne' (by positivity),
      ← neg_le_neg_iff]
    rw [one_div, Real.log_inv, Real.log_div (by positivity) hε.ne'] at hK'
    linarith
  have hδ : ((n : ℝ) - 2) * thK q k ^ K ≤ ε * ((n - 2) / n) := by
    calc ((n : ℝ) - 2) * thK q k ^ K ≤ (n - 2) * (ε / n) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = ε * ((n - 2) / n) := by ring
  have hfrac : ((n : ℝ) - 2) / n < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hlt : ε * (((n : ℝ) - 2) / n) < ε := by nlinarith
  obtain ⟨h1, h2⟩ := sErrLe_of_sandwich hyp hn (by omega) hkq S hW (by linarith)
  exact ⟨sErrLeFT_mono h1 (by linarith), sErrLeBwd_mono h2 (by linarith)⟩

/-- TEX Theorem 11 (half norm): `q ≥ 8k(k − 1)` and `K ≥ log₂(4n/ε)` windows give forward/transpose and all-backward
strong `k`-error at most `ε/4`. -/
theorem largeQTheorem : LargeQTheorem := by
  intro n q k L K S ε hyp hn hk hq hε hε1 hW hK
  have hkq : k ≤ q := le_trans (by nlinarith [Nat.sub_add_cancel (show 1 ≤ k by omega)]) hq
  have hth : thK q k ≤ 1 / 2 := thK_le_half hk hq
  have hth0 : 0 < thK q k := thK_pos hk hkq
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine largeQTradeoff n q k L K S (ε / 4) hyp hn hk hkq (by linarith) (by positivity) (by linarith) hW ?_
  have hl2 : Real.log 2 ≤ Real.log (1 / thK q k) :=
    Real.log_le_log (by norm_num) (by rw [le_one_div (by norm_num) hth0]; linarith)
  have hlog : 0 ≤ Real.log (n / (ε / 4)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  calc Real.log (n / (ε / 4)) / Real.log (1 / thK q k) ≤ Real.log (n / (ε / 4)) / Real.log 2 :=
        div_le_div_of_nonneg_left hlog (Real.log_pos (by norm_num)) hl2
    _ = Real.logb 2 (4 * n / ε) := by rw [Real.logb]; congr 2; field_simp
    _ ≤ K := hK

end StrongKDesign
