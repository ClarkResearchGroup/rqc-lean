import Designs.Strong.Additive.HigherMoments.RandomEdges.Arith
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountArith
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.Growth
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.Counts
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement

/-!
# Matched reduction with an additive `log n`: arithmetic: superseded part

The part of `Designs/Strong/Additive/HigherMoments/RandomEdges/Arith.lean` that the main line does not use.

## Main declarations

* `log_mlDel_le`
* `mlDel`
* `mlDel_le`
* `mlDel_pos`
* `mlDel_spec`
* `mlM_ge_one`
* `one_le_log_mlDel`
* `three_mlDel`
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The accuracy of the blocks -/

/-- The accuracy of the blocks: `36 (3 δ)^(1/2^(k/2)) = kTheta 136 θ k`. -/
def mlDel (θ : ℝ) (k : ℕ) : ℝ := (kTheta 136 θ k / 36) ^ 2 ^ midJ k / 3

theorem mlM_ge_one (k : ℕ) : 1 ≤ mlM k := by
  have := maK_ge_one k
  have h : 0 ≤ (2 : ℝ) ^ midJ k * (4 + maK k) := by positivity
  unfold mlM
  linarith

theorem mlDel_pos (hθ : 0 < θ) (k : ℕ) : 0 < mlDel θ k := by
  have := kTheta_pos (κ := 136) (by norm_num) hθ k
  unfold mlDel
  positivity

theorem three_mlDel (θ : ℝ) (k : ℕ) : 3 * mlDel θ k = (kTheta 136 θ k / 36) ^ 2 ^ midJ k := by
  unfold mlDel
  ring

theorem mlDel_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : mlDel θ k ≤ 1 / 12 := by
  have h0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have h1 := kTheta_le_self hθ hθ4 k
  have h2 : (kTheta 136 θ k / 36) ^ 2 ^ midJ k ≤ kTheta 136 θ k / 36 :=
    pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  unfold mlDel
  linarith

theorem mlDel_spec (hθ : 0 < θ) (k : ℕ) :
    36 * (3 * mlDel θ k) ^ ((1 / 2 : ℝ) ^ midJ k) = kTheta 136 θ k := by
  have h0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have h1 : 0 ≤ kTheta 136 θ k / 36 := by positivity
  have e : ((2 ^ midJ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ midJ k = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [three_mlDel, ← Real.rpow_natCast, ← Real.rpow_mul h1, e, Real.rpow_one]
  ring

theorem one_le_log_mlDel (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : 1 ≤ Real.log (1 / mlDel θ k) := by
  have h := ma_log_four_le (mlDel_pos hθ k) ((mlDel_le hθ hθ4 k).trans (by norm_num))
  linarith [ma_log_four.1]

theorem log_mlDel_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    Real.log (1 / mlDel θ k) ≤ mlM k * Real.log (1 / θ) := by
  have h0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have h1 := log_kTheta_le hθ hθ4 k
  have h2 := ma_log_136_le hθ hθ4
  have h3 := ma_log_four_le hθ hθ4
  have h4 : Real.log 36 ≤ Real.log 136 := Real.log_le_log (by norm_num) (by norm_num)
  have h5 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have e : Real.log (1 / mlDel θ k) = 2 ^ midJ k * (Real.log 36 + Real.log (1 / kTheta 136 θ k)) + Real.log 3 := by
    unfold mlDel
    rw [one_div, Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_div h0.ne' (by norm_num), one_div, Real.log_inv]
    push_cast
    ring
  have h6 : Real.log 36 + Real.log (1 / kTheta 136 θ k) ≤ (4 + maK k) * Real.log (1 / θ) := by
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 ^ midJ k)
  rw [e]
  unfold mlM
  linarith

end StrongKDesign

end
