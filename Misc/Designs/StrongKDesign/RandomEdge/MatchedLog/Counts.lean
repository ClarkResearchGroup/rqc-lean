import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountArith
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountUpperArith
import Designs.Graphs.GraphPacking
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountDefs
import Designs.Model.MinCutDefsStatement
import Designs.Constants.PairDefect
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Cells.Ladder
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement

/-!
# Arithmetic of the matched reduction for random edges: superseded part

The part of `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountArith.lean` that the main line does not use.

## Main declarations

* `kTheta_le_self`
* `le_log_kTheta`
* `log_kTheta_le`
* `log_maEps1_le`
* `maEps1`
* `maEps1_level`
* `maEps1_lt_one`
* `maEps1_pos`
* `maK_ge_one`
* `maTL`
* `maTL_le`
* `ma_log_ladder`
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The accuracies of the ladder -/

/-- `log (1/(136 (θ/136)^m / b)) ≤ 5 m log (1/θ)` for `b ≤ 136`. -/
theorem ma_log_ladder (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (m : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 136) :
    Real.log (1 / (136 * (θ / 136) ^ m / b)) ≤ 5 * m * Real.log (1 / θ) := by
  have h1 := ma_log_136_le hθ hθ4
  have hb2 := Real.log_le_log hb hb'
  have hinv : Real.log θ = -Real.log (1 / θ) := by rw [one_div, Real.log_inv, neg_neg]
  have e : Real.log (1 / (136 * (θ / 136) ^ m / b)) =
      m * (Real.log (1 / θ) + Real.log 136) - Real.log 136 + Real.log b := by
    rw [one_div, Real.log_inv, Real.log_div (by positivity) hb.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_div hθ.ne' (by norm_num), hinv]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)
  linarith

theorem maK_ge_one (k : ℕ) : 1 ≤ maK k := by
  have : (1 : ℝ) ≤ 2 ^ (k - 3) := one_le_pow₀ (by norm_num)
  unfold maK
  linarith

theorem log_kTheta_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    Real.log (1 / kTheta 136 θ k) ≤ maK k * Real.log (1 / θ) := by
  have h := ma_log_ladder hθ hθ4 (2 ^ (k - 3)) (b := 2) (by norm_num) (by norm_num)
  unfold kTheta maK
  push_cast at h
  exact h

theorem kTheta_le_self (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : kTheta 136 θ k ≤ θ := by
  have h : (θ / 136) ^ 2 ^ (k - 3) ≤ θ / 136 :=
    pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  unfold kTheta
  linarith

theorem le_log_kTheta (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    Real.log (1 / θ) ≤ Real.log (1 / kTheta 136 θ k) :=
  Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le (kTheta_pos (by norm_num) hθ k) (kTheta_le_self hθ hθ4 k))

/-- The accuracy of the parallel errors behind one strong 2-design block: `ε₂²/136`, `ε₂ = kEpsTwo 136 θ k`. -/
def maEps1 (θ : ℝ) (k : ℕ) : ℝ := kEpsTwo 136 θ k ^ 2 / 136

theorem maEps1_pos (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : 0 < maEps1 θ k := by
  have := (kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)).1
  unfold maEps1
  positivity

theorem maEps1_lt_one (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : maEps1 θ k < 1 := by
  obtain ⟨h0, h1⟩ := kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)
  unfold maEps1
  nlinarith

/-- One level of the sandwich recursion with `δ = η = maEps1` ends at `kEpsTwo`. -/
theorem maEps1_level (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    maEps1 θ k + 2 * maEps1 θ k + 4 * √(2 * maEps1 θ k) ≤ kEpsTwo 136 θ k := by
  obtain ⟨h0, h1⟩ := kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)
  have hs : √(2 * maEps1 θ k) ≤ kEpsTwo 136 θ k / 8 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    unfold maEps1
    nlinarith [sq_nonneg (kEpsTwo 136 θ k)]
  have h2 : maEps1 θ k ≤ kEpsTwo 136 θ k / 136 := by
    unfold maEps1
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    nlinarith
  linarith

theorem log_maEps1_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hk : 3 ≤ k) :
    Real.log (1 / maEps1 θ k) ≤ 5 * 2 ^ (k - 1) * Real.log (1 / θ) := by
  have h := ma_log_ladder hθ hθ4 (2 ^ (k - 1)) (b := 1) (by norm_num) (by norm_num)
  have e : maEps1 θ k = 136 * (θ / 136) ^ 2 ^ (k - 1) / 1 := by
    unfold maEps1 kEpsTwo
    rw [show k - 1 = k - 2 + 1 by omega, pow_succ 2 (k - 2), pow_mul]
    ring
  rw [e]
  push_cast at h
  exact h

/-! ## The total count -/

/-- Gates of an `L` block of the ladder: two parallel times at accuracy `maEps1`. -/
def maTL (k T₂ : ℕ) (θ : ℝ) : ℕ := 2 * (maReps θ (maEps1 θ k) * T₂)

theorem maTL_le (hk : 3 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (T₂ : ℕ) :
    (maTL k T₂ θ : ℝ) ≤ 11 * 2 ^ k * T₂ := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h := maReps_le hθ hθ4 (by positivity) (log_maEps1_le hθ hθ4 hk)
  have e : 2 * (5 * 2 ^ (k - 1) * Real.log (1 / θ)) / Real.log (1 / θ) = (10 : ℝ) * 2 ^ (k - 1) := by
    field_simp
    norm_num
  have e2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h1 : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  have h2 : (maReps θ (maEps1 θ k) : ℝ) ≤ 11 * 2 ^ (k - 1) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) T₂)
  unfold maTL
  rw [e2]
  push_cast
  linarith

end StrongKDesign

end
