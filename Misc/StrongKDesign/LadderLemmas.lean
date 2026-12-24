import StrongKDesign.LadderLemmas
import Misc.StrongKDesign.Interval
import StrongKDesign.Hyp
import StrongKDesign.LadderStatement
import StrongKDesign.MiddleConst
import Misc.StrongKDesign.LadderStatement

/-!
# The accuracy ladder in closed form, and segments as gate lists: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/LadderLemmas.lean`; what the main line still uses is there.

## Main declarations

* `seg_eq_iff`, `ofFn_seg_cat`: segments are equal iff their gate lists are; the gate list of `s.cat t` is the
  concatenation. `mErrLe_mono`: monotonicity of `MErrLe` in the error.
* `kEpsL_mem`: `ε_L ∈ (0, 1]`; `kTheta_pos`: `0 < kTheta κ ε k`.
* `kEpsL_136`: at `κ = 136` and `η = etaMid L D q k` (`StrongKDesign/MiddleConstStatement.lean`) the block accuracy
  `min(ε_2, etaMid θ)` is `etaMid θ`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Segments as gate lists -/

section Segments

variable {n q : ℕ}

theorem seg_eq_iff {s t : Seg n} : s = t ↔ List.ofFn s.2 = List.ofFn t.2 := by
  obtain ⟨a, S⟩ := s
  obtain ⟨b, T⟩ := t
  exact List.ofFn_inj'.symm

theorem ofFn_seg_cat (s t : Seg n) : List.ofFn (s.cat t).2 = List.ofFn s.2 ++ List.ofFn t.2 :=
  List.ofFn_fin_append _ _

end Segments

/-! ## The accuracy ladder -/

/-- `ε_L ∈ (0, 1]`. -/
theorem kEpsL_mem {κ ε : ℝ} {k : ℕ} {η : ℝ → ℝ} (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η (kTheta κ ε k)) : 0 < kEpsL κ ε k η ∧ kEpsL κ ε k η ≤ 1 := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  refine ⟨lt_min ?_ hη, (min_le_left _ _).trans ?_⟩ <;> rw [kEpsTwo_eq hκ0]
  · exact ladder_pos (by linarith) hε0 _
  · exact ladder_le_one (by linarith) hε0.le hε1 _

/-- At `κ = 136` the accuracy of the strong 2-design blocks is `etaMid θ`: with `δ = (ε/136)^(2^(k−3)) ≤ 1/136`,
`θ = 68 δ` and `ε_2 = 136 δ²`, the inequality `etaMid θ ≤ ε_2` reads `136³ δ² ≤ 1024 · 4^k k³ L^D log q`. -/
theorem kEpsL_136 {L D q k : ℕ} {ε : ℝ} (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : kEpsL 136 ε k (etaMid L D q k) = etaMid L D q k (kTheta 136 ε k) := by
  unfold kEpsL
  refine min_eq_right ?_
  set δ : ℝ := (ε / 136) ^ 2 ^ (k - 3) with hδ
  have hx0 : 0 < ε / 136 := by positivity
  have hx1 : ε / 136 ≤ 1 / 136 := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 136 := by
    calc δ ≤ ε / 136 := pow_le_of_le_one hx0.le (by linarith) (by positivity)
      _ ≤ 1 / 136 := hx1
  have htwo : kEpsTwo 136 ε k = 136 * δ ^ 2 := by
    unfold kEpsTwo
    rw [hδ, ← pow_mul]
    congr 2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega, pow_succ]
  have hth : kTheta 136 ε k = 68 * δ := by
    unfold kTheta
    rw [hδ]
    ring
  rw [htwo, hth]
  unfold etaMid
  have hlog : (0.69 : ℝ) < Real.log q := by
    have h2 : Real.log 2 ≤ Real.log q :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have := Real.log_two_gt_d9
    linarith
  have hk3 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg ((k : ℝ) - 3), sq_nonneg (k : ℝ)]
  have h4k : (64 : ℝ) ≤ 4 ^ k := by
    calc (64 : ℝ) = 4 ^ 3 := by norm_num
      _ ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hLD : (2 : ℝ) ≤ (L : ℝ) ^ D := by
    have h1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (L : ℝ) ^ 1 := by gcongr
      _ ≤ (L : ℝ) ^ D := pow_le_pow_right₀ (by linarith) hD
  set X : ℝ := 64 * 4 ^ k * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q with hX
  have hXlow : (64 * 64 * 27 * 2 * 0.69 : ℝ) ≤ X := by
    rw [hX]
    have := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h4k (by norm_num : (0 : ℝ) ≤ 64)) hk3
      (by norm_num) (by positivity)) hLD (by norm_num) (by positivity)) hlog.le (by norm_num) (by positivity)
    linarith
  have hXpos : 0 < X := by linarith
  rw [div_le_iff₀ hXpos]
  have hδsq : δ ^ 2 ≤ 1 / 136 ^ 2 := by
    calc δ ^ 2 ≤ (1 / 136) ^ 2 := by gcongr
      _ = 1 / 136 ^ 2 := by ring
  have : (68 * δ) ^ 4 = 68 ^ 4 * δ ^ 2 * δ ^ 2 := by ring
  rw [this]
  have h1 : 68 ^ 4 * δ ^ 2 ≤ 136 * X := by nlinarith
  have hδ2 : 0 ≤ δ ^ 2 := by positivity
  nlinarith

end StrongKDesign

end
