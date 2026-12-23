import StrongKDesign.Cells.Ladder
import StrongKDesign.Graph.ExpanderSingleLogConst
import StrongKDesign.RandomEdge.Assembly
import StrongKDesign.RandomEdge.ExpanderStatement

/-!
# Arithmetic for the 2-design count of random edges

Facts about `reChat` and `reT2` (`StrongKDesign/RandomEdge/ExpanderStatement.lean`). No operators appear in this file.

* `reChat_pos`, `randTreeC_pos`: positivity.
* `le_of_reT2_le`: a block of `T ≥ reT2` gates meets both 2-design times.
* `reSeed_mem`: the seed accuracy `min (kEpsTwo 136 ε k) (sleEta … θ)` lies in `(0, 1]` under `SleLarge`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d E : ℕ} {h Δ θ ε : ℝ}

/-! ## Theorem RE: rates and counts -/

theorem randTreeC_pos (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 < randTreeC q k Δ := by
  have hP : 0 < randEdgeCpath q k Δ := by
    rw [randEdgeCpath_eq]
    exact pfCpath_pos (by omega) hΔ
  unfold randTreeC
  exact mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) hP

theorem reChat_pos (hh : 0 < h) (hn : 1 ≤ n) (hE : 0 < E) : 0 < reChat n E h := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  unfold reChat
  positivity

/-- A block of `T ≥ reT2` gates meets both strong 2-design times. -/
theorem le_of_reT2_le {η : ℝ} {T : ℕ} (hT : reT2 n q E h η ≤ T) :
    randMixedTime n q (reChat n E h) η ≤ T ∧ randSameTime n q (reChat n E h) η ≤ T := by
  have hT' : (reT2 n q E h η : ℝ) ≤ T := by exact_mod_cast hT
  unfold reT2 at hT'
  have hc : (max (randMixedTime n q (reChat n E h) η) (randSameTime n q (reChat n E h) η)) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans hT'
  exact ⟨(le_max_left _ _).trans hc, (le_max_right _ _).trans hc⟩

/-- The seed accuracy of Theorem RE lies in `(0, 1]`. -/
theorem reSeed_mem (hq : 2 ≤ q) (hk : 3 ≤ k) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : SleLarge n q k d Δ (kTheta 136 ε k)) :
    0 < min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k)) ∧
      min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k)) ≤ 1 := by
  have hK := kEpsTwo_mem (k := k) (κ := 136) le_rfl hε0 hε1
  have hn := (sleLarge_cells hq hL).2
  have hθ := kTheta_pos (κ := 136) (by norm_num) hε0 k
  have hS := sleEta_pos (n := n) (k := k) (d := d) hq (by omega) (by omega) hd hΔ hθ
  exact ⟨lt_min hK.1 hS, (min_le_left _ _).trans hK.2⟩

end StrongKDesign

end
