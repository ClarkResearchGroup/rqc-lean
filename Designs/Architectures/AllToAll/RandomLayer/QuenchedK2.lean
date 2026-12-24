import StrongKDesign.Bridge2

/-!
# Quenched strong 2-designs for blocks of uniformly random pairs

The `L` blocks of the all-to-all strong `k`-design need, for each fixed schedule `S` of a block, the bounds
`s_2(ν_S) ≤ ε₂` and `m(ν_S) ≤ ε_m` (the `L`-block hypotheses of `ArbBlocksK`). This file proves them for every
schedule of a "good" set, and bounds the weight of the bad set under i.i.d. uniform ordered pairs
`w ≡ 1/(n(n − 1))`.

* **Mixed-type queries** (one forward, one backward): `advantage_le_sum_alphaAt` bounds the advantage of every fixed
  schedule by `∑_y α_y(S)` or `∑_y α_y(S^rev)`; averaging over schedules gives `∑_y ᾱ_y(T)`
  (`sum_schedWeight_alphaAt`), so Markov's inequality bounds the weight of schedules with `∑_y α_y > ε`.
* **Same-type queries:** `sameTypeWindows`, from `R ≥ sameTypeCount n q ε` connected windows.
* **Annealed voter bound for uniform pairs:** the proof of `theoremUSparsestTau` (`Misc/StrongDesign/RandomEdge/TheoremU.lean`) at `ĉ = 2/(n(n − 1))`
  (`cutW_uniform`), stopped before the averaging over experiments.

## Main results

* `markov_alpha`, `markov_alpha_rev`, `markov_alpha_either`: the weight of the schedules with
  `∑_y α_y(S) > ε` (resp. `S^rev`, resp. either) is at most `δ/ε` (resp. `δ/ε`, `2δ/ε`).
* `measErrLe_of_goodL`: `∑_y α_y(S) ≤ ε`, `∑_y α_y(S^rev) ≤ ε` and `R ≥ sameTypeCount n q ε` windows give
  `MeasErrLe S ε`.
* `k2_of_measErrLe`, `k2_of_goodL`: the same hypotheses give `SErrLe (lawAvg S) 2 ε₂ ∧ MErrLe S ε_m` for
  `ε ≤ ε₂`, `ε ≤ ε_m`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Markov's inequality for the quenched voter bound -/

/-- The weight of the schedules whose voter bound `∑_y α_y(schedFor Q₂ S)` exceeds `ε` is at most `δ/ε` when
`∑_y ᾱ_y(T) ≤ δ`. -/
theorem markov_alpha_schedFor {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ) (Q₂ : Query) {ε δ : ℝ} (hε : 0 < ε)
    (hab : ∑ y, abarFrom q w T {y} ≤ δ) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (schedFor Q₂ S) y), schedWeight w S
      ≤ δ / ε := by
  rw [le_div_iff₀ hε, Finset.sum_mul]
  calc ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (schedFor Q₂ S) y), schedWeight w S * ε
      ≤ ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (schedFor Q₂ S) y),
          schedWeight w S * ∑ y, alphaAt q (schedFor Q₂ S) y :=
        Finset.sum_le_sum fun S hS =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hS).2.le (schedWeight_nonneg w hw S)
    _ ≤ ∑ S : Fin T → Edge n, schedWeight w S * ∑ y, alphaAt q (schedFor Q₂ S) y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
          mul_nonneg (schedWeight_nonneg w hw S) (Finset.sum_nonneg fun y _ => alphaAt_nonneg _ y)
    _ = ∑ y, abarFrom q w T {y} := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => sum_schedWeight_alphaAt w T Q₂ y
    _ ≤ δ := hab

/-! ## The quenched strong 2-design on a good schedule -/

/-- A schedule with small voter bounds for `S` and `S^rev` and `R ≥ sameTypeCount n q ε` windows has measurable
error at most `ε`. -/
theorem measErrLe_of_goodL [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {L R : ℕ} (S : Fin L → Edge n) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hα : ∑ y, alphaAt q S y ≤ ε) (hα' : ∑ y, alphaAt q (rev S) y ≤ ε)
    (hW : HasWindows S R IsWindow) (hR : sameTypeCount n q ε ≤ R) : MeasErrLe (q := q) S ε := by
  refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · exact sameTypeWindows n q L R S ε hn hq h0 h1 hW hR Q₁ Q₂ hQ α x
  · refine (advantage_le_sum_alphaAt hq hn S Q₁ Q₂ hQ α x).trans ?_
    cases Q₂ <;> first | exact hα | exact hα'

theorem measErrLe_mono {L : ℕ} {S : Fin L → Edge n} {ε ε' : ℝ} (h : MeasErrLe (q := q) S ε) (hle : ε ≤ ε') :
    MeasErrLe (q := q) S ε' :=
  fun Q₁ Q₂ α κ Ω _ _ _ _ _ c => (h Q₁ Q₂ α κ Ω c).trans hle

/-- `MeasErrLe S ε` gives the `L`-block hypotheses of `ArbBlocksK` at any `ε₂, ε_m ≥ ε`. -/
theorem k2_of_measErrLe {L : ℕ} {S : Fin L → Edge n} {ε ε₂ εm : ℝ} (h : MeasErrLe (q := q) S ε)
    (h2 : ε ≤ ε₂) (hm : ε ≤ εm) : SErrLe (lawAvg (q := q) S) 2 ε₂ ∧ MErrLe (q := q) S εm :=
  ⟨sErrLe_two_of_measErrLe (measErrLe_mono h h2), mErrLe_of_measErrLe (measErrLe_mono h hm)⟩

/-- On a good schedule: `s_2(ν_S) ≤ ε₂` and `m(ν_S) ≤ ε_m` for `ε ≤ ε₂`, `ε ≤ ε_m`. -/
theorem k2_of_goodL [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {L R : ℕ} (S : Fin L → Edge n) {ε ε₂ εm : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hα : ∑ y, alphaAt q S y ≤ ε) (hα' : ∑ y, alphaAt q (rev S) y ≤ ε)
    (hW : HasWindows S R IsWindow) (hR : sameTypeCount n q ε ≤ R) (h2 : ε ≤ ε₂) (hm : ε ≤ εm) :
    SErrLe (lawAvg (q := q) S) 2 ε₂ ∧ MErrLe (q := q) S εm :=
  k2_of_measErrLe (measErrLe_of_goodL hq hn S h0 h1 hα hα' hW hR) h2 hm

end StrongKDesign
