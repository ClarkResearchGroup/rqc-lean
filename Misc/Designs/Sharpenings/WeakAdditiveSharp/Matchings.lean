import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Misc.Designs.Sharpenings.MatchingsHoles.SameDirection
import Misc.Designs.Sharpenings.MatchingsRelative.Proof
import Misc.Designs.Sharpenings.WeakAdditiveSharp.MatchingsDepth
import Misc.Designs.Sharpenings.WeakAdditiveSharp.MatchingsReturn
import Misc.Designs.Sharpenings.WeakAdditiveSharp.Statement

/-!
# Random perfect matchings, `k = 2`, weak additive error, at the sharp depth

## Main results

* `wordErrLe_two_of_advantage`: for one word of two queries, the bound on the advantage of the two-query experiments is a
  bound on the error of all adaptive experiments.
* `labelKernel_matchingSchedule_self_le`: the return probability of the label chain, at the sharp depth for relative error.
* `matchingAdvantage_fwd_le`: two queries to `U`.
* **`weakDesignMatchingsSharp`**.

## Proof

The label chain of `T` random matchings is reversible, so its total variation distance to the limit is at most `δ` as soon
as the return probability after `2 T` layers is at most `1 + δ²` times its limit (`sum_pos_sector_sub_labelKernel_le`).
This is the relative error of the chain, which is small after `(1 + o(1)) log n / log ((q² + 1)/2)` layers
(`abs_matchAvg_schedKernel_sub_le`). Half of this depth is the claim.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

/-! ## From advantages to weak designs -/

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- **One word of two queries**: `k2wMeasErrLe_randLaw` for fixed query types. -/
theorem wordErrLe_two_of_advantage {X : RandomSchedule n} {ε : ℝ} (w : Word 2)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), X.advantage (w 0) (w 1) x ≤ ε) :
    WordErrLe (randLaw q X) w ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 : tv (fun o => randLaw q X fun U => combProb (w 0) (w 1) (toComb c) U o)
      (fun o => haarLaw (n := n) (q := q) fun U => combProb (w 0) (w 1) (toComb c) U o) ≤ ε := by
    unfold tv
    refine half_sum_abs_le _ ε fun B => ?_
    have e1 : ∑ o ∈ B, randLaw q X (fun U => combProb (w 0) (w 1) (toComb c) U o) =
        randLaw q X (fun U => accept (w 0) (w 1) (dilExp (toComb c) B) U) := by
      change ∑ o ∈ B, ∑ ω, X.prob ω * ∫ g, combProb (w 0) (w 1) (toComb c) (circuit (X.sched ω).get g) o
          ∂gateMeasure q (X.sched ω).length =
        ∑ ω, X.prob ω * ∫ g, accept (w 0) (w 1) (dilExp (toComb c) B) (circuit (X.sched ω).get g)
          ∂gateMeasure q (X.sched ω).length
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum, sum_integral_combProb_circuit]
    have e2 : ∑ o ∈ B, haarLaw (n := n) (q := q) (fun U => combProb (w 0) (w 1) (toComb c) U o) =
        haarLaw (n := n) (q := q) (fun U => accept (w 0) (w 1) (dilExp (toComb c) B) U) :=
      sum_integral_combProb_haar (w 0) (w 1) (toComb c) B
    have h2 : |∑ o ∈ B, randLaw q X (fun U => combProb (w 0) (w 1) (toComb c) U o) -
        ∑ o ∈ B, haarLaw (n := n) (q := q) (fun U => combProb (w 0) (w 1) (toComb c) U o)| ≤ ε := by
      rw [e1, e2]
      exact h _ (dilExp (toComb c) B)
    rw [Finset.sum_sub_distrib]
    exact h2
  simp_rw [combProb_toComb] at h1
  exact h1

end StrongKDesign

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n q : ℕ}

/-! ## The label chain -/

/-- **The return probability** of the label chain of `T` random matchings is at most `1 + ε` times its limit, at the depth of
`RelativeDesignMatchingsSharp`. -/
theorem labelKernel_matchingSchedule_self_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {T : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (h1 : 40000 * (q : ℝ) ^ 2 * Real.log (n / ε) ≤ n)
    (h2 : Real.log (n / ε) / Real.log (((q : ℝ) ^ 2 + 1) / 2) +
      36 * Real.log (8000 * (q : ℝ) ^ 2 * Real.log (n / ε)) +
      2000 * (q : ℝ) ^ 2 * Real.log (n / ε) ^ 2 / n ≤ T) (σ : Config n) :
    labelKernel q (matchingSchedule n T) σ σ ≤ (1 + ε) * sectorWeight (q : ℝ) σ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hw : 0 < sectorWeight (q : ℝ) σ := sectorWeight_pos (by linarith only [hq']) σ
  -- the kernel of the reversed gate lists has the same mean
  have e : labelKernel q (matchingSchedule n T) σ σ =
      matchAvg n T fun S => schedKernel (q : ℝ) (gateList S) σ σ := by
    have h3 : labelKernel q (matchingSchedule n T) σ σ =
        matchAvg n T fun S => schedKernel (q : ℝ) (S.map toGate) σ σ := rfl
    have h4 := matchAvg_reverse (n := n) (T := T) fun S => schedKernel (q : ℝ) (S.map toGate) σ σ
    refine h3.trans (h4.symm.trans (congrArg (matchAvg n T) (funext fun S => ?_)))
    simp only [gateList, List.map_reverse]
  obtain ⟨t, r₀, R, ht, hr, hm, hT, hB⟩ := exists_layerErr_le hq' hn2 hε hε1 h1 h2
  have h5 := (abs_matchAvg_schedKernel_sub_le hq' hn hn2 R ht hr hm σ σ rfl).trans
    (mul_le_mul_of_nonneg_right hB hw.le)
  rw [← hT, ← e] at h5
  linarith only [(abs_le.1 h5).2]

/-- **Two queries to `U`.** If the return probability after `2 T` random matchings is at most `1 + δ²` times its limit,
then `T` of them have advantage at most `δ`. -/
theorem matchingAdvantage_fwd_le [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ}
    (hδ : 0 < δ)
    (h : ∀ σ : Config n, labelKernel q (matchingSchedule n (T + T)) σ σ ≤ (1 + δ ^ 2) * sectorWeight (q : ℝ) σ)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (matchingSchedule n T).advantage Query.fwd Query.fwd x ≤ δ := by
  classical
  have e1 : labelKernel q (matchingSchedule n T).rev = labelKernel q (matchingSchedule n T) := by
    rw [labelKernel_matchingSchedule_rev hq T, labelKernel_matchingSchedule T]
  have e2 : labelKernel q ((matchingSchedule n T).append (matchingSchedule n T).rev) =
      labelKernel q (matchingSchedule n (T + T)) := by
    rw [labelKernel_append, e1, labelKernel_matchingSchedule T, labelKernel_matchingSchedule (T + T)]
    exact (pow_add _ T T).symm
  have h1 : ∀ σ : Config n,
      ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (matchingSchedule n T) σ τ) 0 ≤ δ := fun σ => by
    refine sum_pos_sector_sub_labelKernel_le hq (matchingSchedule n T) hδ σ ?_
    rw [e2]
    exact h σ
  have h2 : ∀ σ : Config n,
      ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (matchingSchedule n T).rev σ τ) 0 ≤ δ := fun σ => by
    rw [e1]
    exact h1 σ
  have h3 := advantage_same_le_labelKernel hq hn2 (matchingSchedule n T) Query.fwd Query.fwd rfl x h1 h2
  refine h3.trans (le_of_eq ?_)
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact mul_eq_zero_of_right _ (ite_eq_left (everyTouched_matchSched hn hT σ))

/-! ## The theorem -/

/-- **Random perfect matchings, weak additive error**: `(1 + o(1)) log n / (2 log ((q² + 1)/2))` layers. -/
theorem weakDesignMatchingsSharp : WeakDesignMatchingsSharp := by
  intro q η ε hq hη hε
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε :=
    ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n₀, hn₀⟩ := exists_relativeDepth_le hq hη (pow_pos hδ0 2) (pow_le_one₀ hδ0.le hδ1)
  refine ⟨n₀, fun n T hn heven hT => ?_⟩
  obtain ⟨hn2, h1, h2⟩ := hn₀ n hn
  have hL : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := Real.log_pos (by nlinarith only [hq'])
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  -- twice the number of layers
  have h3 : Real.log (n : ℝ) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) =
      Real.log (n : ℝ) / Real.log (((q : ℝ) ^ 2 + 1) / 2) / 2 := by
    rw [div_div, mul_comm (Real.log (((q : ℝ) ^ 2 + 1) / 2)) 2]
  have h3' : (1 + η) * (Real.log (n : ℝ) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) =
      (1 + η) * (Real.log (n : ℝ) / Real.log (((q : ℝ) ^ 2 + 1) / 2)) / 2 := by
    rw [h3, ← mul_div_assoc]
  have h4 : 0 < Real.log (n : ℝ) / Real.log (((q : ℝ) ^ 2 + 1) / 2) := div_pos hlog hL
  rw [h3'] at hT
  have hT1 : 1 ≤ T := by
    have h5 : (0 : ℝ) < T := lt_of_lt_of_le (half_pos (mul_pos (by linarith only [hη]) h4)) hT
    exact Nat.cast_pos.1 h5
  have hT2 : (1 + η) * (Real.log (n : ℝ) / Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ ((T + T : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    linarith only [hT]
  have h6 : ∀ σ : Config n,
      labelKernel q (matchingSchedule n (T + T)) σ σ ≤ (1 + δ ^ 2) * sectorWeight (q : ℝ) σ := fun σ =>
    labelKernel_matchingSchedule_self_le hq heven hn2 (pow_pos hδ0 2) (pow_le_one₀ hδ0.le hδ1) h1 (h2.trans hT2) σ
  refine (ApproxDesign.isWeakDesign_scheduleLaw_iff (matchingSchedule n T) 2 ε).2 ?_
  exact wordErrLe_two_of_advantage (fun _ : Fin 2 => Query.fwd) fun α _ _ x =>
    (matchingAdvantage_fwd_le hq heven hn2 hT1 hδ0 h6 x).trans hδε

end StrongDesign

end
