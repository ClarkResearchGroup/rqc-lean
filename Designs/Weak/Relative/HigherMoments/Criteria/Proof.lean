import Designs.Graphs.ReverseSweeps
import Designs.Graphs.Staircase
import Designs.Model.ChoiAdaptive
import Designs.Model.RandomEdgeErrors
import Designs.Model.TwoQueries.WindowLists
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Weak.Relative.HigherMoments.Criteria.Statement
import Designs.Weak.Relative.HigherMoments.Merging.Choi
import Designs.Weak.Relative.HigherMoments.Merging.Count
import Designs.Weak.Relative.HigherMoments.Steps.Corollaries
import Designs.Weak.Relative.HigherMoments.Steps.Proof
import Results.Weak.Relative.HigherMoments
import RqcLean.Channel.HSToRelativeError

/-!
# Weak relative-error `k`-designs on every architecture: proof

This file assembles the proofs of `RelKDesign` and `IntervalProj.WeakRelSweep`
(`Results/Weak/Relative/HigherMoments.lean`) and of `RelKDesignAdaptive`
(`Designs/Weak/Relative/HigherMoments/Criteria/Statement.lean`).

## Main results

* `relKDesign`: every schedule with `K ≥ 2 · 10⁶ log(q) relCount k n ε` disjoint windows is a weak `k`-design
  with relative error `ε`, where `relCount k n ε = k min(L, n) + L log n + log (1 / ε)` and `L = log (2 k)`. There is no
  condition on the geometry, the degree or the order of the gates.
* `relKDesignAdaptive`: the same number of windows gives error at most `ε` against adaptive experiments with at most `k`
  queries of one direction.
* `IntervalProj.weakRelSweep`: repeated sweeps of a connected graph, a special case of `relKDesign`, because every sweep
  is a window.
* `relDesignLe_of_hsN`: this norm bound for a first part of the circuit and for the reversed second part gives relative
  error `ε` for the circuit.

**Proof idea.** A fixed circuit is a circuit with independent steps, and a window crosses every set of sites, so
`relKDesign` is a special case of `relIndependentSteps` (`relKDesign_of_steps`). The other two theorems follow from it.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- If a circuit splits into two parts such that the first part and the reversed second part bring the squared norm of
every PSD matrix within the factor `1 + ε` of its Haar value, then the circuit has relative error `ε`. -/
theorem relDesignLe_of_hsN {n q t : ℕ} {l₁ l₂ : List (Edge n)} {L : ℕ} {S : Fin L → Edge n}
    (hS : List.ofFn S = l₁ ++ l₂) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ l ∈ [l₁, l₂.reverse], ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ,
      Y.PosSemidef → hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y)) : RelDesignLe q t S ε := by
  have hF := isCondExp_haarCE (n := n) (q := q) t 0 (Fin t → Reg n q)
  have hsand := relSandwich_of_hsN (M := chanList t 0 (Fin t → Reg n q) (l₁ ++ l₂)) (M₁ := chanList t 0 _ l₁)
    (M₂ := chanList t 0 _ l₂) (N₂ := chanList t 0 _ l₂.reverse) hF
    (fun X => by rw [chanList_append]) (hsRe_chanList t _ l₂)
    (fun X hX => posSemidef_chanList t 0 _ _ hX)
    (fun X => chanList_haarCE t 0 _ _ X)
    (haarCE_chanList t 0 _ l₁) (haarCE_chanList t 0 _ l₂.reverse)
    (fun A B X hA hB => chanList_mul_mul_of_fixed t _ _ hA hB X) hε (h _ (by simp)) (h _ (by simp))
    (posSemidef_choiOmega t)
  unfold RelDesignLe
  rw [lawChoi_eq_submatrix, haarChoi_eq_submatrix, hS]
  exact ⟨hsand.1.submatrix (choiIdx t), hsand.2.submatrix (choiIdx t)⟩

/-- `1 + log n ≤ 3 relCount k n ε`. In particular `relCount k n ε`, the unit of the numbers of windows and gates, is at
least `1/3`. -/
theorem one_le_three_mul_relCount {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log n ≤ 3 * relCount k n ε := by
  have h1 := log_mul_one_add_log_le_relCount hk hn hε hε1
  have h2 : 0 ≤ 1 + Real.log n := add_nonneg zero_le_one (Real.log_natCast_nonneg n)
  have h3 := mul_le_mul_of_nonneg_right (log_two_le_log_two_mul hk) h2
  have h4 := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le h2
  linarith only [h1, h2, h3, h4]

/-- **Weak relative-error `k`-designs on every architecture**: the proof of `RelKDesign`. -/
theorem relKDesign : RelKDesign := relKDesign_of_steps relIndependentSteps

/-- **Adaptive experiments with queries of one direction**: the proof of `RelKDesignAdaptive`, from the lower PSD
inequality of `relKDesign`. -/
theorem relKDesignAdaptive : RelKDesignAdaptive := by
  intro q hq
  refine ⟨2 * 10 ^ 6 * Real.log q, by linarith only [half_le_log_q hq], fun k n L K S ε hk hn hε hε1 hS hK => ?_⟩
  have h := (forall_relDesignLe_iff_weakRelLe (q := q) S k ε).2
    ((isRelativeDesign_circuitLaw_iff (by omega) S k ε).1 (relKDesign q k n L K S ε hq hk hn hε hε1 hS hK))
  refine ⟨fun r hr w hw => ?_, fun r hr w hw => ?_⟩
  · exact wordErrLe_of_choi_lower S true w hw hε.le (h r hr).1
  · exact wordErrLe_of_choi_lower S false w hw hε.le (h r hr).1

namespace IntervalProj

/-- **Weak `k`-designs with relative error from a repeated sweep**: the proof of `WeakRelSweep`. Every sweep fires all
edges of a connected graph, so it is a window, and `relKDesign` applies. -/
theorem weakRelSweep : WeakRelSweep := by
  intro q _ _ hq
  refine ⟨2 * 10 ^ 6 * Real.log q, by linarith only [half_le_log_q hq],
    fun k n G _ B t W₀ W₁ L S ε hk hn hG _ hB hS hε hε1 ht => relKDesign q k n L t S ε hq hk hn hε hε1 ?_ ht⟩
  have hwin : IsWindow B := isWindow_of_coversG hG fun u v huv => List.mem_map.1 (hB.2.1 u v huv)
  rw [hasWindows_iff, hS, List.append_assoc]
  exact hasWindowsL_prepend _ (hasWindowsL_append (hasWindowsL_replicate hwin t) W₁)

end IntervalProj

end StrongKDesign

end
