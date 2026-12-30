import Designs.Operational.AdditiveFromRelative
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites
import Misc.Designs.Sharpenings.TorusWeakRel.Test
import Misc.Designs.Sharpenings.WeakAdditiveSharp.Matchings

/-!
# Two queries: additive error from the relative error of the circuit and its reversal, and more gates do no harm

* `isWeakDesign_two_of_roundTrip`: if the circuit `S` followed by its reversal, and the reversal followed by `S`, have
  relative error `ε²`, then `S` is a weak 2-design with additive error `ε`, also against adaptive queries.
* `isWeakDesign_append`, `weakErrLe_append`: gates added at the end of a circuit do not increase the additive error.
-/

noncomputable section

namespace StrongDesign.GridAdditive

open StrongKDesign (WeakErrLe lawAvg)
open ApproxDesign (IsWeakDesign IsRelativeDesign circuitLaw)
open BlockEquilibration

variable {n q : ℕ}

/-- The return probability of the label chain of the fixed circuit `l` followed by its reversal. -/
private theorem labelKernel_append_rev_self_le (hn : 1 ≤ n) (hq : 2 ≤ q) (l : List (Edge n)) {ε : ℝ}
    (h : IsRelativeDesign (circuitLaw q (l ++ l.reverse).get) 2 ε) (σ : Config n) :
    labelKernel q ((RandomSchedule.fixed l).append (RandomSchedule.fixed l).rev) σ σ ≤
      (1 + ε) * sectorWeight (q : ℝ) σ := by
  have hS : IsRelativeDesign (ApproxDesign.scheduleLaw q (RandomSchedule.fixed (l ++ l.reverse))) 2 ε := by
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact h
  have h1 : (RandomSchedule.fixed (l ++ l.reverse)).MomentLe q (1 + ε) :=
    ((StrongKDesign.moment_iff_weakRelLe (q := q) (by omega) _ ε).2
      ((StrongKDesign.isRelativeDesign_scheduleLaw_iff (q := q) (by omega) _ 2 ε).1 hS)).2
  have h2 := mean_schedKernel_le_of_momentLe hn hq h1 σ σ
  have e1 : toGateList (l ++ l.reverse).get = (l ++ l.reverse).map toGate := by
    rw [toGateList_get, ← List.map_reverse, List.reverse_append, List.reverse_reverse]
  have e2 : labelKernel q ((RandomSchedule.fixed l).append (RandomSchedule.fixed l).rev) σ σ =
      schedKernel (q : ℝ) ((l ++ l.reverse).map toGate) σ σ := by
    rw [labelKernel_apply, RandomSchedule.mean_append, RandomSchedule.mean_fixed, RandomSchedule.mean_rev,
      RandomSchedule.mean_fixed]
  have e3 : sectorKernel (q : ℝ) σ σ = sectorWeight (q : ℝ) σ := ite_eq_left rfl
  rw [RandomSchedule.mean_fixed, e1, e3] at h2
  rw [e2]
  exact h2

theorem isWeakDesign_two_of_roundTrip (hn : 2 ≤ n) (hq : 2 ≤ q) (S : List (Edge n)) (hS : EveryTouched S.get) {ε : ℝ}
    (hε : 0 < ε) (h1 : IsRelativeDesign (circuitLaw q (S ++ S.reverse).get) 2 (ε ^ 2))
    (h2 : IsRelativeDesign (circuitLaw q (S.reverse ++ S).get) 2 (ε ^ 2)) :
    IsWeakDesign (circuitLaw q S.get) 2 ε := by
  have : NeZero q := ⟨by omega⟩
  have k1 : ∀ σ : Config n,
      ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (RandomSchedule.fixed S) σ τ) 0 ≤ ε := fun σ =>
    sum_pos_sector_sub_labelKernel_le hq _ hε σ (labelKernel_append_rev_self_le (by omega) hq S h1 σ)
  have k2 : ∀ σ : Config n,
      ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (RandomSchedule.fixed S).rev σ τ) 0 ≤ ε := fun σ => by
    have e : labelKernel q (RandomSchedule.fixed S).rev = labelKernel q (RandomSchedule.fixed S.reverse) := by
      ext a b
      rw [labelKernel_apply, labelKernel_apply, RandomSchedule.mean_rev, RandomSchedule.mean_fixed,
        RandomSchedule.mean_fixed]
    have h3 : IsRelativeDesign (circuitLaw q (S.reverse ++ S.reverse.reverse).get) 2 (ε ^ 2) := by
      rw [List.reverse_reverse]
      exact h2
    rw [e]
    exact sum_pos_sector_sub_labelKernel_le hq _ hε σ (labelKernel_append_rev_self_le (by omega) hq S.reverse h3 σ)
  rw [← ApproxDesign.scheduleLaw_fixed_list]
  refine (ApproxDesign.isWeakDesign_scheduleLaw_iff (RandomSchedule.fixed S) 2 ε).2 ?_
  refine StrongKDesign.wordErrLe_two_of_advantage (fun _ : Fin 2 => Query.fwd) fun α _ _ x => ?_
  refine (advantage_same_le_labelKernel hq hn (RandomSchedule.fixed S) _ _ rfl x k1 k2).trans (le_of_eq ?_)
  rw [RandomSchedule.mean_fixed, ite_eq_left hS, add_zero]

private theorem lawAvg_get_append_eq (S S' : List (Edge n)) :
    lawAvg (q := q) (S ++ S').get = lawAvg (q := q) (StrongKDesign.cat S.get S'.get) := by
  have h : List.ofFn (StrongKDesign.cat S.get S'.get) = S ++ S' := by
    change List.ofFn (Fin.append S.get S'.get) = S ++ S'
    rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get]
  rw [← h, StrongKDesign.lawAvg_get_ofFn]

private theorem randLaw_fixed_eq (l : List (Edge n)) :
    StrongKDesign.randLaw q (RandomSchedule.fixed l) = lawAvg (q := q) l.get := by
  funext f
  exact RandomSchedule.mean_fixed l _

theorem isWeakDesign_append (hq : 1 ≤ q) (S S' : List (Edge n)) {k : ℕ} {ε : ℝ}
    (h : IsWeakDesign (circuitLaw q S.get) k ε) : IsWeakDesign (circuitLaw q (S ++ S').get) k ε := by
  have : NeZero q := ⟨by omega⟩
  rw [← ApproxDesign.scheduleLaw_fixed_list, ApproxDesign.isWeakDesign_scheduleLaw_iff, randLaw_fixed_eq] at h ⊢
  rw [lawAvg_get_append_eq]
  exact StrongKDesign.wordErrLe_cat_right _ _ _ h

theorem weakErrLe_append (hq : 1 ≤ q) (S S' : List (Edge n)) {k : ℕ} {ε : ℝ}
    (h : WeakErrLe (lawAvg (q := q) S.get) k ε) : WeakErrLe (lawAvg (q := q) (S ++ S').get) k ε := by
  have : NeZero q := ⟨by omega⟩
  intro p hp
  rw [lawAvg_get_append_eq]
  exact StrongKDesign.parErrLe_cat_right _ _ (h p hp)

end StrongDesign.GridAdditive

end
