import Misc.Designs.Sharpenings.StrongAdditiveUniform.ConeEffects
import Misc.Designs.Sharpenings.StrongAdditiveUniform.ConePotential
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairBadCones

/-!
# The light cones of random pairs

## Main results

* `coneLaw_pairSL`: random pairs of the complete graph satisfy `ConeLaw`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.ConeOp MatchAdd.ConeProd ApproxDesign

variable {n q p p' : ℕ}

/-- **The light cones of random pairs.** -/
theorem coneLaw_pairSL (hq : 2 ≤ q) (hn : 2 ≤ n) (B : Finset (Fin n)) (j b s : ℕ) {x κ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hκ : 0 < κ) (hb : 1 ≤ b) (hs : x⁻¹ * 4 ^ j * Real.exp (-(s / (2 * n))) ≤ 1 / 4)
    (hβ : (Real.log (1 / x) / b + κ) * Real.exp (4 * s / n) ≤ 1 / 3) (hB : (b * B.card : ℝ) ≤ κ * x ^ 2 * n) :
    ConeLaw (pairSL hn s) q p p' B b ((1 / ((q : ℝ) ^ 2 + 1)) ^ j) x⁻¹ := by
  have hq1 : 1 ≤ q := by omega
  refine ⟨fun S : Fin s → Edge n => ConeSt.bad B j b (ConeSt.run B (ConeSt.start n) (List.ofFn S).reverse),
    fun S => Finset.filter_subset _ _, sum_bad_le hn B j b s hx hx1 hκ hb hs hβ hB, fun S E hE => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (List.ofFn S).reverse := ⟨_, rfl⟩
  have hgood : ∀ i ∈ B \ ConeSt.bad B j b (ConeSt.run B (ConeSt.start n) l),
      i ∈ B ∧ i ∉ (ConeSt.run B (ConeSt.start n) l).dead ∧ ((ConeSt.run B (ConeSt.start n) l).c i).card ≤ b ∧
        ∀ v ∈ (ConeSt.run B (ConeSt.start n) l).c i, j ≤ (ConeSt.run B (ConeSt.start n) l).d v := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    have h3 : ¬ (i ∈ (ConeSt.run B (ConeSt.start n) l).dead ∨ b < ((ConeSt.run B (ConeSt.start n) l).c i).card ∨
        ∃ v ∈ (ConeSt.run B (ConeSt.start n) l).c i, (ConeSt.run B (ConeSt.start n) l).d v < j) :=
      fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)
    exact ⟨h1, fun h => h3 (Or.inl h), not_lt.1 fun h => h3 (Or.inr (Or.inl h)),
      fun v hv => not_lt.1 fun h => h3 (Or.inr (Or.inr ⟨v, hv, h⟩))⟩
  have h := exists_cone_effects hq1 (l := l) (bad := ConeSt.bad B j b (ConeSt.run B (ConeSt.start n) l))
    (Finset.filter_subset _ _) (C := (ConeSt.run B (ConeSt.start n) l).c) hE
    (fun i hi U hU hiU => chanList_mul_run hq1 (hgood i hi).1 hU hiU l (ConeSt.start n) (ConeSt.inv_start B)
      (hgood i hi).2.1 (E i) (siteProd U E) (hE i (hgood i hi).1).acts
      (actsOn_siteProd hq1 fun k hk => actsOn_mono hq1
        (Finset.singleton_subset_iff.2 (Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_singleton_self k⟩)) (hE k (hU hk)).acts))
    (fun i hi => (hsN_run_le hq j (hgood i hi).1 l (hgood i hi).2.1 (hgood i hi).2.2.2 (hE i (hgood i hi).1)).1)
    (fun i hi k hk hki => (ConeSt.inv_start B).run l i (hgood i hi).1 (hgood i hi).2.1 k hk hki)
    (fun i _ => ConeSt.subset_run B l (ConeSt.start n) i (Finset.mem_singleton_self i))
    (fun i hi => (hgood i hi).2.2.1)
    (fun i hi => (hsN_run_le hq j (hgood i hi).1 l (hgood i hi).2.1 (hgood i hi).2.2.2 (hE i (hgood i hi).1)).2)
  rw [hl] at h
  exact h

end StrongKDesign.UnifAdd

end
