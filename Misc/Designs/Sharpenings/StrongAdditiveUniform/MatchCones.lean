import Misc.Designs.Sharpenings.StrongAdditiveUniform.ConeEffects

/-!
# The light cones of random perfect matchings

## Main results

* `coneLaw_matchSL`: random perfect matchings satisfy `ConeLaw`; the light cones are binary trees.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.ConeOp MatchAdd.ConeProd ApproxDesign

variable {n q p p' : ℕ}

/-- **The light cones of random perfect matchings.** -/
theorem coneLaw_matchSL (hq : 2 ≤ q) (hn2 : 2 ≤ n) (hn : Even n) (B : Finset (Fin n)) (s : ℕ) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (hB : x⁻¹ ^ 2 * 4 ^ s * B.card ≤ n / 2) :
    ConeLaw (matchSL n s) q p p' B (2 ^ s) ((1 / ((q : ℝ) ^ 2 + 1)) ^ s) x⁻¹ := by
  have hq1 : 1 ≤ q := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  -- the layers as the list of the light cones, the last layer first
  obtain ⟨L, hL⟩ : ∃ L : (Fin s → Equiv.Perm (Fin n)) → List (Equiv.Perm (Fin n)), ∀ τ, L τ = (List.ofFn τ).reverse :=
    ⟨_, fun _ => rfl⟩
  have hlist : ∀ τ : Fin s → Equiv.Perm (Fin n), (matchSL n s).gates τ = layersOf (L τ) := by
    intro τ
    rw [hL]
    unfold layersOf
    rw [List.reverse_reverse, List.map_ofFn]
    rfl
  refine ⟨fun τ : Fin s → Equiv.Perm (Fin n) => badSites (L τ) B, fun τ i hi => (mem_badSites.1 hi).1, ?_,
    fun τ E hE => ?_⟩
  · have h1 : ∑ τ : Fin s → Equiv.Perm (Fin n), (matchSL n s).wt τ * x⁻¹ ^ (badSites (L τ) B).card =
        listAvg n s fun Λ => x⁻¹ ^ (badSites Λ B).card := by
      unfold listAvg
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)) _ _ fun τ => ?_
      have h2 : L τ = List.ofFn ((Equiv.arrowCongr Fin.revPerm (Equiv.refl (Equiv.Perm (Fin n)))) τ) := by
        rw [hL]
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
        refine congrArg τ (Fin.ext ?_)
        simp only [List.length_ofFn]
        show s - 1 - i = s - (i + 1)
        omega
      rw [← h2]
      rfl
    refine h1.le.trans ((listAvg_pow_badSites_le hn hn2 s (one_le_inv_iff₀.2 ⟨hx, hx1⟩) B).trans ?_)
    have h3 : x⁻¹ ^ 2 * 4 ^ s * (B.card : ℝ) ^ 2 / n ≤ Real.log 2 * B.card := by
      rw [div_le_iff₀ hnR]
      have h4 := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) B.card)
      have h5 := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
        (mul_nonneg hnR.le (Nat.cast_nonneg (α := ℝ) B.card))
      have h6 : 0 ≤ (n : ℝ) * B.card := mul_nonneg hnR.le (Nat.cast_nonneg _)
      nlinarith only [h4, h5, h6]
    refine (Real.exp_le_exp.2 h3).trans (le_of_eq ?_)
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
  · have hlen : (L τ).length = s := (congrArg List.length (hL τ)).trans (List.length_reverse.trans List.length_ofFn)
    have h := exists_cone_effects hq1 (l := (layersOf (L τ)).reverse) (bad := badSites (L τ) B)
      (fun i hi => (mem_badSites.1 hi).1) (C := cone (L τ)) hE
      (fun i hi U hU hiU => by
        refine chanList_layersOf_mul hq1 (L τ) (D := {i}) (D' := U) ?_ (hE i (good_of_mem hi).1).acts
          (actsOn_siteProd hq1 fun k hk => actsOn_mono hq1 (Finset.singleton_subset_iff.2 hk) (hE k (hU hk)).acts)
        rw [Finset.singleton_biUnion]
        refine Finset.disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.1 hv'
        exact Finset.disjoint_left.1 ((good_of_mem hi).2.2 k (hU hk) fun h => hiU (by rw [← h]; exact hk)) hv hvk)
      (fun i hi => actsOn_evolved hn (L τ) (hE i (good_of_mem hi).1).acts)
      (fun i hi k hk hki => (good_of_mem hi).2.2 k hk hki) (fun i _ => Ops.mem_cone_self (L τ) i) (b := 2 ^ s)
      (fun i _ => by
        have h := card_cone_le (L τ) i
        rwa [hlen] at h)
      (κ := (1 / ((q : ℝ) ^ 2 + 1)) ^ s)
      fun i hi => by
        have h := trace_evolved_le hq hn (good_of_mem hi).2.1 (hE i (good_of_mem hi).1)
        rwa [hlen] at h
    have e : backOp (matchSL n s) τ B E = chanList p p' Unit (layersOf (L τ)).reverse (siteProd B E) :=
      congrArg (fun l : List (Edge n) => chanList p p' Unit l.reverse (siteProd B E)) (hlist τ)
    rw [e]
    exact h

end StrongKDesign.UnifAdd

end
