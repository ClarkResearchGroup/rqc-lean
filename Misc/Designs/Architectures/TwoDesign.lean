import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Additive.SecondMoments.ArchitecturesStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.MatchingIsoperimetry
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeWall
import Designs.Strong.Additive.SecondMoments.Matchings.RandomMatchings
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Designs.Graphs.GridDAdj
import Designs.Graphs.GridDBrick
import Designs.TwoCopies.ConflictCounts.BlockCriterionProof
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.TwoCopies.WeightFunction.WindowDesigns
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.ConflictCounts.WallCost
import Designs.Model.TwoQueries.WindowStatement
import Designs.TwoCopies.ConflictCounts.MatchingConflicts
import Designs.Operational.Graph
import Designs.Model.RandomEdgeUniform
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Misc.Designs.Architectures.TwoDesignStatement

/-!
# Strong 2-designs, architecture by architecture: proofs of the special cases

The part of `Designs/Strong/Additive/SecondMoments/Architectures.lean` that the main line does not use: proofs of the
propositions of `Misc/Designs/Architectures/TwoDesignStatement.lean`.

## Main results

* `twoDesignTypicalAllToAll`: one sample of a circuit of random pairs.
* `twoDesignExpanderSweeps`: blocks that fire every edge of an expander.
* `twoDesignBrickworkLine`: one-dimensional brickwork.
* `twoDesignGridRandomSites`: random edges of a grid, with the number of edges bounded by `D n` (`reE_grid_le`).
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign Boundary

variable {n q : ℕ}

namespace TwoDesign

/-! ## Random edges and edge boundaries -/

/-- The `D`-dimensional grid on `L^D` sites has at most `D L^D` edges. -/
theorem reE_grid_le {L D : ℕ} (G : SimpleGraph (Fin (L ^ D))) [DecidableRel G.Adj]
    (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) : reE G ≤ D * L ^ D := by
  classical
  have key : ∀ e ∈ reEdges G, ∃ i : Fin D, e.1.2.1 = e.1.1.1 + L ^ i.1 := by
    intro e he
    obtain ⟨-, hlt, hadj⟩ := mem_filter.1 he
    obtain ⟨i, hi, hstep⟩ := (GridD.gridDAdj_iff _ _).1 ((hG _ _).1 hadj)
    refine ⟨i, ?_⟩
    set f := finFunctionFinEquiv.symm e.1.1 with hf
    set g := finFunctionFinEquiv.symm e.1.2 with hg
    have hx : (finFunctionFinEquiv f : Fin (L ^ D)) = e.1.1 := finFunctionFinEquiv.apply_symm_apply _
    have hy : (finFunctionFinEquiv g : Fin (L ^ D)) = e.1.2 := finFunctionFinEquiv.apply_symm_apply _
    have up : ∀ u v : Fin D → Fin L, (∀ j, j ≠ i → u j = v j) → (u i).1 + 1 = (v i).1 →
        (finFunctionFinEquiv v : Fin (L ^ D)).1 = (finFunctionFinEquiv u : Fin (L ^ D)).1 + L ^ i.1 := by
      intro u v huv h
      rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
      have : ∀ j : Fin D, (v j : ℕ) * L ^ j.1 = (u j : ℕ) * L ^ j.1 + if j = i then L ^ i.1 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl, ← h]
          ring
        · rw [ite_eq_right hj, huv j hj, add_zero]
      rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
    rcases hstep with h | h
    · have := up f g hi h
      rwa [hx, hy] at this
    · have := up g f (fun j hj => (hi j hj).symm) h
      rw [hx, hy] at this
      have : e.1.1.1 < e.1.2.1 := hlt
      omega
  have hcard : (reEdges G).card ≤ (univ : Finset (Fin D × Fin (L ^ D))).card := by
    rcases Nat.eq_zero_or_pos D with hD | hD
    · have : reEdges G = ∅ := by
        refine eq_empty_of_forall_notMem fun e he => ?_
        obtain ⟨-, -, hadj⟩ := mem_filter.1 he
        obtain ⟨i, -⟩ := (hG _ _).1 hadj
        have := i.2
        omega
      simp [this]
    · have i0 : Fin D := ⟨0, hD⟩
      have : Nonempty (Fin D) := ⟨i0⟩
      choose! axis haxis using key
      refine card_le_card_of_injOn (fun e => (axis e, e.1.1))
        (fun _ _ => mem_univ _) fun a ha b hb hab => ?_
      rw [mem_coe] at ha hb
      simp only [Prod.mk.injEq] at hab
      have h2 : a.1.2 = b.1.2 := Fin.ext (by rw [haxis a ha, haxis b hb, hab.1, hab.2])
      exact Subtype.ext (Prod.ext hab.2 h2)
  simpa [reE] using hcard

end TwoDesign

open TwoDesign

/-! ## Random edges -/

/-- **Typical all-to-all circuits.** -/
theorem twoDesignTypicalAllToAll : TwoDesignTypicalAllToAll := by
  intro n q _ ε δ T hq hn hε hε1 hδ hδ1 hT
  obtain ⟨hc, hφ, hcut, hS⟩ := complete_data hn
  have hS' : 2 * log (2 * n) ≤ 2 * (1 + log n) := by
    have l2 := log_two_lt_d9
    norm_num at l2
    rw [log_mul two_ne_zero (by positivity)]
    linarith only [l2]
  refine typical_le hq hn (unifW n) (fun e => ?_) (sum_unifW hn) _ hc hφ hcut (hS.trans hS') hε hε1 hδ hδ1 T ?_
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold unifW
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith only [hn']))
  · have e : (34 : ℝ) / (2 / n) = 17 * n := by
      rw [div_div_eq_mul_div]
      ring
    rwa [e]

/-! ## Independent blocks -/

/-- **Sweeps of an expander of bounded degree.** -/
theorem twoDesignExpanderSweeps : TwoDesignExpanderSweeps := by
  intro n q _ G _ Δ h ε Bs R hq hn hdeg hh hexp hε hε1 hR hT Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdeg' : ∀ v, G.degree v ≤ Δ := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have hbd : ∀ A : Finset (Fin n), ¬ Absorbed A →
      max 1 (h * (min A.card (n - A.card) : ℕ)) ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by
    intro A hA
    obtain ⟨hE, -, -, hcut, -⟩ := expansion_data hn hh hexp
    have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
    have h1 := hcut A hA
    rw [cutW_reW, div_le_div_iff_of_pos_right hEr] at h1
    have h2 := me_le_cut hh.le hexp (S := A) (nonempty_iff_ne_empty.2 fun h => hA (Or.inl h))
      fun h => hA (Or.inr h)
    have h3 : (0 : ℝ) < (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) := hh.trans_le h2
    exact max_le (by exact_mod_cast (Nat.cast_pos.1 h3)) h1
  have hb : AdmissibleF n fun s => max 1 (h * s) :=
    ⟨fun _ _ _ => le_max_left _ _, fun s t _ hst _ =>
      max_le_max le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hh.le)⟩
  have hhΔ : h ≤ Δ := by
    have y : Fin n := ⟨0, by omega⟩
    have h1 := hexp {y} (by simp) (by simpa using hn)
    have h2 : (({y} ×ˢ ({y} : Finset (Fin n))ᶜ).filter fun x => G.Adj x.1 x.2).card ≤ Δ := by
      refine le_trans (card_le_card_of_injOn Prod.snd (t := univ.filter fun w => G.Adj y w) ?_ ?_) (hdeg y)
      · intro p hp
        simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
        rw [← hp.1.1]
        exact hp.2
      · intro a ha b hb' hab
        simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq] at ha hb'
        exact Prod.ext (ha.1.1.trans hb'.1.1.symm) hab
    rw [card_singleton, Nat.cast_one, mul_one] at h1
    exact h1.trans (by exact_mod_cast h2)
  have hsig : sigmaF n (fun s => max 1 (h * s)) ≤ (1 + log ((n : ℝ) / 2)) / h := by
    have h1 := sigma_id_le hn
    unfold sigmaF at h1 ⊢
    rw [le_div_iff₀ hh, sum_mul]
    refine le_trans (sum_le_sum fun s hs => ?_) h1
    have s0 : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.1 hs).1
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)) s0, one_mul]
    exact le_max_right _ _
  refine sweepBoundary n q G hq hn Δ _ ε Bs R hdeg' hb hbd hε hε1 hR ?_ Q₁ Q₂ α x
  have hΔh : 1 ≤ (Δ : ℝ) / h := (one_le_div hh).2 hhΔ
  have hL : log (2 * n / ε) = log 2 + log n - log ε := by
    rw [log_div (by positivity) hε.ne', log_mul two_ne_zero (by positivity)]
  have hle : log ε ≤ 0 := log_nonpos hε.le hε1
  have hln : log 2 ≤ log n := log_le_log two_pos hn'
  have hl2 : log ((n : ℝ) / 2) = log n - log 2 := log_div (by positivity) two_ne_zero
  have l2 := log_two_gt_d9
  norm_num at l2
  set L := log (2 * n / ε) with hLdef
  have hL0 : 0 ≤ L := by linarith only [hL, hle, hln, l2]
  set r := (Δ : ℝ) / h
  have h1 : (Δ : ℝ) * sigmaF n (fun s => max 1 (h * s)) ≤ r * L := by
    refine (mul_le_mul_of_nonneg_left hsig (Nat.cast_nonneg _)).trans ?_
    rw [show (Δ : ℝ) * ((1 + log ((n : ℝ) / 2)) / h) = r * (1 + log ((n : ℝ) / 2)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hL, hl2, hle, l2]) (by linarith only [hΔh])
  have h2 : L ≤ r * L := le_mul_of_one_le_left hL0 hΔh
  have h3 := mul_le_mul_of_nonneg_left hT (log_pos one_lt_two).le
  have h4 : 34 * (r * L) ≤ log 2 * (50 * r * L) := by
    have : 0 ≤ r * L := hL0.trans h2
    nlinarith only [mul_le_mul_of_nonneg_right l2.le this, this]
  linarith only [h1, h2, h3, h4]

/-- **One-dimensional brickwork.** -/
theorem twoDesignBrickworkLine : TwoDesignBrickworkLine := by
  intro L q T M _ σ S ε hL hq hε hε1 hσ hS hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ 1 := by rwa [pow_one]
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hW : HasWindows S (T / (2 * 1)) IsWindow :=
    hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB) (GridDBrick.hasWindows_brickwork hσ hS)
  refine strongDesignUniversal (L ^ 1) q M _ S ε hn hq hε hε1 hW ?_ Q₁ Q₂ α x
  have h1 : T < 2 * (T / (2 * 1) + 1) := by omega
  have h2 : (T : ℝ) < 2 * (((T / (2 * 1) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  rw [pow_one]
  set Λ := log (2 * (L : ℝ) / ε) with hΛ
  have hΛ0 : 0 ≤ Λ := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hL'])
  have h3 : 11.6 * (L : ℝ) + 26 * Λ ≤ ((T / (2 * 1) : ℕ) : ℝ) := by linarith only [h2, hT]
  have h4 : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := L) (n := 2))
  have l2 := log_two_gt_d9
  norm_num at l2
  have l0 : 0 < log 2 := log_pos one_lt_two
  have h5 := mul_le_mul_of_nonneg_left h3 l0.le
  have h6 : 8 * (L : ℝ) ≤ log 2 * (11.6 * L) := by nlinarith only [l2, hL']
  have h7 : 18 * Λ ≤ log 2 * (26 * Λ) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le hΛ0, hΛ0]
  linarith only [h4, h5, h6, h7]

/-! ## Paths and grids -/

/-- **Uniformly random edges of a `D`-dimensional grid**, in terms of the number of sites. -/
theorem twoDesignGridRandomSites : TwoDesignGridRandomSites := by
  intro L D q _ G _ ε T hD hL hq hG hε hε1 hT
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  have hE : (reE G : ℝ) ≤ (D : ℝ) * (L : ℝ) ^ D := by exact_mod_cast reE_grid_le G hG
  have hL0 : 0 ≤ log (2 * (L : ℝ) ^ D / ε) := by
    refine log_nonneg ?_
    rw [le_div_iff₀ hε]
    have : (2 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast hn
    linarith only [this, hε1]
  refine ApproxDesign.sErrLe_iidLawW_of_isStrongDesign (reW_nonneg G)
    (twoDesignGridRandom L D q G ε T hD hL hq hG hε hε1 (le_trans ?_ hT))
  have h1 := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 24 * (D : ℝ) ^ 2 * L by positivity)
  have h2 := mul_le_mul_of_nonneg_right hE hL0
  have e : 24 * (D : ℝ) ^ 2 * L * ((D : ℝ) * (L : ℝ) ^ D) = 24 * (D : ℝ) ^ 3 * L * (L : ℝ) ^ D := by ring
  linarith only [h1, h2, e]

end StrongDesign

end
