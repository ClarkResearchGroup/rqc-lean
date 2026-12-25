import Misc.Designs.Architectures.RandomEdges.MatchedArith
import Misc.Designs.Architectures.RandomEdges.RandomEdgeCutFree
import Designs.Model.RandomEdgeErrors
import Designs.CutBounds.OneCut
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative
import Designs.KCopies.Averages.TwoSites
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.RandomEdge.Matched.Convert
import Misc.Designs.StrongKDesign.Recursion
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.TwoSites
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SandwichW
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Cells.Ladder
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.Counts
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import Misc.Designs.StrongKDesign.RandomEdge.Exp.IntervalW

/-!
# Matched strong additive reduction for random edges of any connected graph: proofs

This file holds the part of `Designs/KCopies/Averages/TwoSites.lean` that only superseded results use.

Proofs of the propositions of `Misc/Designs/Architectures/RandomEdges/MatchedStatement.lean`. Plan and orders of the constants:
`Notes/wip/matched/LEAN_PLAN.md`.

## Main results

* `randomEdgeStrongMatched : RandomEdgeStrongMatched`: if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, then
  `T ≥ maF · maLoss · (1 + log n / log (1/θ)) · T₂` gates have strong `k`-error at most `θ`;
* `randomEdgeStrongMatchedRange`, `randomEdgeStrongMatchedPoly`: the corollaries for `c log (1/θ) ≤ n`, and for
  `θ ≤ 1/n` in addition.

## Proof

For `n ≥ 3` (`assemble_three`): the smallest cut gives `(1/24) (E/c) log (1/θ) ≤ T₂`
(`Designs/CutBounds/OneCut.lean`); repetition
(`Designs/Strong/Additive/HigherMoments/RandomEdges/Law/Submultiplicative.lean`) brings the 2-error to the accuracies of
the seed; the middle theorem `randomEdgeCutMiddleAll` is run at the accuracy `maTheta0` and its `k`-error is amplified
by repetition; `sErrLe_iidLawW_of_blocks` assembles the blocks. For `n = 2` one gate is already Haar (`aFwdLe_two`).
-/

noncomputable section

namespace StrongKDesign
open StrongDesign

/-- The headline for `n ≥ 3`. -/
theorem assemble_three {n q k c : ℕ} {θ : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {T₂ T : ℕ}
    (hn : 3 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hΔ : 0 < pathGap q k)
    (hconn : G.Connected) (hc : IsMinCut G c) (hS : SErrLe (iidLawW n q (reW G) T₂) 2 θ)
    (hT : maF q k (pathGap q k) * maLoss n c θ * (1 + Real.log n / Real.log (1 / θ)) * T₂ ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨hc1, hcE, hcn⟩ := hc.bounds hconn
  have hn2 : 2 ≤ n := by omega
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn2 hconn)
  have hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 θ := aFwdLe_iidLawW_of_sErrLe (by omega) hS
  have hlow : 1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / θ) ≤ T₂ := by
    obtain ⟨-, A, hA, hA', hcard⟩ := hc
    exact graph_log_lower_of_parErrLe hq hn hA hA' hcard hθ4 (hA2 2 0 (by omega))
  have hcount := ma_count_le hq hk hn2 hΔ hc1 hcE hcn hθ hθ4 hlow hT
  have hk0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have hθ0 := maTheta0_pos n q k c (pathGap q k) θ
  have hθ04 := maTheta0_le (q := q) (k := k) (Δ := pathGap q k) hn2 hc1 hcn hθ hθ4
  have hlx : 1 ≤ Real.log (1 / maTheta0 n q k c (pathGap q k) θ) := by
    rw [log_maTheta0]
    linarith [log_four_le_maX (q := q) (k := k) (Δ := pathGap q k) hn2 hc1 hcn hθ hθ4, ma_log_four.1]
  -- the seed of a block, `L` blocks
  have he0 := maEps1_pos hθ hθ4 k
  have he1 : maEps1 θ k < 1 := maEps1_lt_one hθ hθ4 k
  have hL : ∀ m, maTL k T₂ θ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (kEpsTwo 136 θ k) := by
    intro m hm
    have h2 : AFwdLe (iidLawW n q (reW G) (maReps θ (maEps1 θ k) * T₂)) 2 (maEps1 θ k) := fun p p' hp =>
      parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA2 p p' hp) (one_le_maReps hθ hθ4 he0 he1) le_rfl)
        (maReps_spec hθ hθ4 he0 le_rfl)
    refine sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_mono_k h2 (by omega)) h2
      (by unfold maTL at hm; omega)) (maEps1_level hθ hθ4 k)
  have hs0 := rsEtaMid_pos (n := n) (k := k) hq (by omega) hn2 hΔ hθ0 hlx
  have hs1 : rsEtaMid n q k (pathGap q k) (maTheta0 n q k c (pathGap q k) θ) < 1 :=
    rsEtaMid_lt_one hq (by omega) hn2 hθ0 hθ04
  have hseed : ParErrLe (iidLawW n q (reW G) (maSeedReps n q k c (pathGap q k) θ * T₂)) 1 1
      (rsEtaMid n q k (pathGap q k) (maTheta0 n q k c (pathGap q k) θ)) :=
    parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA2 1 1 (by omega)) (one_le_maReps hθ hθ4 hs0 hs1) le_rfl)
      (maReps_spec hθ hθ4 hs0 le_rfl)
  have hblock : AFwdLe (iidLawW n q (reW G) (maBlock n q k (reE G) c T₂ (pathGap q k) θ)) k
      (maTheta0 n q k c (pathGap q k) θ) :=
    randomEdgeCutMiddleAll n q k c _ G _ _ hn2 hq (by omega) hθ0 (by linarith) hconn hc.1 hseed le_rfl
  have hk1 : kTheta 136 θ k < 1 := by linarith [kTheta_le_self hθ hθ4 k]
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith) hL
    (TM := maTM n q k (reE G) c T₂ (pathGap q k) θ) (fun m hm p p' hp => ?_) hcount
  exact parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hblock p p' hp) (one_le_maReps hθ0 hθ04 hk0 hk1)
    (by unfold maTM at hm; omega)) (maReps_spec hθ0 hθ04 hk0 le_rfl)

/-! ## Two sites -/

theorem maF_ge {q k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hk : 3 ≤ k) (hΔ : 0 < Δ) : ((k : ℝ) - 1) * 2 ≤ maF q k Δ := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := maA_ge (q := q) (k := k) (Δ := Δ)
  have h2 := maK_ge_one k
  have h3 := maCeta_ge (k := k) (Δ := Δ) hq
  have h4 := maB_ge_one (k := k) hq hΔ
  have h6 : 0 ≤ (k : ℝ) - 2 := by linarith
  have h7 : 0 ≤ ((k : ℝ) - 2) * (6 * maA q k Δ * maK k * (maK k + 1) * (2 * maCeta q k Δ + 24 * maB q k Δ) +
      144 * maB q k Δ * maK k) := by positivity
  have h8 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h9 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 11 * 2 ^ k) (by linarith : 0 ≤ (k : ℝ) - 1)
  unfold maF
  linarith

theorem maLoss_ge_one {n c : ℕ} {θ : ℝ} (hl : 0 ≤ Real.log (1 / θ)) : 1 ≤ maLoss n c θ := by
  have h1 := Real.sqrt_nonneg ((c : ℝ) * Real.log (1 / θ) / n)
  have h2 : 0 ≤ Real.log (1 / θ) / n := by positivity
  unfold maLoss
  linarith

/-- **Matched strong additive reduction for random edges of any connected graph.** -/
theorem randomEdgeStrongMatched : RandomEdgeStrongMatched := by
  intro n q k c θ G _ T₂ T hn hq hk hθ hθ4 hconn hc hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  rcases hn.eq_or_lt with h2 | h3
  · subst h2
    have hw0 := reW_nonneg G
    have hw1 := sum_reW (reE_pos le_rfl hconn)
    have hA2 : AFwdLe (iidLawW 2 q (reW G) T₂) 2 θ := aFwdLe_iidLawW_of_sErrLe (by omega) hS
    have hT2 : 1 ≤ T₂ := one_le_of_parErrLe hq le_rfl hw0 hw1 (by linarith) (hA2 2 0 (by omega))
    have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
    have hP : 1 ≤ 1 + Real.log (2 : ℕ) / Real.log (1 / θ) := by
      linarith [div_nonneg (ma_log_n_nonneg 2) hl.le]
    have hF := maF_ge (q := q) hq hk hΔ
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hT2' : (1 : ℝ) ≤ T₂ := by exact_mod_cast hT2
    have h5 : ((k : ℝ) - 1) * 2 ≤ T := by
      refine le_trans ?_ hT
      have h6 : 1 ≤ maLoss 2 c θ * (1 + Real.log (2 : ℕ) / Real.log (1 / θ)) * T₂ :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (maLoss_ge_one hl.le) hP) hT2'
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ maF q k (pathGap q k))
      linarith
    have h8 : (k - 1) * 2 + (k - 2) * 0 ≤ T := by
      have : (((k - 1) * 2 : ℕ) : ℝ) ≤ T := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        exact h5
      have := Nat.cast_le.mp this
      omega
    refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith)
      (fun m hm => ?_) (fun m hm p p' hp => ?_) h8
    · refine sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_two hw1 1) (aFwdLe_two hw1 2) hm) ?_
      simpa using (kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)).1.le
    · exact parErrLe_mono (aFwdLe_iidLawW_of_le hw0 hw1 (aFwdLe_two hw1 k) (by omega) p p' hp)
        (kTheta_pos (by norm_num) hθ k).le
  · exact assemble_three h3 hq hk hθ hθ4 hΔ hconn hc hS hT

/-- **Matched reduction in the range `c log (1/θ) ≤ n`.** -/
theorem randomEdgeStrongMatchedRange : RandomEdgeStrongMatchedRange := randomEdgeStrongMatched.range

/-- **Matched reduction at accuracy `θ ≤ 1/n` in the range `c log (1/θ) ≤ n`.** -/
theorem randomEdgeStrongMatchedPoly : RandomEdgeStrongMatchedPoly := randomEdgeStrongMatchedRange.poly

end StrongKDesign

end
