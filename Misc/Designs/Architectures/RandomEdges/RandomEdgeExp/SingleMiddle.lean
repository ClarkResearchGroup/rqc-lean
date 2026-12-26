import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.AnyGraph
import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.SingleQSectorW
import Misc.Designs.Architectures.RandomEdges.RandomEdgeSingleStatement
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SandwichW
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.Exp.IntervalW

/-!
# The single-log middle theorem and the lift, random edges of any connected graph

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G`, drawn uniformly (`reW G`). On a system with
`rsL ≤ n` and `2 arbEll ≤ n` (`RsLarge`), the middle theorem follows from `aFwdLe_iidLawW_of_levels` with
`N₀ = rsN0`: ordinary sectors from `secLeW_ordinary_reW` (`A = reAord`), `Q` sectors from `qsecLeW_single`, levels
from `lvlStepW_reAlvlArb`. The count `rsNstar` has a single factor `log n` in the `Q` sectors. On every system the
better of this and `middleRE_arb` is used (`rsNmid`), and the lift to strong `k`-designs is as in
`randomEdgeGraphK_lift`.

The constants `RsLarge`, `rsN0`, `rsNstar`, `rsEtaStar`, `rsNmid`, `rsEtaMid`, `rsSeedEta`, `rsDepthLift` are defined
in the Statement file `Misc/Designs/Architectures/RandomEdges/RandomEdgeSingleStatement.lean`; the Statement-file forms of the
results below are proved in `Misc/Designs/Architectures/RandomEdges/RandomEdgeSingleFree.lean`.

## Main results

* **`middleRE_single`**: under `RsLarge`, `b ≥ rsNstar` gates after a seed of accuracy `rsEtaStar` give `AFwdLe`.
* **`middleRE_single_mid`**: on every system, `b ≥ rsNmid` gates after a seed of accuracy `rsEtaMid`.
* **`randomEdgeGraphK_lift_single`**: `T ≥ rsDepthLift … T₂ Δ ε` gates give strong `k`-error `≤ ε` from a seed of
  `T₂` gates with strong 2-error and `(1,1)` error at most `rsSeedEta`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ ε : ℝ}

theorem rsNmid_of_large {E : ℕ} (hL : RsLarge n q k Δ θ) :
    rsNmid n q k E Δ θ = min (rsNstar n q k E Δ θ) (reNarb n q k E Δ θ) := by
  unfold rsNmid
  exact ite_eq_left_of_eq_true _ _ (eq_true hL)

theorem rsNmid_of_not_large {E : ℕ} (hL : ¬ RsLarge n q k Δ θ) : rsNmid n q k E Δ θ = reNarb n q k E Δ θ := by
  unfold rsNmid
  exact ite_eq_right_of_eq_false _ _ (eq_false hL)

theorem rsEtaMid_of_large (hL : RsLarge n q k Δ θ) :
    rsEtaMid n q k Δ θ = min (rsEtaStar n q k Δ θ) (etaArbLvl n q k θ) := by
  unfold rsEtaMid
  exact ite_eq_left_of_eq_true _ _ (eq_true hL)

theorem rsEtaMid_of_not_large (hL : ¬ RsLarge n q k Δ θ) : rsEtaMid n q k Δ θ = etaArbLvl n q k θ := by
  unfold rsEtaMid
  exact ite_eq_right_of_eq_false _ _ (eq_false hL)

/-- **Single-log middle theorem for random edges of any connected graph**: under `RsLarge`, if the first `a`
gates have `(1,1)` parallel error at most `rsEtaStar`, then after `b ≥ rsNstar` further gates the forward middle
bound `AFwdLe … k θ` holds. -/
theorem middleRE_single (hq : 2 ≤ q) (hk : 2 ≤ k) (hn2 : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (hL : RsLarge n q k Δ θ) {a b : ℕ} (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaStar n q k Δ θ))
    (hb : rsNstar n q k (reE G) Δ θ ≤ b) : AFwdLe (iidLawW n q (reW G) (a + b)) k θ := by
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  have hη1 : rsEtaStar n q k Δ θ ≤ rsEta n q k Δ θ := min_le_left _ _
  have hη2 : rsEtaStar n q k Δ θ ≤ etaArbLvl n q k θ := min_le_right _ _
  have hN1 : rsNQ n q k (reE G) Δ θ ≤ rsN0 n q k (reE G) Δ θ := le_max_left _ _
  have hN2 : ⌈(1 + reAord q k (reE G) Δ) * arbLam n q k θ⌉₊ ≤ rsN0 n q k (reE G) Δ θ := le_max_right _ _
  refine aFwdLe_iidLawW_of_levels hw0 hw1
    (reAlvlArb_nonneg (n := n) (q := q) (k := k) (E := reE G) (θ := θ) hq hΔ) hθ hθ2
    (T₀ := a) (N₀ := rsN0 n q k (reE G) Δ θ) ?_ ?_ ?_ hb
  · intro p p' hs0 hpk s hs
    refine secLeW_ordinary_reW hq (by omega) hn2 hθ hθ2 hΔ hgap hconn hs0 hpk le_rfl a ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN2.trans hs)
  · intro r r' hrk s hs
    exact qsecLeW_single hq hk hθ hθ2 hΔ hgap hconn hL.1 hrk (parErrLe_mono hW hη1) (hN1.trans hs)
  · intro r r' hrk s _
    exact lvlStepW_reAlvlArb hq (by omega) hn2 hθ hθ2 hΔ hgap hL.2 hconn hrk (parErrLe_mono hW hη2) s

/-- **Single-log middle theorem on every system size**: if the first `a` gates have `(1,1)` parallel error at most
`rsEtaMid`, then after `b ≥ rsNmid` further gates the forward middle bound `AFwdLe … k θ` holds. Under `RsLarge`
the count is the smaller of `rsNstar` (`middleRE_single`) and `reNarb` (`middleRE_arb`); otherwise it is
`reNarb`. -/
theorem middleRE_single_mid (hq : 2 ≤ q) (hk : 2 ≤ k) (hn2 : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {a b : ℕ} (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaMid n q k Δ θ))
    (hb : rsNmid n q k (reE G) Δ θ ≤ b) : AFwdLe (iidLawW n q (reW G) (a + b)) k θ := by
  by_cases hL : RsLarge n q k Δ θ
  · rw [rsNmid_of_large hL] at hb
    rw [rsEtaMid_of_large hL] at hW
    rcases min_le_iff.mp hb with hb' | hb'
    · exact middleRE_single hq hk hn2 hΔ hgap hθ hθ2 hconn hL (parErrLe_mono hW (min_le_left _ _)) hb'
    · exact middleRE_arb hq hk hn2 hΔ hgap hθ hθ2 hconn (parErrLe_mono hW (min_le_right _ _)) hb'
  · rw [rsNmid_of_not_large hL] at hb
    rw [rsEtaMid_of_not_large hL] at hW
    exact middleRE_arb hq hk hn2 hΔ hgap hθ hθ2 hconn hW hb

/-- **Lifting a `k = 2` seed on any connected graph with the single-log middle**, given a lower bound `Δ` on the
path gap. -/
theorem randomEdgeGraphK_lift_single (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {T₂ T : ℕ} (hL : ∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rsSeedEta n q k Δ ε))
    (hP : ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rsSeedEta n q k Δ ε))
    (hT : rsDepthLift n q k (reE G) T₂ Δ ε ≤ T) : SErrLe (iidLawW n q (reW G) T) k ε := by
  have hθ0 : 0 < kTheta 136 ε k := kTheta_pos (by norm_num) hε0 k
  have hθ2 : kTheta 136 ε k ≤ 1 / 2 := kTheta_136_le_half hk hε0 hε1
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn hconn)
  have hηL : rsSeedEta n q k Δ ε ≤ kEpsTwo 136 ε k := min_le_left _ _
  have hηM : rsSeedEta n q k Δ ε ≤ rsEtaMid n q k Δ (kTheta 136 ε k) := min_le_right _ _
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hε0 hε1
    (TL := T₂) (TM := rsNmid n q k (reE G) Δ (kTheta 136 ε k)) ?_ ?_ hT
  · intro m hm
    exact sErrLe_mono (hL m hm) hηL
  · intro m hm
    have hM := middleRE_single_mid hq (by omega) hn hΔ hgap hθ0 hθ2 hconn (parErrLe_mono hP hηM)
      (b := m - T₂) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at hM

end StrongKDesign

end
