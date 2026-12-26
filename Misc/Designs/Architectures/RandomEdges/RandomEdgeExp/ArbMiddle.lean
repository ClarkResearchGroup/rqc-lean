import Misc.Designs.Architectures.Expander.RandomEdgeExp.Middle
import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.ArbQSectorW
import Misc.Designs.StrongKDesign.RandomEdge.Exp.ArbLevelsW
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# The middle theorem for random edges on every system size

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G`, drawn uniformly (`reW G`). After a seed of
`a` gates whose `(1,1)` parallel error is at most `etaArbLvl`, a further `b ≥ reNarb` gates give the forward middle
bound `AFwdLe` at accuracy `θ`, for every `n ≥ 2` (no largeness condition on `n`).

* Small systems (`n < 2ℓ`): every sector from `secLeW_small_reW`
  (`Misc/Designs/StrongKDesign/RandomEdge/Exp/ArbLevelsW.lean`), with `tmin / 2 ≤ 2θ²`.
* Large systems (`2ℓ ≤ n`): `aFwdLe_iidLawW_of_levels` (`Misc/Designs/StrongKDesign/RandomEdge/Exp/SectorsW.lean`) with
  `N₀ = reNarbQ` and level rate `reAlvlArb`; ordinary sectors from `secLeW_ordinary_reW` with `A = reAarb`, `Q` sectors
  from `qsecLeW_arb` (seed accuracy `etaArbLvl ≤ etaArb`), levels from `lvlStepW_reAlvlArb`.

The Theorem RE′ middle takes the better of this and `middleRE_explicit` when `SleLarge` holds.

## Main results

* **`middleRE_arb`**: the middle theorem on every system size, count `reNarb`.
* **`middleRE_mid`**: the middle theorem with count `reNmid` and seed accuracy `reEtaMid`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **Middle theorem for random edges on every system size**: if the first `a` gates have `(1,1)` parallel
error at most `etaArbLvl`, then after `b ≥ reNarb` further gates the forward middle bound `AFwdLe … k θ` holds. -/
theorem middleRE_arb (hq : 2 ≤ q) (hk : 2 ≤ k) (hn2 : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {a b : ℕ} (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (etaArbLvl n q k θ))
    (hb : reNarb n q k (reE G) Δ θ ≤ b) : AFwdLe (iidLawW n q (reW G) (a + b)) k θ := by
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  rcases lt_or_ge n (2 * arbEll n q k θ) with hn | hn
  · refine aFwdLe_iidLawW_of_secLeW hw0 hw1 hθ.le fun p p' hpk => ?_
    have h0 : 4 ^ 0 * midTmin k θ ≤ 2 * θ ^ 2 := four_pow_mul_midTmin_le hθ (Nat.zero_le _)
    have ht : midTmin k θ / 2 ≤ 2 * θ ^ 2 := by
      have := midTmin_pos (k := k) hθ
      rw [pow_zero, one_mul] at h0
      linarith
    exact (secLeW_small_reW hq (by omega) hn2 hθ hθ2 hΔ hgap hn hconn hpk a
      (reNarbQ_le_reNarb.trans hb)).mono ht
  · refine aFwdLe_iidLawW_of_levels hw0 hw1
      (reAlvlArb_nonneg (n := n) (q := q) (k := k) (E := reE G) (θ := θ) hq hΔ) hθ hθ2
      (T₀ := a) (N₀ := reNarbQ n q k (reE G) Δ θ) ?_ ?_ ?_ hb
    · intro p p' hs0 hpk s hs
      exact secLeW_ordinary_reW hq (by omega) hn2 hθ hθ2 hΔ hgap hconn hs0 hpk reAord_le_reAarb a
        (le_reNarbQ.trans (by exact_mod_cast hs))
    · intro r r' hrk s hs
      exact qsecLeW_arb hq (by omega) hn2 hθ hθ2 hΔ hgap hn hconn hrk (parErrLe_mono hW etaArbLvl_le_etaArb) hs
    · intro r r' hrk s _
      exact lvlStepW_reAlvlArb hq (by omega) hn2 hθ hθ2 hΔ hgap hn hconn hrk hW s

/-- **Middle theorem of Theorem RE′**: if the first `a` gates have `(1,1)` parallel error at most `reEtaMid`,
then after `b ≥ reNmid` further gates the forward middle bound `AFwdLe … k θ` holds. Under `SleLarge` the
count is the smaller of `reNstar` (`middleRE_explicit`) and `reNarb` (`middleRE_arb`); otherwise it is
`reNarb`. -/
theorem middleRE_mid (hq : 2 ≤ q) (hk : 2 ≤ k) (hn2 : 2 ≤ n) {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h)
    {a b : ℕ} (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (reEtaMid n q k d Δ θ))
    (hb : reNmid n q k d (reE G) h Δ θ ≤ b) : AFwdLe (iidLawW n q (reW G) (a + b)) k θ := by
  by_cases hL : SleLarge n q k d Δ θ
  · rw [reNmid_of_large hL] at hb
    rw [reEtaMid_of_large hL] at hW
    rcases min_le_iff.mp hb with hb' | hb'
    · exact middleRE_explicit hq hk hd hh hΔ hgap hθ hθ2 hconn hdeg hexp hL
        (parErrLe_mono hW (min_le_left _ _)) hb'
    · exact middleRE_arb hq hk hn2 hΔ hgap hθ hθ2 hconn (parErrLe_mono hW (min_le_right _ _)) hb'
  · rw [reNmid_of_not_large hL] at hb
    rw [reEtaMid_of_not_large hL] at hW
    exact middleRE_arb hq hk hn2 hΔ hgap hθ hθ2 hconn hW hb

end StrongKDesign

end
