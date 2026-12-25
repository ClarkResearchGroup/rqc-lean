import Misc.Designs.Architectures.Expander.RandomEdgeExp.QSectorW
import Misc.Designs.StrongKDesign.RandomEdge.Exp.LevelsW
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SectorsW
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# The middle theorem for random edges of an expander

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G` of maximal degree `d` and edge expansion
`h`, drawn uniformly (`reW G`). After a seed of `a` gates whose `(1,1)` parallel error is at most `sleEta`, a
further `b ≥ reNstar` gates give the forward middle bound `AFwdLe` at accuracy `θ`.

The parts are assembled by `aFwdLe_iidLawW_of_levels` (`Misc/Designs/StrongKDesign/RandomEdge/Exp/SectorsW.lean`) with
`N₀ = reNQ` and level rate `reAlvl`:

* ordinary sectors: `secLeW_ordinary_reW` with `A = max reAQ reAord`;
* `Q` sectors (Theorem B_RE): `qsecLeW_RE`, seed accuracy `sleEta ≤ sleEtaM`;
* levels (Lemma C): `lvlStepW_cells`, seed accuracy `sleEta ≤ etaLvl`.

The gate count `reNQ + midJ k · lvlN reAlvl k θ` is `reNstar` by definition.

## Main results

* **`middleRE_explicit`** (Theorem D_RE).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **Theorem D_RE** (middle theorem for random edges of an expander): under `SleLarge`, if the first `a`
gates have `(1,1)` parallel error at most `sleEta`, then after `b ≥ reNstar` further gates the forward
middle bound `AFwdLe … k θ` holds. -/
theorem middleRE_explicit (hq : 2 ≤ q) (hk : 2 ≤ k) {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h) (hL : SleLarge n q k d Δ θ)
    {a b : ℕ} (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (sleEta n q k d Δ θ))
    (hb : reNstar n q k d (reE G) h Δ θ ≤ b) : AFwdLe (iidLawW n q (reW G) (a + b)) k θ := by
  have hn : 2 ≤ n := (sleLarge_cells hq hL).2
  refine aFwdLe_iidLawW_of_levels (reW_nonneg G) (sum_reW (reE_pos hn hconn))
    (reAlvl_nonneg (n := n) (q := q) (k := k) (E := reE G) (θ := θ) hΔ) hθ hθ2
    (T₀ := a) (N₀ := reNQ n q k d (reE G) h Δ θ) ?_ ?_ ?_ hb
  · intro p p' hs0 hpk s hs
    exact secLeW_ordinary_reW hq (by omega) hn hθ hθ2 hΔ hgap hconn hs0 hpk (le_max_right _ _) a
      (le_reNQ.trans (by exact_mod_cast hs))
  · intro r r' hrk s hs
    exact qsecLeW_RE hq hk hd hh hΔ hgap hθ hθ2 hconn hdeg hexp hL hrk
      (parErrLe_mono hW sleEta_le_sleEtaM) hs
  · intro r r' hrk s _
    exact lvlStepW_cells hq hn hθ hθ2 hΔ hgap hL.2.2 hconn hrk (parErrLe_mono hW sleEta_le_etaLvl) s

end StrongKDesign

end
