import Misc.Designs.Architectures.Expander.RandomEdgeExp.Assembly
import Misc.Designs.StrongKDesign.RandomEdgeExpanderStatement
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.RandomEdge.Exp.Const
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SandwichW
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.Exp.IntervalW

/-!
# Strong `k`-designs from random edges of an expander under `SleLarge`: assembly of Theorem RE

The assembly of `Misc/Designs/StrongKDesign/RandomEdgeExp/Assembly.lean` with the middle count `reNstar` and the seed
accuracy `min (kEpsTwo 136 ε k) (sleEta … θ)`: `k − 1` strong 2-design blocks of `reT2 … ε_L` gates (`k2_iidLawW_reW`)
and `k − 2` middle blocks (`middleRE_explicit`, under `SleLarge`), combined by `sErrLe_iidLawW_of_blocks`.

## Main results

* **`randomEdgeExpanderK_explicit`** (Theorem RE): under `SleLarge`, `T ≥ reDepth n q k d (reE G) h Δ ε` gates
  give strong `k`-error at most `ε`, given `PathGapGe q k Δ`, `0 < Δ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

/-- **Theorem RE**, given a lower bound `Δ` on the path gap: `T ≥ reDepth n q k d (reE G) h Δ ε` gates, each Haar
on `U(q²)` on a uniformly random ordered edge of a connected graph `G` of max degree `≤ d` and edge expansion
`≥ h`, give strong `k`-error at most `ε`, once `n` is above the threshold `SleLarge`. -/
theorem randomEdgeExpanderK_explicit {d : ℕ} {h ε : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {T : ℕ}
    (hq : 2 ≤ q) (hk : 3 ≤ k) (hd : 1 ≤ d) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h)
    (hL : SleLarge n q k d Δ (kTheta 136 ε k)) (hT : reDepth n q k d (reE G) h Δ ε ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k ε := by
  have hθ0 : 0 < kTheta 136 ε k := kTheta_pos (by norm_num) hε0 k
  have hθ2 : kTheta 136 ε k ≤ 1 / 2 := kTheta_136_le_half hk hε0 hε1
  have hn : 2 ≤ n := (sleLarge_cells hq hL).2
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn hconn)
  have hS := reSeed_mem hq hk hd hΔ hε0 hε1 hL
  have hW := (k2_iidLawW_reW hq hn hh hconn hexp hS.1 hS.2
    (le_refl (reT2 n q (reE G) h (min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k)))))).2
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hε0 hε1
    (TL := reT2 n q (reE G) h (min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k))))
    (TM := reNstar n q k d (reE G) h Δ (kTheta 136 ε k)) ?_ ?_ hT
  · intro m hm
    exact sErrLe_mono (k2_iidLawW_reW hq hn hh hconn hexp hS.1 hS.2 hm).1 (min_le_left _ _)
  · intro m hm
    have hM := middleRE_explicit hq (by omega) hd hh hΔ hgap hθ0 hθ2 hconn hdeg hexp hL
      (parErrLe_mono hW (min_le_right _ _))
      (b := m - reT2 n q (reE G) h (min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k)))) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at hM

end StrongKDesign

end
