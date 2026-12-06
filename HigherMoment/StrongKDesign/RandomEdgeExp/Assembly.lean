import StrongKDesign.RandomEdgeExp.ArbMiddle
import StrongKDesign.RandomEdgeExp.SandwichW
import StrongKDesign.RandomEdgeExp.IntervalW
import StrongKDesign.RandomEdgeExp.IidK2W

/-!
# Strong `k`-designs from random edges of an expander: assembly

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G` drawn uniformly (`reW G`), all independent;
the law of `T` gates is `iidLawW n q (reW G) T`. With `θ = kTheta 136 ε k` the circuit is cut into `k − 1` blocks
of `TL = reT2 … ε_L` gates (strong 2-designs with error `ε_L`, `k2_iidLawW_reW`) and `k − 2` blocks of `TM` gates
(the middle theorem, whose `(1,1)` seed condition is the second half of `k2_iidLawW_reW`), and
`sErrLe_iidLawW_of_blocks` with the sandwich step `iidLevelW` combines them, as in `allToAllKDesignAnnealed`
(`Annealed/Assembly.lean`). The seed accuracy `ε_L` is the minimum of the 2-design target `kEpsTwo 136 ε k` and
the accuracy the middle theorem needs.

## Main results

* `k2_iidLawW_reW`: after `T ≥ reT2 n q (reE G) h η` random edges of a connected graph with edge expansion
  `≥ h`, the strong 2-error and the `(1,1)` parallel error are at most `η`.
* **`randomEdgeExpanderK_explicit`** (Theorem RE): under `SleLarge`, `T ≥ reDepth n q k d (reE G) h Δ ε` gates
  give strong `k`-error at most `ε`, given `PathGapGe q k Δ`, `0 < Δ`.
* **`randomEdgeExpanderK_mid`** (Theorem RE′): for every `n ≥ 2`, `T ≥ reDepthAll n q k d (reE G) h Δ ε` gates
  give strong `k`-error at most `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

/-- **Strong 2-designs from random edges of an expander.** After `T ≥ reT2 n q (reE G) h η` gates on uniformly
random edges of a connected graph with edge expansion `≥ h`, the strong 2-error and the `(1,1)` parallel error
are at most `η`. -/
theorem k2_iidLawW_reW (hq : 2 ≤ q) (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) (hexp : EdgeExpansionGe G h) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1)
    {T : ℕ} (hT : reT2 n q (reE G) h η ≤ T) :
    SErrLe (iidLawW n q (reW G) T) 2 η ∧ ParErrLe (iidLawW n q (reW G) T) 1 1 η :=
  k2_iidLawW hq hn (reW_nonneg G) (sum_reW (reE_pos hn hconn))
    (reChat_pos hh (by omega) (reE_pos hn hconn)) (reChat_cut_le hexp) h0 h1 hT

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

/-- **Theorem RE′**, given a lower bound `Δ` on the path gap: for every `n ≥ 2`, `T ≥ reDepthAll n q k d (reE G) h
Δ ε` gates on uniformly random ordered edges of a connected graph `G` of max degree `≤ d` and edge expansion `≥ h`
give strong `k`-error at most `ε`. -/
theorem randomEdgeExpanderK_mid {d : ℕ} {h ε : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {T : ℕ}
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hd : 1 ≤ d) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h)
    (hT : reDepthAll n q k d (reE G) h Δ ε ≤ T) : SErrLe (iidLawW n q (reW G) T) k ε := by
  have hθ0 : 0 < kTheta 136 ε k := kTheta_pos (by norm_num) hε0 k
  have hθ2 : kTheta 136 ε k ≤ 1 / 2 := kTheta_136_le_half hk hε0 hε1
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn hconn)
  have hS := reSeedMid_mem (Δ := Δ) hq hk hn hd hΔ hε0 hε1
  have hW := (k2_iidLawW_reW hq hn hh hconn hexp hS.1 hS.2
    (le_refl (reT2 n q (reE G) h (min (kEpsTwo 136 ε k) (reEtaMid n q k d Δ (kTheta 136 ε k)))))).2
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hε0 hε1
    (TL := reT2 n q (reE G) h (min (kEpsTwo 136 ε k) (reEtaMid n q k d Δ (kTheta 136 ε k))))
    (TM := reNmid n q k d (reE G) h Δ (kTheta 136 ε k)) ?_ ?_ hT
  · intro m hm
    exact sErrLe_mono (k2_iidLawW_reW hq hn hh hconn hexp hS.1 hS.2 hm).1 (min_le_left _ _)
  · intro m hm
    have hM := middleRE_mid hq (by omega) hn hd hh hΔ hgap hθ0 hθ2 hconn hdeg hexp
      (parErrLe_mono hW (min_le_right _ _))
      (b := m - reT2 n q (reE G) h (min (kEpsTwo 136 ε k) (reEtaMid n q k d Δ (kTheta 136 ε k)))) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at hM

end StrongKDesign

end
