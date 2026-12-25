import Misc.Designs.Architectures.Expander.Cells.QSector
import Misc.Designs.Architectures.Expander.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.Cells.Ladder
import Designs.Graphs.GraphWindow
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Designs.Strong.Additive.HigherMoments.Criteria.RouteConstants
import Designs.Strong.Additive.HigherMoments.Criteria.CellCoherence
import Misc.Designs.StrongKDesign.Graph.Cells.GraphWindow
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.Graph.Rows.Expander
import Misc.Designs.StrongKDesign.MiddleArbRoute
import Misc.Designs.StrongKDesign.MiddleArbRouteStatement
import Misc.Designs.StrongKDesign.Rows.Statement
import Misc.Designs.StrongKDesign.LadderStatement

/-!
# Single-log strong `k`-designs on bounded-degree expanders, given a lower bound on the path gap

The middle theorem and Theorems 1, 1′ of `Misc/Designs/Architectures/Expander/ExpanderSingleLogStatement.lean` for a
lower bound `Δ` on the path gap (`PathGapGe q k Δ`). Graph windows (`GraphWin G g`) of a connected graph `G` with max
degree `≤ d` and edge expansion `≥ h` are a reversal-closed class of `g`-sweeps. The middle conclusion is assembled by
`middleWinAt_of_levels` (`Designs/Strong/Additive/HigherMoments/Criteria/FromLevels.lean`) from the ordinary sectors
(`secLe_ordinary_graphWin`), the `Q` sectors (`qsecLe_graphWin`, Theorem B,
`Misc/Designs/Architectures/Expander/Cells/QSector.lean`) and
the cell coherence step (`cohStep_cells`, `Designs/Strong/Additive/HigherMoments/Criteria/CellCoherence.lean`); its
count is `sleNstar` by definition. The interval layout at the single middle target `θ = kTheta 136 ε k` is
`arbWindowsK_win`
(`Misc/Designs/StrongKDesign/Cells/Ladder.lean`), with the `k = 2` input `k2Windows_graphWin`
(`Misc/Designs/StrongKDesign/Graph/Cells/GraphWindow.lean`).

## Main results

* `middleGraph_explicit`: under `SleLarge`, `MiddleWinAt n q k (GraphWin G g) θ (sleNstar …) (sleEta …)`;
* `middleGraph_mid`: for every `n ≥ 2`, the same with `sleNmid` windows and seed accuracy `sleEtaMid` (the better of
  `middleGraph_explicit` and the routed arbitrary-sweep middle `middleGSweep_explicitR`);
* `expanderGraphK_explicit` (Theorem 1 with `Δ`): under `SleLarge` at `θ = kTheta 136 ε k`, a schedule with
  `R ≥ sleRstar` graph windows has strong `k`-error `≤ ε`;
* `expanderGraphK_mid` (Theorem 1′ with `Δ`): for every `n ≥ 2`, the same with `R ≥ sleRmid`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g d : ℕ}

/-- The middle target `θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))` is in `(0, 1/2]`. -/
theorem sle_kTheta_mem {ε : ℝ} (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < kTheta 136 ε k ∧ kTheta 136 ε k ≤ 1 / 2 := by
  unfold kTheta
  have hx0 : 0 ≤ ε / 136 := by positivity
  have hx1 : ε / 136 ≤ 1 / 136 := by linarith
  have hp : (ε / 136) ^ 2 ^ (k - 3) ≤ ε / 136 :=
    pow_le_of_le_one hx0 (by linarith) (by have _ := hk; positivity)
  have hp0 : 0 < (ε / 136) ^ 2 ^ (k - 3) := by positivity
  constructor
  · positivity
  · linarith

/-- **Middle theorem for graph windows on an expander, given a lower bound on the path gap.** On a connected graph
with max degree `≤ d` and edge expansion `≥ h`, under `SleLarge`, `sleNstar` graph windows bring every sector within
the middle target `θ`, with seed accuracy `sleEta`. -/
theorem middleGraph_explicit (hq : 2 ≤ q) (hk : 3 ≤ k) (hg : 1 ≤ g) (hd : 1 ≤ d) {h Δ θ : ℝ} (hh : 0 < h)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h)
    (hL : SleLarge n q k d Δ θ) :
    MiddleWinAt n q k (GraphWin G g) θ (sleNstar n q k g d h Δ θ) (sleEta n q k d Δ θ) := by
  -- `hg` is not needed (the Q-sector bound holds for every `g`); kept for the uniform signature.
  have _hg := hg
  have hn : 2 ≤ n := (sleLarge_cells hq hL).2
  exact middleWinAt_of_levels (Pw := GraphWin G g) (g := g) (a := lvlAc q k g Δ) (η := sleEta n q k d Δ θ)
    (N₀ := sleNQ n q k g d h Δ θ) (fun _ hB => hB.1) (fun _ hB => hB.reverse) hθ hθ2 (lvlAc_nonneg hΔ)
    (one_le_sleNQ hq (by omega) hn hθ hθ2 hh hΔ)
    (fun _ W _ S _ _ _ hs hpk _ hs' =>
      secLe_ordinary_graphWin hq (by omega) hn hθ hθ2 hh hΔ hgap hs hpk (List.ofFn W) S hs')
    (fun _ W hW S hS _ _ hrk _ hs' =>
      qsecLe_graphWin hq hk hd hh hΔ hgap hθ hθ2 hconn hdeg hexp hL hrk W (mErrLe_mono hW (min_le_left _ _)) S hS
        hs')
    (fun _ W hW S _ _ _ hrk s _ =>
      cohStep_cells hq hn hθ hθ2 hΔ hgap hL.2.2 hrk W (mErrLe_mono hW (min_le_right _ _)) (S.list s)
        (S.isGSweep s))

/-- **Middle theorem for graph windows, every `n ≥ 2`.** `sleNmid` graph windows bring every sector within the
middle target `θ`, with seed accuracy `sleEtaMid`: under `SleLarge` the better of `middleGraph_explicit` and the
routed arbitrary-sweep middle `middleGSweep_explicitR`, otherwise the latter. -/
theorem middleGraph_mid (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hg : 1 ≤ g) (hd : 1 ≤ d) {h Δ θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h) :
    MiddleWinAt n q k (GraphWin G g) θ (sleNmid n q k g d h Δ θ) (sleEtaMid n q k d Δ θ) := by
  have hA : MiddleWinAt n q k (GraphWin G g) θ (NarbR n q k g Δ θ) (etaArb n q k θ) :=
    (middleGSweep_explicitR (n := n) (g := g) hΔ hgap).middleWinAt hn hq hg hθ hθ2 (fun _ hB => hB.1)
  by_cases hL : SleLarge n q k d Δ θ
  · rw [sleNmid_of_large hL, sleEtaMid_of_large hL]
    have hE := middleGraph_explicit hq hk hg hd hh hΔ hgap hθ hθ2 hconn hdeg hexp hL
    rcases le_total (sleNstar n q k g d h Δ θ) (NarbR n q k g Δ θ) with hle | hle
    · rw [min_eq_left hle]
      exact hE.mono le_rfl (min_le_left _ _)
    · rw [min_eq_right hle]
      exact hA.mono le_rfl (min_le_right _ _)
  · rw [sleNmid_of_not_large hL, sleEtaMid_of_not_large hL]
    exact hA

/-- **Theorem 1 (single log on expanders), given a lower bound on the path gap.** On a connected graph with max
degree `≤ d` and edge expansion `≥ h`, under `SleLarge` at `θ = kTheta 136 ε k`, every schedule with
`R ≥ sleRstar` disjoint consecutive graph windows has strong `k`-error `≤ ε`. -/
theorem expanderGraphK_explicit {h Δ ε : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {R M : ℕ}
    (S : Fin M → Edge n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hd : 1 ≤ d) (hh : 0 < h) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hconn : G.Connected) (hdeg : MaxDegLe G d)
    (hexp : EdgeExpansionGe G h) (hL : SleLarge n q k d Δ (kTheta 136 ε k))
    (hS : HasWindows S R (GraphWin G g)) (hR : sleRstar n q k g d h Δ ε ≤ R) :
    SErrLe (lawAvg (q := q) S) k ε := by
  have hn : 2 ≤ n := (sleLarge_cells hq hL).2
  obtain ⟨hθ, hθ2⟩ := sle_kTheta_mem hk hε0 hε1
  have hη : 0 < sleEta n q k d Δ (kTheta 136 ε k) := sleEta_pos hq (by omega) (by omega) hd hΔ hθ
  obtain ⟨hT0, hT1⟩ := kEpsTwo_mem (κ := 136) (k := k) le_rfl hε0 hε1
  exact arbWindowsK_win n q k (GraphWin G g) (expanderR₂ n q (sleWallH d h)) 136 ε
    (sleNstar n q k g d h Δ (kTheta 136 ε k)) (sleEta n q k d Δ (kTheta 136 ε k)) R M S hn hq hk le_rfl hε0 hε1
    (middleGraph_explicit hq hk hg hd hh hΔ hgap hθ hθ2 hconn hdeg hexp hL)
    (k2Windows_graphWin hn hq hd hdeg hh hexp) hη
    (expanderR₂_nonneg (by omega) (div_nonneg hh.le (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this])) (lt_min hT0 hη) ((min_le_left _ _).trans hT1))
    hS hR

/-- **Theorem 1′ (every `n ≥ 2`), given a lower bound on the path gap.** As `expanderGraphK_explicit` without
`SleLarge`, with `R ≥ sleRmid`. -/
theorem expanderGraphK_mid {h Δ ε : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {R M : ℕ}
    (S : Fin M → Edge n) (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hd : 1 ≤ d) (hh : 0 < h)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hconn : G.Connected)
    (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h) (hS : HasWindows S R (GraphWin G g))
    (hR : sleRmid n q k g d h Δ ε ≤ R) :
    SErrLe (lawAvg (q := q) S) k ε := by
  obtain ⟨hθ, hθ2⟩ := sle_kTheta_mem hk hε0 hε1
  have hη : 0 < sleEtaMid n q k d Δ (kTheta 136 ε k) := sleEtaMid_pos hq (by omega) hn hd hΔ hθ
  obtain ⟨hT0, hT1⟩ := kEpsTwo_mem (κ := 136) (k := k) le_rfl hε0 hε1
  exact arbWindowsK_win n q k (GraphWin G g) (expanderR₂ n q (sleWallH d h)) 136 ε
    (sleNmid n q k g d h Δ (kTheta 136 ε k)) (sleEtaMid n q k d Δ (kTheta 136 ε k)) R M S hn hq hk le_rfl hε0 hε1
    (middleGraph_mid hn hq hk hg hd hh hΔ hgap hθ hθ2 hconn hdeg hexp)
    (k2Windows_graphWin hn hq hd hdeg hh hexp) hη
    (expanderR₂_nonneg (by omega) (div_nonneg hh.le (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this])) (lt_min hT0 hη) ((min_le_left _ _).trans hT1))
    hS hR

end StrongKDesign

end
