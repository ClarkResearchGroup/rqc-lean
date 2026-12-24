import Architectures.Brickwork.BrickworkGapStatement
import Architectures.PathGapFreeStatement
import Architectures.RandomEdges.MatchedExpanderStatement
import Architectures.RandomEdges.WindowStatement
import Misc.Architectures.AllToAll.AllToAllAnnealedStatement
import Misc.Architectures.Brickwork.WeakLogStatement
import Misc.StrongKDesign.WeakLogRouteStatement
import Misc.StrongKDesign.WeakRandomEdgeStatement
import Misc.Architectures.AllToAll.AllToAllWitnessStatement
import Misc.Architectures.Expander.RandomEdgeExpanderStatement
import Misc.Architectures.RandomEdges.MatchedConstStatement
import Misc.Architectures.RandomEdges.MatchedExpanderStatement
import Misc.Architectures.Star.StarStatement
import StrongKDesign.ArbGapPinchStatement

/-!
# Strong and weak `k`-designs without a path-gap hypothesis: statements

This file holds the part of `Architectures/PathGapFreeStatement.lean` that only superseded results use.

The headline statements of `Architectures/` and `StrongKDesign/` for `k ≥ 3` (weak designs: `k ≥ 1`) assume
`0 < pathGap q k`. This is a theorem, `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`), for `q ≥ 2` and
`k ≥ 1`. For each headline `X` with that hypothesis, this file states `XPos`: the same statement with the hypothesis
removed. All constants stay explicit in `pathGap q k`, whose value is `(q − 1)² / (q² + 1)` for `k ≥ 2` (`pathGap_eq`).

`MiddleGSweepGapPPos` gets the hypotheses `2 ≤ q` and `1 ≤ k` instead, which `MiddleGSweepGapP` does not state.
`ExpanderKDesignLogGapPos` still assumes Win's criterion `WinSpanningTree`.
This file contains definitions only and imports only Statement files; the proofs are in
`Architectures/PathGapFree.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from all-to-all random circuits (annealed constants).** A circuit of
`T ≥ annDepth n q k (pathGap q k) ε` gates, each Haar-random on `U(q²)` on a uniformly random pair of distinct
qudits, all independent, has strong `k`-error at most `ε`. This is `AllToAllKDesignAnnealed` without the
hypothesis `0 < pathGap q k`. -/
def AllToAllKDesignAnnealedPos : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    annDepth n q k (pathGap q k) ε ≤ T → SErrLe (iidLaw n q T) k ε

/-- **Strong `k`-designs from all-to-all random circuits, single logarithm in `n`.** If the system is large
(`witLarge`), a circuit of `T ≥ witDepth n q k (pathGap q k) ε` gates, each Haar-random on `U(q²)` on a uniformly
random pair of distinct qudits, all independent, has strong `k`-error at most `ε`. This is
`AllToAllKDesignWitness` without the hypothesis `0 < pathGap q k`. -/
def AllToAllKDesignWitnessPos : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    witLarge n q k (kTheta 136 ε k) → witDepth n q k (pathGap q k) ε ≤ T → SErrLe (iidLaw n q T) k ε

/-- **Theorem RE′ (every `n ≥ 2`).** On a connected graph with max degree `≤ d` and edge expansion `≥ h`,
`T ≥ reDepthAll` i.i.d. Haar gates on uniformly random ordered edges of the graph have strong `k`-error `≤ ε`.
This is `RandomEdgeExpanderKGapAll` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeExpanderKGapAllPos : Prop :=
  ∀ (n q k d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h →
    reDepthAll n q k d (reE G) h (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Matched strong additive reduction, every accuracy `θ ≤ 1/4`, maximum degree at most `q²`.** If `T₂`
uniformly random edges of `G` give strong 2-error at most `θ`, then every `T ≥ mcF q k (pathGap q k) · T₂` gives
strong `k`-error at most `θ`. This is `RandomEdgeMatchedDeg` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeMatchedDegPos : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < θ → θ ≤ 1 / 4 →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ → mcF q k (pathGap q k) * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

/-- **Upper bound at every accuracy `θ ≤ 1/4`, maximum degree at most `q²`**: `mcUp · E · (diam G + log (1/θ))`
gates give strong `k`-error at most `θ`. This is `RandomEdgeUpperDeg` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeUpperDegPos : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < θ → θ ≤ 1 / 4 →
    mcUp q k (pathGap q k) * reE G * (G.diam + Real.log (1 / θ)) ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched strong additive reduction on expanders, every accuracy `θ ≤ 1/4`.** If `T₂` uniformly random edges
of `G` give strong 2-error at most `1/4`, then every `T ≥ meF · log (1/θ) · T₂` gives strong `k`-error at most
`θ`. This is `RandomEdgeMatchedExpander` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeMatchedExpanderPos : Prop :=
  ∀ (n q k d : ℕ) (h A θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h →
    0 < θ → θ ≤ 1 / 4 → SErrLe (iidLawW n q (reW G) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) A * Real.log (1 / θ) * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched strong additive reduction on expanders, constant accuracy.** If `T₂` uniformly random edges of `G`
give strong 2-error at most `1/4`, then every `T ≥ meF · T₂` gives strong `k`-error at most `1/4`. This is
`RandomEdgeMatchedExpanderConst` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeMatchedExpanderConstPos : Prop :=
  ∀ (n q k d : ℕ) (h A : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h →
    SErrLe (iidLawW n q (reW G) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) A * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k (1 / 4)

/-- **The same accuracy `θ ≤ 1/4` on both sides**: if `T₂` gates have strong 2-error at most `θ`, then every
`T ≥ meF · log (1/θ) · T₂` has strong `k`-error at most `θ`. This is `RandomEdgeMatchedExpanderSame` without the
hypothesis `0 < pathGap q k`. -/
def RandomEdgeMatchedExpanderSamePos : Prop :=
  ∀ (n q k d : ℕ) (h A θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h →
    0 < θ → θ ≤ 1 / 4 → SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    meF q k (pathGap q k) A * Real.log (1 / θ) * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction on the complete graph, every accuracy `θ ≤ 1/4`** (`A = 2`). This is
`RandomEdgeMatchedComplete` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeMatchedCompletePos : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (T₂ T : ℕ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < θ → θ ≤ 1 / 4 →
    SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) 2 * Real.log (1 / θ) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k θ

/-- **Matched reduction on the complete graph, constant accuracy** (`A = 2`). This is
`RandomEdgeMatchedCompleteConst` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeMatchedCompleteConstPos : Prop :=
  ∀ (n q k : ℕ) (T₂ T : ℕ), 2 ≤ n → 2 ≤ q → 3 ≤ k →
    SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) 2 * T₂ ≤ T → SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k (1 / 4)

/-- **Matched reduction for the strong additive error, random edges of any connected graph.** Let `c` be the edge
connectivity of `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` have strong 2-error at most `θ`, then
`T ≥ maF · maLoss · (1 + log n / log (1/θ)) · T₂` of them have strong `k`-error at most `θ`. This is
`RandomEdgeStrongMatched` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeStrongMatchedPos : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    maF q k (pathGap q k) * maLoss n c θ * (1 + Real.log n / Real.log (1 / θ)) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction in the range `c log (1/θ) ≤ n`**, without the loss factor:
`T ≥ 3 maF (1 + log n / log (1/θ)) T₂`. This is `RandomEdgeStrongMatchedRange` without the hypothesis
`0 < pathGap q k`. -/
def RandomEdgeStrongMatchedRangePos : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
    (c : ℝ) * Real.log (1 / θ) ≤ n →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    3 * maF q k (pathGap q k) * (1 + Real.log n / Real.log (1 / θ)) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction at accuracy `θ ≤ 1/n` in the range `c log (1/θ) ≤ n`**: `T ≥ 6 maF T₂`. This is
`RandomEdgeStrongMatchedPoly` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeStrongMatchedPolyPos : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < θ → θ ≤ 1 / 4 → θ ≤ 1 / n → G.Connected → IsMinCut G c →
    (c : ℝ) * Real.log (1 / θ) ≤ n →
    SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    6 * maF q k (pathGap q k) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW G) T) k θ

/-- **Middle theorem for random edges of a `c`-edge-connected graph.** On a system with `RsLarge`, if the first
`a` uniformly random edges of `G` give `(1,1)` parallel error at most `rsEtaStar`, then after `b ≥ rcNstar`
further ones the forward middle bound `AFwdLe … k θ` holds. This is `RandomEdgeCutMiddle` without the hypothesis
`0 < pathGap q k`. -/
def RandomEdgeCutMiddlePos : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → G.Connected → G.IsEdgeConnected c →
    RsLarge n q k (pathGap q k) θ →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaStar n q k (pathGap q k) θ) →
    rcNstar n q k (reE G) c (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Middle theorem for random edges of a `c`-edge-connected graph, every system size.** If the first `a`
uniformly random edges of `G` give `(1,1)` parallel error at most `rsEtaMid`, then after `b ≥ rcNmid` further
ones the forward middle bound `AFwdLe … k θ` holds. This is `RandomEdgeCutMiddleAll` without the hypothesis
`0 < pathGap q k`. -/
def RandomEdgeCutMiddleAllPos : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → G.Connected → G.IsEdgeConnected c →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaMid n q k (pathGap q k) θ) →
    rcNmid n q k (reE G) c (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Lifting a `k = 2` seed on a `c`-edge-connected graph.** If every `m ≥ T₂` uniformly random edges of `G`
give strong 2-error at most `rsSeedEta` and `T₂` of them give `(1,1)` parallel error at most `rsSeedEta`, then
`T ≥ rcDepthLift` of them give strong `k`-error at most `ε`. This is `RandomEdgeGraphKLiftCut` without the
hypothesis `0 < pathGap q k`. -/
def RandomEdgeGraphKLiftCutPos : Prop :=
  ∀ (n q k c : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected → G.IsEdgeConnected c →
    (∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rsSeedEta n q k (pathGap q k) ε)) →
    ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rsSeedEta n q k (pathGap q k) ε) →
    rcDepthLift n q k (reE G) c T₂ (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Lifting a `k = 2` seed on any connected graph.** If every `m ≥ T₂` uniformly random edges of `G` give
strong 2-error at most `rgEta` and `T₂` of them give `(1,1)` parallel error at most `rgEta`, then
`T ≥ rgDepthLift` of them give strong `k`-error at most `ε`. This is `RandomEdgeGraphKLift` without the
hypothesis `0 < pathGap q k`. -/
def RandomEdgeGraphKLiftPos : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected →
    (∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rgEta n q k ε)) →
    ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rgEta n q k ε) →
    rgDepthLift n q k (reE G) T₂ (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Strong `k`-designs from random edges of any connected graph, sparsest-cut form.** If
`ĉ |A| (n − |A|) ≤ cutW (reW G) A` for every non-absorbed `A`, then `T ≥ rgDepthCut` uniformly random edges of
`G` give strong `k`-error at most `ε`. This is `RandomEdgeGraphKGapCut` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeGraphKGapCutPos : Prop :=
  ∀ (n q k : ℕ) (chat ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < chat → 0 < ε → ε ≤ 1 → G.Connected →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW (reW G) A) →
    rgDepthCut n q k (reE G) chat (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Strong `k`-designs from random edges of any connected graph of bounded degree.** For maximum degree `d`
with `d − 1 < λ < q²`, `1 ≤ λ`, `T ≥ rgDepthDeg` uniformly random edges of `G` give strong `k`-error at most `ε`.
This is `RandomEdgeGraphKGapDeg` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeGraphKGapDegPos : Prop :=
  ∀ (n q k d : ℕ) (lam ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 1 ≤ lam → (d : ℝ) - 1 < lam → lam < (q : ℝ) ^ 2 → 0 < ε → ε ≤ 1 →
    G.Connected → (∀ v, G.degree v ≤ d) →
    rgDepthDeg n q k d (reE G) G.diam lam (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Single-log middle theorem for random edges of any connected graph.** On a system with `RsLarge`, if the
first `a` uniformly random edges of `G` give `(1,1)` parallel error at most `rsEtaStar`, then after `b ≥ rsNstar`
further ones the forward middle bound `AFwdLe … k θ` holds. This is `RandomEdgeSingleMiddle` without the
hypothesis `0 < pathGap q k`. -/
def RandomEdgeSingleMiddlePos : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → G.Connected →
    RsLarge n q k (pathGap q k) θ →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaStar n q k (pathGap q k) θ) →
    rsNstar n q k (reE G) (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Middle theorem for random edges of any connected graph, every system size.** If the first `a` uniformly
random edges of `G` give `(1,1)` parallel error at most `rsEtaMid`, then after `b ≥ rsNmid` further ones the
forward middle bound `AFwdLe … k θ` holds. This is `RandomEdgeSingleMiddleAll` without the hypothesis
`0 < pathGap q k`. -/
def RandomEdgeSingleMiddleAllPos : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → G.Connected →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaMid n q k (pathGap q k) θ) →
    rsNmid n q k (reE G) (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Lifting a `k = 2` seed on any connected graph with the single-log middle.** If every `m ≥ T₂` uniformly
random edges of `G` give strong 2-error at most `rsSeedEta` and `T₂` of them give `(1,1)` parallel error at most
`rsSeedEta`, then `T ≥ rsDepthLift` of them give strong `k`-error at most `ε`. This is
`RandomEdgeGraphKLiftSingle` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeGraphKLiftSinglePos : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected →
    (∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rsSeedEta n q k (pathGap q k) ε)) →
    ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rsSeedEta n q k (pathGap q k) ε) →
    rsDepthLift n q k (reE G) T₂ (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Strong `k`-designs from random gates on a star, single logarithm in `n`.** If the system is large
(`witLarge`), a circuit of `T ≥ starDepth n q k (pathGap q k) ε` gates, each Haar-random on `U(q²)` on a
uniformly random ordered edge of the star with centre `c`, all independent, has strong `k`-error at most `ε`.
This is `StarKDesignWitness` without the hypothesis `0 < pathGap q k`. -/
def StarKDesignWitnessPos : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (c : Fin n), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    witLarge n q k (kTheta 136 ε k) → starDepth n q k (pathGap q k) ε ≤ T →
      SErrLe (iidLawW n q (reW (starGraph c)) T) k ε

/-- **Weak `k`-designs from `D`-dimensional brickwork, `O(log(n/ε))` sweeps.** Brickwork on the box
`{0, …, L−1}^D` of `s ≥ weakLogNmid L D q k (pathGap q k) ε` sweeps (`2Ds` layers) in a brick order has weak
`k`-error at most `ε`, for `0 < ε ≤ 1/2`. This is `WeakBrickworkSweepsLogGap` without the hypothesis
`0 < pathGap q k`. -/
def WeakBrickworkSweepsLogGapPos : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    weakLogNmid L D q k (pathGap q k) ε ≤ s →
    WeakErrLe (lawAvg (q := q) S) k ε

/-- **Weak `k`-designs from i.i.d. random edges, cut form.** Let `w` be a probability vector on the ordered pairs
whose cuts all have weight at least `c > 0` (`IsCutBoundE w c`). Then
`T ≥ (randEdgeC q k (pathGap q k) / c) log(n k log q / ε²)` i.i.d. gates on edges drawn from `w` have weak
`k`-error at most `ε`. This is `WeakRandomEdgeCutGap` without the hypothesis `0 < pathGap q k`. -/
def WeakRandomEdgeCutGapPos : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → 0 < c → IsCutBoundE w c →
    randEdgeC q k (pathGap q k) / c * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T →
    WeakErrLe (iidLawW n q w T) k ε

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows, routed count.** Every schedule on `n ≥ 2` sites
with `weakLogNarbR n q k g (pathGap q k) ε` disjoint windows that are `g`-sweeps has weak `k`-error at most `ε`,
for `0 < ε ≤ 1/2`. This is `WeakGSweepLogGapR` without the hypothesis `0 < pathGap q k`. -/
def WeakGSweepLogGapRPos : Prop :=
  ∀ (n q k g M : ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 →
    HasWindows S (weakLogNarbR n q k g (pathGap q k) ε) (IsGSweep g) →
    WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
