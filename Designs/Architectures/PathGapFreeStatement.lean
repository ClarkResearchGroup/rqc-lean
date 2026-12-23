import Architectures.AllToAll.AllToAllAnnealedStatement
import Architectures.AllToAll.AllToAllWitnessStatement
import Architectures.Brickwork.BrickworkGapStatement
import Architectures.Brickwork.WeakLogStatement
import Architectures.CompleteGraph.CompleteLogStatement
import Architectures.Expander.ExpanderLogStatement
import Architectures.Expander.ExpanderSingleLogStatement
import Architectures.Expander.RandomEdgeExpanderStatement
import Architectures.RandomEdges.MatchedConstStatement
import Architectures.RandomEdges.MatchedExpanderStatement
import Architectures.RandomEdges.MatchedLogStatement
import Architectures.RandomEdges.MatchedStatement
import Architectures.RandomEdges.RandomEdgeCutStatement
import Architectures.RandomEdges.RandomEdgeGraphStatement
import Architectures.RandomEdges.RandomEdgeSingleStatement
import Architectures.RandomEdges.WindowStatement
import Architectures.Star.StarStatement
import StrongKDesign.ArbGapPinchStatement
import StrongKDesign.RandomEdge.WeakStatement
import StrongKDesign.WeakLogRouteStatement

/-!
# Strong and weak `k`-designs without a path-gap hypothesis: statements

The headline statements of `Architectures/` and `StrongKDesign/` for `k ≥ 3` (weak designs: `k ≥ 1`) assume
`0 < pathGap q k`. This is a theorem, `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`), for `q ≥ 2` and
`k ≥ 1`. For each headline `X` with that hypothesis, this file states `XPos`: the same statement with the hypothesis
removed. All constants stay explicit in `pathGap q k`; no numerical lower bound for `pathGap q k` is claimed.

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

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in layers.** Brickwork of depth
`T ≥ (k − 1) T₂ + 2D(k − 2) Nmid L D q k (pathGap q k) θ` in a brick order has strong `k`-error at most `ε`,
where `θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))` and
`T₂ = 156 D³ L + 194 D log(L^{2D}/etaMid L D q k θ) + 1024 D` is the depth at which brickwork is a strong
2-design with error `etaMid θ = θ⁴/(64 · 4^k k³ L^D log q)`. This is `BrickworkKDepthGap` without the hypothesis
`0 < pathGap q k`. -/
def BrickworkKDepthGapPos : Prop :=
  ∀ (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L +
        194 * D * Real.log ((L : ℝ) ^ (2 * D) / etaMid L D q k (kTheta 136 ε k)) + 1024 * D) +
        2 * D * ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta 136 ε k) ≤ T →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps** (periods of `2D` layers). Brickwork
of `s ≥ (k − 1)(78 D² L + 97 log(L^{2D}/etaMid L D q k θ) + 512) + (k − 2) Nmid L D q k (pathGap q k) θ` sweeps,
`θ = kTheta 136 ε k`, in a brick order has strong `k`-error at most `ε`. This is `BrickworkKSweepsGap` without
the hypothesis `0 < pathGap q k`. -/
def BrickworkKSweepsGapPos : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L +
        97 * Real.log ((L : ℝ) ^ (2 * D) / etaMid L D q k (kTheta 136 ε k)) + 512) +
        ((k : ℝ) - 2) * Nmid L D q k (pathGap q k) (kTheta 136 ε k) ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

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

/-- **Theorem 1.1 on the complete graph, `k ≥ 3`.** On `K_n` there is a schedule of at most `knDepth` matching
layers with strong `k`-error `≤ ε`. This is `CompleteKDesignLogGap` without the hypothesis `0 < pathGap q k`. -/
def CompleteKDesignLogGapPos : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    ∃ layers : List (List (Edge n)), (∀ l ∈ layers, IsMatchingLayer ⊤ l) ∧
      layers.length ≤ knDepth n q k (pathGap q k) ε ∧
      SErrLe (lawAvg (q := q) (layers.flatten).get) k ε

/-- **Theorem 1.1 on expanders, `k ≥ 3`, given Win's criterion.** On a connected graph `G` with maximum degree
`≤ D` (`D ≥ 2`) and edge expansion `≥ h > 0`, there is a schedule of at most `expDepth` matching layers of `G`
with strong `k`-error `≤ ε`. This is `ExpanderKDesignLogGap` without the hypothesis `0 < pathGap q k`. -/
def ExpanderKDesignLogGapPos : Prop :=
  WinSpanningTree →
  ∀ (n q k D : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ n → 2 ≤ q → 3 ≤ k → 2 ≤ D → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G D → EdgeExpansionGe G h →
    ∃ layers : List (List (Edge n)), (∀ l ∈ layers, IsMatchingLayer G l) ∧
      layers.length ≤ expDepth n q k D h (pathGap q k) ε ∧
      SErrLe (lawAvg (q := q) (layers.flatten).get) k ε

/-- **Middle theorem for graph windows on an expander.** On a connected graph with max degree `≤ d` and edge
expansion `≥ h`, under `SleLarge`, `sleNstar` graph windows bring every sector within the middle target, with
seed accuracy `sleEta`. This is `MiddleGraphGapS` without the hypothesis `0 < pathGap q k`. -/
def MiddleGraphGapSPos : Prop :=
  ∀ (n q k g d : ℕ) (h θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ q → 1 ≤ g → 3 ≤ k → 1 ≤ d → 0 < h → 0 < θ → θ ≤ 1 / 2 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) θ →
    MiddleWinAt n q k (GraphWin G g) θ (sleNstar n q k g d h (pathGap q k) θ) (sleEta n q k d (pathGap q k) θ)

/-- **Theorem 1 (single log on expanders).** On a connected graph with max degree `≤ d` and edge expansion `≥ h`,
under `SleLarge`, every schedule with `R ≥ sleRstar` disjoint consecutive graph windows has strong `k`-error
`≤ ε`. This is `ExpanderGraphKGapS` without the hypothesis `0 < pathGap q k`. -/
def ExpanderGraphKGapSPos : Prop :=
  ∀ (n q k g d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ q → 1 ≤ g → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) (kTheta 136 ε k) →
    HasWindows S R (GraphWin G g) → sleRstar n q k g d h (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Theorem 1′ (every `n ≥ 2`).** As Theorem 1 without `SleLarge`, with `R ≥ sleRmid`. This is
`ExpanderGraphKGapAll` without the hypothesis `0 < pathGap q k`. -/
def ExpanderGraphKGapAllPos : Prop :=
  ∀ (n q k g d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h →
    HasWindows S R (GraphWin G g) → sleRmid n q k g d h (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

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

/-- **Matched reduction with an additive `log n`, random edges of any connected graph.** Let `c` be the edge
connectivity of `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` have strong 2-error at most `θ`, then
`T ≥ C (T₂ + (E/c) log n)` of them have strong `k`-error at most `θ`, with `C` depending on `q` and `k` only.
This is `RandomEdgeMatchedLog` without the hypothesis `0 < pathGap q k`. -/
def RandomEdgeMatchedLogPos : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ →
      C * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction at any bounded degree.** For maximum degree at most `D` and `θ ≤ 1/4`: if `T₂` uniformly
random edges of `G` have strong 2-error at most `θ`, then `T ≥ C T₂` of them have strong `k`-error at most `θ`,
with `C` depending on `q`, `k` and `D` only. This is `RandomEdgeMatchedDegAny` without the hypothesis
`0 < pathGap q k`. -/
def RandomEdgeMatchedDegAnyPos : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ → C * (T₂ : ℝ) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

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

/-- **Matched strong additive reduction, two cliques of `m` sites joined by `β ≥ 1` edges, every accuracy
`θ ≤ 1/4`.** If `T₂` uniformly random edges of `G` give strong 2-error at most `θ`, then every
`T ≥ C exp (C β log m / m) · T₂` gives strong `k`-error at most `θ`, with `C` depending on `q` and `k` only. This
is `WindowMatchedEx` without the hypothesis `0 < pathGap q k`. -/
def WindowMatchedExPos : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] (A : Finset (Fin (2 * m))) (β : ℕ) (θ : ℝ)
      (T₂ T : ℕ),
      1 ≤ m → A.card = m → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) → (∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) →
      ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β → 1 ≤ β → 0 < θ → θ ≤ 1 / 4 →
      SErrLe (iidLawW (2 * m) q (reW G) T₂) 2 θ →
      C * Real.exp (C * (β * Real.log m / m)) * T₂ ≤ T → SErrLe (iidLawW (2 * m) q (reW G) T) k θ

/-- **Sparse case**: if `β log m ≤ a m`, the factor of the reduction is `C exp (C a)`, with `C` depending on `q`
and `k` only. This is `WindowMatchedSparseEx` without the hypothesis `0 < pathGap q k`. -/
def WindowMatchedSparseExPos : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (a : ℝ) (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] (A : Finset (Fin (2 * m))) (β : ℕ)
      (θ : ℝ) (T₂ T : ℕ),
      1 ≤ m → A.card = m → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) → (∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) →
      ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β → 1 ≤ β → β * Real.log m ≤ a * m → 0 < θ → θ ≤ 1 / 4 →
      SErrLe (iidLawW (2 * m) q (reW G) T₂) 2 θ →
      C * Real.exp (C * a) * T₂ ≤ T → SErrLe (iidLawW (2 * m) q (reW G) T) k θ

/-- **Strong `k`-designs from random gates on a star, single logarithm in `n`.** If the system is large
(`witLarge`), a circuit of `T ≥ starDepth n q k (pathGap q k) ε` gates, each Haar-random on `U(q²)` on a
uniformly random ordered edge of the star with centre `c`, all independent, has strong `k`-error at most `ε`.
This is `StarKDesignWitness` without the hypothesis `0 < pathGap q k`. -/
def StarKDesignWitnessPos : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (c : Fin n), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    witLarge n q k (kTheta 136 ε k) → starDepth n q k (pathGap q k) ε ≤ T →
      SErrLe (iidLawW n q (reW (starGraph c)) T) k ε

/-- **Middle theorem for arbitrary `g`-sweeps with pinched levels.** The middle theorem (TEX Theorem 7) holds for
`g`-sweeps with the count `NarbP n q k g (pathGap q k) θ` and the seed accuracy `etaArbP n q k θ`. This is
`MiddleGSweepGapP` without the hypothesis `0 < pathGap q k` (it assumes `2 ≤ q` and `1 ≤ k` instead). -/
def MiddleGSweepGapPPos : Prop :=
  ∀ (n q k g : ℕ), 2 ≤ q → 1 ≤ k →
    MiddleGSweep n q k g (NarbP n q k g (pathGap q k)) (etaArbP n q k)

/-- **TEX Theorem 9, per-block inputs, pinched levels.** A circuit `X`, `B 0`, …, `B (2k − 4)`, `Y` (in firing
order) whose `L` blocks `B (2i)` (`i < k − 1`) have strong 2-error `≤ kEpsTwo 136 ε k` and `m ≤ etaArbP n q k θ`,
and whose `M` blocks `B (2i+1)` (`i < k − 2`) contain `NarbP n q k g (pathGap q k) θ` disjoint consecutive
`g`-sweeps, has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. This is `ArbBlocksKGapP` without the hypothesis
`0 < pathGap q k`. -/
def ArbBlocksKGapPPos : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (B : ℕ → List (Edge n)) (X Y : List (Edge n)) (M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 →
    (∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo 136 ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (etaArbP n q k (kTheta 136 ε k))) →
    (∀ i, i < k - 2 →
      HasWindows (B (2 * i + 1)).get (NarbP n q k g (pathGap q k) (kTheta 136 ε k)) (IsGSweep g)) →
    List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Theorem 9, counted in windows, pinched levels.** If every window of type `P` is a `g`-sweep and
`K2Windows n q P R₂` holds, then a schedule with
`R ≥ (k − 1)(R₂(etaArbP n q k θ) + 1) + (k − 2) NarbP n q k g (pathGap q k) θ` disjoint consecutive windows of
type `P` has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. This is `ArbWindowsKGapP` without the hypothesis
`0 < pathGap q k`. -/
def ArbWindowsKGapPPos : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) →
    0 ≤ R₂ (etaArbP n q k (kTheta 136 ε k)) →
    HasWindows S R P →
    ((k : ℝ) - 1) * (R₂ (etaArbP n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * NarbP n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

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
