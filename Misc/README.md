# Misc

Results that are proved and still compile but are not on the main line of the repository. Most were superseded
by an asymptotically better result elsewhere in the repository; the rest are side projects or special cases.
Rule used for the sort (owner, 2026-12-13): a result with better constants but worse asymptotics than another
result goes here; constants alone do not keep a result in the main line.

## Layout and build

- A file that was `<Group>/<Lib>/<Path>.lean` (module `<Lib>.<Path>`) is now `Misc/<Lib>/<Path>.lean`, module
  `Misc.<Lib>.<Path>`. Namespaces and declaration names did not change.
- `lake build Misc` builds everything here (not a default target). `lake build MiscAudit` prints the axioms of the
  results here; those `#print axioms` lines were moved out of `Audit.lean`, `HeadlineAudit.lean` and
  `Designs/K2/BlockEquilibrationAudit.lean`.
- Files here may import the main line; nothing outside `Misc/` imports `Misc`.
- Statement files that moved here are no longer part of the audit surface of the main line.

## Contents

| Folder / files | What it proves | Why it is here |
|---|---|---|
| `NewEigenvalues/` (whole library) | Spectral facts about the moment operator of the 3-site, q = 2 brickwork (positivity, beta integrals, arcsine law, kernels) | Side project; the main theorems of its note are not formalized; nothing imports it |
| `PcgLean/` (whole library) | L^p → L² bound for the perfect-matching ensemble on a ring (`PCG.thm11`, conditional on Conjecture A; `PCG.thm11_q2`, unconditional at q = 2 by a checked certificate) | Side project from an outside line of work; not connected to the rest |
| `BrickworkGap/Staircase/` | Parts of Section 3 of arXiv 2411.13739 (staircase eigenvalue bound) | Unfinished: Lemma 17 and Theorem 19 are not assembled. `Blocks.lean` does not compile (it was never built before the move: nothing imported it) and is left out of the `Misc` umbrella |
| `BrauerLevels/SmallQ/` | Structural and no-go results for q < t (no block-adapted basis) | Side results; the main Brauer-level theorems do not use them |
| `BlockEquilibration/WallCost*` | Wall-cost refinement of the relative-error window bound, explicit brickwork and hypercube ratios, counterexamples on gate order; `BrickworkCircuitStatement`, `BrickworkLowerStatement` (with `BrickworkLower/`, `Quantum/Brickwork*`): the 1D brickwork ratio for the circuit, and a lower bound on its relative error with exact finite-`n` amplitudes | Refinement nothing downstream uses |
| `Sharpenings/RandomEdge*` | Random edges with better constants (`twoDesignRandomEdgesSharp`, `twoDesignExpansionSharp`, `twoDesignAllToAllSharp`, `twoDesignStarSharp`), from the profile bound `profileAbar`, `strongDesignRandomEdgeProfile` | `twoDesignRandomEdges` and its corollaries go through the core criteria |
| `Sharpenings/BrickworkSpeed*` | One-dimensional brickwork in depth `L (q² + 1)/(q² − 1) + O(√(L log(L/ε)) + log(L/ε))`, `5L/3` for qubits (`twoDesignBrickworkLineSpeed`, `twoDesignBrickworkLineRate`) | `twoDesignBrickworkLine` goes through the core criteria |
| `Sharpenings/Grid2D*` | Brickwork on the `L × L` grid in `9 L + 9 log(L²/ε)` periods of four layers (`twoDesignGrid2Windows`, `twoDesignGrid2Brickwork`) | `twoDesignBrickwork` holds in every dimension and goes through the core criteria |
| `Sharpenings/Connectivity*` | The connectivity criterion with advantage `n(n − 1)/2 · (1 − c γ (1 − γ/4))^R`, `γ = ((q − 1)/(q + 1))²` (`connectivityPairs`): for qubits `(9.3/c) log(n²/(2ε))` blocks instead of `(18/c) log(n/ε)` | `connectivityTheorem` has the simpler proof and the smaller `log n` term |
| `Sharpenings/ColouringRate*` | The relative-error criterion in terms of random two-colourings of the parts of a partition: `(10.5/α) log(61n/ε) + 2` blocks for qubits (`colouringCriterionQubit`), `8.5 log(17.2n/ε)` always connected blocks (`connectedCriterionQubit`), and `α/2 ≤ κ ≤ 2.4 α` for the crossing rate `κ` | `relativeCriterion` has the simpler condition; at equal rates `κ = α` it has about the same coefficient of `log(1/ε)` and twice that of `log n`, and neither bound is smaller for every block |
| `Sharpenings/PairsStar*` | `(9/2) n log(8n/ε)` random pairs (`twoDesignAllToAllHalf`), `9 (n − 1) log(5n/ε)` random edges of a star (`twoDesignStarHalf`), a sharper bound for queries in the same direction (`twoDesignSameSharp`) | `twoDesignAllToAll`, `twoDesignStar` go through the core criteria |
| `Sharpenings/Universal*` | Any architecture in `3.11 n + O(log(n/ε))` connected windows (`strongDesignUniversalSharp`), one-dimensional brickwork in depth `6.22 L + O(log(L/ε))` (`twoDesignBrickworkLineSharp`) | `strongDesignUniversal`, `twoDesignBrickworkLine` go through the core criteria |
| `Sharpenings/{Wall, BlockFree, Expansion, Hypercube}*` | Counts from the wall time (`strongDesignWall`), without blocks (`strongDesignBlockFree`), for expanding blocks (`strongDesignExpansion`, `strongDesignHypercube`) | Covered by `blockCriterion` and `wallBlocks` up to constants |
| `Architectures/CompleteGraph/`, `Architectures/RandomEdges/Window*`, `StrongKDesign/RandomEdge/Window/` | All-to-all with a designed schedule (`completeKDesignLogGap`); two cliques joined by few edges (`windowTwoPart`) | Special cases, not needed on the main line |
| `Architectures/Sweeps/MatchingProfile*` | Sweeps counted by the matching profile weight `W_G` (`matchingProfileK2`, `matchingProfileSweepK`) | `profileK2` uses edge boundaries |
| `Sharpenings/InfluenceBlocks*` | `influenceBlocksSharp`: independent blocks with all pair influences at least `c`, with rates that depend on `q` and on the query directions in place of `1 − c/18` | `influenceBlocks` has a simpler statement and is a corollary of the two core criteria |
| `Sharpenings/TreeDesign*` | `strongDesignTreeSharp`: `(treeTau + 1)(5/2 log(n/ε) + 1)` random edges of a tree | `strongDesignTree` has `100 · treeTau · log(n/ε)` and goes through the core criteria |
| `Sharpenings/PoissonHit` | `annAdvantage_le_of_poisson_hit`: a hitting time in continuous time gives a strong 2-design directly | The main line uses a fixed number of gates and the influence criterion |
| `StrongDesign/{Theorem3a, Theorem3b*, Coins, StrongAssembly, WindowLists, StrongStatement, ProofStrong}`, `StrongDesign/DepthStatement` | Depth bounds from the number of connected windows (`theorem3a`) and from cut sizes (`theorem3b`, `corollary3b`, `strongDesignTheorem`) | The core criteria (`blockCriterion`, `wallBlocks`) cover them up to constants |
| `StrongDesign/{TheoremV*, WallProof}`, `Architectures/Matchings/{MatchingLayer, TheoremVMatch}` | Older block theorem for fixed blocks (`theoremV`), random perfect matchings (`randomMatchings`), the wall version of Theorem 3b | `theoremVAvg` (the same bound for independent random blocks), `theoremW` (sweeps of a bounded-degree graph); `twoDesignMatchings`; `wallBlocks` |
| `StrongDesign/RandomEdge/{Hit, Restart}*`, `.../FillStatement` | Random edges from a hitting time or a fill time (`strongDesignRandomEdgeHit`, `strongDesignRandomEdgeFill`) | `influenceBlocks` and `annAdvantage_le_of_hit` (`StrongDesign/Core/`) |
| `StrongDesign/RandomEdge/{TheoremU, Statement, StrongStatement, ProofStrong, Proof}`, `StrongKDesign/RandomEdge/Exp/IidK2W` | Random edges from the sparsest cut (`strongDesignRandomEdge`, `k2_iidLawW`), and the general bound behind it (`theoremU`) | `annAdvantage_le_of_cutW_min` and `k2_iidLawW_min` (any edge weights), `twoDesignRandomEdges` (uniform edges of a graph); for `theoremU`, `theoremU_aux` and `strongDesignRandomEdgeVol` |
| `Architectures/Grid/` | Two-dimensional grid (`strongDesignGrid`, `gridBrickwork`, `lightconeGrid`); brickwork in `D` dimensions with larger constants (`gridDBrickwork`, `gridDBrickworkDepthMeas`) | `twoDesignBrickworkWindows`, `twoDesignBrickwork`, `gridDLightcone` |
| `StrongDesign/Theorem4*` | Strong 2-design depth for g-windows (`StrongDesign.theorem4`) | Beaten by `TheoremW` / `StrongDesignBoundedDegree`.  |
| `StrongKDesign/LargeQ{Proof,Arith}` | Strong k-designs for q ≥ 8k(k−1), forward-only or backward-only queries | Assumes an unproved relative-design hypothesis (`LargeQSandwich`) |
| `StrongKDesign/RandomLayer/` | All-to-all strong k-design, first route (`allToAllKDesignGap`, depth ~ n log³n · Λ²) | Beaten by `randomEdgeAllToAll` (n log(n/ε)) |
| `Architectures/AllToAll/`, `StrongKDesign/RandomEdge/{Annealed, Witness}/`, `StrongKDesign/Witness/` | All-to-all strong k-designs with explicit constants: `allToAllKDesignAnnealed` (n log² n), `allToAllKDesignWitness` (n log n for large n) | `randomEdgeAllToAll` has n log(n/ε) gates at every n; its explicit constant (`randomEdgeAllToAllConst`) is far larger |
| `Architectures/Star/` | Star, explicit constants, large n (`starKDesignWitness`) | `randomEdgeStar` |
| `Architectures/Expander/RandomEdgeExp*`, `Architectures/RandomEdges/RandomEdgeExpanderFree`, `StrongKDesign/RandomEdge/Exp/` | Random edges of an expander, explicit constants (`randomEdgeExpanderKGapAll`) | `randomEdgeExpansion` |
| `Architectures/RandomEdges/{RandomEdgeGraph*, RandomEdgeSingle*, RandomEdgeCut*, RandomEdgeExp/}` | Random edges of any connected graph, explicit constants: a 2-design count at a smaller error plus a middle term (`randomEdgeGraphKLift`, `randomEdgeGraphKLiftSingle`, `randomEdgeGraphKLiftCut`, `randomEdgeGraphKGapCut`, `randomEdgeGraphKGapDeg`) | `randomEdgeMatchedLog` has the same error on both sides; `randomEdgeExpansion` and `randomEdgeDiam` replace the gate counts |
| `Architectures/RandomEdges/Matched*` | Earlier matched reductions from k to 2, with explicit constants or extra logarithms (`randomEdgeStrongMatched{,Range,Poly}`, `randomEdgeMatchedDeg`, `randomEdgeUpperDeg`, `randomEdgeMatchedExpander{,Const,Same}`, `randomEdgeMatchedComplete{,Const}`) | `randomEdgeMatchedLog`, `randomEdgeMatchedDegAny`, `randomEdgeMatchedExpanderEx`, `randomEdgeMatchedAllToAllEx` |
| `StrongKDesign/ArbGap{Statement,Free,RouteStatement,RouteFree}` | General-architecture and row statements with middle counts `Narb` and `NarbR` (`ArbWindowsKGap(R)`, `PathRowKGap(R)`, `ExpanderRowKGap(R)`, `PathStairKGap(R)`, `PathBrickKGap(R)`) | `NarbP` (`ArbGapPinchStatement.lean`) is better in k on the log²n term with the same order in n, ε |
| `StrongKDesign/WeakLogRoute*`, `Architectures/Brickwork/WeakLog*`, `StrongKDesign/RandomEdge/{Assembly, WeakCut}` | Weak additive k-designs with explicit constants: O(log(n/ε)) windows or brickwork sweeps (`weakGSweepLogGapR`, `weakBrickworkSweepsLogGap`), O(log(n/ε)/c) random edges (`weakRandomEdgeCutGap`) | `relKDesign` and `relRandomEdge` have the same order in n and ε for the stronger relative error, on every architecture and without the factor g² of the first two; their constants are existential |
| `Architectures/Expander/ExpanderSweep*` | One sweep of an expander, repeated: O(log² n) repetitions, O(log n) for large n (`expanderKSweepGap`) | `sweepExpanderK` has O(log n) sweeps at every n |
| `Architectures/Sweeps/`, `Architectures/Matchings/`, `StrongKDesign/{Chosen, IntervalProj, Matching}/` | Versions of the k log(2k) theorems whose constant may depend on k: `periodicDesignFixedK`, `row{Diam, PathCycle, Tree, DaryTree, Expander, Grid}FixedK`, `Chosen.chosenRow{Tree, Expander, Complete}FixedK`, `Chosen.chosenDesignGap`, `matchingDesignGap`, `IntervalProj.weakRelSweepGap` | They follow from the theorems without the suffix, whose constants do not depend on k |
| `StrongKDesign/WeakProof` | Weak additive k-designs in O(log²(n/ε)) sweeps (`weakGSweepGap`, `weakBrickworkSweepsGap`) | The single-log versions (`WeakLog*`) are asymptotically better. |
| `ExactEntropy/{VarianceConditional*, VarianceUnconditional*, VarianceThetaFree*, PoincareBridge, ThetaFree/VarianceBound, Variance/Moment*}`, `ExactEntropy/Conc{,ThetaFree}Statement`, `EntropyRates/Conc{,ThetaFree}Proof` | Variance bounds Var1, Var2, Var2′ and the concentration bounds `theoremConc`, `theoremConc2` | The log-free variance bound Var3 and `theoremConc3` are asymptotically better (no log² factor) |
| `ExactEntropy/{Proof, Main, MainCleanAll}`, `EntropyRates/{Profiles/Main, Theorem3Proof}` | Theorems 1, 2, 3, 3′ of the mean entropy (rate notes 1–3) | Theorem 4 (`EntropyRates/Proof.lean`) and `theoremMeanAllTau` are asymptotically better. |
| `Noisy/SingleKrausProof` | `NoisyStatement.Ex_trace_sq_of_P`, a second proof of `Rqc.HaarStep.Ex_trace_sq` | The core proves the same formula directly |

Where only part of a main-line file was superseded, the file here has the same path under `Misc/` and imports the main-line one.

## Superseded or conditional results still in the main line

- `LargeQTheorem` and `LargeQTradeoff` are stated in `Designs/Lift/StrongKDesign/LargeQStatement.lean` and proved here, because they
  assume `LargeQSandwich`.
