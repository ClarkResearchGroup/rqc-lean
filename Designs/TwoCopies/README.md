# Two copies: strong 2-designs and the voter process

Namespace `StrongDesign`. Paths below are relative to the repository root.

Lean formalization of the notes *Strong additive-error 2-designs: exact reduction and depth bounds*
(`Designs/TwoCopies/note/strong_additive.md`, Sections 0–3) and *detailed proofs for formalization (Theorems 3a, 3b, 4)*
(`Designs/TwoCopies/note/depth_proofs.md`), and the follow-ups *One Lyapunov function for the voter bound on every graph* (`Designs/TwoCopies/note/unified.md`)
and *Strong additive 2-designs when edges are sampled i.i.d.* (`Designs/TwoCopies/note/random_edges.md`), and *Strong 2-designs in measurable error* (`Designs/TwoCopies/note/measurable_error.md`): the project's strong additive error
`ε_str` is the measurable error `Err_2` of arXiv:2608.13491 (half norm), and every strong-design theorem holds for
all two-query combs.

Every Prop of the Statement files is proved; all print
`[propext, Classical.choice, Quot.sound]` (`lake build Audit`, or `scripts/leancheck.sh` on a file with the
`#print axioms` lines). Sections 6–9 of the first note (star counterexample, numerics, open problems) are not
formalized.

## Statement files (audit surface; Mathlib only)

The theorems for two copies that the main results name are stated in `Results/Strong/Additive/SecondMoments/` and
`Results/Weak/Relative/SecondMoments.lean`; see [Results/README.md](../../Results/README.md). The files below hold the definitions and the
statements of intermediate results.

| File | Props |
|---|---|
| `Designs/Model/TwoQueries/CriteriaStatement.lean` | definitions of random schedules, `advantage` and `influence`, and variants of the two criteria: `InfluenceLowerSet` (a set of target sites), `InfluenceIndependent` (the pair influences do not depend on the operator), `ConnectivityWindows` (blocks that connect all sites with probability one), `InfluenceBlocks` (`R` blocks with pair influences `≥ c`: advantage at most `n²(1 − c/18)^R` for every two queries, a corollary of both criteria). The criteria `InfluenceUpper`, `InfluenceLower`, `ConnectivityTheorem` are in `Results/Strong/Additive/SecondMoments/Criteria.lean` |
| `Designs/TwoCopies/ConflictCounts/BlockCriterionStatement.lean` | independent blocks, fixed or random: the condition `Charges`, `BlockCriterionTypical` (one sampled schedule), and the special cases `WallBlocks`, `SweepBoundary` (sweeps of a graph, in terms of its edge boundaries), `RandomEdgeBoundary`. `BlockCriterion` and `InfluenceTime` are in `Results/Strong/Additive/SecondMoments/Criteria.lean` |
| `Designs/Weak/Relative/SecondMoments/CriterionStatement.lean` | weak 2-designs with relative error (two copies only; nothing here is about higher `k`). The crossing rate `κ(B)` of a random block (`CrossesJointly`, `crossingRate`), the two-copy channel and `MomentLe`, `MomentGe`, `RelativeCriterionQubit` (`(10/κ) log(27n²/ε) + 2` blocks), and bounds on `κ`: `CrossingRateConnected`, `CrossingRateEdge`, `CrossingRateThinned`. `RelativeCriterion` and `RelativeConverse` are in `Results/Weak/Relative/SecondMoments.lean` |
| `Designs/Model/TwoQueries/Statement.lean` | `HaarPauliTwirl`, `CircuitPauliTwirl` (Lemmas 1–2), `Theorem1Mixed` (best mixed-type advantage is exactly `τ(S)` or `τ(S^rev)`, attained), `Theorem1Same` (relative error bounds same-type experiments), `SupportLumping`, `Theorem2` (`α/(2n) − q^{−2n} ≤ τ ≤ ∑_y α_y ≤ n α`) |
| `Designs/Model/TwoQueries/WindowStatement.lean` | definitions only: windows (`IsWindow`, `HasWindows`), `alphaFrom`, `MatchingBound`, `sigmaF`. The depth bounds `Theorem3a`, `Theorem3b`, `Theorem3b'`, their corollaries and `Theorem4` are in `Misc/Designs/StrongDesign/DepthStatement.lean` |
| `Designs/Model/TwoQueries/WeightStatement.lean` | the weights `k_o(z) = λ^{−dist(o, z)}`, `OmegaDegree` (`Ω_o ≤ 1 + Δ/(λ−Δ+1)`), `TheoremW` (`R` blocks each firing every edge of `G`, extra `G`-gates anywhere: `α ≤ Ω² λ^{diam}(1−ρ)^R`), `TheoremWTau` (explicit threshold for `τ(S), τ(S^rev) ≤ ε`, maximum degree `Δ < q² + 1`) |
| `Designs/Model/TwoQueries/RandomEdgeStatement.lean` | i.i.d. edges: `AnnealedReduction` (mixed advantage `≤ ∑_y ᾱ_y(T)`) and the annealed voter model. `TheoremU` and its explicit forms, `LemmaA` and `LemmaBb` (`Potential/Statement.lean`), and the complete-graph bounds `PropR1`, `PropR4`, `CompleteK1`, are in `Misc/Designs/StrongDesign/` |
| `Designs/Model/TwoQueries/SameTypeTimeStatement.lean` | definitions only: the same-type thresholds `randSameTime`, `randSameTimeCut`. The theorems with a sparsest-cut constant (`StrongDesignRandomEdge`) and with a degree bound (`StrongDesignRandomEdgeDeg`) are in `Misc/Designs/StrongDesign/` |
| `Designs/Strong/Additive/SecondMoments/RandomEdges/VolumeStatement.lean` | i.i.d. edges with a volume bound in place of the degree bound: `TheoremUVolTau` (mixed types) and `StrongDesignRandomEdgeVol` (all four query-type pairs) for a connected graph with `Ω ≥ volW G λ o = ∑_z λ^{−dist(o, z)}` for every `o`, `1 ≤ λ < q²`: the thresholds of `TheoremUTau` and `StrongDesignRandomEdgeDeg` with `Ω` in place of `omegaDeg λ Δ`; no degree condition, of the same order as the degree version when `Ω` is bounded (sphere growth below `λ^r`, e.g. lattices of any dimension) |
| `Designs/Model/TwoQueries/DesignStatement.lean` | `SameTypeWindows` (`R ≥ (2/log((q+1)²/(4q)))(log n + log(1/ε))` connected windows bound every same-type experiment, through `BlockEquilibration.designCorollary`), `StrongDesignBoundedDegree` (hypotheses of `TheoremWTau` and the same-type count): every two-query experiment has advantage `≤ ε`. `StrongDesignUniversal` (any windows, from `WallBlocks`) is in `Results/Strong/Additive/SecondMoments/Criteria.lean`; a sharper count is in `Misc/Designs/Sharpenings/` |
| `Designs/TwoCopies/ConflictCounts/WallCostStatement.lean` | definitions only: `minConf` (fewest conflicts on any voter path through a block), `wallCost` (both orientations), used by `WallBlocks`. The wall-time and block-free theorems are in `Misc/Designs/Sharpenings/` |
| `Designs/Graphs/GridDStatement.lean` | definitions only: the `D`-dimensional grid and its brickwork (`gridDAdj`, `IsGridDWindow`, `brickGate`, `brickLayer`, `brickwork`, `IsBrickOrder`), used by `StrongKDesign`. The upper bound `TwoDesignBrickwork` is in `Results/Strong/Additive/SecondMoments/Sweeps/Architectures.lean`, the lower bounds are `GridDBrickworkDepthLower` (`Results/LowerBounds/Geometry.lean`) and `GridDLightcone` (`Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLowerStatement.lean`) |
| `Designs/Model/TwoQueries/LightConeStatement.lean` | matching lower bounds: `LightconeLowerBound` (the backward lightcone of a site misses a site ⇒ `τ(S) ≥ 1 − q^{−2}`), `LightconeExperiment` (then some mixed-type experiment has advantage `≥ 1 − q^{−2}`), `LightconeGraph` (gates on a graph, depth below a graph distance), `LightconeLogDepth` (any architecture, `2^depth < n`) |
| `Designs/TwoCopies/MeasurableError/Statement.lean` | measurable error (`Designs/TwoCopies/note/measurable_error.md`, arXiv:2608.13491 Eq. (4)): `Comb` (ancilla, input state, any trace-preserving channel between the two queries, finite POVM), `measErr` (total variation of the outcome laws); `MeasurableEquivalence` (bounds on `advantage` over `Experiment`s and on `measErr` over combs are the same), `AnnMeasurableReduction` (i.i.d. edges), and the strong-design theorems in measurable error (`StrongDesignUniversalMeas`, `StrongDesignBoundedDegreeMeas`, conclusion `MeasErrLe`) |

Each Prop `Foo` is proved by a theorem `foo`: `theorem1Mixed` and `theorem2` in `Designs/TwoCopies/VoterReduction/ReductionProof.lean`, `theorem1Same` in
`VoterReduction/SameTypes.lean`, `connectivityTheorem` and the influence criterion in `Criteria/CriteriaProof.lean`, `blockCriterion` and `randomEdgeBoundary` in
`ConflictCounts/BlockCriterionProof.lean`; the section "Layout" says what the other files prove. The criteria for
relative error are proved in `Designs/Weak/Relative/SecondMoments/CriterionProof.lean` (`relativeCriterion`, `relativeCriterionQubit`), the converse
in `Designs/Weak/Relative/SecondMoments/Converse.lean` and the bounds on the crossing rate in `Designs/Weak/Relative/SecondMoments/CrossingRate.lean`.

## Modelling choices

- Sites `Fin n`, register basis `Fin n → Fin q`; a schedule is `S : Fin L → Edge n` (ordered pairs of distinct
  sites) in firing order, `U = U_L ⋯ U_1`, gates i.i.d. Haar on `U(q²)`.
- An experiment has an ancilla type `α`, a state `ρ`, a unitary `V` between the two queries and a two-outcome effect
  `E`; the advantage is `|E_S tr(E σ_U) − E_Haar tr(E σ_U)|`. The sup over `E` is the trace distance, so no trace norm
  is needed.
- Relative error (`RelErr`) is stated as Loewner bounds on the Choi matrix `E[vec(U⊗U) vec(U⊗U)†]`.
- The voter model is a matrix product of one-gate kernels (`voterKernel`); `Designs/TwoCopies/VoterReduction/Coins.lean` rewrites it as an expectation
  over gate coins, `Misc/Designs/StrongDesign/Theorem3bRun.lean` as one over conflict-indexed coins (Lemma I).

## Layout

File names in a row are relative to the folder above the table.

`Designs/Model/TwoQueries/`:

| Files | Content |
|---|---|
| `CircuitMeasure` | probability instances, continuity of the circuit, integrability |
| `GateTwirl`, `CircuitTwirl` | Lemma 1 on two sites, the pair kernel, Lemma 2 |
| `WindowLists` | `Grid.HW` (list form of `HasWindows`), `Grid.everyTouched_of` |

`Designs/TwoCopies/VoterReduction/`:

| Files | Content |
|---|---|
| `Mixed*` (14 files) | Theorem 1, mixed types: four base cases and complex conjugation of experiments |
| `SameTypes` | Theorem 1, same types |
| `SupportChain`, `SupportChainDefs` | `K_S` lumps onto supports; `τ = tauSupp` |
| `VoterCoupling`, `VoterBounds` | graphical representation, duality (3.1), the sandwich of Theorem 2 |
| `Coins` | coin model of the voter; the number of inactive sites |
| `ReductionProof` | the theorems of `Designs/Model/TwoQueries/Statement.lean` |
| `LightConeProof` | the theorems of `Designs/Model/TwoQueries/LightConeStatement.lean` |
| `ConnectedBlocksWindows`, `ConnectedBlocksBridge` | schedules, windows, gate and global Haar measures and the Choi matrix of `Designs/TwoCopies/ConnectedBlocks/` matched with ours; `RelErr` from `designCorollary` |

`Designs/TwoCopies/Criteria/`, the two criteria:

| Files | Content |
|---|---|
| `ScheduleAverages` | expectations over random schedules |
| `OperatorInfluence` | operator influence = voter probability |
| `InfluenceDecay` | influence deficit and its decay over blocks, reversal |
| `MixedLower` | the experiment for the lower bound |
| `SameKernel`, `ClassValue`, `SameValue` | same directions: the advantage is at most an expected number of classes minus one (`sameVal`); this number is at most a sum with one term per class (`oneClassVal`), so a bound for every single set of sites shows that a random schedule contracts it; blocks that cross every cut do, and so does a random perfect matching (`Designs/Strong/Additive/SecondMoments/Matchings/Sharp/SameDirection`) |
| `CriteriaProof` | the influence and connectivity criteria and the theorems of `Designs/Model/TwoQueries/CriteriaStatement.lean` |
| `RandomEdgeReduction`, `RandomEdgeLyapunov` | the i.i.d. ensemble as an average over schedules, Lyapunov lemma for the annealed voter |
| `RandomEdgeSameTypes` | the output state as a linear function of the Choi matrix, the complementary outcome. The same-type bound for i.i.d. edges through Theorem R is in `Misc/Designs/StrongDesign/RandomEdge/` |
| `RandomEdgePowers`, `HittingRate` | monotonicity and powers of the annealed voter; the rate of the contraction for the number of inactive sites. The 2-design theorems from a fill time or a hitting time are in `Misc/Designs/StrongDesign/RandomEdge/` |

`Designs/TwoCopies/ConflictCounts/`, independent blocks:

| Files | Content |
|---|---|
| `Tail` | the voter model from one site is not absorbed with probability at most `exp(G/2 − βR/9)` |
| `Conflicts` | conflicts of a sweep; the wall cost is at least the number of pairwise disjoint gates in conflict |
| `WallCost` | minimum conflicts along paths |
| `PairAveraging` | the wall cost is at least `(1 − θ) min(\|A\|, n − \|A\|)` if repeated averaging over the gates brings values in `[0, 1]` to within `θ` of each other |
| `WindowTools`, `FixedSchedule` | tools for windows; blocks of a fixed schedule |
| `BlockCriterionProof` | `blockCriterion`, `influenceTime` and the theorems of `BlockCriterionStatement.lean` |

`Designs/TwoCopies/WeightFunction/`:

| Files | Content |
|---|---|
| `WeightOneGate`, `VolumeFromDegree` | facts about the weights `λ^{−dist(o, z)}` and the constants; sphere sizes and the volume bound |
| `MovingWeights` | the bound behind all results that depend on the diameter: for the best centre `o`, the expected weight of the inactive sites decreases by the factor `1 − κ`, `κ = (q² − λ)/((q² + λ) Ω)`, when a gate acts on every edge of a graph (`window_le`), and by `1 − κ w_min` for one random edge (`edge_le`) |
| `WeightWindows` | Theorem W: windows of a fixed schedule |
| `WeightRandomEdges`, `CutConstants` | the same for i.i.d. edges (`randomEdge_inactive`); `wmin_le_cutW` |
| `WindowDesigns` | the strong-design theorems of `Designs/Model/TwoQueries/DesignStatement.lean`, through the two criteria |

`Designs/TwoCopies/FlipRatio/`, relative error for two copies on any graph:

| Files | Content |
|---|---|
| `OneGate` | a function of the site labels whose value changes at most by a given factor when both signs of a pair are flipped; how a gate improves this factor for the pairs that share a site with it |
| `CircuitBound` | from these ratios to `MomentBetween`, the two-sided bound on the two-copy moment. Used for one-dimensional brickwork in `Designs/Weak/Relative/SecondMoments/Brickwork/` |

`Designs/TwoCopies/SupportCoupling/`, one forward and one backward query, any random schedule:

| Files | Content |
|---|---|
| `Rows` | for every experiment, weights on the starting strings that do not depend on the schedule and bound its advantage |
| `Coupling` | the two chains run together, and the probability that they end differently (`siteLag`, `siteGap`) |
| `Criterion` | the advantage is at most twice that probability plus the probability that some site is untouched. The schedule is averaged before the worst starting site is taken |

Other folders:

| Files | Content |
|---|---|
| `Designs/TwoCopies/MeasurableError/Proof` | the dilated experiment `dilExp` of a comb (unitary dilation `RqcLean/Channel/Dilation`), subset sums of a total variation, the measurable-error theorems |
| `Designs/Graphs/BfsTree` | breadth-first tree, subtree weights |
| `Designs/Graphs/FamilyWeights`, `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/{Block, Families, Proof}` | a schedule chosen for the graph (`twoDesignChosen`): weights on a rooted tree; one block of gates on a few sites; consensus in rounds of blocks; the schedule and its depth. The construction is described below |
| `Designs/Graphs/{GridDAdj, GridDBrick}` | adjacency and windows of the `D`-dimensional grid; brickwork layers and their windows (the grid proofs and the isoperimetry are in `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/`) |
| `Designs/Strong/Additive/SecondMoments/RandomEdges/{CutBoundary, HittingBound, Volume}` | random edges: same directions, from a lower bound on every cut; from a hitting bound at a fixed number of gates (`annAdvantage_le_of_hit`); the two theorems of `VolumeStatement.lean`, through the two criteria |
| `Designs/Weak/Relative/SecondMoments/{CriterionProof, Merges, CrossingRate, SignChain/JointBlocks, ChannelComparison, Converse}` | the relative-error criterion for two copies: merging of parts along a gate list; the crossing rate and the one-block potential estimate; the sign chain as a process on signed partitions; the comparison of the two-copy channel with Haar in the completely positive order; the converse |
| `Misc/Designs/StrongDesign/` | the potential `1/(m₀ + M_o)` and what is proved with it (`Potential/`, `TheoremV*`, `RandomEdge/TheoremU`); the older depth bounds and their tools (`Theorem3a`, `Theorem3b*`, `Theorem4*`, `WallProof`; `TheoremVMatch` is in `Misc/Designs/Architectures/Matchings/`); Propositions R1 and R4 (`PropR`); the complete-graph bound K1 (`CompleteK1`) |

Core additions: `RqcLean/Pauli/Weyl.lean` (Weyl/Pauli basis), `RqcLean/Haar/PauliTwirl.lean` (Haar twirl in an
orthogonal unitary basis, lift to an extra tensor factor), `RqcLean/Channel/Dilation.lean` (unitary dilation of a Kraus
family on a system with an ancilla).

### The schedule chosen for a graph (`twoDesignChosen`)

Take a breadth-first spanning tree of the graph. The family of a site is the site with its children in the tree, so a
family has at most `Δ + 1` sites, and the graph connects them. A block repeats sweeps of the edges inside one family, a
number of times that depends only on `q` and `Δ`. A block that starts with at least one active site ends with all of its
sites active, except with a probability that decreases as `q^{-2r}` in the number `r` of active sites at the start.
Families of sites at even depth are disjoint, and so are those of sites at odd depth. One round runs all blocks of even
depth in parallel, then all blocks of odd depth.

To count the rounds, fix a centre `o` and give each site a weight that depends on its tree path to `o`: in every family,
all members except the one closest to `o` have the same weight, and together half of the weight of that one. The total
weight is at most 3. For the centre with the smallest relative weight of inactive sites, a fixed fraction of this weight
lies in families that have active and inactive sites, and one round activates a fixed fraction of it. So each round
multiplies the smallest relative weight by at most `31/32` in expectation. It is at least `(2Δ)^{-2 diam G}/3` before
consensus, which gives a depth of order `diam G + log (n/ε)`.

## Deviations from the notes

- Theorem 1 mixed: the four non-base type pairs come from complex conjugation of the experiment, not from transposition
  of the ensemble.
- Of the estimates in "What transfers" of `random_edges.md`, only the upper bound `ε_mix(E_T) ≤ ∑_y ᾱ_y` is in Lean for
  the i.i.d. ensemble (`AnnealedReduction`). It holds for every schedule (an untouched site `y` has `α_y = 1`). The
  comparison of `ε_mix(E_T)` with `max TV(K̄^T(P, ·), uniform)`, which are equal only up to the probability of an untouched
  site, is not formalized in this form.
- Theorem W: the gain per conflict is bounded with `(m₀ + Ω_o)²` for the minimising centre `o` (the note writes
  `m₀ + M ≤ m₀ + Ω_o`; with `Ω_max` the factors do not cancel). The stated `ρ` is unchanged.

- Wall profile (`note/wall_profile.md`): `minConf` is the least number of conflicts on any voter path through the block, which
  reproduces the note's constant 27 (`WallTheorem` in `Misc/Designs/Sharpenings/WallStatement.lean`). Sections 1–3 of the
  original note, which define the wall cost `m_W(A)`, are not in the copy here and are not formalized. The spectral lower
  bound on the profile is not formalized.

## Not formalized

The star counterexample (Section 6 of the strong-additive note), the expansion of random graphs, and from `random_edges.md`: R2 and R3
(comparison with a birth–death chain), K2 (sharp constants for queries in the same direction on the complete graph), the exact values and
the cutoff conjecture.

Some results of the notes are proved by another route or in another form. Grids: `twoDesignBrickwork` and
`twoDesignBrickworkWindows`, with their own isoperimetric inequality in place of Bollobás–Leader. Graphs with a given edge boundary:
`sweepBoundary`. Bounded growth in place of bounded degree: `theoremW` with a volume bound and `strongDesignRandomEdgeVol`. R5 (queries in
the same direction): `twoDesignWeak`, with `18 (E/m) log(n/ε)` random edges, through `connectivityTheorem`.
 From `unified.md`: the per-graph numerical corollaries (path, binary tree) are instances of
`TheoremUTau` / `TheoremWTau` and are not stated separately.
