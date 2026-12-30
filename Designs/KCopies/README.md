# From strong 2-designs to `k`-designs

Namespace `StrongKDesign`. The proof shows that a circuit made of a strong 2-design, two middle parts and another strong 2-design is a strong
`k`-design, and it counts the gates of the middle parts. This folder holds the steps that do not depend on the architecture; the theorems are proved in
`Designs/Strong/Additive/HigherMoments/`, `Designs/Strong/Relative/` and `Designs/Weak/Relative/HigherMoments/`, and stated in `Results/`
(index: [Results/README.md](../../Results/README.md)). Paths are relative to the repository root.

## Definitions and intermediate errors

The theorems use the operational definitions of `Results/Definitions/`: `IsCoherentDesign`, `IsStrongDesign`, `IsWeakDesign`, `IsRelativeDesign`
and `IsStrongRelativeDesign`, applied to the law of a fixed circuit (`circuitLaw`), of random edges (`randomEdgeLaw`) or of a random
schedule (`scheduleLaw`). The proofs use error bounds for expectation functionals (`Avg n q`, `Designs/Model/ErrorStatement`), which are stated for each word of queries or
each sector. `Designs/Operational/` connects the two:

| Definition | Error in the proofs | File |
|---|---|---|
| `IsCoherentDesign _ k ε` | proved from `AFwdLe` or `AOvlLe` for the two halves of the circuit; implies `IsStrongDesign _ k ε` | `Designs/Operational/Coherent/Doubling`, `Designs/Operational/Coherent/Basic` |
| `IsStrongDesign _ k ε` | equivalent to `SErrLe _ k ε` | `Designs/Operational/Strong`, `Designs/Operational/Graph` (random edges of a graph) |
| `IsWeakDesign _ k ε` | implies `WeakErrLe _ k ε` (parallel queries) | `Designs/Operational/Strong` |
| `IsRelativeDesign _ k ε` | equivalent to `WeakRelLe _ k ε` | `Designs/Operational/Relative` |
| `IsStrongRelativeDesign _ k ε` | equivalent to `StrongRelLe _ k ε` | `Designs/Operational/Relative` |

The middle theorems, the seeds, the lift and the lower bounds in one sector are stated with the errors of the second column.

## The argument

Notation: a strong `k`-design error bounds every adaptive experiment with at most `k` queries to `U`, `Uᵀ`, `U†`, `Ū`. A *sector*
`(p, p')` is the parallel application of `p` copies of `U` and `p'` copies of `Ū`. `θ` is the accuracy asked of a middle part.

1. **2-design blocks.** `Designs/Model/TwoCopies` turns the measurable-error bounds of the namespace `StrongDesign` into the error notions of
   `Designs/Model/ErrorStatement` at `k = 2`.
   `Designs/Operational/TwoQuery`: for every random schedule, `SErrLe _ 2 ε` holds if and only if every two-query experiment has advantage at
   most `ε`.
2. **Middle parts.** After a sufficiently accurate 2-design block, further gates bring every sector with `p + p' ≤ k` within `θ` of
   Haar. The quantity followed is the relative entropy to the Haar-twirled state.
   - *Entropy production.* A stretch of gates lowers the entropy by at least a constant times the sum of the defects of its gates
     (`Designs/KCopies/Step1EntropyGrows/SweepStates`, `Designs/KCopies/Step1EntropyGrows/Production`).
   - *Ordinary sectors* (`p = 0` or `p' = 0`). The path gap bounds the entropy of a block of sites by the gate defects in it
     (`Designs/KCopies/Step3RegionsToAll/Bisection`, `Designs/KCopies/Step2GatesToRegion/VirtualPairs`), and blocks are joined with a gluing inequality (`Designs/Strong/Additive/HigherMoments/Criteria/AdditiveGluing`, `Designs/KCopies/Step3RegionsToAll/Chain`).
   - *Mixed sectors.* The part of the state in which no forward copy is maximally entangled with a conjugate copy is handled like the
     ordinary sectors, using that the 2-design block made the weight of such pairs small (`RqcLean/Haar/Mixed/Pairing`,
     `Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors`). The parts with such pairs are put back together with further gates
     that contract the Hilbert–Schmidt distance to Haar (`Designs/KCopies/Step8PairsBack/Reassembly`).
3. **Lift.** `cascadeLift` (stated in `Results/Strong/Additive/HigherMoments/Criteria.lean`, proved in `Designs/KCopies/TwoHalves/Lift`): if a circuit `S` has error at most `η₁` in every sector with
   `p + p' ≤ k`, and the inverse of a circuit `T` has error at most `η₂` there, then `S` followed by `T` is a coherent `k`-design with error
   `(2k + 1)(√(2η₁) + √(2η₂))`: the experiment may choose the type of each query in superposition. `S` needs at least one gate; there is no
   condition on `n`, `q` or `k`. `ApproxDesign.isCoherentDesign_of_measure` (`Designs/Operational/Coherent/Doubling`) is the same statement for
   two independent random circuits. `sErrLe_of_measure` (`TwoHalves/Proof`) is the version for query types fixed in advance; it holds for
   arbitrary laws, without invariance under a global phase. `quadraticLift` assumes the errors `η₁`, `η₂` in the sectors with
   `p + p' ≤ 2k` and gives three times the square of the bound above, so an error of order `k² (η₁ + η₂)`.
   `isCoherentDesign_cat_of_aOvlLe` gives the same error when `η₁`, `η₂` are overlap errors (`AOvlLe`, `Designs/KCopies/Averages/OverlapError`):
   the averaged output states have purifications with overlap at least `1 − η`. This is a weaker assumption than trace distance `η`. The theorems
   on sweeps use it; the others use `cascadeLift`.
4. **Layout.** `S` is a 2-design block followed by a middle part, and `T` is a middle part followed by a 2-design block, so its inverse has
   the form of step 2. With `cascadeLift` a target `ε` needs middle parts of accuracy `θ = ε²/(8(2k + 1)²)` at order `k`, and for sweeps it needs
   overlap error `ε/(24(2k + 1)²)` at order `2k` (`Designs/KCopies/TwoHalves/Layout`). For random edges
   the two halves have the same law (`Designs/Strong/Additive/HigherMoments/RandomEdges/Cascade`).

An older layout, a recursion over the number of queries with `k − 1` strong 2-design blocks and `k − 2` middle parts, is in
`Misc/Designs/StrongKDesign/` (`Recursion.lean`, `Sandwich/`, `RandomEdge/Exp/IntervalW.lean`).

The path gap enters only in step 2. The middle theorems take a number `Δ > 0` and the hypothesis `PathGapGe q k Δ` that `Δ` is a
lower bound on the gap (`Designs/Model/PathGapStatement`). The final theorems insert `Δ = (q − 1)²/(q² + 1)`, which is the exact gap for `q ≥ 2`,
`k ≥ 2` (`pathGapGe_value` in `Designs/KCopies/Step2GatesToRegion/PathGapValue`, from the library `PathGap`). It does not depend on `k`; the theorems with cost
`k log(2k)` need this. Statements with explicit constants contain this number.

### Folders

The folders `Step1` to `Step8` are all inside item 2 of the argument, the middle parts; `TwoHalves/` is items 3 and 4.

| Folder | Content |
|---|---|
| `Averages/` | Twirls over gates and over regions as conditional expectations; from an entropy bound to the error for parallel queries |
| `Pairs/` | Projections onto maximally entangled pairs of a forward and a conjugate copy |
| `HilbertSchmidt/` | Contraction in Hilbert–Schmidt norm by a sweep; trace moments |
| `Step1EntropyGrows/` | Entropy produced by a stretch of gates, at least a constant times the sum of the defects of the gates |
| `Step2GatesToRegion/` | Path gap: the gates of a connected block of sites control the twirl of the block |
| `Step3RegionsToAll/` | Overlapping blocks are glued to the twirl over all sites |
| `Step4PairsAreRare/` | The weight of maximally entangled pairs is small after a 2-design and stays small under later gates |
| `Step5OneUnitaryOrTwo/` | One unitary shared by the forward and the conjugate copies, compared with two independent ones; the difference is controlled by the defect weighted with pairs |
| `Step6DefectShrinks/` | Effect of one gate on that weighted defect |
| `Step7CloseRecursion/` | Sum over sets of sites and over windows; decay at cost `k log(2k)` |
| `Step8PairsBack/` | Sectors with pairs: splitting into harmonic sectors and reassembly |
| `TwoHalves/` | `cascadeLift` and the layout |

## Which middle count is where

| Setting | Files | Count of a middle part, fixed `q`, `k`, `θ` |
|---|---|---|
| Any fixed circuit with enough connected windows that are `g`-sweeps (theorem `windowsKDesign`) | `Designs/Strong/Additive/HigherMoments/Criteria/` | `O(log² n)` windows (`NarbP`) |
| Sweeps of a connected graph, brickwork in any dimension (`sweepSharpDesign`, `periodicDesign`, `rowGrid`, `rowExpander`) | `Designs/Strong/Additive/HigherMoments/Sweeps/` | `O(log n)` sweeps |
| Independent random maximum matchings of the complete graph (`matchingDesign`) | `Designs/Strong/Additive/HigherMoments/Matchings/` | `O(log n)` layers |
| Random edges of any connected graph, polynomial in `k` with minimum cut `c` (`randomEdgeSharpDesign`, `randomEdgeMatchedLogPoly`, `randomEdgeMatchedDegAnyPoly`, and the theorems with suffix `ConstCasc`) | `Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/` | `C(q) (E/c) k log(2k) log(2nk/θ)` gates, plus twice the 2-design count |
| Random edges of any connected graph (`randomEdgeMatchedLogLog`, `randomEdgeSharpLogLog`) | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLogPolynomialInK/`, with lemmas from `LogLog/`, `Designs/CutBounds/{ManyCuts, SignChain}` | `C(q) k log²(2k) (1 + log(1 + log n))` times the 2-design count |

Parts that several of these proofs share have their own folders: `Designs/Constants/` (polynomial bounds on the constants; the constants that occur in the
theorems are defined in `Results/Constants.lean` and `Results/ConstantsInternal.lean`),
`Designs/Strong/Additive/HigherMoments/Criteria/` (the per-window bounds as definitions, and the accuracy asked of the 2-design),
`Designs/Graphs/` and `Designs/CutBounds/` (minimum cuts), and `Designs/KCopies/` (entropy bounds for the twirls on `k` copies, by step of the
proof). `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/` holds the one-gate inequality for random edges.

Designed schedules (`Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/`) are counted in layers, not in repetitions; see the section on cost `k log(2k)`.

**General windows.** In `windowsKDesign` the windows may be sweeps of different graphs, with arbitrary gates between them. Its middle
theorem is `middleGSweepGapP`. Blocks of about `log n` sites cost a second factor `log n`. The files
`Designs/Constants/{AnyGraph, AnyGraphStatement}` and `Designs/Strong/Additive/HigherMoments/Criteria/RouteConstants`
hold constants and lemmas that this theorem uses.

**Random edges.** `randomEdgeSharpDesign` (`Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/`) gives a coherent
`k`-design after `2 T₂ + C(q) (E/c) k log(2k) log(2nk/θ)` gates, `T₂` the 2-design count at error `θ⁴/(160000 k⁶)`. The 2-design is used
twice: as a first part of the circuit that makes the weight of every pair of copies small, and in the lift from forward queries to all
queries. The proof needs only the parallel error of two copies for `T₂` (`isCoherentDesign_of_seed_polyK`).

`randomEdgeMatchedLogPoly` is the version with the same error on both sides: `25 C(q) k log²(2k) (T₂ + (E/c) log n)` gates. The first part
repeats the `T₂` gates. At maximum degree `D` a lower bound on `T₂` (`Designs/CutBounds/`) absorbs the second term, at the price of a
constant that depends on `D` (`randomEdgeMatchedDegAnyPoly`).

The gate counts for stars, expanders and graphs of degree at most `q²` (`Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount`)
combine a known 2-design count with `isCoherentDesign_of_seed_polyK`. Uniformly random pairs are the complete graph, with expansion `n/2`. A separate
proof with a smaller constant is in `Misc/Designs/Sharpenings/PairsLargeK/`. All these constants are explicit.

`randomEdgeMatchedErrDivNConst` (`Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverN`) is the case of 2-design error `θ/n`, where the lower bound on `T₂` absorbs the
term `(E/c) log n`: `625 C(q) k log²(2k) T₂(θ/n)` gates on any connected graph.

`randomEdgeMatchedLogLog` gives `C(q) k log²(2k) (1 + log(1 + log n)) T₂` gates on any connected graph, with the same
additive error on both sides and no term `(E/c) log n`. Its proof, too, needs only the parallel error of two copies for `T₂` (`matchedLogLogSum_of_aFwdLe`). The proof runs through the cut levels `κ = 2^j c` from large to small
(`Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/`), and `T₂` pays for each level through a lower bound from many disjoint cuts (`Designs/CutBounds/ManyCuts`).
`randomEdgeSharpLogLog` puts the factor `log log n` only on the count of a 2-design of constant error.

## Strong relative-error designs

`Designs/Model/RelativeErrorStatement` defines two-sided relative error in every sector `p + p' ≤ k` (`StrongRelLe`). It is equivalent to
`IsStrongRelativeDesign` (`Designs/Operational/Relative`, with the lemmas on adaptive experiments in `Designs/Operational/AdaptiveExperiments`). A Hilbert–Schmidt contraction by `δ` gives
relative error `δ q^(2nk)` (`relSandwich_of_contraction` in `RqcLean/Channel/HSToRelativeError`). For random matchings one layer contracts by
`(q + 1)²/(2(q² + 1))` (`matchLayer_norm` in `Designs/Strong/Relative/MatchingNorm`, from the brickwork norm on the path), which gives `matchingRelDesign_all`
(`Designs/Strong/Relative/MatchingDesign`) in depth `O(nk + log(1/ε))` with explicit constants. No 2-design seed is used.

Half of the factor `q^(2nk)` can be saved by a burn-in (`Designs/Strong/Relative/BurnIn`). If the first part of the circuit is a weak `k`-design with relative
error `1`, which costs `O(k min(L, n) + L log n)` layers, `L = log(2k)`, by `relKDesign`, `relMatching` or `relRandomEdge`, and the rest contracts by `δ`, then the whole has strong relative error at most
`q^(nk) √(2 k!) δ`. This gives `brickworkRelDesign` (`Designs/Strong/Relative/BrickworkDesign`), `matchingRelDesign` (`Designs/Strong/Relative/Matchings/Design`) and
`randomPairsRelDesign` (`Designs/Strong/Relative/RandomPairsDesign`), with explicit constants. The contraction rates are:

- brickwork on the open chain: every layer after the first contracts by `2q/(q² + 1)` (`Designs/Strong/Relative/BrickworkNorm`);
- random matchings: the norm of one layer is at most `r` for every `r > 2/(q² + 1)` and `n ≥ n₀(q, r)`, uniformly in `k` (`BlockNorms` to `LayerNorm` in
  `Designs/Strong/Relative/Matchings/`): the twirls over a pair of sites and over the other sites are compared with bounds for overlapping blocks, which start from
  three sites and, for qubits, from `PathGap.fourSiteTheorem`;
- random pairs: one gate contracts by `1 − 2γ/n` for every `γ < (q² − 1)/(q² + 1)` and many sites, from the same bounds.

For a fixed circuit without a burn-in, `strongRelLe_of_chanList_contraction` in `Designs/Strong/Relative/Contraction` turns a contraction by `δ` in every sector into
relative error `δ q^(2nk)`; this gives `brickworkRelDesign_all`. Versions with the factor `q^(nk) m_k^(n/2)`, where `m_k` is the average of `|tr u|^k` over `U(q²)`, are in
`Misc/Designs/Sharpenings/LayerMoment/`; they have no burn-in and are better for `k = 2` and for few sites.

Depth of order `n` is necessary for every `k ≥ 2`: `matchingRelOrder` and `brickworkRelOrder` in `Designs/LowerBounds/RelativeDepth/`.

## Weak relative-error designs

Relative error of any ensemble is defined in `Designs/Model/RelativeErrorStatement`: `WeakRelLe μ k ε` (copies of `U` only) and `StrongRelLe μ k ε` (copies of
`U` and `Ū`), both through the Choi matrices `secChoi`. The theorems on designs are stated with the equivalent `IsRelativeDesign` and
`IsStrongRelativeDesign`, the lower bounds that need only the upper half in one sector with `SecRelUpper`. The proofs use the `t`-fold Choi matrices (`RelDesignLe`, `RelIidDesignLe`,
in `Designs/Operational/ChoiForms`), and the criteria for two copies the forms `MomentLe`, `MomentGe`, `RelErr` and `MomentBetween`;
`Designs/Operational/RelativeForms` proves that all of them are the same condition.

`Designs/Weak/Relative/HigherMoments/{Steps, Merging, Criteria, RandomEdges, Matchings}` contain a separate argument. Its general theorem is
`relIndependentSteps` (`Steps/Proof`): the circuit has independent steps, each with at most one gate, whose pair of sites has a given distribution. If it
contains `2 · 10⁶ log(q) ((k + log n)/h + log(1/ε)/c)` disjoint runs of steps in which every set `A` of sites is crossed with weight at least `c` and at least
`h min(|A|, |Aᶜ|, log(2k))` (`IsCrossingRun`), it is a weak `k`-design with relative error `ε`, for `k⁸ ≤ q^n` or `h min(log(2k), n) ≤ c`. Two special cases,
derived in `Steps/Corollaries`:

- a fixed circuit with `2 · 10⁶ log(q) (k min(L, n) + L log n + log(1/ε))` disjoint connected windows, `L = log(2k)` (`relKDesign`);
- `1/c` times as many random gates, if every cut has weight at least `c` (`relRandomEdge`).

A second theorem for fixed circuits has no factor `log(2k)`: every fixed circuit that contains `exp(3000 q⁶) (k + log n + log(1/ε))` disjoint windows, each
of which connects all `n` sites, is a weak `k`-design with relative error `ε`, for every `k` (`relKDesignLinear`, `EveryCircuit/Theorem`). The gates
between the windows are arbitrary, and nothing is assumed about the depth of a window or the degrees of its graph. The constant depends on
the local dimension only and is very large. The proof is in `EveryCircuit/` and `OneCopy/` and uses the merging inequality
below; steps 2 to 5 of the list describe the theorems with a factor `log(2k)`. Its own steps are:

- for every partition into blocks there are pairs of sites (links) that connect all blocks, such that after one window the product of small powers of the
  Casimir operators of the links has a mean of at most `exp(C · blocks)` (`oneWindowBound`, `EveryCircuit/WindowLinks`);
- so the blocks agree along a walk through all of them (`EveryCircuit/MeanLogs`), and then one copy can be removed at a price whose exponent does not
  grow with the number of copies, or the state is already close to the Haar average (`EveryCircuit/RemoveCopy`);
- a recursion in the number of copies then needs order `k + log n` steps of 200 windows each (`isRelativeDesign_of_stepPays`, `EveryCircuit/Recursion`).

The argument of `relIndependentSteps` uses the norm of a gate against a block that it touches in one site (`Designs/Strong/Relative/Matchings/BlockNorms`), but no 2-design count, no
entropy and no strong-design result.

`relRandomEdgeMatched` (`Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof`) is the matched form for uniformly random edges of a connected graph: `T₂` gates with
relative (or only additive) 2-error `ε` give relative `k`-error `ε` after `C(q) log(2k) (k + log(1 + log n)) T₂` gates. It takes the bounds on the
edge cuts from the proof of `randomEdgeMatchedLogLog` (`X_of_design`, `Designs/Graphs/CutClasses`) and the iteration below with one scale for
each cut level `2^l c` (`Designs/Weak/Relative/HigherMoments/RandomEdges/CutLevels`, `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof`).

In this list, paths without `RqcLean/` are relative to `Designs/Weak/Relative/HigherMoments/`.

1. Read the circuit backwards from single sites and follow a partition of the sites into Haar-twirled blocks. A gate between two blocks `A`, `B`
   merges them with weight at least `1 − f(|A|) − f(|B|)`, where `f` is `0`, `1/4` and `1/5` for one, two and at least three sites; otherwise the two
   sites of the gate form a block of their own (`mergeRec_procK`, `Merging/Merge`). This holds for every `q` and `k`. The proof adds the losses of the gate
   against each of the two blocks (`RegionProj.merge`, `Merging/BlockGap`).
2. A potential, the sum over the blocks of a number that depends on their size only, falls on average at every such gate (`Merging/Potential`, a finite
   table). The iteration (`Merging/Iterate`) uses only this gain, in proportion to the number of blocks (`StepGain`), and the bound of step 3. In a run of steps
   every block is crossed with total weight at least `c` (`Steps/RunGain`).
3. The initial cost is bounded by a recursion in the number of copies. The Haar twirl of the first `h` of `h + t` copies turns them into a part of the
   reference (`Merging/{LowerCopy, LowerCopies}`). While blocks remain, a block other than the largest one costs `min(|A|, m)` constant factors per
   removed copy, with `q^m ≥ 2 k²` (`hsN_partCE_le_dropCopies`, `Merging/CappedCopies`). If one run lowers the exponent in proportion to the sum of these
   numbers (`CapGain`; `Merging/CappedCuts` derives it from the weights across sets), then order `(k + log n)/h` runs are enough for a bound that does not depend on
   `n` (`start_of_capGain`, `Merging/LevelRecursion`). This needs `k⁸ ≤ q^n`. Otherwise the bound `q^(2nk)` on the whole initial cost is used
   (`Merging/InitialCost`).
4. Two halves of the circuit together give the two-sided bound on the Choi matrix (`RqcLean/Channel/HSToRelativeError`, `Steps/Law`; `Merging/Choi`,
   `RandomEdges/Choi`).
5. Random steps can miss a site. Further steps of the same order remove the cost of the missed sites (`hsN_stepChan_le_singles`, `Steps/Channel`;
   `RandomEdges/UntouchedSites`).

**Matchings and several rates.** A layer of a random matching is not a product of independent steps, and for uniformly random edges of a graph the rate of the gain
grows with the number of blocks. For both, `hsN_partCE_singlesP_le_of_rate` and `hsN_partCE_singlesP_le_of_rates` (`Merging/ManyRates`) combine steps 2 and 3 for channels
that act in the same way on every number of copies (`DropChan`, `Merging/CappedRecursion`), with gains of the form `StepGain` only. The count is `k L + L log n`
divided by the rate.

**Without the factor `log(2k)`.** The count `(k + log n)/h` of `relIndependentSteps` has no such factor if small sets have enough gates across their boundary. The
applications are random gates with any distribution (`RandomEdges/Boundary`), fixed circuits (`Criteria/Boundary`), and random pairs and grids
(`BoundaryExamples`). For random matchings (`Matchings/LinearProof`) `start_of_capGain` is applied to an additional potential that counts the separated sites
(`Matchings/{CrossingGain, CopyRecursion}`). One-dimensional brickwork (`Brickwork/`, `relBrickworkLinear`, every `k`) has a separate proof from Theorem 19 of Li
(`Designs/Strong/Relative/DegreeDecay/`).

The idea of a merging inequality, the iteration and the idea of lowering the number of copies are due to Li (arXiv:2612.28380), who
treats all-to-all and 1D brickwork circuits.

## Other parts

`Designs/LowerBounds/WeakDepth/` (depth of order `log n` is necessary for weak designs), `Designs/Model/{ChoiStatement, ChoiAdaptive}` (Choi
matrices of `t`-fold twirls and the step from a bound on them to adaptive experiments; the theorems for large local dimension, conditional on
`LargeQSandwich`, are in `Misc/Designs/StrongKDesign/LargeQ*`), `Designs/Graphs/{Staircase, StaircaseStatement}` (the
schedule `(0,1), (1,2), …, (n−2, n−1)` on the path, which is a 1-sweep).

## Cost `k log(2k)`: sweeps, designed schedules, random matchings

These theorems have middle parts of count `O(k log(2k) log(2nk/θ))`, linear in `log n`, with constants that do not depend on `k`, because
the path gap does not.

- **Lift.** The two halves of step 4 above, so only two middle parts (`Designs/KCopies/TwoHalves/Layout`). For sweeps the error of
  the lift is of the order of `k²` times the overlap error of the halves; for matchings and designed schedules it is of the order of the
  square root of the parallel error.
- **Harmonic sectors.** A sector `(p, r)` splits into harmonic sectors `(p − j, r − j)`, the parts killed by every pair projector
  (`Designs/KCopies/Step8PairsBack/PairInsertions`). It is enough to bring each of them close to Haar (`Designs/KCopies/Step8PairsBack/Reassembly`, `harmonicReassembly`).
- **Block estimates.** The cost of a connected block is linear in `k` times its size (`Designs/KCopies/Step2GatesToRegion/{ConnectedRegion, OneSweep}`), and blocks of
  `O(log(2k))` sites are glued with a constant factor 2 (`Designs/KCopies/Step3RegionsToAll/{Chain, WeightedFamily}`). This handles the ordinary sectors
  (`Designs/Strong/Additive/HigherMoments/Sweeps/Ordinary`) and, given that the weight of maximally entangled pairs is small, the mixed ones (`Designs/KCopies/Step7CloseRecursion/Decay`).
- **Seed of constant accuracy.** Colouring the sites turns the two-copy marginals left by the seed into bounds on the weight of
  entangled pairs on all regions at once (`Colouring*`, `SeedFilter` and `MiddleSeed` in
  `Designs/Strong/Additive/HigherMoments/Sweeps/`). `middleSweepSeed` needs seed error `θ²/(64k²)`,
  independent of `n`, for total variation distance `θ`. In overlap the loss is linear: `middleSweepOverlap` (`MiddleOverlap`) needs seed error
  `η/(16k²)` for overlap error `η`. It gives the strong-design bound `sweepSharpDesign`, with a 2-design of error `ε/(10000k⁴)`. Small `n` is handled by Hilbert–Schmidt contraction alone (`Designs/Strong/Additive/HigherMoments/Sweeps/SmallSystems`).
- **Random matchings** (`Designs/Strong/Additive/HigherMoments/Matchings/`). The same plan with averages over the matching layers: the seed is `matchingSeed`
  (`Designs/Strong/Additive/SecondMoments/Matchings/SeedLaw`), the middle theorem `middleMatching`, the design
  `matchingDesign` (`Designs/Strong/Additive/HigherMoments/Matchings/Design`).
- **Designed schedules** (`Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/`). The connected graph is covered by overlapping connected blocks of `O(log(nk/θ))` sites that are
  coloured with `4Δ + 2` colours. Sweeps inside the blocks, colour by colour, approximate the block twirls, and their composition is
  compared with Haar. The assembly is `Design.lean`, `Half.lean` and `ColouredSweep.lean` there.
- **Weak designs in relative error**: `IntervalProj.weakRelSweep` is a special case of `relKDesign`
  (`Designs/Weak/Relative/HigherMoments/Criteria/Proof`, see "Weak relative-error designs" above) and uses no 2-design seed. An independent
  proof with the Choi matrix on two copies of the sites, for the larger count `k L log(1 + n/L) + log(1/ε)` (`weakRelSweep_smoothing`), is in `Misc/Designs/StrongKDesign/IntervalProj/SmoothingProof`.
- **Lower bounds** that no proof here uses are in `Designs/LowerBounds/`.

## Sources

The middle argument follows unpublished notes by Eisert, cited in docstrings as `Notes/strong_designs_lattice_rewrite.pdf` (not in the
repository), and `Notes/02_12_strong_designs_brickwork_arbitrary.tex`. The one-logarithm count on graphs follows
`Notes/13_12_single_log_middle_any_graph.tex`.

## Definitions of single architectures in general folders

General files import them, so they cannot move next to the theorems on their architecture without splitting Statement files.

| Definitions | File |
|---|---|
| expander conditions `MaxDegLe`, `EdgeExpansionGe` | `Designs/Graphs/ExpansionStatement` |
| `GraphWin`, a window in which every edge of a graph fires | `Designs/Model/GraphWindowStatement` |
| uniform edge weight `reW`, 2-design count `reT2` | `Designs/Model/GraphWeightStatement` |
| all-to-all gate law `unifW`, `iidLaw` | `Designs/Model/AllToAllStatement` |
| constants `midEll`, `midKblk`, `midLam`, `etaMid` on a grid of `L^D` sites | `Designs/Constants/{Basic, BasicStatement}` |
| `D`-dimensional grid and brickwork | `Designs/Graphs/{GridDStatement, GridDAdj, GridDBrick}` |
