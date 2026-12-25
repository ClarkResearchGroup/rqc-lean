# PathGap

The spectral gap of the path Hamiltonian of random two-site gates and the norm of the brickwork layer operator, for
every local dimension `q ≥ 2`.

Take `n` qudits of dimension `q` on a line and `t` copies of the register. For each pair of neighbouring sites, the
edge twirl averages an operator over conjugation by `u^{⊗t}` with a Haar-random gate `u` on that pair. The global twirl
does the same with a Haar unitary on all sites. The path Hamiltonian is the sum of `id − (edge twirl)` over the `n − 1`
edges, and its gap is the largest `Δ` for which it is at least `Δ (id − global twirl)`.

## Results

The main theorems for `q ≥ 3` are stated in `MainStatement.lean` and `BrickworkStatement.lean`, and proved in `Main.lean` and
`Brickwork.lean`. They have no hypotheses beyond the
stated ranges of `q`, `t`, `n` and `k`.

| Theorem | Content |
|---|---|
| `gapTheorem` | for `q ≥ 3`, `t ≥ 2`, `n ≥ 2` the gap is exactly `1 − (2q/(q²+1)) cos(π/n)`; it does not depend on `t` |
| `pathGapTheorem` | for `q ≥ 3`, `k ≥ 2`, `pathGap q k = (q − 1)²/(q² + 1)`, where `pathGap q k` is the largest constant that works for all orders `1 ≤ t ≤ k` and all lengths `n ≥ 2` |
| `brickworkTheorem` | for `q ≥ 3`, `t ≥ 2`, `n ≥ 2`, `‖E_even E_odd − G‖ = (2q/(q²+1)) cos(π/n)`, where `E_even` and `E_odd` are the products of the edge twirls over the even and the odd edges and `G` is the global twirl |
| `threeSiteTheorem` | for `q ≥ 3` the three-site bound holds at every order `t` |

The three-site bound (`ThreeSiteBound q t`) says that on three sites `‖E₁ E₀ − G‖ ≤ q/(q² + 1)`, with `E₀`, `E₁` the
two edge twirls and `G` the global twirl.

## Outline of the proof

1. **From three sites to `n` sites** (`chainTheorem`). The edge twirls are orthogonal projections, and those on
   disjoint edges commute. The three-site bound controls neighbouring edges, and a general bound for chains of
   projections bounds the norm of the brickwork step by `(2q/(q²+1)) cos(π/n)` for every `n` (`brickworkChainTheorem`).
   This implies the gap `1 − (2q/(q²+1)) cos(π/n)`. An explicit test operator shows that no larger constant holds
   (`sharpTheorem`).
2. **From all orders to one order** (`reductionTheorem`). Suppose the three-site bound holds at order `t` and fails at
   order `t + 1`. Then `E₀ E₁ E₀` has an eigenvector at order `t + 1` with eigenvalue strictly between `(q/(q²+1))²`
   and `1`, and all its contractions to order `t` vanish. The Casimir operator of the unitary group of the three sites
   has a large eigenvalue on such operators. It is therefore enough to know the three-site bound at one order `t₀ − 1`
   and to exclude these eigenvalues of `E₀ E₁ E₀` where the Casimir eigenvalue is large (`CasimirSectorBound`).
3. **The one order** (`SmallOrder/`). The three-site bound at a fixed order follows from an upper bound on the trace of
   a power of a finite matrix indexed by pairs of permutations (`threeSiteBound_of_traceCriterion`). For `q ≥ 4` order
   3 suffices, and the trace is computed as a function of `q` (`traceCriterion_three`). For `q = 3` order 5 is needed,
   and the trace is computed in exact integer arithmetic (`traceCriterion_five`).
4. **Large Casimir eigenvalues** (`Sector/`). An eigenvector of `E₀ E₁ E₀` and its image under `E₁`, both normalised,
   are two unit vectors whose overlap is the square root of the eigenvalue. The inner products of their images under
   the parts of the Casimir operator that act on two sites satisfy explicit relations and fourth-order bounds, and
   these force the overlap to be at most `q/(q² + 1)` (`casimirSectorBound_of_four_le`, `casimirSectorBound_three`).
5. **The brickwork layers** (`brickworkTheorem`). The edge twirls inside a layer commute. A bound for two commuting
   families of projections turns the three-site bound into `‖E_even E_odd − G‖ ≤ (2q/(q²+1)) cos(π/n)`
   (`brickworkChainTheorem`). A smaller norm would give the path Hamiltonian a gap larger than the exact value
   (`pathGapAt_of_brickworkBound`).

The order-five check runs in the Lean kernel (`decide +kernel`) and takes about 1.5 minutes. No compiled code is
trusted (`native_decide` is not used), and the theorems depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. The finite checks for qubits are described below; the same holds for them.

## Components

The steps above are separate theorems, stated in `Statement.lean` and `ReductionStatement.lean` for `q ≥ 2`. Some of
them have the three-site bound as a hypothesis.

| Theorem | Content | Hypotheses |
|---|---|---|
| `chainTheorem` | the gap at order `t` is at least `1 − (2q/(q²+1)) cos(π/n)` for every `n ≥ 2` | the three-site bound at order `t` |
| `brickworkChainTheorem` | `‖E_even E_odd − G‖ ≤ (2q/(q²+1)) cos(π/n)` at order `t` for every `n ≥ 2` | the three-site bound at order `t` |
| `sharpTheorem` | no larger constant holds, for `t ≥ 2`, `n ≥ 2` | none |
| `pathGapValue` | `pathGap q k = (q − 1)²/(q² + 1)` for `k ≥ 2` | the three-site bound at orders `1, …, k` |
| `reductionTheorem` | the three-site bound holds at every order, for `1 ≤ t₀` and `2 t₀ ≤ q³` | the three-site bound at order `t₀ − 1`, and `CasimirSectorBound` at all orders `t ≥ t₀` |

`CasimirSectorBound` says that `E₀ E₁ E₀` has no eigenvalue strictly between `(q/(q² + 1))²` and `1` on the eigenspaces
of the Casimir operator with eigenvalue at least a given `L₀`; the reduction uses `L₀ = 2 t₀ q³ − 2 t₀ (t₀ − 1)`. The
main theorems use `t₀ = 4` for `q ≥ 4` and `t₀ = 6` for `q = 3`.

For `q = 2` the three-site bound fails at every order `t ≥ 4`: there `‖E₁ E₀ − G‖ ≥ 1/2 > 2/5`
(`half_le_of_brickworkBound_three`). So `chainTheorem` and `brickworkChainTheorem` say nothing for `q = 2`, `t ≥ 4`,
`pathGapValue` says nothing for `q = 2`, `k ≥ 4`, and the hypotheses of `reductionTheorem` cannot both hold.

## Qubits

The brickwork norm and the gap for `q = 2` are due to Z. Dong and X. Fan, arXiv:2609.40164. The statements are in
`Qubit/Statement.lean`. They have no hypotheses beyond the stated ranges, and the order `t` has no upper limit.

| Theorem | Content |
|---|---|
| `Qubit.qubitBrickworkTheorem` | for `t ≥ 2`, `n ≥ 2`, `‖E_even E_odd − G‖ = (4/5) cos(π/n)`, except that the norm is `1/2` for `n = 3`, `t ≥ 4` |
| `Qubit.qubitGapTheorem` | for `t ≥ 2`, `n ≥ 2` the gap is exactly `1 − (4/5) cos(π/n)`, except that it is `1/2` for `n = 3`, `t ≥ 4` |
| `Qubit.qubitPathGapTheorem` | `pathGap 2 k = 1/5` for every `k ≥ 2` |

A separate theorem, `fourSiteTheorem` (`Qubit/FourSite/`), concerns four qubits and the twirls over the sites `{0, 1}` and
`{1, 2, 3}`: `‖E₀₁ E₁₂₃ − G‖² ≤ 4/21` at every order `t`. The random matchings in `Designs/Strong/Relative/Matchings/` use it.
Its proof compares Haar and Clifford averages as in steps 1 to 5 below, for the four averages over the blocks `{0, 1}`, `{2, 3}`
and `{0}`, `{1, 2, 3}`.

For `n ≥ 16` the first two are also stated separately (`qubitBrickworkLargeTheorem`, `qubitGapLargeTheorem`); their
proof does not use the finite data for the shorter chains.

Outline:

1. An operator is fixed by a Haar layer if and only if it is fixed by all Pauli rotations `exp(iθP)` with `P` on an
   edge of the layer. For each `P` let `F_P` be the projection onto the complement of the operators fixed by the
   rotations about `P` (`opSystem`).
2. Replace all rotations by those of angle `π/4`, which belong to the Clifford group. Three neighbouring sites then
   lead to a finite graph with 336 vertices, and the Clifford layers satisfy the bound `(4/5) cos(π/n)`
   (`opSystem_cliffordBound`).
3. More operators are fixed by the Clifford layers than by the Haar layers. For such an operator the vectors `F_P u`
   turn the comparison into an inequality for functions on the `4ⁿ − 1` nonzero Pauli labels
   (`haarBound_of_layerForm`). The order `t` does not enter it.
4. An explicit certificate proves this inequality for `n ≥ 16` (`labelCertificate_large`). For `9 ≤ n ≤ 15` it is the
   positivity of one finite matrix per length (`layerForm_mid`).
5. For shorter chains the inequality of step 3 is replaced by others:
   - `n = 7, 8`: an inequality for both layers at once, again the positivity of finite matrices (`haarBound_of_jointForm`);
   - `n = 4, 5, 6`: the vectors `F_P F_Q u` for commuting pairs `P, Q` take the place of `F_P u`
     (`haarBound_of_pairCertificate`). For `n = 4` this also needs a lower bound on the sum of the `F_P F_Q` on each
     eigenspace of the Casimir operator (`pairDefect_ge`);
   - `n = 3`, `t ≥ 4`: the reflection of the chain exchanges the two layers, which gives the bound `1/2`
     (`brickworkBound_three_half`).
6. The values are attained: for `n = 3`, `t ≥ 4` by an explicit operator (`half_le_of_brickworkBound_three`), otherwise by
   `sharpTheorem`.

The orders `t = 2, 3` do not need steps 1 to 5, since the three-site bound holds there (`qubitBrickwork_low`).

The finite data for `4 ≤ n ≤ 15` are checked by the Lean kernel (`decide +kernel`). `Qubit/PairDataFour.lean`,
`PairDataFive.lean` and `PairDataSix.lean` are the slowest files of the library: 9 to 14 minutes and 10 to 14 GB of memory
each, measured on a loaded machine.

## Files

The six Statement files import only Mathlib (directly or through `Statement.lean`) and define every object that the
statements use.

| File | Content |
|---|---|
| `MainStatement.lean` | statements of `threeSiteTheorem`, `gapTheorem`, `pathGapTheorem` |
| `Main.lean` | `threeSiteTheorem`, `gapTheorem`, `pathGapTheorem` |
| `BrickworkStatement.lean` | the layer twirl, and statements of `brickworkChainTheorem`, `brickworkTheorem` |
| `Layer.lean` | the layer twirls are Hilbert–Schmidt projections; what both layers fix, the global twirl fixes |
| `Brickwork.lean` | `brickworkTheorem` |
| `Statement.lean` | definitions, and statements of `chainTheorem`, `sharpTheorem`, `pathGapValue` |
| `Twirl.lean` | the two twirls as Hilbert–Schmidt projections |
| `Region.lean` | twirls over a set of sites; overlapping regions; what all edge twirls fix, the global twirl fixes |
| `Slices.lean` | three consecutive sites inside a longer path |
| `Chain.lean` | `brickworkChainTheorem`, `pathGapAt_of_brickworkBound`, `chainTheorem` |
| `Modes.lean` | the second-order vectors (identity on the first `k` sites, swap on the rest) |
| `Sharp.lean` | `sharpTheorem` |
| `Value.lean` | `pathGapValue` |
| `ReductionStatement.lean` | the Casimir operator, `CasimirSectorBound` and the statement of the reduction |
| `Contraction.lean` | contractions and the Casimir operator commute with the twirls; the three-site bound passes to lower orders |
| `Spectral.lean` | the three-site bound as a bound on the eigenvalues of `E₀ E₁ E₀` |
| `Reduction.lean` | `reductionTheorem` |

`SmallOrder/`: the three-site bound at order 3 (`q ≥ 3`) and at order 5 (`q = 3`).

| File | Content |
|---|---|
| `Defs.lean` | the transfer matrix of the two edge twirls and `TraceCriterion` |
| `Range.lean` | the transfer matrix represents `E₁ E₀` on its range, for `t ≤ q²` |
| `Multiplicity.lean` | lower bounds on the multiplicities of the eigenvalues `1` and `(q/(q²+1))²` |
| `Criterion.lean` | `threeSiteBound_of_traceCriterion` |
| `OrderThree.lean` | `traceCriterion_three` |
| `TransferWalk.lean` | the transfer map as the square of a walk on pairs of permutations |
| `OrderFiveProgram.lean` | tables for the 120 permutations and an evaluator for the walk |
| `OrderFiveChecks.lean` | the finite checks done by the kernel |
| `OrderFive.lean` | `traceCriterion_five` |

`Sector/`: the bound on the sectors of large Casimir eigenvalue.

| File | Content |
|---|---|
| `ActionDefs.lean` | unitary actions of a matrix Lie algebra, the parts of the Casimir operator, the second moments `Θ` of a vector |
| `GramDefs.lean` | `SectorGram`, the relations between the two unit vectors and their images |
| `OpRep.lean` | the action on operators on `t` copies |
| `CrossSums.lean`, `Cross.lean` | inner products between the images of the two vectors |
| `Theta.lean`, `TracelessProj.lean`, `Variance.lean` | norms of the images of one vector in terms of two weights |
| `QuarticUnits.lean`, `QuarticTotal.lean`, `QuarticSwap.lean`, `QuarticProj.lean`, `QuarticDefect.lean`, `QuarticWeights.lean`, `Quartic.lean` | the fourth-order bounds on the two weights |
| `Assembly.lean` | the two vectors satisfy `SectorGram` |
| `LargeQ.lean`, `QThree.lean` | the relations bound the overlap, for `q ≥ 4` and for `q = 3` |
| `SectorBound.lean` | `casimirSectorBound_of_four_le`, `casimirSectorBound_three` |

`Qubit/`: local dimension `q = 2`.

| File | Content |
|---|---|
| `Statement.lean` | the statements for `q = 2` |
| `Full.lean` | `qubitBrickworkTheorem`, `qubitGapTheorem`, `qubitPathGapTheorem` |
| `Main.lean` | `qubitBrickworkLargeTheorem`, `qubitGapLargeTheorem` |
| `LowOrder.lean` | orders two and three; the statements on the gap follow from the one on the norm |
| `ThreeSiteWitness.lean` | `half_le_of_brickworkBound_three` |
| `Defs.lean` | `PauliSystem`, the averages on functions of labels, `LayerForm`, `LabelCertificate` |
| `PauliOps.lean`, `OpSystem.lean` | Pauli strings and rotations; the operators on `t` copies form a `PauliSystem` |
| `Planes.lean`, `CliffordBound.lean` | the graph with 336 vertices; the bound for the Clifford layers |
| `System.lean`, `TraceBound.lean`, `Criterion.lean` | from an inequality on labels to the bound for the Haar layers |
| `Words.lean`, `Sine.lean`, `LargeCertificate.lean` | the certificate for `n ≥ 16` |
| `FiniteForms/{OneLayer, OneLayerData, MidChains}.lean` | the matrices and certificates for `9 ≤ n ≤ 15` |
| `JointCriterion.lean`, `FiniteForms/{TwoLayer, TwoLayerData, SevenEight}.lean` | the inequality for both layers and its certificates, `n = 7, 8` |
| `PairRelations.lean`, `PairCompare.lean`, `ShortChains.lean` | the comparison through commuting pairs of labels, `n = 4, 5, 6` |
| `PairCounts.lean`, `PairDataFour.lean`, `PairDataFive.lean`, `PairDataSix.lean` | the finite data of this comparison and an algorithm to count pairs |
| `FourWeights.lean`, `FourScalar.lean`, `SiteTriangle.lean`, `FourMoments.lean` | `pairDefect_ge`, for `n = 4` |
| `ThreeSite.lean` | `brickworkBound_three_half`, for `n = 3` |
| `FourSite/Statement.lean` | the twirl over a set of sites and the statement of `fourSiteTheorem` |
| `FourSite/{Main, Bridge}.lean` | `fourSiteTheorem`; the same bound for the linear maps `regionTwirl` |
| `FourSite/{Cut, Compare, Clifford}.lean` | the comparison of Haar with Clifford for two ways to cut a chain in two; the bound for the Clifford averages |
| `FourSite/{Counts, Tables, Data, Casimir}.lean` | the finite data (about one minute and 8 GB), and the reduction to one eigenspace of the Casimir operator |

The linear algebra that does not refer to the path (chains of projections, group twirls, the Lie algebra generated by
two overlapping tensor factors, the Casimir bound on traceless operators, invariant sesquilinear forms) is in the core
library `RqcLean`.

Build with `lake build PathGap`. In this repository `Designs/KCopies/Step2GatesToRegion/PathGapValue.lean` uses
`chainTheorem` with `threeSiteTheorem` and `threeSiteBound_two`, and `Qubit.qubitGapTheorem`, to prove the lower bound
`(q − 1)²/(q² + 1)` on the path gap (`pathGapGe_value`) that the design theorems use.
