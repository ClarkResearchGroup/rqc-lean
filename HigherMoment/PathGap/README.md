# PathGap

The spectral gap of the path Hamiltonian of random two-site gates and the norm of the brickwork layer operator, for
local dimension `q ≥ 3`, and for qubits on at least 16 sites.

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
   projections gives the gap `1 − (2q/(q²+1)) cos(π/n)` for every `n`. An explicit test operator shows that no larger
   constant holds (`sharpTheorem`).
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
`Quot.sound`.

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
`Qubit/Statement.lean`. The following is proved here.

| Theorem | Content |
|---|---|
| `Qubit.qubitBrickworkLargeTheorem` | for `t ≥ 2`, `n ≥ 16`, `‖E_even E_odd − G‖ = (4/5) cos(π/n)` |
| `Qubit.qubitGapLargeTheorem` | for `t ≥ 2`, `n ≥ 16` the gap is exactly `1 − (4/5) cos(π/n)` |
| `qubitBrickwork_low`, `qubitGap_low` | the same values for `t = 2, 3` and every `n ≥ 2` |
| `pathGap_two_low` | `pathGap 2 k = 1/5` for `k = 2, 3` |
| `half_le_of_brickworkBound_three` | for `n = 3`, `t ≥ 4` the norm is at least `1/2` |

The order `t` has no upper limit. Not proved here: the values for `3 ≤ n ≤ 15`, `t ≥ 4`, and therefore also
`pathGap 2 k = 1/5` for `k ≥ 4`, which concerns all lengths `n` at once.

Outline for `n ≥ 16`:

1. An operator is fixed by a Haar layer if and only if it is fixed by all Pauli rotations `exp(iθP)` with `P` on an
   edge of the layer. For each `P` let `F_P` be the projection onto the complement of the operators fixed by the
   rotations about `P` (`opSystem`).
2. Replace all rotations by those of angle `π/4`, which belong to the Clifford group. Three neighbouring sites then
   lead to a finite graph with 336 vertices, and the Clifford layers satisfy the bound `(4/5) cos(π/n)`
   (`opSystem_cliffordBound`).
3. More operators are fixed by the Clifford layers than by the Haar layers. For such an operator the vectors `F_P u`
   turn the comparison into an inequality for functions on the `4ⁿ − 1` nonzero Pauli labels
   (`haarBound_of_layerForm`). The order `t` does not enter it.
4. An explicit certificate proves this inequality for `n ≥ 16` (`labelCertificate_large`).

## Files

The five Statement files import only Mathlib (directly or through `Statement.lean`) and define every object that the
statements use.

| File | Content |
|---|---|
| `MainStatement.lean` | statements of `threeSiteTheorem`, `gapTheorem`, `pathGapTheorem` |
| `Main.lean` | `threeSiteTheorem`, `gapTheorem`, `pathGapTheorem` |
| `BrickworkStatement.lean` | the layer twirl, and statements of `brickworkChainTheorem`, `brickworkTheorem` |
| `Layer.lean` | the layer twirls are Hilbert–Schmidt projections; what both layers fix, the global twirl fixes |
| `Brickwork.lean` | `brickworkChainTheorem`, `brickworkTheorem` |
| `Statement.lean` | definitions, and statements of `chainTheorem`, `sharpTheorem`, `pathGapValue` |
| `Twirl.lean` | the two twirls as Hilbert–Schmidt projections |
| `Region.lean` | twirls over a set of sites; overlapping regions; what all edge twirls fix, the global twirl fixes |
| `Slices.lean` | three consecutive sites inside a longer path |
| `Chain.lean` | `chainTheorem` |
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
| `Main.lean` | `qubitBrickworkLargeTheorem`, `qubitGapLargeTheorem` |
| `LowOrder.lean` | orders two and three; the statements on the gap follow from the one on the norm |
| `ThreeSiteWitness.lean` | `half_le_of_brickworkBound_three` |
| `Defs.lean` | `PauliSystem`, the averages on functions of labels, `LayerForm`, `LabelCertificate` |
| `PauliOps.lean`, `OpSystem.lean` | Pauli strings and rotations; the operators on `t` copies form a `PauliSystem` |
| `Planes.lean`, `CliffordBound.lean` | the graph with 336 vertices; the bound for the Clifford layers |
| `System.lean`, `TraceBound.lean`, `Criterion.lean` | from an inequality on labels to the bound for the Haar layers |
| `Words.lean`, `Sine.lean`, `LargeCertificate.lean` | the certificate for `n ≥ 16` |

The linear algebra that does not refer to the path (chains of projections, group twirls, the Lie algebra generated by
two overlapping tensor factors, the Casimir bound on traceless operators, invariant sesquilinear forms) is in the core
library `RqcLean`.

Build with `lake build PathGap`; it is not a default target.
