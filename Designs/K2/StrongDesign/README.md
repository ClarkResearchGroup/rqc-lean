# StrongDesign

Lean formalization of the notes *Strong additive-error 2-designs: exact reduction and depth bounds*
(`note/strong_additive.md`, Sections 0–3) and *detailed proofs for formalization (Theorems 3a, 3b, 4)*
(`note/depth_proofs.md`), and the follow-ups *One Lyapunov function for the voter bound on every graph* (`note/unified.md`)
and *Strong additive 2-designs when edges are sampled i.i.d.* (`note/random_edges.md`), and *Strong 2-designs in measurable error* (`note/measurable_error.md`): the project's strong additive error
`ε_str` is the measurable error `Err_2` of arXiv:2608.13491 (half norm), and every strong-design theorem holds for
all two-query combs.

Every Prop of the Statement files is proved; all print
`[propext, Classical.choice, Quot.sound]` (`lake build Audit`, or `scripts/leancheck.sh` on a file with the
`#print axioms` lines). Sections 6–9 of the first note (star counterexample, numerics, open problems) are not
formalized.

## Statement files (audit surface; Mathlib only)

| File | Props |
|---|---|
| `CoreStatement.lean` | the two criteria for fixed or random schedules: `InfluenceUpper`, `InfluenceLower(Set)` (one forward and one backward query: the advantage is controlled above and below by the deficit of the pair influences, which do not depend on the operator, `InfluenceIndependent`), `ConnectivityTheorem`, `ConnectivityWindows` (two queries in the same direction: `R` independent blocks that cross every cut with probability `≥ c`), `InfluenceBlocks` (`R` blocks with pair influences `≥ c`: advantage at most `n²(1 − c/18)^R` for every two queries, a corollary of both criteria) |
| `BlockStatement.lean` | independent blocks, fixed or random: `BlockCriterion` (one condition on the conflicts met in a block, all query types), `BlockCriterionTypical` (one sampled schedule), and the special cases `WallBlocks`, `SweepBoundary` (sweeps of a graph, in terms of its edge boundaries), `RandomEdgeBoundary`; `InfluenceTime` (for copies of one random block, the 2-design time is the time in which a local operator spreads to every site, up to the factor `72 log(n²/ε) + 1`) |
| `RelativeStatement.lean` | weak 2-designs with relative error (two copies only; nothing here is about higher `k`). The crossing rate `κ(B)` of a random block (`CrossesJointly`, `crossingRate`), the two-copy channel and `MomentLe`, `MomentGe`. `RelativeCriterion` (`R` independent blocks of rate `≥ κ` with `κR ≥ log(2nμ²/ε) + ((q+1)/(q−1))² log(5.4q²n²/((q−1)²ε)) + 2κ`, `μ = q²(q²+1)/2 − 1`), `RelativeCriterionQubit` (`(10/κ) log(27n²/ε) + 2` blocks), `RelativeConverse` (`R` copies of `B` with upper error `1/4` need `R ≥ 1/(8κ(B))`), and bounds on `κ`: `CrossingRateConnected`, `CrossingRateEdge`, `CrossingRateThinned` |
| `Statement.lean` | `HaarPauliTwirl`, `CircuitPauliTwirl` (Lemmas 1–2), `Theorem1Mixed` (best mixed-type advantage is exactly `τ(S)` or `τ(S^rev)`, attained), `Theorem1Same` (relative error bounds same-type experiments), `SupportLumping`, `Theorem2` (`α/(2n) − q^{−2n} ≤ τ ≤ ∑_y α_y ≤ n α`) |
| `DepthStatement.lean` | definitions only: windows (`IsWindow`, `HasWindows`), `alphaFrom`, `MatchingBound`, `sigmaF`. The depth bounds `Theorem3a`, `Theorem3b`, `Theorem3b'`, their corollaries and `Theorem4` are in `Misc/StrongDesign/DepthStatement.lean` |
| `UnifiedStatement.lean` | `LemmaA` (one conflict decreases `ψ = 1/(m₀ + M_o)` by `c k_o(j)/(m₀+M)²`, every centre), `OmegaDegree` (`Ω_o ≤ 1 + Δ/(λ−Δ+1)`), `TheoremW` (`R` blocks each firing every edge of `G`, extra `G`-gates anywhere: `α ≤ Ω² λ^{diam}(1−ρ)^R`), `TheoremWTau` (explicit threshold for `τ(S), τ(S^rev) ≤ ε`, maximum degree `Δ < q² + 1`) |
| `RandomEdge/Statement.lean` | i.i.d. edges: `AnnealedReduction` (mixed advantage `≤ ∑_y ᾱ_y(T)`), `LemmaBb` (a bound on `κ` for a connected graph). `TheoremU` and its explicit forms, and the complete-graph bounds `PropR1`, `PropR4`, `CompleteK1`, are in `Misc/StrongDesign/` |
| `RandomEdge/StrongStatement.lean` | definitions only: the same-type thresholds `randSameTime`, `randSameTimeCut`. The theorems with a sparsest-cut constant (`StrongDesignRandomEdge`) and with a degree bound (`StrongDesignRandomEdgeDeg`) are in `Misc/StrongDesign/` |
| `RandomEdge/VolStatement.lean` | i.i.d. edges with a volume bound in place of the degree bound: `TheoremUVolTau` (mixed types) and `StrongDesignRandomEdgeVol` (all four query-type pairs) for a connected graph with `Ω ≥ volW G λ o = ∑_z λ^{−dist(o, z)}` for every `o`, `1 ≤ λ < q²`: the thresholds of `TheoremUTau` and `StrongDesignRandomEdgeDeg` with `Ω` in place of `omegaDeg λ Δ`; no degree condition, of the same order as the degree version when `Ω` is bounded (sphere growth below `λ^r`, e.g. lattices of any dimension) |
| `StrongStatement.lean` | all four query-type pairs at once: `SameTypeWindows` (`R ≥ (2/log((q+1)²/(4q)))(log n + log(1/ε))` connected windows bound every same-type experiment, through `BlockEquilibration.designCorollary`), `StrongDesignUniversal` (any windows, `R log 2 ≥ 16⌊n/2⌋ + 18 log(2n/ε)`, from `WallBlocks`; the sharper count is in `Misc/Sharpenings/`), `StrongDesignBoundedDegree` (hypotheses of `TheoremWTau` and the same-type count): every two-query experiment has advantage `≤ ε` |
| `WallStatement.lean` | definitions only: `minConf` (fewest conflicts on any voter path through a block), `wallCost` (both orientations), used by `WallBlocks`. The wall-time and block-free theorems are in `Misc/Sharpenings/` |
| `Brickwork/GridDStatement.lean` | definitions only: the `D`-dimensional grid and its brickwork (`gridDAdj`, `IsGridDWindow`, `brickGate`, `brickLayer`, `brickwork`, `IsBrickOrder`), used by `StrongKDesign`. The upper bound `TwoDesignBrickwork` is in `Designs/Architectures/TwoDesignStatement.lean`, the lower bounds `GridDLightcone` and `GridDBrickworkDepthLower` in `Designs/Architectures/Grid/` |
| `LightconeStatement.lean` | matching lower bounds: `LightconeLowerBound` (the backward lightcone of a site misses a site ⇒ `τ(S) ≥ 1 − q^{−2}`), `LightconeExperiment` (then some mixed-type experiment has advantage `≥ 1 − q^{−2}`), `LightconeGraph` (gates on a graph, depth below a graph distance), `LightconeLogDepth` (any architecture, `2^depth < n`) |
| `MeasurableStatement.lean` | measurable error (`note/measurable_error.md`, arXiv:2608.13491 Eq. (4)): `Comb` (ancilla, input state, any trace-preserving channel between the two queries, finite POVM), `measErr` (total variation of the outcome laws); `MeasurableEquivalence` (bounds on `advantage` over `Experiment`s and on `measErr` over combs are the same), `AnnMeasurableReduction` (i.i.d. edges), and the strong-design theorems in measurable error (`StrongDesignUniversalMeas`, `StrongDesignBoundedDegreeMeas`, conclusion `MeasErrLe`) |

`Proof.lean` proves each Prop `Foo` by a theorem `foo` (`theorem1Mixed`, `theorem2`, …). The criteria of
`RelativeStatement.lean` are proved in `RelativeProof.lean` (`relativeCriterion`, `relativeCriterionQubit`), the converse
in `Core/RelativeConverse.lean` and the bounds on the crossing rate in `Core/CrossingRate.lean`.

## Modelling choices

- Sites `Fin n`, register basis `Fin n → Fin q`; a schedule is `S : Fin L → Edge n` (ordered pairs of distinct
  sites) in firing order, `U = U_L ⋯ U_1`, gates i.i.d. Haar on `U(q²)`.
- An experiment has an ancilla type `α`, a state `ρ`, a unitary `V` between the two queries and a two-outcome effect
  `E`; the advantage is `|E_S tr(E σ_U) − E_Haar tr(E σ_U)|`. The sup over `E` is the trace distance, so no trace norm
  is needed.
- Relative error (`RelErr`) is stated as Loewner bounds on the Choi matrix `E[vec(U⊗U) vec(U⊗U)†]`.
- The voter model is a matrix product of one-gate kernels (`voterKernel`); `Coins.lean` rewrites it as an expectation
  over gate coins, `Misc/StrongDesign/Theorem3bRun.lean` as one over conflict-indexed coins (Lemma I).

## Layout

| Files | Content |
|---|---|
| `Basic` | probability instances, continuity of the circuit, integrability |
| `GateTwirl`, `CircuitTwirl` | Lemma 1 on two sites, the pair kernel, Lemma 2 |
| `Mixed*` (14 files) | Theorem 1, mixed types: four base cases and complex conjugation of experiments |
| `SameTypes` | Theorem 1, same types |
| `Lumping`, `SuppDefs` | `K_S` lumps onto supports; `τ = tauSupp` |
| `Marks`, `Voter` | graphical representation, duality (3.1), the sandwich of Theorem 2 |
| `Core/` | the two criteria: `Basic` (expectations over random schedules), `OperatorInfluence` (operator influence = voter probability), `Voter` (influence deficit and its decay over blocks, reversal), `MixedLower` (the experiment for the lower bound), `SameKernel` and `SameValue` (same directions: the advantage is at most an expected number of classes minus one, which contracts over blocks), `Proof` (the theorems of `CoreStatement.lean`); `Tail` (the voter model from one site is not absorbed with probability at most `exp(G/2 − βR/9)`), `Conflicts` (conflicts of a sweep, wall cost), `BlockProof` (the theorems of `BlockStatement.lean`); `CutBoundary` (random edges, same directions, from a lower bound on every cut), `RandomEdgeHit` (`annAdvantage_le_of_hit`: random edges, from a hitting bound at a fixed number of gates) |
| `RelativeProof`, `Core/{Merges, CrossingRate, RelativeChain, RelativeChannel, RelativeConverse}` | the relative-error criterion for two copies: merging of parts along a gate list; the crossing rate and the one-block potential estimate; the sign chain as a process on signed partitions; the comparison of the two-copy channel with Haar in the completely positive order; the converse |
| `Coins` | coin model of the voter |
| `Theorem3bRun` | conflict-indexed coins, Lemma 3 |
| `Theorem3a`, `Theorem3b*`, `Theorem4*`, `WallProof`, `TheoremVMatch` (in `Misc/`) | the older depth bounds and their tools |
| `WindowLists`, `Brickwork/GridDAdj`, `Brickwork/GridDBrick` | `Grid.HW` (list form of `HasWindows`), `Grid.everyTouched_of`; adjacency and windows of the `D`-dimensional grid; brickwork layers and their windows (the grid proofs, isoperimetry and headlines are in `Designs/Architectures/Grid/`) |
| `UnifiedLemmaA`, `OmegaDegree` | Lemma A and the weight API; sphere sizes and the volume bound |
| `BfsTree`, `BfsMatch` | breadth-first tree, tops and entries, subtree weights, matchings of tree edges |
| `TheoremWCharge`, `TheoremW` | expected gain along a gate list, charging of a matching, Theorem W |
| `RandomEdge/Annealed`, `RandomEdge/AnnealedLyap` | the i.i.d. ensemble as an average over schedules, Lyapunov lemma for the annealed voter |
| `RandomEdge/TheoremU`, `RandomEdge/LemmaBb` | the Lyapunov function for i.i.d. edges, Lemma B(b) |
| `RandomEdge/Same`, `RandomEdge/ProofStrong` | same-type bound for i.i.d. edges through `BlockEquilibration`'s Theorem R; its threshold for a cut constant |
| `RandomEdge/ProofVol` | the two theorems of `RandomEdge/VolStatement.lean` (the proofs of `theoremUTau_of` and `strongDesignRandomEdgeDeg` with the volume bound as a hypothesis) |
| `RandomEdge/Restart`, `RandomEdge/Hit` | monotonicity and powers of the annealed voter; the number of inactive sites. The 2-design theorems from a fill time or a hitting time are in `Misc/StrongDesign/RandomEdge/` |
| `RandomEdge/Local/` | the annealed voter in continuous time, restricted to a region with killing at its boundary: `Semigroup` (comparison and independence of disjoint regions), `Resolvent` (maximum principle), `Star` (one step along a path from a finite certificate), `BlockStep` (many active sources activate most of a block of targets), `Poisson` (continuous time as an average over a Poisson number of gates), `PoissonFixed` (`hit_fixed_of_poisson`: a hitting bound in continuous time gives one at a fixed number of gates). Used in `Designs/Architectures/Tree/Hit/` |
| `PropR`, `CompleteK1` (in `Misc/StrongDesign/`) | Propositions R1, R4; the complete-graph bound K1 |
| `BridgeBEWindows`, `BridgeBE` | schedules, windows, gate and global Haar measures and the Choi matrix of `BlockEquilibration` matched with ours; `RelErr` from `designCorollary` |
| `StrongAssembly`, `ProofStrong` | the strong-design theorems of `StrongStatement.lean` |
| `WallBasic` | minimum conflicts along paths |
| `ProofMeasurable` | the dilated experiment `dilExp` of a comb (unitary dilation `RqcLean/Channel/Dilation`), subset sums of a total variation, the measurable-error theorems |

Core additions: `RqcLean/Matrix/Weyl.lean` (Weyl/Pauli basis), `RqcLean/Haar/PauliTwirl.lean` (Haar twirl in an
orthogonal unitary basis, lift to an extra tensor factor), `RqcLean/Channel/Dilation.lean` (unitary dilation of a Kraus
family on a system with an ancilla).

## Deviations from the notes

- Theorem 1 mixed: the four non-base type pairs come from complex conjugation of the experiment, not from transposition
  of the ensemble.
- `AnnealedReduction` is an upper bound, not the identity `ε_mix(E_T) = max TV(K̄^T(P, ·), uniform)` of
  `random_edges.md`: that identity needs every site to be touched, which fails with positive probability. The bound
  `≤ ∑_y ᾱ_y` holds for every schedule (an untouched site `y` has `α_y = 1`).
- Theorem W: the gain per conflict is bounded with `(m₀ + Ω_o)²` for the minimising centre `o` (the note writes
  `m₀ + M ≤ m₀ + Ω_o`; with `Ω_max` the factors do not cancel). The stated `ρ` is unchanged.

- Wall profile: `minConf` is the least number of conflicts on any voter path through the block, which reproduces the
  note's constant 27; the note's Sections 1–3, which define the wall cost `m_W(A)`, are not formalized. The spectral
  lower bound on the profile is not formalized.

## Not formalized

Theorem 3b's corollaries for `D`-dimensional grids and expanders (need Bollobás–Leader
and random-graph expansion), the growth version of Theorem 4, and Section 6 (star counterexample) are not formalized. From `random_edges.md`: R2, R3 (birth–death comparison),
the same-type results R5 and K2 (they need a sign-chain analysis not formalized here), the exact values and the cutoff
conjecture. From `unified.md`: the per-graph numerical corollaries (path, binary tree) are instances of
`TheoremUTau` / `TheoremWTau` and are not stated separately.
