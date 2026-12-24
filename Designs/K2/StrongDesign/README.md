# StrongDesign

Lean formalization of the notes *Strong additive-error 2-designs: exact reduction and depth bounds*
(`note/strong_additive.md`, Sections 0–3) and *detailed proofs for formalization (Theorems 3a, 3b, 4)*
(`note/depth_proofs.md`), and the follow-ups *One Lyapunov function for the voter bound on every graph* (`note/unified.md`)
and *Strong additive 2-designs when edges are sampled i.i.d.* (`note/random_edges.md`), and *Strong 2-designs in measurable error* (`note/measurable_error.md`): the project's strong additive error
`ε_str` is the measurable error `Err_2` of arXiv:2608.13491 (half norm), and every strong-design theorem holds for
all two-query combs.

Every Prop of the eight Statement files is proved; all print
`[propext, Classical.choice, Quot.sound]` (`lake build Audit`, or `scripts/leancheck.sh` on a file with the
`#print axioms` lines). Sections 6–9 of the first note (star counterexample, numerics, open problems) are not
formalized.

## Statement files (audit surface; Mathlib only)

| File | Props |
|---|---|
| `CoreStatement.lean` | the two criteria for fixed or random schedules: `InfluenceUpper`, `InfluenceLower(Set)` (one forward and one backward query: the advantage is controlled above and below by the deficit of the pair influences, which do not depend on the operator, `InfluenceIndependent`), `ConnectivityTheorem`, `ConnectivityWindows` (two queries in the same direction: `R` independent blocks that cross every cut with probability `≥ c`), `InfluenceBlocks` (blocks with pair influences `≥ c`, all query types) |
| `BlockStatement.lean` | independent blocks, fixed or random: `BlockCriterion` (one condition on the conflicts met in a block, all query types), `BlockCriterionTypical` (one sampled schedule), and the special cases `WallBlocks`, `SweepBoundary` (sweeps of a graph, in terms of its edge boundaries), `RandomEdgeBoundary`; `InfluenceAmplification` (mixed advantage `≤ 1/2` amplifies to a strong 2-design in `72 log(n²/ε)` copies) |
| `Statement.lean` | `HaarPauliTwirl`, `CircuitPauliTwirl` (Lemmas 1–2), `Theorem1Mixed` (best mixed-type advantage is exactly `τ(S)` or `τ(S^rev)`, attained), `Theorem1Same` (relative error bounds same-type experiments), `SupportLumping`, `Theorem2` (`α/(2n) − q^{−2n} ≤ τ ≤ ∑_y α_y ≤ n α`) |
| `DepthStatement.lean` | `Theorem3a` (`α ≤ q^{n−1−|V|} η^R`), `Corollary3a`, `Corollary3aNumeric` (`R ≥ 3.11(n−2) + 4.49 log(1/tol)`), `Theorem3b` (`R ≥ 54Σ_f + 14b + 2H(b) + 3 ⇒ α ≤ 191 n e^{−0.15b}`), `Corollary3b` (`R ≥ 54Σ_f + 97 log(n/tol) + 510 ⇒ α ≤ tol`), `Theorem3b'`; in `Misc/StrongDesign/DepthStatement.lean`: `Theorem4` (`α ≤ 2 λ^{diam}(1−c)^R`, `c = c(q, Δ, mult)`, existential) |
| `UnifiedStatement.lean` | `LemmaA` (one conflict decreases `ψ = 1/(m₀ + M_o)` by `c k_o(j)/(m₀+M)²`, every centre), `OmegaDegree` (`Ω_o ≤ 1 + Δ/(λ−Δ+1)`), `TheoremW` (`R` blocks each firing every edge of `G`, extra `G`-gates anywhere: `α ≤ Ω² λ^{diam}(1−ρ)^R`), `TheoremWTau` (explicit threshold for `τ(S), τ(S^rev) ≤ ε`, maximum degree `Δ < q² + 1`) |
| `RandomEdge/Statement.lean` | i.i.d. edges: `AnnealedReduction` (mixed advantage `≤ ∑_y ᾱ_y(T)`), `TheoremU` (`ᾱ ≤ Ω² λ^{diam}(1−cκ)^T`), `LemmaBa`, `LemmaBb` (two bounds on `κ`), `TheoremUTau` (bounded degree), `TheoremUSparsestTau` (`λ = 1`, sparsest cut) (the complete-graph bounds `PropR1`, `PropR4`, `CompleteK1`, `CompleteK1Tau` are in `Misc/StrongDesign/`; the last, `q = 2`, `n ≥ 107`: `T ≥ (n−1)(3 log n + log(1/ε) + 6.3)`) |
| `RandomEdge/StrongStatement.lean` | i.i.d. edges, all four query-type pairs: `StrongDesignRandomEdge` (sparsest-cut constant `ĉ`: `T ≥ randMixedTime` and `T ≥ randSameTime`), `StrongDesignRandomEdgeDeg` (now in `Misc/StrongDesign/RandomStrongStatement.lean`; connected graph of maximum degree `Δ`, `w_min ≤ w(x, y) + w(y, x)` on its edges: the threshold of `TheoremUTau` and `T ≥ randSameTimeCut n q w_min ε`; `O(n log(n/ε))` gates on bounded-degree graphs of logarithmic diameter, e.g. binary trees, where the sparsest cut costs a factor `n`) |
| `RandomEdge/VolStatement.lean` | i.i.d. edges with a volume bound in place of the degree bound: `TheoremUVolTau` (mixed types) and `StrongDesignRandomEdgeVol` (all four query-type pairs) for a connected graph with `Ω ≥ volW G λ o = ∑_z λ^{−dist(o, z)}` for every `o`, `1 ≤ λ < q²`: the thresholds of `TheoremUTau` and `StrongDesignRandomEdgeDeg` with `Ω` in place of `omegaDeg λ Δ`; no degree condition, of the same order as the degree version when `Ω` is bounded (sphere growth below `λ^r`, e.g. lattices of any dimension) |
| `RandomEdge/ProfileStatement.lean` | i.i.d. edges in terms of a lower bound `φ` on the edge-isoperimetric profile and a cut constant `c ≤ φ`, with no condition on degree, diameter or volume: `ProfileAbar` (`ᾱ_y(T) ≤ exp(c S)(1 − c/A_q)^T`, `S = ∑_s 1/φ(s)`, `A_q = 2(q²+1)/(q²−2)`) and `StrongDesignRandomEdgeProfile` (`T ≥ A_q (S + log(n/ε)/c)` and `T ≥ randSameTimeCut n q c ε`) |
| `RandomEdge/HitStatement.lean` | i.i.d. edges in terms of a hitting time: if the annealed voter started at any site contains any other site after `τ` steps with probability `≥ c`, then `T ≥ randSameTimeCut n q (c/τ) ε` suffices for all four query-type pairs (`StrongDesignRandomEdgeHit`). No hypothesis on the graph or its cuts. Weaker hypothesis than `RandomEdge/FillStatement.lean`, which asks for all sites at once |
| `StrongStatement.lean` | all four query-type pairs at once: `SameTypeWindows` (`R ≥ (2/log((q+1)²/(4q)))(log n + log(1/ε))` connected windows bound every same-type experiment, through `BlockEquilibration.designCorollary`), `StrongDesignTheorem` (`R ≥ 54Σ_f + 97 log(n²/ε) + 510` windows with matching bound `f`), `StrongDesignUniversal` (any windows, `R ≥ 3.11(n−2) + 4.49 log(n/ε)` and the same-type count), `StrongDesignBoundedDegree` (hypotheses of `TheoremWTau` and the same-type count): every two-query experiment has advantage `≤ ε` |
| `WallStatement.lean` | the profile as an invariant of the architecture (`note/wall_profile.md`): `minConf` (fewest conflicts on any voter path through a block), `wallCost` (both orientations), `wallProfile`, `wallTime`; `WallTheorem` (blocks that are windows, `R ≥ 27·wallTime + 97 log(n/η) + 510` ⇒ `α ≤ η`), `WallMatching` (`wallTime ≤ 2Σ_f`, so it contains Corollary 3b), `WallTimeLe` (`wallTime ≤ ⌊n/2⌋`), `StrongDesignWall` (`R ≥ 27·wallTime + 97 log(n²/ε) + 510` ⇒ every experiment `≤ ε`) |
| `BlockFreeStatement.lean` | no blocks: `crossTime S s` (least `ℓ` such that every `ℓ` consecutive gates cross every set with `s ≤ |A| ≤ n − s`); `BlockFreeTheorem` (`L ≥ 27 ∑_s crossTime S s + (97 log(n/η) + 510) crossTime S 1` gates ⇒ `α ≤ η`), `StrongDesignBlockFree` (same with `log(n²/ε)` ⇒ every experiment `≤ ε`) |
| `Brickwork/GridDStatement.lean` | definitions only: the `D`-dimensional grid and its brickwork (`gridDAdj`, `IsGridDWindow`, `brickGate`, `brickLayer`, `brickwork`, `IsBrickOrder`), used by `StrongKDesign`. The grid headlines (`GridBrickwork`, `StrongDesignGrid`, `StrongDesignGridMeas`, `LightconeGrid`, `GridDBrickwork`, `GridDBrickworkMeas`, `GridDLightcone`, `GridDBrickworkDepth`, `GridDBrickworkDepthMeas`, `GridDBrickworkDepthLower`) are in `Designs/Architectures/Grid/` |
| `LightconeStatement.lean` | matching lower bounds: `LightconeLowerBound` (the backward lightcone of a site misses a site ⇒ `τ(S) ≥ 1 − q^{−2}`), `LightconeExperiment` (then some mixed-type experiment has advantage `≥ 1 − q^{−2}`), `LightconeGraph` (gates on a graph, depth below a graph distance), `LightconeLogDepth` (any architecture, `2^depth < n`) |
| `MeasurableStatement.lean` | measurable error (`note/measurable_error.md`, arXiv:2608.13491 Eq. (4)): `Comb` (ancilla, input state, any trace-preserving channel between the two queries, finite POVM), `measErr` (total variation of the outcome laws); `MeasurableEquivalence` (bounds on `advantage` over `Experiment`s and on `measErr` over combs are the same), `AnnMeasurableReduction` (i.i.d. edges), and the strong-design theorems in measurable error (`StrongDesignTheoremMeas`, …, `StrongDesignRandomEdgeMeas`, `StrongDesignRandomEdgeDegMeas`, conclusion `MeasErrLe`; the grid case `StrongDesignGridMeas` is in `Designs/Architectures/Grid/StrongStatement.lean`) |

`Proof.lean` proves each Prop `Foo` by a theorem `foo` (`theorem1Mixed`, `theorem2`, …; the depth
theorems are proved in `Theorem3a.lean` and `Theorem3b.lean`; `Theorem4` is proved in `Misc/StrongDesign/Theorem4.lean`, since `TheoremW` and `StrongDesignBoundedDegree` beat it.)

## Modelling choices

- Sites `Fin n`, register basis `Fin n → Fin q`; a schedule is `S : Fin L → Edge n` (ordered pairs of distinct
  sites) in firing order, `U = U_L ⋯ U_1`, gates i.i.d. Haar on `U(q²)`.
- An experiment has an ancilla type `α`, a state `ρ`, a unitary `V` between the two queries and a two-outcome effect
  `E`; the advantage is `|E_S tr(E σ_U) − E_Haar tr(E σ_U)|`. The sup over `E` is the trace distance, so no trace norm
  is needed.
- Relative error (`RelErr`) is stated as Loewner bounds on the Choi matrix `E[vec(U⊗U) vec(U⊗U)†]`.
- The voter model is a matrix product of one-gate kernels (`voterKernel`); `Coins.lean` rewrites it as an expectation
  over gate coins, `Theorem3bRun.lean` as one over conflict-indexed coins (Lemma I).

## Layout

| Files | Content |
|---|---|
| `Basic` | probability instances, continuity of the circuit, integrability |
| `GateTwirl`, `CircuitTwirl` | Lemma 1 on two sites, the pair kernel, Lemma 2 |
| `Mixed*` (14 files) | Theorem 1, mixed types: four base cases and complex conjugation of experiments |
| `SameTypes` | Theorem 1, same types |
| `Lumping`, `SuppDefs` | `K_S` lumps onto supports; `τ = tauSupp` |
| `Marks`, `Voter` | graphical representation, duality (3.1), the sandwich of Theorem 2 |
| `Core/` | the two criteria: `Basic` (expectations over random schedules), `OperatorInfluence` (operator influence = voter probability), `Voter` (influence deficit, reversal, contraction over blocks), `MixedLower` (the experiment for the lower bound), `SameKernel` and `SameValue` (same directions: the advantage is at most an expected number of classes minus one, which contracts over blocks), `Proof` (the theorems of `CoreStatement.lean`); `Tail` (exponential tail of the total cost of the conflicts), `Conflicts` (conflicts of a sweep, wall cost), `BlockProof` (the theorems of `BlockStatement.lean`); `InfluenceDecay` (`influence_deficit_concat_le`: the influence deficit decays geometrically over independent blocks), `CutBoundary` (random edges, same directions, from a lower bound on every cut), `RandomEdgeHit` (`annAdvantage_le_of_hit`: random edges, from a hitting bound at a fixed number of gates) |
| `Coins`, `Theorem3a` | coin model, window factorization, Theorem 3a |
| `Theorem3b{Run,Bands,Tail,Path}`, `Theorem3b` | Lemmas I and 3, band count, exponential tail bounds, Theorems 3b, 3b' |
| `Theorem4{Graph,Acct,Ign,Const}`, `Theorem4` (in `Misc/StrongDesign/`, module `Misc.StrongDesign.Theorem4*`) | BFS weights, accounting, ignition, the Lyapunov function |
| `WindowLists`, `Brickwork/GridDAdj`, `Brickwork/GridDBrick` | `Grid.HW` (list form of `HasWindows`), voter-kernel row sums, `Grid.everyTouched_of`; adjacency and windows of the `D`-dimensional grid; brickwork layers and their windows (the grid proofs, isoperimetry and headlines are in `Designs/Architectures/Grid/`) |
| `UnifiedLemmaA`, `OmegaDegree` | Lemma A and the weight API; sphere sizes and the volume bound |
| `BfsTree`, `BfsMatch` | breadth-first tree, tops and entries, subtree weights, matchings of tree edges |
| `TheoremWCharge`, `TheoremW` | expected gain along a gate list, charging of a matching, Theorem W |
| `RandomEdge/Annealed`, `RandomEdge/AnnealedLyap` | the i.i.d. ensemble as an average over schedules, Lyapunov lemma for the annealed voter |
| `RandomEdge/TheoremU`, `RandomEdge/LemmaBb`, `RandomEdge/Proof` | Theorem U, Lemma B, explicit corollaries |
| `RandomEdge/Same`, `RandomEdge/ProofStrong` | same-type bound for i.i.d. edges through `BlockEquilibration`'s Theorem R; the two i.i.d. strong-design theorems |
| `RandomEdge/ProofVol` | the two theorems of `RandomEdge/VolStatement.lean` (the proofs of `theoremUTau_of` and `strongDesignRandomEdgeDeg` with the volume bound as a hypothesis) |
| `RandomEdge/ProofProfile` | the two theorems of `RandomEdge/ProfileStatement.lean`: the Lyapunov function `H(|V|) = ∏_{|V| ≤ j < n}(1 + a_j)` for the annealed voter (`profSeq`, `profH`, `profH_step`) |
| `RandomEdge/Hit` | the theorem of `RandomEdge/HitStatement.lean`: over `τ` steps the expected number of inactive sites, counted while the voter is alive, shrinks by the factor `1 − c (1 − q⁻²)` (`HitHyp.contract`); filling implies hitting (`hitHyp_of_fill`) |
| `RandomEdge/Local/` | the annealed voter in continuous time, restricted to a region with killing at its boundary: `Semigroup` (comparison and independence of disjoint regions), `Resolvent` (maximum principle), `Star` (one step along a path from a finite certificate), `BlockStep` (many active sources activate most of a block of targets), `Poisson` (continuous time as an average over a Poisson number of gates), `PoissonFixed` (`hit_fixed_of_poisson`: a hitting bound in continuous time gives one at a fixed number of gates). Used in `Designs/Architectures/Tree/Hit/` |
| `PropR`, `CompleteK1` (in `Misc/StrongDesign/`) | Propositions R1, R4; the complete-graph bound K1 |
| `BridgeBEWindows`, `BridgeBE` | schedules, windows, gate and global Haar measures and the Choi matrix of `BlockEquilibration` matched with ours; `RelErr` from `designCorollary` |
| `StrongAssembly`, `ProofStrong` | the three strong-design theorems of `StrongStatement.lean` |
| `BlockFreeBands`, `BlockFreeCross`, `BlockFreePath`, `BlockFree` | weighted band count, facts about `crossTime`, stretches along a path, the block-free theorems |
| `WallBasic`, `WallProof`, `Wall` | minimum conflicts along paths, Theorem 3b with per-window conflict bounds, the wall theorems |
| `ProofMeasurable` | the dilated experiment `dilExp` of a comb (unitary dilation `RqcLean/Channel/Dilation`), subset sums of a total variation, the measurable-error theorems |

Core additions: `RqcLean/Matrix/Weyl.lean` (Weyl/Pauli basis), `RqcLean/Haar/PauliTwirl.lean` (Haar twirl in an
orthogonal unitary basis, lift to an extra tensor factor), `RqcLean/Channel/Dilation.lean` (unitary dilation of a Kraus
family on a system with an ancilla).

## Deviations from the notes

- Theorem 3b does not use Hoeffding's inequality: an exponential Markov bound with slope 0.3 gives the same
  constants. Corollary 3b uses `log 191 ≤ 5.28`.
- Theorem 4 uses `N₁ = mult·Δ·(Δ+1)^{j₁}` (the note allows any `n`-independent bound) and any `j₁` with `d(j₁) ≤ 1/2`.
- Theorem 1 mixed: the four non-base type pairs come from complex conjugation of the experiment, not from transposition
  of the ensemble.
- The `L × L` grid corollary is new (not in the notes); it uses an elementary isoperimetric bound
  `|∂A| ≥ √(min(|A|, n−|A|)/2)` instead of Bollobás–Leader. Its constant 756 is about 1000 times the numerical value
  (fixation after about 0.67 L windows).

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
