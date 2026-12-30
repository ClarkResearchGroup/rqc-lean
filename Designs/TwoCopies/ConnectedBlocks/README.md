# Relative-error 2-designs from connected blocks

`Designs/TwoCopies/ConnectedBlocks/`, namespace `BlockEquilibration`. The relative-error bound `designCorollary` gives
`relativeDesignFixedSchedule` (`Designs/Weak/Relative/SecondMoments/Architectures.lean`, through `relErr_of_windows` in
`Designs/TwoCopies/VoterReduction/ConnectedBlocksBridge.lean`). It also bounds two queries in the same direction (`sameTypeWindows`), but the
strong 2-design theorems of the main line use the connectivity criterion for that; `sameTypeWindows` is used in `Misc/`. The axioms are printed by
`lake build Designs.TwoCopies.ConnectedBlocksAudit`.

Lean proof of the draft *Relative-error equilibration in logarithmically many connected blocks*
(31 October 2026): `q > 1`, a schedule with `K` disjoint connected windows, and `δ = (n-2) θ^K < 1`
give `1 - δ ≤ P_S(σ,τ)/π_s(τ) ≤ 1/(1-δ)`, so `O_q(log n + log 1/ε)` blocks give relative error `ε`.

- Build: `lake build Designs.TwoCopies.ConnectedBlocks.CircuitDesign`. Axioms: `lake build Designs.TwoCopies.ConnectedBlocksAudit`.
- `EquilibrationStatement.lean` imports only Mathlib and is the audit surface. It defines
  `MainTheorem`, `RelErrorBound` and `DepthCorollary`, proved in `Equilibration.lean` as `mainTheorem`,
  `relErrorBound` and `depthCorollary`.

The circuit form is in the same folder, with `CircuitDesignStatement.lean` as its audit
surface: for integer `q ≥ 2` and independent Haar gates on `U(q²)`, the second moment of the circuit
satisfies `(1-δ) M_Haar ≼ M_C ≼ (1/(1-δ)) M_Haar` in the completely positive order
(`circuitTheorem`), so `log(2n/ε)/log((q+1)²/(4q))` connected blocks form a relative-error `ε` unitary
2-design (`designCorollary`; `delta ≤ ε/2` is enough). The link to the chain is `M_C(Q_τ) = ∑_σ P_S(σ,τ) Q_σ`, where
`Q_x = ⊗ₖ Π^{x_k}` is a product of site symmetric and antisymmetric projectors and
`tr Q_x = q²ⁿ π(x)`. A schedule touching every site is measure-and-prepare onto the `Q_x`
(`schedMoment_expansion`). The Haar input is `Rqc.twirl2g_eq`.

**Correction to the draft.** Theorem 1 needs `1 ≤ K`. At `n = 2`, `K = 0` the schedule is empty,
`δ = 0` and `P_S` is the identity, so the claimed bound fails. Corollary 2 is unaffected.

| Draft | Lean |
|---|---|
| Step 1, characters | `GateOnCharacters.lean` |
| Step 2, voter genealogy | `VoterGenealogy.lean` (`voter_identity`) |
| Step 3, random clusters | `RandomCluster.lean` (`fk_expansion`); parity observation in `Equilibration.lean` |
| Step 4, percolation comparison | `Domination.lean`, by induction on the number of bonds rather than a sequential coupling |
| Step 5, cluster process | `SetPartitions.lean`, `ClusterProcess.lean` (`Fval_core`, `Fval_bot_le`) |
| Step 6 and Corollary 2 | `Equilibration.lean` |

## Edges sampled i.i.d. (Theorem R, in `Misc/`)

Lean proof of Theorem R of *Weak relative-error 2-designs when edges are sampled i.i.d.*
(`Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md`). The statements and the final proofs are in
`Misc/Designs/BlockEquilibration/`, because the circuit-level theorem `RelativeDesignEdges`
(`Results/Weak/Relative/SecondMoments.lean`) supersedes them; the tools are in
`Designs/Weak/Relative/SecondMoments/SignChain/`, since the relative-error criterion (`Designs/Weak/Relative/SecondMoments/CriterionStatement.lean`) uses them. Audit surface
`Misc/Designs/BlockEquilibration/RandomEdgeStatement.lean` (Mathlib only):
for a probability vector `w` on gates and any `c_G ≥ 0` below every cut weight `w(∂A)`, the averaged
sign kernel `P̄ = ∑_e w_e P_e` satisfies, for `σ, τ` of equal parity,
`1 − (n−1)(1−κ)^T ≤ P̄^T(σ,τ)/π_s(τ) ≤ 1 + A_q(e^δ − 1)` (`theoremR`), with `κ = p' c_G/2`,
`p' = ((q−1)/(q+1))²`, `δ = (n−1)((q+1)/(q−1))(1−κ)^T`, `A_q = 2q²(1+q^{−n})/(q²−1)`; hence relative
error `ε` after `T ≥ (2/(p' c_G)) log(1.72 A_q (q+1) n/((q−1)ε))` steps (`theoremRDepth`), and
`T ≥ (18/c_G) log(17.2 n/ε)` for `q = 2` (`theoremRQubit`).

| Note | Lean (files without a folder are in `Designs/Weak/Relative/SecondMoments/SignChain/`) |
|---|---|
| Step 1, signed partitions | `Defs.lean`: `SLab` (a label per site, a sign per label; empty labels give the factor `1 ± 1`) |
| Step 2, one gate; Step 4, merge weight | `GateSplit.lean` (`gate_same`, `gate_split`, `h_split`, `h_merge_ge`) |
| Step 6, base case | `Labels.lean`; scalar inequalities in `Algebra.lean` |
| Step 5, counting parts | `Misc/Designs/BlockEquilibration/RandomEdge/{Labels, Algebra}.lean` |
| Steps 3, 5, 6 | `Misc/Designs/BlockEquilibration/RandomEdge/Main.lean`: no Markov chain `Q`; an induction on `T` over all signed labellings, splitting off the first step (`claim`) |
| Depth corollaries | `Misc/Designs/BlockEquilibration/RandomEdge/Depth.lean` |

These theorems are about the sign chain only; the circuit is treated by the relative-error criterion. The complete-graph corollary is not
stated separately (it is `theoremRQubit` with `c_G = 2/n`).

## Wall cost `m*` in place of the window count

Lean proof of the note *Wall cost m\* in place of the window count K* (`Misc/Designs/BlockEquilibration/note/wall_cost.md`). This part is in `Misc/` (nothing downstream uses it): the files are `Misc/Designs/BlockEquilibration/WallCost/*.lean`, module names `Misc.Designs.BlockEquilibration.WallCost.*`, built by `lake build Misc`, with axiom lines in `MiscAudit` (not in `Designs/TwoCopies/ConnectedBlocksAudit.lean`). Audit surface
`Misc/Designs/BlockEquilibration/WallCostStatement.lean` and, for Proposition 8, `Misc/Designs/BlockEquilibration/WallCostCexStatement.lean` (both Mathlib only); proofs in
`Misc/Designs/BlockEquilibration/WallCost/`, glued in `WallCost/Main.lean` and `WallCost/CexMain.lean` there. In the table below, file names without a folder are in that `WallCost/` folder. Every numbered statement of the note is
proved; the negative findings of Section 9 (numerical counts) are not formalized.

| Note | Lean |
|---|---|
| Lemma 1 (live block, adjoint identity, Gram matrix) | `WallCost/Chars.lean`, `PiGeom.lean`, `ProjPi.lean`, `Gram.lean` |
| Theorem 1 (`‖P_S − Π‖ ≤ c_n^{m*}`) | `L2Upper.lean` (`wallL2Strong`), `L2Lower.lean` (`wallL2`) |
| Theorem 2 (reversal, doubling, superadditivity) | `Reverse.lean` (`mstarReverse`, `mstarDouble`), `Basic.lean` (`mstarSuperadd`), `Example.lean` |
| Theorem 3 (`β^{m*} ≤ ‖P_S − Π‖`, equality at n = 3) | `Paths.lean`, `L2Lower.lean` (`wallL2Lower`, `wallL2Exact3`) |
| Lemma 4, Lemma C, Corollary 4.1 | `Moment.lean` |
| Theorem 5, Proposition 7 | `Union.lean` (`wallUnion`, `wallUnionCount`, `wallLowerFix`) |
| Corollary 5.1, Corollary 5.4 | `BurnIn.lean`, `Main.lean` (`burnIn`, `burnInSimple`, `burnInRatio`, `brickworkRatio`, `hypercubeRatio`) |
| Lemmas 5.2, 5.3 | `Layers.lean` (`layerBound`, `brickworkMstar`), `Hypercube.lean` (`hypercubeMstar`) |
| Theorem 6 | `Smoothing.lean` (`smoothing`), `Hybrid.lean`, `Main.lean` (`hybrid`) |
| Proposition 8(a), m* of the family | `CexMstar.lean` (`cexMstar`) |
| Proposition 8(b), bad order, exact value `(1 − ρ_r)^M` | `CexBadPerc.lean`, `CexBadGen.lean`, `CexBadSites.lean`, `CexBadPhases.lean`, `CexBad.lean` (`cexBadOrder`) |
| Proposition 8(c), good order | `CexGood.lean` (`cexGoodOrder`) |
| Proposition 8, conclusion (i) | `CexRefute.lean`, `CexMain.lean` (`cexRefutes`) |

Deviations from the note.

- The adapted partition process with condition (P) is represented by its Bellman value `advValue`: the largest
  expected value over adaptive adversaries who choose the direction and a merge probability in `[p′, 1]` at each
  conflict. Every process satisfying (P) is bounded by it, so the bounds are those of the note.
- Theorem 5 is proved by an induction on the gate list with the right-hand side as potential, not by the token
  argument; the statement is the same.
- Theorem 1 avoids spectral theory: `‖(P_S − Π)f‖² = ⟨f, Yf⟩` with `Y = P_{S^rev S} − Π`, iterated Cauchy–Schwarz
  and a Hilbert–Schmidt bound reduce it to `tr Y^N`, which is a trace in the character basis bounded by the sine
  weight. Theorem 3 bounds the operator norm from below by `tr Y^N` and a closed wall of cost `2m*(S)`.
- Theorems 2 and 3 take `q → ∞` as one explicit large `q` (`100 · 2^n · 4^{|S|}`), with the Gram estimate
  `|G′(T,U) − [T = U]| ≤ 10/q`.
- Proposition 7 (`WallLowerFix`) needs `1 ≤ n`: on zero sites the excess of the empty partition is `−1`.
- Step 6 of the log-depth proof is the public lemma `ratio_of_Fval` in `Equilibration.lean` (any bound `δ < 1` on the
  cluster quantity), and `mainTheorem` is derived from it.
- Proposition 8 is stated for chain length `r ≥ 1` (the note takes `r ≥ 2`); `r = 1` works as well. Part (b) is
  proved by a percolation functional defined by recursion on the edge list (invariant under reordering the edges),
  not by `edgeAt` and a product-measure independence argument. Part (a) uses superadditivity to drop the first busy
  phases instead of the note's start-pattern analysis.

## 1D brickwork: circuit form of the upper bound, and a lower bound

The files of this section are in `Misc/Designs/BlockEquilibration/` (modules `Misc.Designs.BlockEquilibration.…`), because they use the
wall-cost results there (`brickworkRatio`, the Gram identities).

**Upper bound.** `BrickworkCircuitStatement.lean` states `brickworkRatio` for the second moment of the circuit in the
completely positive order: `2P` layers on `n ≥ 4` sites, `1 ≤ K < P` and
`δ = ((1+θ^K)^{n-2} − 1) θ^{2(P−K)−1}` give `(1−δ) M_Haar ≼ M_C ≼ (1/(1−δ)) M_Haar` (`brickworkCircuit`), and relative
error `ε` if `δ ≤ ε/(1+ε)` (`brickworkDesign`). Proof: `Misc/Designs/BlockEquilibration/Quantum/BrickworkCircuit.lean`; `momentBetween_of_ratio` does
this step for any schedule that touches every site.

**Lower bound.** `BrickworkLowerStatement.lean`, for even `n ≥ 4` and every depth `T`:

`ε(T) ≥ ∑_{j odd, j < n/2} A_j μ_j^{2⌊T/2⌋}`, with `μ_j = (2q/(q²+1)) cos(jπ/n)` and the exact finite-`n` amplitudes
`A_j = (4/n) cot²(jπ/n) ((q²+1)² − 4q² cos(2jπ/n))² / ((q⁴−1)(q⁴ − 2q² cos(2jπ/n) + 1)) · (qⁿ+1)/(qⁿ−1)`.

It is proved for the label chain (`brickworkReturnLower`, `brickworkRelErrorLower`) and, for `T ≥ 1`, for the circuit in
the completely positive order (`brickworkCircuitLower`). Consequence (`brickworkDepthLower`): relative error `ε` needs
`T ≥ log(4(q²−1) cot²(π/n) / ((q²+1) n ε)) / log(1/μ_1)`.

| Step | Lean |
|---|---|
| A layer is a self-adjoint projection; its action on one wall | `Misc/Designs/BlockEquilibration/BrickworkLower/Layer.lean` |
| `⟨f, K f⟩ ≥ ∑ λ_i ⟨f, e_i⟩²/‖e_i‖²` for orthogonal eigenfunctions `e_i` of `K = A(BA)^P` | `Misc/Designs/BlockEquilibration/BrickworkLower/Rayleigh.lean` |
| The sine modes, their norms, and their values at the label `- + ⋯ + -` | `Misc/Designs/BlockEquilibration/BrickworkLower/Modes.lean` |
| Assembly; even depths (one more layer cannot increase the error) | `Misc/Designs/BlockEquilibration/BrickworkLower/Main.lean` |
| From the label chain to the circuit (test operator `Q_τ`), and the depth corollary | `Misc/Designs/BlockEquilibration/Quantum/BrickworkLower.lean` |

Not proved: odd `n`, and that `- + ⋯ + -` is the worst label (it is in the exact numerics tried so far, even `n ≤ 10`).
