# Inventory

Open work, and choices that look like mistakes but were made on purpose. The layout is in `MAP.md`, the rules (including protected files) in `CLAUDE.md`, the results in `README.md`.

## Made on purpose

- **Variance and concentration bounds.** The `log²` and moment bounds and `theoremVar2_final` (`Misc/ExactEntropy/Variance/`), the θ-free bound `theoremVar2'_final` (`ThetaFree/`) and the log-free bound `theoremVar3_final` (`LogFree/`) are all kept as stated theorems. The unconditional and θ-free proofs (`Misc/ExactEntropy/Variance{Unconditional,ThetaFree}{Proof,Statement}.lean`, `VarianceConditionalProof.lean`, `PoincareBridge.lean`, `Misc/ExactEntropy/Variance/`, `Misc/ExactEntropy/ThetaFree/VarianceBound`) and the concentration proofs `Misc/EntropyRates/Conc{,ThetaFree}Proof.lean` are in `Misc/`, because the log-free bound is asymptotically better. `theoremVar3_final` calls helper lemmas of the other two generations but none of their theorems. `LogFree.var_S_logFree` is a near copy of `ThetaFree.var_S_thetaFree` with different moment inputs. `theoremVar2'_final` is better for `τ ≲ 14`, `theoremVar3_final` beyond, and `theoremVar1_final` is the only bound valid for `d ≥ 2` without trace normalisation.
- **`Theorem4`** is stated in `Monitored/ExactEntropy/Statement.lean` but proved in `EntropyRates`. It has no Statement file of its own, because that would split the protected one.
- **`X_eq` needs an explicit `rfl`.** `Walk.X` is `Wᴴ * W` and the frozen `Monitored/ExactEntropy/Statement.lean` says `star W * W`, so the bridge in `Monitored/ExactEntropy/Bridge.lean` cannot use `rw` or `simp`.
- **Heartbeats.** No `set_option maxHeartbeats` anywhere; every declaration compiles under the default limit. The only options set are `maxRecDepth 100000`, in `Misc/PcgLean/Cert/LogValid` and `HigherMoment/PathGap/Qubit/FiniteForms/{OneLayerData, TwoLayerData}`, and `linter.unused*` in a few files of `Monitored/` and `Misc/PcgLean/`. The declarations closest to the limit (136k to 113k heartbeats, the first to break if Mathlib moves) are `diag4_scalar`, `dGm_split`, `dII_q_aux`, `bulk_beta`. Expensive `linarith` / `nlinarith` calls name their hypotheses with `only [...]`. `Misc/PcgLean/Cert/Table.lean` is data validated by `LogValid`; its list `logTbl` is split into eight pieces of at most 32 entries because elaboration cost grows faster than the length.
- **Shared estimates kept specific on purpose.** `PowerSums.κ_le_eps` (`κ ≤ 1.004 ε²`, `ExactEntropy/Tools/PowerSumBounds`) is a short case of the core `Rqc.PowerSums.κ_le_mul`, because the constant `1.004` belongs to the entropy-walk theorems. `ThetaFree.inv_one_sub_le` stays in `ThetaFree/Scalar` as a constant-specific helper. The copies of `δD` and `K` in `Misc/ExactEntropy/Statement.lean` are deliberate; `Misc/ExactEntropy/Proof.lean` bridges them to `EulerMaclaurin.δD` and `K` (`δD_eq`, `K_eq`, `RHSsimple_eq`). The one-off numerical expansions of `H_succ` (`Coefficient/BrownianClosedForms`, `Covariance/CovComp.cc_H_facts`, `FirstOrderTerm/BoundaryGAux.bg_H`, `FirstOrderTerm/BulkInstScalar`, `FirstOrderTerm/Sums.sum_Wm_le_log`) are not duplicates of the core family `Analysis/Harmonic`.
- **Bridge and sanity statements kept on purpose** (no consumer, safe to delete): `ExactEntropyStatement.sT_eq`, `MT_eq`, `NoisyStatement.purity_eq_choiPurity`, `NoisyA.Pstep_eq_markovOp`, `Coefficient.ThirdOrder.check_E0_tight`, `PCG.conjA_ring_of_cert` (with `PCG.conjA_ring`, which only it uses; both in `Misc/PcgLean/`). `Rqc.HaarStep.Ex_zero` and `NoisyStatement.Ek_zero` are used only as `simp` arguments and stay.

## Open follow-up work

Mathematics

1. **Higher-degree Weingarten.** `Wg d 4` is not written out (the same method as degree 3, a `24 × 24` Gram matrix over `S₄` with `decide` tables, would do).
2. **Local-gate circuits in the core.** Brickwork circuit layers (a circuit as a product of embedded gates on ordered sites), the degree-2 local twirl (two copies of a register) and positivity of the partial trace are not done. The block-diagonal `embedU` of the Harish-Chandra peeling does not use `Circuit/Local`.
3. **Classical-quantum bridge.** No file relates the degree-2 Haar twirl of the core (`Haar/Twirl2Operator`) to `PCG.piRing` and the perfect-matching ensemble of `PcgLean` (`Misc/PcgLean/`), which imports only `Analysis/KL` and `Analysis/Monotone` from the core.
4. **Further index-generic statements.** The `Fin d`-indexed modules listed in `RqcLean/README.md`, section 4.13, could be generalised mechanically where a consumer for another index type appears. The modules that need a total order would take `[LinearOrder ι]` or a chosen `ι ≃ Fin (card ι)`.
5. **Rederiving `Walk.hasDerivAt_psi_shift`, `hasDerivAt_psi_first`** from `hasDerivAt_psi_shift_gen` needs `∏ᵢ pᵢ^{(δ+n₀eₘ)ᵢ−δᵢ} = pₘ^{n₀}` and is no shorter than their 5-line proofs. A process-level lemma `∫ W(X_t) · tr X_tⁿ = …` for a weight `W X = ∑ⱼ altRatio αⱼ X` would make `E_master1`, `E_master2` instances of it, but each instance is no shorter than the present proofs (6 and about 12 lines).
6. **Provenance of `PcgLean`** (now `Misc/PcgLean/`). Locate its origin project ("Perfect Matching 2-designs") and check whether that project has moved on.
7. **Conditional results.** `LargeQTheorem` and `LargeQTradeoff` (stated in `Misc/Designs/StrongKDesign/LargeQStatement.lean`,
   proved in `Misc/Designs/StrongKDesign/LargeQProof.lean`) assume `LargeQSandwich`, which is not proved. No `k`-design
   statement on the main line has an unproved hypothesis.
8. **Matched reduction from `k` to 2 with a constant factor.** `randomEdgeMatchedLogLog` gives a strong `k`-design from
   `C(q) k log²(2k) (1 + log(1 + log n)) T₂` random edges of any connected graph, `T₂` the 2-design count at the same
   additive error. A constant factor on every connected graph is open; it is proved at bounded degree
   (`randomEdgeMatchedDegAnyPoly`, with a factor `k log²(2k)` and a constant that depends on the degree). The weak relative version
   `relRandomEdgeMatched` has the factor `C(q) log(2k) (k + log(1 + log n))`, and there too a factor without `log log n` is open. Both are for
   uniformly random edges of a graph. For general distributions of the pairs `relRandomEdgeMatchedCut` gives weak relative error `ε`
   after order `(k + log n) / h + T₂` gates, if `k⁸ ≤ qⁿ`; `T₂` is the count of a weak 2-design with additive error `ε`, and `h` measures
   the boundaries of small sets as in `RelRandomEdgeBoundary`. Open: a strong version for general distributions, and
   larger `k`.
9. **Cost `k log(2k)`.** `sweepSharpDesign` uses the 2-design count at error `ε/(10000 k⁴)`. The theorems on random edges use it at
    error `θ⁴/(160000 k⁶)`; an error linear in `θ` would need their middle theorem in overlap (`AOvlLe`), as `middleSweepOverlap` for sweeps. The constants of the `k log(2k)` theorems do not depend on `k`; in
    `sweepSharpDesign`, `periodicProfileDesign` and `rowExpander` they are explicit (`sweepC`), in the theorems with the
    diameter, for brickwork and for matchings they are only shown to exist.
    **Weak relative error without `log (2k)`.** For every fixed circuit, `exp(3000 q⁶) (k + log n + log(1/ε))` disjoint windows, each of which
    connects all `n` sites, are enough, for every `k` (`relKDesignLinear`,
    `Designs/Weak/Relative/HigherMoments/EveryCircuit/Theorem`; not in `Results/` yet). The constant is very large, so
    `relKDesign`, with the factor `log (2k)` and the constant `2 · 10⁶ log q`, gives fewer windows unless `k` is enormous. With
    moderate constants order `k + log n` is proved for one-dimensional brickwork (every `k`), and for
    `k⁸ ≤ qⁿ` for random matchings, random pairs and bounded-degree expanders; on a grid in `D` dimensions such bounds have a
    factor `(log 2k)^(1/D)`. For independent random gates the
    order is settled for every distribution of the pairs, if `log n ≤ k` and `k⁸ ≤ qⁿ`: `k / h + log(1/ε) / c`
    (`relRandomEdgeOrder`), so there these factors are necessary. For fixed circuits order
    `(k + log n) / h + log(1/ε)` windows are enough (`relWindowsBoundary`), where `h` compares the gates across small sets with
    the gates at a site. Open:
    * random gates and random matchings with `k⁸ > qⁿ`;
    * random gates with `k < log n`, where the necessity of `(log n) / h` is not proved in general;
    * fixed circuits: a constant of moderate size in `relKDesignLinear`. For gates between neighbours on a path every window has `h` at
      most `1 / log (2k)` for large `n`, so `relWindowsBoundary`, whose constant is moderate, does not give the right order
      for graphs with bottlenecks. The lower bound for every circuit, `relCutSizeOrderLower`,
      has a factor `1 / log k`;
    * random matchings: the lower bound is of order `k / log(1 + min(n, k)) + log (n/ε)`, the second term for even `n` and `ε` not exponentially small in `n` (`relMatchingOrderLower`,
      `relativeDepthLowerMatchings`), the upper bound of order `k + log (n/ε)` (`relMatchingLinear`).

Code hygiene

10. **Unused declarations.** In the `reindexUG` family of `Haar/Index`, `continuous_reindexUG`, `map_reindexUG_haarι` and `reindex_cjι` have no user outside that file and the audit; they are documented API and can be deleted if API without a consumer is not wanted (the others are used in `Designs/`, `PathGap` and `Haar/Weingarten/`). `OneStep.sum_chi_nR`, `Coefficient.pf_w2`, `Coefficient.pf_w11`, `Setting.stepC_def` are unreferenced and can be deleted. In the core, a reachability analysis finds declarations with no reference outside `RqcLean/Audit.lean`; the Kraus algebra lemmas (`krausMap_neg/sub/smul/option`, `krausAdj_neg/sub`, `conjTranspose_krausMap/krausAdj`, `isHermitian_krausMap_one`, `isHermitian_krausAdj_one`) and `Weingarten.numCycles_eq_fintype_card` are the ones that no docstring or README mentions. Rerun the analysis before deleting.
11. **Dead local facts.** About 300 candidate `have` facts have not been tested for deletion (a `have` is dead when the file still compiles without it): about 270 in the core (largest: `RqcLean/Entropy/Klein` 24, `Analysis/LogTaylor` 15, `Spectral/HarishChandra/Secular` 14, `Haar/Weingarten/Degree3` 13, `Spectral/HarishChandra/Assembly` 12, `Haar/Twirl2` 12, `Haar/Twirl3` 12) and a few in the protected files. Facts that `linarith`, `nlinarith` or `positivity` use implicitly are kept; replacing those calls by `linarith only [...]` would make the facts visible uses.
12. **Docstrings.** The docstring of `Monitored/Noisy/Statement.lean` (lines 12 and 14) says `HaarStep.step B` and `HaarStep.Ex`; they are `Rqc.HaarStep.step` and `Rqc.HaarStep.Ex`. It is a protected file, so the edit has to be announced. The modules `Coefficient/BulkLabels`, `Coefficient/BrownianComparison`, `Coefficient/BrownianComparisonBulk`, `Coefficient/Glue` have docstring paragraphs that narrate removed declarations in the past tense.
13. **Optional renames.** `Variance/Klein2`, `Misc/PcgLean/Cert/MSound`, `Misc/PcgLean/Cert/QSound` have names that could follow their content. "Final" stays in the headline names (`theoremVar2_final`, `TheoremVar2'Final`, ...).
14. **Definitions of single architectures in general folders.** Several cannot move until definitions are split out of Statement files; the table at the end of `Designs/KCopies/README.md` lists them. `starGraph`, which three files of `Results/` use, is in a file on random edges (`Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountDefsStatement.lean`) and belongs with the graphs in `Designs/Graphs/`.
15. **Two names for one count.** `reBd` (`Results/LowerBounds/Geometry.lean`) and `cutEdges` (`Designs/Model/GraphWeightStatement.lean`) both count the edges of a graph that leave a set of sites.
16. **Edge law in `RelativeDesignEdges` and `RelativeDesignTree`.** Both statements carry two hypotheses `h0`, `h1` that make the uniform weight a probability distribution. They follow from the graph having an edge, and `randomEdgeLaw`, which the other statements use, is defined without them.
17. **Constant of the weak relative-error designs.** `relIndependentSteps` has the constant `2 · 10⁶`. Several lemmas behind it are
    stated with a margin of about 2 (`capGain_stepChan_run`, `stepGain_stepChan_run`, `hsN_partCE_le_dropCopies`, `start_of_capGain`). With sharper
    numbers there, a count on paper gives `5 · 10⁵`. Not tried in Lean.
18. **Anticoncentration and relative error: what is proved on paper only.** `AnticoncentrationRelative` adds copies of one
    connected layout; layouts that connect all sites but are all different (sweeps in a changing order, on graphs of
    unbounded degree) are not covered. Also not in Lean: gates that are present only with some probability, random edges
    with `E` divided by the edge connectivity, and product inputs.

## Open decisions

**Shared Statement module for `U`, `haar`, `pathMeasure`.** `Monitored/Noisy/Statement.lean` imports `Monitored/ExactEntropy/Statement.lean` for the unitary group, Haar measure and path measure of the walk; `Designs/TwoCopies/ConnectedBlocks/CircuitDesignStatement.lean` imports it for the first two. A new Mathlib-only module holding those three definitions, imported by all three Statement files, would remove both imports. That moves definitions out of `ExactEntropy/Statement.lean` and changes the import lines of `Noisy/Statement.lean`, i.e. it edits files of the audit surface.

**Normalization of the error `ε` of a strong design.** Two conventions are in use, and we should decide clearly which one to go for. Here `ε` is a
total variation distance, equal to half the trace norm: an experimenter distinguishes the circuit from Haar with probability at most `1/2 + ε/2`.
Measurable error in arXiv:2507.06216 (Eq. (3)) is the full trace norm, so its `ε` is twice ours. The strong-design paper (arXiv:2509.26310) is reported to use the full trace norm as well (to be checked against the paper). The
choice affects every explicit constant with `log(1/ε)` or `ε²`, the comparison with the literature, and the public repository, which shares the
definitions (`Results/Definitions/Designs.lean`). Current leaning of the owner (25 Dec 2026, not
final, to be settled later): keep `1/2 + ε/2`, and perhaps redefine relative error in the same way. One reading of that: today relative error `ε`
(factor `1 ± ε`) gives success probability at most `1/2 + ε/4` (`RelativeSuccess`, `Results/Definitions/Equivalence.lean`); with the factor
`1 ± 2ε` it would give `1/2 + ε/2`, so that relative error `ε` implies additive error `ε`. The alternative is the full trace norm, `1/2 + ε/4`,
with relative error as it is. Until it is settled, say which convention is meant wherever a bound from the literature is quoted.

**Place of the hypercube.** `twoDesignHypercube` is stated in `Results/Strong/Additive/SecondMoments/RandomEdges/Architectures.lean`, but its circuit has layers, one for each dimension, in an order that may be random or fixed. The proof files are in `Designs/Strong/Additive/SecondMoments/Sweeps/`. The statement could move to `Results/Strong/Additive/SecondMoments/Sweeps/Architectures.lean`.

**Statements that do not use the definitions of a design.** `GridDBrickworkDepthLower` bounds the advantage of a two-query experiment; it could say that the circuit is not a strong 2-design, and a version for any graph could use `lightconeGraph`. The criteria for `k = 2` and `TreeDesignLower` are about two-query experiments, `ProfileK2` and `WindowsKDesign` about windows, and `CascadeLift` about the error for parallel queries. Decide which of them to restate with `IsStrongDesign` or `IsRelativeDesign`.

**Intermediate statements.** No statement in `Results/` needs `TwoDesignTypical`, `TwoDesignWeak`, `BoundarySumHalf`, `WeakDepthLowerErr` or `NestedCutsUniform`. They stay in the Statement files of `Designs/` for now; decide which of them, with their proofs, go to `Misc/`.
