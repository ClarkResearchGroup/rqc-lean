# Inventory

Open work, and choices that look like mistakes but were made on purpose. The layout is in `MAP.md`, the rules (including protected files) in `CLAUDE.md`, the results in `README.md`.

## Made on purpose

- **Variance and concentration bounds.** The `log²` and moment bounds and `theoremVar2_final` (`Variance/`), the θ-free bound `theoremVar2'_final` (`ThetaFree/`) and the log-free bound `theoremVar3_final` (`LogFree/`) are all kept as stated theorems. The unconditional and θ-free proofs (`Misc/ExactEntropy/Variance{Unconditional,ThetaFree}{Proof,Statement}.lean`, `VarianceConditionalProof.lean`, `PoincareBridge.lean`, `Variance/{Moments, MomentsScalar, MomentBound}`, `ThetaFree/VarianceBound`) and the concentration proofs `Misc/EntropyRates/Conc{,ThetaFree}Proof.lean` are in `Misc/`, because the log-free bound is asymptotically better. `theoremVar3_final` calls helper lemmas of the other two generations but none of their theorems. `LogFree.var_S_logFree` is a near copy of `ThetaFree.var_S_thetaFree` with different moment inputs. `theoremVar2'_final` is better for `τ ≲ 20`, `theoremVar3_final` beyond, and `theoremVar1_final` is the only bound valid for `d ≥ 2` without trace normalisation.
- **`Theorem4`** is stated in `Monitored/ExactEntropy/Statement.lean` but proved in `EntropyRates`. It has no Statement file of its own, because that would split the protected one.
- **`X_eq` needs an explicit `rfl`.** `Walk.X` is `Wᴴ * W` and the frozen `Monitored/ExactEntropy/Statement.lean` says `star W * W`, so the bridge in `Monitored/ExactEntropy/Bridge.lean` cannot use `rw` or `simp`.
- **Heartbeats.** No `set_option maxHeartbeats` anywhere; every declaration compiles under the default limit. The only option set is `set_option maxRecDepth 100000` in `Misc/PcgLean/Cert/LogValid`. The declarations closest to the limit (136k to 113k heartbeats, the first to break if Mathlib moves) are `diag4_scalar`, `dGm_split`, `dII_q_aux`, `bulk_beta`. Expensive `linarith` / `nlinarith` calls name their hypotheses with `only [...]`. `Misc/PcgLean/Cert/Table.lean` is data validated by `LogValid`; its list `logTbl` is split into eight pieces of at most 32 entries because elaboration cost grows faster than the length.
- **Shared estimates kept specific on purpose.** `PowerSums.κ_le_eps` (`κ ≤ 1.004 ε²`, `ExactEntropy/Tools/PowerSumBounds`) is a short case of the core `Rqc.PowerSums.κ_le_mul`, because the constant `1.004` belongs to the entropy-walk theorems. `ThetaFree.inv_one_sub_le` stays in `ThetaFree/Scalar` as a constant-specific helper. The copies of `δD` and `K` in `ExactEntropy/Statement.lean` are deliberate; `ExactEntropy/Proof.lean` bridges them to `EulerMaclaurin.δD` and `K` (`δD_eq`, `K_eq`, `RHSsimple_eq`). The one-off numerical expansions of `H_succ` (`Coefficient/BrownianClosedForms`, `Covariance/CovComp.cc_H_facts`, `FirstOrderTerm/BoundaryGAux.bg_H`, `FirstOrderTerm/BulkInstScalar`, `FirstOrderTerm/Sums.sum_Wm_le_log`) are not duplicates of the core family `Analysis/Harmonic`.
- **Bridge and sanity statements kept on purpose** (no consumer, safe to delete): `ExactEntropyStatement.sT_eq`, `MT_eq`, `NoisyStatement.purity_eq_choiPurity`, `NoisyA.Pstep_eq_markovOp`, `Coefficient.ThirdOrder.check_E0_tight`, `PCG.conjA_ring_of_cert` (with `PCG.conjA_ring`, which only it uses; both in `Misc/PcgLean/`). `Rqc.HaarStep.Ex_zero` and `NoisyStatement.Ek_zero` are used only as `simp` arguments and stay.

## Open follow-up work

Mathematics

1. **Higher-degree Weingarten.** `Wg d 4` is not written out (the same method as degree 3, a `24 × 24` Gram matrix over `S₄` with `decide` tables, would do). The off-diagonal degree-3 tables of `Haar/DiagMoments` (`E_g3`, `E_k3`, `E_l3`, `E_f3`) and the other tables of `Rqc.Cubic` and `Rqc.DiagMoments` are proved by symmetry and are not cross-checked against the calculus; this needs index patterns with `i ≠ i'`.
2. **Local-gate circuits in the core.** Brickwork circuit layers (a circuit as a product of embedded gates on ordered sites), the degree-2 local twirl (two copies of a register) and positivity of the partial trace are not done. The block-diagonal `embedU` of the Harish-Chandra peeling does not use `Circuit/Local`.
3. **Classical-quantum bridge.** No file relates the degree-2 Haar twirl of the core (`Haar/Twirl2Operator`) to `PCG.piRing` and the perfect-matching ensemble of `PcgLean` (`Misc/PcgLean/`), which imports only `Analysis/KL` and `Analysis/Monotone` from the core.
4. **Further index-generic statements.** The `Fin d`-indexed modules listed in `RqcLean/README.md`, section 4.13, could be generalised mechanically where a consumer for another index type appears. The modules that need a total order would take `[LinearOrder ι]` or a chosen `ι ≃ Fin (card ι)`.
5. **Rederiving `Walk.hasDerivAt_psi_shift`, `hasDerivAt_psi_first`** from `hasDerivAt_psi_shift_gen` needs `∏ᵢ pᵢ^{(δ+n₀eₘ)ᵢ−δᵢ} = pₘ^{n₀}` and is no shorter than their 5-line proofs. A process-level lemma `∫ W(X_t) · tr X_tⁿ = …` for a weight `W X = ∑ⱼ altRatio αⱼ X` would make `E_master1`, `E_master2` instances of it, but each instance is no shorter than the present proofs (6 and about 12 lines).
6. **Provenance of `PcgLean`** (now `Misc/PcgLean/`). Locate its origin project ("Perfect Matching 2-designs") and check whether that project has moved on.
7. **Path gap.** Main-line constants contain its value `(q−1)²/(q²+1)` (`pathGapGe_value`; exact for `q ≥ 2`, `k ≥ 2`: `PathGap.pathGapTheorem`, `PathGap.Qubit.qubitPathGapTheorem`). The symbol `StrongKDesign.pathGap q k` and the proof of its positivity that does not use the value are in `Misc/Designs/StrongKDesign/Middle/`, for the statements in `Misc/` that use the symbol.
8. **Conditional results.** `LargeQTheorem` and `LargeQTradeoff` (stated in `Misc/Designs/StrongKDesign/LargeQStatement.lean`,
   proved in `Misc/Designs/StrongKDesign/LargeQProof.lean`) assume `LargeQSandwich`, which is not proved. No `k`-design
   statement on the main line has an unproved hypothesis.
9. **Matched reduction from `k` to 2 with a constant factor.** `randomEdgeMatchedLogLog` gives a strong `k`-design from
   `C(q, k) (1 + log(1 + log n)) T₂` random edges of any connected graph, `T₂` the 2-design count at the same
   additive error. A constant factor on every connected graph is open; it is proved at bounded degree
   (`randomEdgeMatchedDegAnyConstCasc`, with a constant that depends on the degree). The constant of `randomEdgeMatchedLogLog` is existential; no
   explicit version (`Const`) is written. The weak relative version `relRandomEdgeMatched` has the same factor, and
   there too a constant factor is open. Both are for uniformly random edges of a graph, not for general laws of the
   pairs of sites.
10. **Cost `k log(2k)`.** `sweepSharpDesign` uses the 2-design count at error `c ε⁴/k⁶`; error `c ε/k⁴` would need a two-block lift
    whose error is linear in the parallel error. The constants of the `k log(2k)` theorems are only shown to exist. They do not
    depend on `k`.

Code hygiene

11. **Unused declarations.** The `reindexUG` family of `Haar/Index` (`reindexUG`, `reindexHomeo`, `continuous_reindexUG`, `map_reindexUG_haarι`, `reindexUG_measurePreserving`, `integral_reindexUG`, `reindex_cjι`) has no user in the library; it is documented API with audit lines and can be deleted if API without a consumer is not wanted. `OneStep.sum_chi_nR`, `Coefficient.pf_w2`, `Coefficient.pf_w11`, `Setting.stepC_def` are unreferenced and can be deleted. In the core, a reachability analysis finds declarations with no reference outside `RqcLean/Audit.lean`; the Kraus algebra lemmas (`krausMap_neg/sub/smul/option`, `krausAdj_neg/sub`, `conjTranspose_krausMap/krausAdj`, `isHermitian_krausMap_one`, `isHermitian_krausAdj_one`) and `Weingarten.numCycles_eq_fintype_card` are the ones that no docstring or README mentions. Rerun the analysis before deleting.
12. **Dead local facts.** About 340 candidate `have` facts have not been tested for deletion (a `have` is dead when the file still compiles without it): about 310 in the core (largest: `Matrix/Klein` 24, `Haar/Poincare/Mollifier` 22, `Analysis/LogTaylor` 15, `Analysis/Gronwall` 15, `Spectral/HarishChandra/Secular` 14, `Haar/Weingarten/Degree3` 13, `Spectral/HarishChandra/Assembly` 12, `Haar/Twirl2` 12, `Haar/Twirl3` 12) and about 26 in the protected files (25 in `Noisy/TheoremA/Hierarchy.lean`). Facts that `linarith`, `nlinarith` or `positivity` use implicitly are kept; replacing those calls by `linarith only [...]` would make the facts visible uses.
13. **`Degree3` and `Twirl3`.** `Haar/Weingarten/Degree3` imports `Haar/Twirl3` only for `E_diag_cube_of_weingarten`; splitting that theorem into its own module would free `Degree3` of `Twirl3`.
14. **Docstrings.** The docstring of `Monitored/Noisy/Statement.lean` (lines 12 and 14) says `HaarStep.step B` and `HaarStep.Ex`; they are `Rqc.HaarStep.step` and `Rqc.HaarStep.Ex`. It is a protected file, so the edit has to be announced. The modules `Coefficient/BulkLabels`, `Coefficient/BrownianComparison`, `Coefficient/BrownianComparisonBulk`, `Coefficient/Glue` have docstring paragraphs that narrate removed declarations in the past tense.
15. **Optional renames.** `Variance/Klein2`, `PcgLean/Cert/MSound`, `Cert/QSound` have names that could follow their content (`docs/RENAMES.md`, block `OPT`). "Final" stays in the headline names (`theoremVar2_final`, `TheoremVar2'Final`, ...).
16. **Architecture-specific files in `K2` and `Lift`.** Several cannot move until definitions are split out of Statement files; the table at the end of `Designs/Lift/README.md` lists them.
17. **Stale paths in Statement docstrings.** Some Statement files of `Designs/` still cite modules by the path they had before 2026-12-13 (`docs/RENAMES.md`, section 10). They are protected, so the edit has to be announced.

## Open decisions

**Shared Statement module for `U`, `haar`, `pathMeasure`.** `Monitored/Noisy/Statement.lean` imports `Monitored/ExactEntropy/Statement.lean` for the unitary group, Haar measure and path measure of the walk; this is the last import of one project by another. A new Mathlib-only module holding those three definitions, imported by both Statement files, would remove it. That moves definitions out of `ExactEntropy/Statement.lean` and changes the import lines of `Noisy/Statement.lean`, i.e. it edits two files of the audit surface. Nothing else depends on it.

**Normalization of the error `ε` of a strong design.** Two conventions are in use, and we should decide clearly which one to go for. Here `ε` is a
total variation distance, equal to half the trace norm: an experimenter distinguishes the circuit from Haar with probability at most `1/2 + ε/2`.
The strong-design paper (arXiv:2509.26310) is reported to use the full trace norm, so its `ε` is twice ours (to be checked against the paper). The
choice affects every explicit constant with `log(1/ε)` or `ε²`, the comparison with the literature, and the public repository, which shares the
definitions (`ApproxDesign/Statement.lean`). Current leaning of the owner (25 Dec 2026, not
final, to be settled later): keep `1/2 + ε/2`, and perhaps redefine relative error in the same way. One reading of that: today relative error `ε`
(factor `1 ± ε`) gives success probability at most `1/2 + ε/4` (`RelativeSuccess`, `ApproxDesign/EquivalenceStatement.lean`); with the factor
`1 ± 2ε` it would give `1/2 + ε/2`, so that relative error `ε` implies additive error `ε`. The alternative is the full trace norm, `1/2 + ε/4`,
with relative error as it is. Until it is settled, say which convention is meant wherever a bound from the literature is quoted.
