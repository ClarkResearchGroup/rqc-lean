# Renames of the restructuring of 2026-10-24

> Since 2026-11-07 the project libraries live in group folders (`Monitored/{ExactEntropy,EntropyRates,Noisy}/`, `SecondMoment/{PcgLean,BlockEquilibration}/`, `HigherMoment/{BrickworkGap,BrauerLevels}/`; see `README.md`, "Folder layout"). Paths below predate that move: read `ExactEntropy/X` as `Monitored/ExactEntropy/X`, and so on.

The restructuring (owner decisions 1 to 3 of 2026-10-24, `INVENTORY.md` items 11 and 16) did three things, in four commits on top of `976ea26`:

1. **C1 (`3bd27f5`) and C2 (`2d97cd2`): a fifth library.** The rate notes `Rate`, `Rate2`, `Rate3`, `Rate4`, `Final`, the two concentration proofs `ConcProof`, `ConcProof2` and `Tools/DiagMomentClosedForms` (64 modules) moved from `ExactEntropy/` to the new leaf library `EntropyRates/`; `ExactEntropy/Proof.lean` was split (Theorems 1 and 2 stay, Theorems 3, 3′ and 4 are in `EntropyRates/Proof.lean`). Three modules that the rest of `ExactEntropy` needs stayed (`OneStep/Pivots`, `Fluct/EntropyBounds`, `Analysis/DBounds`) and three new modules cut the dependency (`OneStep/Zeta3`, `MainCleanAll`, and the core module `RqcLean/Spectral/PartitionPivots`).
2. **R1 (`47dd99e`): content-based module paths** (126 `git mv`, paths and import lines only).
3. **R2 (`c9841b5`): content-based namespaces and declaration names** (no path changes).

Headline theorem names and the namespaces `ExactEntropyStatement`, `NoisyStatement`, `NoisyA`, `PCG`, `Rqc` are unchanged; so are all theorem statements (the Statement files differ from `976ea26` in import lines and docstrings only). `HeadlineAudit.expected` is reproduced byte for byte. Paths below are relative to the repository root; "old" is the tree at `976ea26`, the last commit before the restructuring. Names inside the wave history of `INVENTORY.md` are old names. Sections 1 to 6 describe the restructuring; **section 7** records the renames of wave C (`4c9e275` to `d6861ac`, later the same day), which moved `HaarStep` to the core and changed 18 lemma names and the master-formula lemmas of the rate notes; **section 8** lists the declarations that wave D moved, deleted and added (no renames); the names of the other sections are those of the restructuring (`HaarStep` below is `ExactEntropy/HaarStep`, now `Rqc.HaarStep`).

## 1. Libraries

| old | new |
|---|---|
| `ExactEntropy` (153 files; `Rate*`, `Final`, `ConcProof{,2}` included) | `ExactEntropy` (91 files) and `EntropyRates` (65 files; imports `RqcLean` and `ExactEntropy`; imported only by `Audit.lean` and `HeadlineAudit.lean`) |
| `ExactEntropy.lean` (153 modules) | `ExactEntropy.lean` (91) and the new `EntropyRates.lean` (65) |
| `lean_lib` `ExactEntropy`, `Noisy`, `PcgLean`, `RqcLean` | the same four, plus `lean_lib` `EntropyRates` (a default target) |

## 2. Module paths

### 2.1 `ExactEntropy`: Statement files (the audit surface; only the file names changed)

The statements, the `Prop` names (`TheoremVar2'Final`, `TheoremConc2`, ...) and the namespace `ExactEntropyStatement` are untouched. The names follow the variance bound that each file states: *conditional* (on a Poincaré hypothesis), *unconditional*, *θ-free*, *log-free*.

| old | new |
|---|---|
| `ExactEntropy/MeanStatementAllTau.lean` | `ExactEntropy/MeanAllTauStatement.lean` |
| `ExactEntropy/VarianceStatement.lean` | `ExactEntropy/VarianceConditionalStatement.lean` |
| `ExactEntropy/VarianceStatementFinal.lean` | `ExactEntropy/VarianceUnconditionalStatement.lean` |
| `ExactEntropy/VarianceStatementFinal2.lean` | `ExactEntropy/VarianceThetaFreeStatement.lean` |
| `ExactEntropy/VarianceStatementFinal3.lean` | `ExactEntropy/VarianceLogFreeStatement.lean` |
| `ExactEntropy/ConcStatement2.lean` | `ExactEntropy/ConcThetaFreeStatement.lean` |
| `ExactEntropy/ConcStatement3.lean` | `ExactEntropy/ConcLogFreeStatement.lean` |

### 2.2 `ExactEntropy`: proof files at the top level

| old | new |
|---|---|
| `ExactEntropy/VarianceProof.lean` | `ExactEntropy/VarianceConditionalProof.lean` |
| `ExactEntropy/VarianceFinal.lean` | `ExactEntropy/VarianceUnconditionalProof.lean` |
| `ExactEntropy/VarianceFinal2.lean` | `ExactEntropy/VarianceThetaFreeProof.lean` |
| `ExactEntropy/VarianceFinal3.lean` | `ExactEntropy/VarianceLogFreeProof.lean` |
| `ExactEntropy/ConcProof3.lean` | `ExactEntropy/ConcLogFreeProof.lean` |

### 2.3 `ExactEntropy`: subdirectories

`CChannel/` is now part of `OneStep/`, `MeanVsD/` of `MeanChannel/`, `Route2/` is `ThetaFree/`, `Od/` is `LogFree/`; `Variance/Tier1` and `Tier2` are named after the bound they prove.

| old | new |
|---|---|
| `ExactEntropy/CChannel/Em2SqAlg.lean` | `ExactEntropy/OneStep/Em2SqAlg.lean` |
| `ExactEntropy/CChannel/PivotAlgebra.lean` | `ExactEntropy/OneStep/PivotAlgebra.lean` |
| `ExactEntropy/CChannel/PivotM1.lean` | `ExactEntropy/OneStep/PivotM1.lean` |
| `ExactEntropy/CChannel/PivotRel.lean` | `ExactEntropy/OneStep/PivotRel.lean` |
| `ExactEntropy/CChannel/Zeta4.lean` | `ExactEntropy/OneStep/Zeta4.lean` |
| `ExactEntropy/CChannel/Zeta4Proof.lean` | `ExactEntropy/OneStep/Zeta4Proof.lean` |
| `ExactEntropy/MeanVsD/Process.lean` | `ExactEntropy/MeanChannel/Process.lean` |
| `ExactEntropy/Route2/Assembly.lean` | `ExactEntropy/ThetaFree/Assembly.lean` |
| `ExactEntropy/Route2/Final.lean` | `ExactEntropy/ThetaFree/VarianceBound.lean` |
| `ExactEntropy/Route2/Gradient.lean` | `ExactEntropy/ThetaFree/Gradient.lean` |
| `ExactEntropy/Route2/IncrTwirl.lean` | `ExactEntropy/ThetaFree/IncrTwirl.lean` |
| `ExactEntropy/Route2/Increment.lean` | `ExactEntropy/ThetaFree/Increment.lean` |
| `ExactEntropy/Route2/RUpperGrad.lean` | `ExactEntropy/ThetaFree/RUpperGrad.lean` |
| `ExactEntropy/Route2/Scalar.lean` | `ExactEntropy/ThetaFree/Scalar.lean` |
| `ExactEntropy/Route2/StepVar.lean` | `ExactEntropy/ThetaFree/StepVar.lean` |
| `ExactEntropy/Od/MeanAllTau.lean` | `ExactEntropy/LogFree/MeanAllTau.lean` |
| `ExactEntropy/Od/MeanId.lean` | `ExactEntropy/LogFree/MeanIdentity.lean` |
| `ExactEntropy/Od/Moments.lean` | `ExactEntropy/LogFree/Moments.lean` |
| `ExactEntropy/Od/Normalised.lean` | `ExactEntropy/LogFree/Normalised.lean` |
| `ExactEntropy/Od/Renyi.lean` | `ExactEntropy/LogFree/Renyi.lean` |
| `ExactEntropy/Od/Scalar.lean` | `ExactEntropy/LogFree/Scalar.lean` |
| `ExactEntropy/Od/StepM2.lean` | `ExactEntropy/LogFree/StepM2.lean` |
| `ExactEntropy/Od/StepM3.lean` | `ExactEntropy/LogFree/StepM3.lean` |
| `ExactEntropy/Od/StepMh.lean` | `ExactEntropy/LogFree/StepMh.lean` |
| `ExactEntropy/Od/VarOd.lean` | `ExactEntropy/LogFree/VarianceBound.lean` |
| `ExactEntropy/Variance/Tier1.lean` | `ExactEntropy/Variance/LogSqBound.lean` |
| `ExactEntropy/Variance/Tier2.lean` | `ExactEntropy/Variance/MomentBound.lean` |
| `ExactEntropy/Variance/OneStep1.lean` | `ExactEntropy/Variance/LipschitzStep.lean` |
| `ExactEntropy/Variance/PropA.lean` | `ExactEntropy/Variance/ExpectedGradient.lean` |

### 2.4 Modules of the rate notes that stayed in `ExactEntropy` (C1)

Needed by the proofs of Theorems 1 and 2 and of the moment variance bound, so they could not move to the leaf. Their declarations moved with them to the namespaces given in section 4.

| old | new |
|---|---|
| `ExactEntropy/Rate/PivotBasic.lean` | `ExactEntropy/OneStep/Pivots.lean` |
| `ExactEntropy/Final/EntropyBounds.lean` | `ExactEntropy/Fluct/EntropyBounds.lean` |
| `ExactEntropy/Final/DBounds.lean` | `ExactEntropy/Analysis/DBounds.lean` |

### 2.5 `EntropyRates` (the 64 modules that left `ExactEntropy`)

`Rate/` is `Covariance/` (rate note 1), `Rate2/` is `Coefficient/` (rate note 2), `Rate3/` is `FirstOrderTerm/` (rate note 3), `Rate4/` is `AllTau/` (rate note 4), `Final/` is `Profiles/`. The new files `EntropyRates.lean` (root) and `EntropyRates/Proof.lean` (Theorems 3, 3′, 4, from `ExactEntropy/Proof.lean`) have no old path.

| old | new |
|---|---|
| `ExactEntropy/ConcProof.lean` | `EntropyRates/ConcProof.lean` |
| `ExactEntropy/ConcProof2.lean` | `EntropyRates/ConcThetaFreeProof.lean` |
| `ExactEntropy/Final/Main.lean` | `EntropyRates/Profiles/Main.lean` |
| `ExactEntropy/Final/Profiles.lean` | `EntropyRates/Profiles/PhiG.lean` |
| `ExactEntropy/Final/PhiGap.lean` | `EntropyRates/Profiles/PhiGap.lean` |
| `ExactEntropy/Rate/CovB.lean` | `EntropyRates/Covariance/CovB.lean` |
| `ExactEntropy/Rate/CovComp.lean` | `EntropyRates/Covariance/CovComp.lean` |
| `ExactEntropy/Rate/CovCompT.lean` | `EntropyRates/Covariance/CovCompScalar.lean` |
| `ExactEntropy/Rate/Defs.lean` | `EntropyRates/Covariance/Defs.lean` |
| `ExactEntropy/Rate/Diag4.lean` | `EntropyRates/Covariance/Diag4.lean` |
| `ExactEntropy/Rate/ExactCov.lean` | `EntropyRates/Covariance/ExactCov.lean` |
| `ExactEntropy/Rate/Main.lean` | `EntropyRates/Covariance/KBound.lean` |
| `ExactEntropy/Rate/Decomp.lean` | `EntropyRates/Covariance/LogRatioBound.lean` |
| `ExactEntropy/Rate/Master1.lean` | `EntropyRates/Covariance/Master1.lean` |
| `ExactEntropy/Rate/OneStep2.lean` | `EntropyRates/Covariance/PivotMoments.lean` |
| `ExactEntropy/Rate/ZStep.lean` | `EntropyRates/Covariance/ZStep.lean` |
| `ExactEntropy/Rate/Zeta4Moment.lean` | `EntropyRates/Covariance/Zeta4Moment.lean` |
| `ExactEntropy/Rate2/Brown2.lean` | `EntropyRates/Coefficient/BrownianClosedForms.lean` |
| `ExactEntropy/Rate2/Comp2.lean` | `EntropyRates/Coefficient/BrownianComparison.lean` |
| `ExactEntropy/Rate2/Comp2Bulk.lean` | `EntropyRates/Coefficient/BrownianComparisonBulk.lean` |
| `ExactEntropy/Rate2/BrownExp.lean` | `EntropyRates/Coefficient/BrownianExpansions.lean` |
| `ExactEntropy/Rate2/Bulk.lean` | `EntropyRates/Coefficient/Bulk.lean` |
| `ExactEntropy/Rate2/OneStep3.lean` | `EntropyRates/Coefficient/BulkLabels.lean` |
| `ExactEntropy/Rate2/Cubic.lean` | `EntropyRates/Coefficient/Decomposition.lean` |
| `ExactEntropy/Rate2/Defs.lean` | `EntropyRates/Coefficient/Defs.lean` |
| `ExactEntropy/Rate2/Deriv3.lean` | `EntropyRates/Coefficient/Deriv3.lean` |
| `ExactEntropy/Rate2/Deriv3b.lean` | `EntropyRates/Coefficient/Deriv3Haar.lean` |
| `ExactEntropy/Rate2/Deriv3a.lean` | `EntropyRates/Coefficient/Deriv3Scalar.lean` |
| `ExactEntropy/Rate2/ExactT2.lean` | `EntropyRates/Coefficient/ExactT2.lean` |
| `ExactEntropy/Rate2/ExpPoly.lean` | `EntropyRates/Coefficient/ExpPoly.lean` |
| `ExactEntropy/Rate2/Main.lean` | `EntropyRates/Coefficient/Glue.lean` |
| `ExactEntropy/Rate2/HaarMoments3.lean` | `EntropyRates/Coefficient/HaarMoments3.lean` |
| `ExactEntropy/Rate2/Master2.lean` | `EntropyRates/Coefficient/Master2.lean` |
| `ExactEntropy/Rate2/O3.lean` | `EntropyRates/Coefficient/ThirdOrder.lean` |
| `ExactEntropy/Rate2/O3Data.lean` | `EntropyRates/Coefficient/ThirdOrderData.lean` |
| `ExactEntropy/Rate2/O3Ident.lean` | `EntropyRates/Coefficient/ThirdOrderIdent.lean` |
| `ExactEntropy/Rate2/Weights2.lean` | `EntropyRates/Coefficient/Weights2.lean` |
| `ExactEntropy/Rate3/Boundary.lean` | `EntropyRates/FirstOrderTerm/Boundary.lean` |
| `ExactEntropy/Rate3/BoundaryG.lean` | `EntropyRates/FirstOrderTerm/BoundaryG.lean` |
| `ExactEntropy/Rate3/BoundaryGAux.lean` | `EntropyRates/FirstOrderTerm/BoundaryGAux.lean` |
| `ExactEntropy/Rate3/Brackets.lean` | `EntropyRates/FirstOrderTerm/Brackets.lean` |
| `ExactEntropy/Rate3/Bulk.lean` | `EntropyRates/FirstOrderTerm/Bulk.lean` |
| `ExactEntropy/Rate3/BulkInst.lean` | `EntropyRates/FirstOrderTerm/BulkInst.lean` |
| `ExactEntropy/Rate3/BulkInstScalar.lean` | `EntropyRates/FirstOrderTerm/BulkInstScalar.lean` |
| `ExactEntropy/Rate3/Comparisons.lean` | `EntropyRates/FirstOrderTerm/Comparisons.lean` |
| `ExactEntropy/Rate3/Defs.lean` | `EntropyRates/FirstOrderTerm/Defs.lean` |
| `ExactEntropy/Rate3/Drift.lean` | `EntropyRates/FirstOrderTerm/Drift.lean` |
| `ExactEntropy/Rate3/Main.lean` | `EntropyRates/FirstOrderTerm/Main.lean` |
| `ExactEntropy/Rate3/Mean.lean` | `EntropyRates/FirstOrderTerm/Mean.lean` |
| `ExactEntropy/Rate3/Regroup.lean` | `EntropyRates/FirstOrderTerm/Regroup.lean` |
| `ExactEntropy/Rate3/Sums.lean` | `EntropyRates/FirstOrderTerm/Sums.lean` |
| `ExactEntropy/Rate3/Theta.lean` | `EntropyRates/FirstOrderTerm/Theta.lean` |
| `ExactEntropy/Rate4/Absorb.lean` | `EntropyRates/AllTau/Absorb.lean` |
| `ExactEntropy/Rate4/Cubic.lean` | `EntropyRates/AllTau/Cubic.lean` |
| `ExactEntropy/Rate4/Defs.lean` | `EntropyRates/AllTau/Defs.lean` |
| `ExactEntropy/Rate4/Envelope.lean` | `EntropyRates/AllTau/Envelope.lean` |
| `ExactEntropy/Rate4/Holder.lean` | `EntropyRates/AllTau/Holder.lean` |
| `ExactEntropy/Rate4/LogZ.lean` | `EntropyRates/AllTau/LogZ.lean` |
| `ExactEntropy/Rate4/LogZStep.lean` | `EntropyRates/AllTau/LogZStep.lean` |
| `ExactEntropy/Rate4/Main.lean` | `EntropyRates/AllTau/Main.lean` |
| `ExactEntropy/Rate4/Pointwise.lean` | `EntropyRates/AllTau/Pointwise.lean` |
| `ExactEntropy/Rate4/Renyi.lean` | `EntropyRates/AllTau/Renyi.lean` |
| `ExactEntropy/Rate4/XiBound.lean` | `EntropyRates/AllTau/XiBound.lean` |
| `ExactEntropy/Tools/DiagMomentClosedForms.lean` | `EntropyRates/Tools/DiagMomentClosedForms.lean` |

### 2.6 `Noisy`

One file per theorem family, named after its content; the table that gives, for every headline label (`theoremP`, `theoremN1`, ...), the file that proves it is in the docstring of `Noisy/Proof.lean`, and each file states its own labels in a "Headline label" line.

| old | new |
|---|---|
| `Noisy/ProofP.lean` | `Noisy/ExactMomentsProof.lean` |
| `Noisy/ProofIneq.lean` | `Noisy/PurityBoundProof.lean` |
| `Noisy/ProofN.lean` | `Noisy/NoiseFloorProof.lean` |
| `Noisy/ProofN2.lean` | `Noisy/NoiseFloorStartProof.lean` |
| `Noisy/ProofNunif.lean` | `Noisy/NoiseFloorUniformProof.lean` |
| `Noisy/ProofNcor.lean` | `Noisy/NoiseDominatedProof.lean` |
| `Noisy/ProofNzero.lean` | `Noisy/ChainNonzeroProof.lean` |
| `Noisy/ProofUnit.lean` | `Noisy/SingleKrausProof.lean` |
| `Noisy/TheoremA/ProofA.lean` | `Noisy/TheoremA/MomentProof.lean` |
| `Noisy/TheoremA/ProofEntropy.lean` | `Noisy/TheoremA/EntropyProof.lean` |
| `Noisy/TheoremA/Prop11.lean` | `Noisy/TheoremA/ChainVsEuler.lean` |
| `Noisy/TheoremA/Bridge.lean` | `Noisy/TheoremA/EulerVsExact.lean` |
| `Noisy/TheoremA/Lemma12.lean` | `Noisy/TheoremA/SpectralConvergence.lean` |
| `Noisy/TheoremA/Step2.lean` | `Noisy/TheoremA/HaarExpectations.lean` |
| `Noisy/TheoremA/ProdMoments.lean` | `Noisy/TheoremA/ProductRecursion.lean` |
| `Noisy/TheoremA/Product.lean` | `Noisy/TheoremA/ProductHierarchy.lean` |

### 2.7 `PcgLean`

| old | new |
|---|---|
| `PcgLean/Top.lean` | `PcgLean/Thm11OfCert.lean` |
| `PcgLean/Base2.lean` | `PcgLean/BaseCase.lean` |
| `PcgLean/BT.lean` | `PcgLean/OperatorBound.lean` |
| `PcgLean/TboundAll.lean` | `PcgLean/TBoundSigned.lean` |
| `PcgLean/RingLemma41.lean` | `PcgLean/RingChainBounds.lean` |
| `PcgLean/Cert/Final.lean` | `PcgLean/Cert/Thm11Q2.lean` |
| `PcgLean/LemmaR.lean` | `PcgLean/TwoBitReduction.lean` |

## 3. Modules created or split

| new module | content | taken from |
|---|---|---|
| `RqcLean/Spectral/PartitionPivots` (core, namespace `Rqc.Spectral`) | the labels `lab2`, `lab11`, `labM2`, `labM11`, their identities and the four pivot forms `psi_labM2_eq`, `psi_labM2_zero_eq`, `psi_labM11_eq`, `psi_labM11_one_eq` | `Rate2/Master2` (private helpers made public: `getD_two_cast`, `getD_one_one_cast`, `prod_rpow_eq_prod_subset`) |
| `ExactEntropy/OneStep/Zeta3` | `zeta3`, `zeta21`, `zeta111`, their pivot-integral forms, the pivot algebra and the closed forms `zeta*_val` | `Rate2/ExactT2`, `Rate2/OneStep3` (now `EntropyRates/Coefficient/{ExactT2, BulkLabels}`) |
| `ExactEntropy/MainCleanAll` | `Main.main_clean_all` | `Final/Main` (now `EntropyRates/Profiles/Main`) |
| `EntropyRates/Proof` | `ExactEntropyStatement.theorem3`, `theorem3'`, `theorem4` and the profile bridges | `ExactEntropy/Proof.lean` (which keeps `theorem1`, `theorem2`) |
| `EntropyRates.lean`, `EntropyRates/README.md` | root file and library guide | new; the guide takes over the "Rate notes" and "`Final/`" sections of `ExactEntropy/README.md` |

## 4. Namespaces

| old namespace | new namespace | where |
|---|---|---|
| `Route2` | `ThetaFree` | `ExactEntropy/ThetaFree/` |
| `Od` | `LogFree` | `ExactEntropy/LogFree/` |
| `CChannel` | `OneStep` | `ExactEntropy/OneStep/` |
| `MeanVsD` | `MeanChannel` | `ExactEntropy/MeanChannel/Process` |
| `Core` | `Fluct` | `ExactEntropy/Fluct/Scalar` |
| `FluctGlue` | `Fluct` | `ExactEntropy/Fluct/Scalar` |
| `HaarTwirl` | `HaarStep` (since wave C `Rqc.HaarStep`, section 7) | `ExactEntropy/HaarStep` (since wave C `RqcLean/Channel/HaarStep`) |
| `Rate2.O3` | `Coefficient.ThirdOrder` | `EntropyRates/Coefficient/{ThirdOrder, ThirdOrderData, ThirdOrderIdent}` |
| `Rate2` | `Coefficient` | `EntropyRates/Coefficient/` |
| `Rate3` | `FirstOrderTerm` | `EntropyRates/FirstOrderTerm/` |
| `Rate4` | `AllTau` | `EntropyRates/AllTau/` |
| `Rate` | `Covariance` | `EntropyRates/Covariance/` |
| `Final` | `Profiles` | `EntropyRates/Profiles/` |
| `NoisyA.Prop11` | `NoisyA.ChainVsEuler` | `Noisy/TheoremA/ChainVsEuler` |
| `NoisyA.Step2` | `NoisyA.HaarExpectations` | `Noisy/TheoremA/HaarExpectations` |
| `NoisyA.ProofA` | `NoisyA.MomentProof` | `Noisy/TheoremA/MomentProof` |
| `NoisyA.Lemma12` | `NoisyA.SpectralConvergence` | `Noisy/TheoremA/SpectralConvergence` |
| `NoisyA.ProdMoments` | `NoisyA.ProductRecursion` | `Noisy/TheoremA/ProductRecursion` |

The three files that hold the `Main` assemblies keep `namespace Main` (`Main.main_clean`, `Main.main_eps2`, `Main.main_eps4`, ...), and the proof files of the Statement layer keep `ExactEntropyStatement`. The directory `EntropyRates/Coefficient/` uses `Coefficient` (and `Coefficient.ThirdOrder`, `Coefficient.ExpPoly`); one namespace per leaf directory otherwise.

Declarations that left their file's old namespace when the file kept its name or was cut:

| old | new | reason |
|---|---|---|
| `Rate.cj_stepEig` | `OneStep.cj_stepEig` | stay-side module (C1) |
| `Rate.continuous_piv` | `OneStep.continuous_piv` | stay-side module (C1) |
| `Rate.diag_stepEig` | `OneStep.diag_stepEig` | stay-side module (C1) |
| `Rate.piv` | `OneStep.piv` | stay-side module (C1) |
| `Rate.piv_one` | `OneStep.piv_one` | stay-side module (C1) |
| `Rate.pivots_zero_stepEig` | `OneStep.pivots_zero_stepEig` | stay-side module (C1) |
| `Rate.schurPivot_one` | `OneStep.schurPivot_one` | stay-side module (C1) |
| `Final.S_le_log` | `EntropyBounds.S_le_log` | stay-side module (C1) |
| `Final.S_nonneg` | `EntropyBounds.S_nonneg` | stay-side module (C1) |
| `Final.integral_S_le_log` | `EntropyBounds.integral_S_le_log` | stay-side module (C1) |
| `Final.integral_S_nonneg` | `EntropyBounds.integral_S_nonneg` | stay-side module (C1) |
| `Final.D_le_log` | `DBounds.D_le_log` | stay-side module (C1) |
| `Final.D_nonneg` | `DBounds.D_nonneg` | stay-side module (C1) |
| `CChannel.zeta_nonneg_of_close` | `Fluct.zeta_nonneg_of_close` | stay-side module (C1) |
| `Rate2.zeta3` | `OneStep.zeta3` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta21` | `OneStep.zeta21` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta111` | `OneStep.zeta111` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta3_eq_integral` | `OneStep.zeta3_eq_integral` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta21_eq_integral` | `OneStep.zeta21_eq_integral` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta111_eq_integral` | `OneStep.zeta111_eq_integral` | new module `OneStep/Zeta3` (C1) |
| `Rate2.piv_zero` | `OneStep.piv_zero` | new module `OneStep/Zeta3` (C1) |
| `Rate2.piv_prod_two` | `OneStep.piv_prod_two` | new module `OneStep/Zeta3` (C1) |
| `Rate2.piv_prod_three` | `OneStep.piv_prod_three` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta3_val` | `OneStep.zeta3_val` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta21_val` | `OneStep.zeta21_val` | new module `OneStep/Zeta3` (C1) |
| `Rate2.zeta111_val` | `OneStep.zeta111_val` | new module `OneStep/Zeta3` (C1) |
| `Rate2.{lab2, lab11, labM2, labM11, labM2_zero_one, labM2_one_one, labM11_zero_one, labM11_two_one, psi_labM2_eq, psi_labM2_zero_eq, psi_labM11_eq, psi_labM11_one_eq}` | `Rqc.Spectral.<same>` | new core module `Spectral/PartitionPivots` (C1) |
| `Final.EB_{eig_nonneg, S_eq_sum_negMulLog, entropy_le_log}` (private) | `EntropyBounds.EB_<same>` | stay-side module (C1) |
| `Final.DBounds_<name>` (the 14 private helpers of `Analysis/DBounds`) | `DBounds.DBounds_<name>` | stay-side module (C1) |
| `Rate2.os3_one_add_u_pos`, `Rate2.os3_schurPivot_two` (private) | `OneStep.os3_<same>` | new module `OneStep/Zeta3` (C1) |
| `ExactEntropyStatement.theorem3`, `theorem3'`, `theorem4` | same names, now proved in `EntropyRates/Proof.lean` | `#print axioms` of these (and of `theoremConc`, `theoremConc2`) needs `import EntropyRates` |

## 5. Declaration names

| old | new | reason |
|---|---|---|
| `NoisyStatement.Ek_eq_kernelPow` | `NoisyStatement.Ek_eq_markovOpPow` | removes the old `kernel` spelling of the Markov operator (`Rqc.Chain.markovOp`) |
| `Variance.P1_eq_kernel` | `Variance.P1_eq_markovOp` | removes the old `kernel` spelling of the Markov operator (`Rqc.Chain.markovOp`) |
| `NoisyA.Pstep_eq_kernel` | `NoisyA.Pstep_eq_markovOp` | removes the old `kernel` spelling of the Markov operator (`Rqc.Chain.markovOp`) |
| `Route2.var_S_route2` | `ThetaFree.var_S_thetaFree` | named after the bound / the content, not the history |
| `Od.var_S_od` | `LogFree.var_S_logFree` | named after the bound / the content, not the history |
| `Variance.var_S_tier1` | `Variance.var_S_logSq` | named after the bound / the content, not the history |
| `Variance.var_S_tier2` | `Variance.var_S_moment` | named after the bound / the content, not the history |
| `Variance.tier1_numeric` | `Variance.logSq_numeric` | named after the bound / the content, not the history |
| `Variance.tier2_scalar` | `Variance.moment_scalar` | named after the bound / the content, not the history |
| `Route2.route2_scalar'` | `ThetaFree.assembly_scalar'` | named after the bound / the content, not the history |
| `Od.od_scalar` | `LogFree.scalar_bound` | named after the bound / the content, not the history |

Every other declaration keeps its name; the namespace prefixes of section 4 apply (`Rate2.g` is `Coefficient.g`, `Od.var_S_od` is `LogFree.var_S_logFree`, and so on).

## 6. Wording

Docstrings and comments use "moment variance bound" and "`log²` variance bound" (files `Variance/MomentBound`, `Variance/LogSqBound`) for what used to be "Tier 2" and "Tier 1", and "rate note k" for the provenance of a file of `EntropyRates` (`Covariance`: rate note 1, `Coefficient`: 2, `FirstOrderTerm`: 3, `AllTau`: 4); the `writeups/` and `notes/` files they cite are in the source repository `random_channel_compositions`.

## 7. Wave C (2026-10-24, `4c9e275` to `d6861ac`)

Three units on the tree of the restructuring (`5857431`): `heart` (no `maxHeartbeats` override: no renames), `misc` (`HaarStep` to the core, κ and `δD`/`K` duplicates, the Pieri rule) and `adj` (one spelling `ᴴ` for the adjoint of a matrix). Headline theorem names, Statement-file declarations and the `PcgLean` trust base are unchanged (`HeadlineAudit.lean` and `HeadlineAudit.expected` did not change). None of the names of 7.2 occurs in the root `Audit.lean`; the audit lines of `RqcLean/Audit.lean` follow the renames, and the `HaarStep` lines moved from the root `Audit.lean` to `RqcLean/Audit.lean` (`var_Z`). `INVENTORY.md` items 1, 7, 10, 14, 17 have the details.

### 7.1 Modules

| old | new |
|---|---|
| `ExactEntropy/HaarStep.lean` (namespace `HaarStep`) | `RqcLean/Channel/HaarStep.lean` (module `RqcLean.Channel.HaarStep`, namespace `Rqc.HaarStep`; declarations unchanged: `step`, `Ex`, `Ex_zero`, `Ex_succ`, `Ex_const_mul`, `trace_step`, `trace_step_sq`, `zetaP`, `zetaM`, `Ex_trace`, `Ex_trace_sq`, `var_Z`) |
| `import ExactEntropy.HaarStep` (in the `Variance/`, `ThetaFree/`, `LogFree/`, `Walk/` files that use it, in `EntropyRates/Covariance/ZStep`, `Noisy/SingleKrausProof`; `ExactEntropy.lean` lost the line) | `import RqcLean.Channel.HaarStep`; `Noisy/ExactMomentsProof` imports `RqcLean.Haar.Twirl2` and `RqcLean.Circuit.Chain` instead |
| `HaarStep.<name>` in `ExactEntropy`, `EntropyRates`, `Noisy` (`open Rqc` makes the short form resolve; `LogFree/Normalised` writes `Rqc.HaarStep.step`) | `Rqc.HaarStep.<name>` |

New modules without an old path: `RqcLean/Matrix/Adjoint` (Mathlib only; eight lemmas), `RqcLean/Spectral/Pieri` (`cLab`, `altRatio`, `altRatio_diag`, `altRatio_staircase`, `pieri_simple`, `pieri`, `specSum_id_eq_altRatio`, `trace_sq_eq_altRatio`; wave D moved `trace_sq_eq_altRatio` to `Spectral/Master` and `alt_ratio_eq_psi` from `Spectral/Master` to `Spectral/Pieri`, section 8.1). `RqcLean.lean` was regenerated (80 imports). New declarations in existing modules: `Rqc.HaarStep.step_eq_krausAdj`, `Rqc.PowerSums.{κ_le_sq_div, κ_le_mul, κ_le_four_thirds}`, `Variance.m3_tail` (split off `m3_core`), `PCG.Cert.{logTbl0, …, logTbl7}` (`logTbl` is their concatenation), `Covariance.lab1_eq_shift`, `ExactEntropyStatement.δD_eq`, `Walk.{E_altRatio_trace_rpow, hasDerivAt_E_mul_trace_rpow, hasDerivAt_E_trace_pow_mul_trace_rpow, abs_specSum_id_X_le}`.

### 7.2 Adjoint: lemmas about the adjoint of a matrix are `conjTranspose_*`, not `star_*` (`adj`, 18 names, statements unchanged up to the spelling `star M` / `Mᴴ`)

| old | new |
|---|---|
| `Rqc.star_embedGate` (`Circuit/Local`; namespace `Rqc`) | `Rqc.conjTranspose_embedGate` |
| `Rqc.Weingarten.star_tpow` | `Rqc.Weingarten.conjTranspose_tpow` |
| `Rqc.Weingarten.star_tpow_mul_tpow` | `Rqc.Weingarten.conjTranspose_tpow_mul_tpow` |
| `Rqc.Weingarten.tpow_mul_star_tpow` | `Rqc.Weingarten.tpow_mul_conjTranspose_tpow` |
| `Rqc.Weingarten.star_permOp` | `Rqc.Weingarten.conjTranspose_permOp` |
| `Rqc.Weingarten.InCommutant.star` | `Rqc.Weingarten.InCommutant.conjTranspose` |
| `Rqc.Weingarten.trace_star_permOp_mul_twirlK` | `Rqc.Weingarten.trace_conjTranspose_permOp_mul_twirlK` |
| `Rqc.Weingarten.trace_star_permOp_mul_single` | `Rqc.Weingarten.trace_conjTranspose_permOp_mul_single` |
| `Rqc.Weingarten.trace_star_permOp_mul_tpow_diagonal` | `Rqc.Weingarten.trace_conjTranspose_permOp_mul_tpow_diagonal` |
| `Rqc.Weingarten.star_mem_span_permOp` | `Rqc.Weingarten.conjTranspose_mem_span_permOp` |
| `Rqc.Poincare.star_exp_path` | `Rqc.Poincare.conjTranspose_exp_path` |
| `Rqc.ptraceRight_star` | `Rqc.ptraceRight_conjTranspose` |
| `Rqc.ptraceLeft_star` | `Rqc.ptraceLeft_conjTranspose` |
| `Rqc.reindex_star_equiv` | `Rqc.reindex_conjTranspose_equiv` |
| `Rqc.twirl2op_star_kk_mul_kk` (`Haar/Twirl2Operator`) | `Rqc.twirl2op_conjTranspose_kk_mul_kk` |
| `Rqc.isHermitian_star_mul_mul` (`Haar/Twirl2Real`; a special case of Mathlib's `Matrix.isHermitian_conjTranspose_mul_mul`) | `Rqc.isHermitian_conjTranspose_mul_mul_ug` |
| `Rqc.sum_norm_sq_unitary_star_mulVec` (`Matrix/Pivot`) | `Rqc.sum_norm_sq_unitary_conjTranspose_mulVec` |
| `Rqc.isUnit_det_star_unitary` (`Haar/Basic`) | `Rqc.isUnit_det_conjTranspose_unitary` |

Kept on purpose, because the statement is about scalar `star`: `star_det_mul_det_eq_one`, `Ct_star`, `star_mul_self_eq`, `star_dotProduct_self_eq`, `star_single_one`, `star_mul_self_of_smul`, `integral_prod_mul_prod_star*`, `integral_mul_star_k1`, `integral_pow_three_mul_star_pow_three`.

Two local lemmas were deleted for the new core module `Matrix/Adjoint`:

| old | new |
|---|---|
| `Variance.star_mem` (`Variance/AffSq`) | `Rqc.conjTranspose_mem_unitaryGroup` |
| `Rqc.Poincare.coe_inv_UG` (`Haar/Poincare/Smooth`) | `Rqc.coe_inv_unitaryGroup` |

The other six lemmas of `Matrix/Adjoint` are `mem_unitaryGroup_iff_mul_conjTranspose`, `mem_unitaryGroup_iff_conjTranspose_mul`, `mem_unitary_iff_conjTranspose`, `mul_conjTranspose_self_of_mem_unitaryGroup`, `conjTranspose_mul_self_of_mem_unitaryGroup`, `coe_star_unitaryGroup` (all `Rqc.`; they restate Mathlib's `Matrix.mem_unitaryGroup_iff`, `Matrix.mem_unitaryGroup_iff'`, `Unitary.mem_iff`, `Unitary.mul_star_self_of_mem`, `Unitary.star_mul_self_of_mem`, `Unitary.coe_star` with `ᴴ`).

### 7.3 Duplicates merged and master formulas (`misc`)

| old | new |
|---|---|
| `OneStep.kappa_le` | `Rqc.PowerSums.κ_le_four_thirds` (core; deleted) |
| `CleanFromExplicit.deltaD`, `CleanFromExplicit.Kem` | `EulerMaclaurin.δD`, `EulerMaclaurin.K` (deleted) |
| `CleanFromExplicit.abs_deltaD_le`, `CleanFromExplicit.Kem_le` | `CleanFromExplicit.abs_δD_le`, `CleanFromExplicit.K_le` |
| `Main.Main_δD`, `Main.Main_K` | deleted (no longer needed) |
| `Covariance.master1_simple`, `Covariance.master1_pointwise`, `Covariance.sum_mul_alternant_staircase`; `Coefficient.master2_simple`, `Coefficient.master2_pointwise`, `Coefficient.sum_sq_mul_alternant_staircase` | deleted; `Rqc.Spectral.pieri` (+ `pieri_simple`, `altRatio_diag`, `specSum_id_eq_altRatio`, `trace_sq_eq_altRatio`) and the core `Rqc.Spherical.sum_mul_alternant_staircase`, `sum_sq_mul_alternant_staircase`; `Covariance.master1`, `Coefficient.master2` keep their names and statements |

## 8. Wave D (2026-10-24, `6d9f138` to `6bf6138`)

Two units on the tree of wave C (`d6861ac`): `gen2` (the Haar layer for any finite index type, `master` derived from `pieri`; `INVENTORY.md` items 2 and 1) and `dead22` (842 dead local `have` facts deleted; item 22; no renames and no moved declarations). No module was added, removed or renamed (`RqcLean.lean` is unchanged), no declaration was renamed, and `gen2` changed no file of a project. Headline theorem names, Statement-file declarations and the `PcgLean` trust base are unchanged (`HeadlineAudit.lean` and `HeadlineAudit.expected` did not change). None of the declarations below occurs in the root `Audit.lean`. The lines of `RqcLean/Audit.lean` for the moved declarations did not change (the names are the same); 16 lines were added for the new ones (8.3).

### 8.1 Declarations that changed module (names and namespaces unchanged)

| declaration | old module | new module |
|---|---|---|
| `Rqc.UGι`, `Rqc.instCompactSpaceUGι`, `Rqc.instNonemptyUGι`, `Rqc.instSecondCountableMatrixι`, `Rqc.instSecondCountableUGι`, `Rqc.map_mul_right_of_haar_prob`, `Rqc.inv_of_haar_prob`, `Rqc.haarι`, `Rqc.haarU_eq_haarι`, `Rqc.instIsHaarMeasureHaarι`, `Rqc.instIsProbabilityMeasureHaarι`, `Rqc.instIsMulLeftInvariantHaarι`, `Rqc.instIsMulRightInvariantHaarι`, `Rqc.instIsInvInvariantHaarι` | `RqcLean/Haar/Index` | `RqcLean/Haar/Basic` |
| `Rqc.cjι`, `Rqc.cj_eq_cjι` | `RqcLean/Haar/Index` | `RqcLean/Haar/Conj` |
| `Rqc.twirl_eq_twirlι` | `RqcLean/Haar/Index` | `RqcLean/Haar/Twirl1` |
| `Rqc.Spectral.alt_ratio_eq_psi` | `RqcLean/Spectral/Master` | `RqcLean/Spectral/Pieri` |
| `Rqc.Spectral.trace_sq_eq_altRatio` | `RqcLean/Spectral/Pieri` | `RqcLean/Spectral/Master` |

Imports that changed: `Haar/Index` now imports `Haar/Commutant`, `Haar/Conj`, `Haar/MatrixIntegral` and `Matrix/Basic` (it imported `Haar/Twirl1` and `Matrix/Basic`), and `Haar/Twirl1`, `Haar/Twirl2Operator`, `Haar/Twirl2` import `Haar/Index`, so the order is `Basic`, `Conj`, `MatrixIntegral`, `Commutant`, `Index`, `Twirl1`, `Twirl2Operator`, `Twirl2`; `Spectral/Pieri` now imports `Spectral/HarishChandra/Assembly` only and `Spectral/Master` imports `Spectral/Pieri` and `Analysis/MellinDeriv` (it was the other way round: `Pieri` imported `Master`). Every file that imports `Pieri` also imports `Master`, so no project import changed.

### 8.2 Deleted

| old | new |
|---|---|
| `Rqc.instCompactSpaceUG`, `Rqc.instNonemptyUG`, `Rqc.instSecondCountableMatrix`, `Rqc.instSecondCountableUG` (`Haar/Basic`; the instances for `UG d`) | the generic instances `instCompactSpaceUGι`, `instNonemptyUGι`, `instSecondCountableMatrixι`, `instSecondCountableUGι` apply to `UG d` and `Matrix (Fin d) (Fin d) ℂ` by unification; no file named the four |

### 8.3 New declarations and declarations generalised in place

New declarations (18, all in `Rqc`). With a line in `RqcLean/Audit.lean` (13): `integral_conj_invariant_of_integrable` (`Haar/MatrixIntegral`), `trace_cjι`, `cjι_cjι`, `continuous_cjι` (`Haar/Conj`), `eq_smul_one_of_comm_unitaryι`, `eq_of_invariantι` (`Haar/Commutant`), `integral_conj_invariantι`, `twirlι_conj_invariant`, `trace_twirlι` (`Haar/Index`), `twirl2_operatorι` (`Haar/Twirl2Operator`), `twirl2gι_eq`, `twirl2ι_eq`, `twirl2ι_traceless` (`Haar/Twirl2`). Without (5): the definitions `twirl2gι`, `twirl2ι` and the `rfl` bridges `twirl2g_eq_twirl2gι`, `twirl2_eq_twirl2ι`, `twirl2ι_eq_twirl2gι` (`Haar/Twirl2`). Three old declarations got an audit line: `Rqc.eq_smul_one_of_comm_unitary`, `Rqc.Spectral.master_simple`, `Rqc.Spectral.pieri_simple` (13 + 3 = 16 new lines).

Generalised in place, same names: the `Fin d` index (the implicit `d : ℕ`) became an index type `ι` with `[Fintype ι] [DecidableEq ι]`, which a `Fin d` use unifies with (nothing in the repository wrote the named argument `(d := …)` of these declarations): `Rqc.mint` with `mint_mul_left`, `mint_mul_right`, `mint_sub`, `trace_mint` (`Haar/MatrixIntegral`); `reflectU`, `permU`, `phaseU`, `rotM`, `rotM_row_i`, `rotM_row_j`, `rotM_row_other`, `rotM_unitary`, `rotU`, `swapOp`, `conj_diag_apply`, `permMatrix_kronecker`, `conj_perm_apply`, `cnt`, `exists_cnt_ne`, `support_of_invariant`, `exists_perm_pair` (`Haar/Commutant`); `twirl2op_kk` and the other `twirl2op_*` helpers (`Haar/Twirl2Operator`); `continuous_kron` (`Haar/Twirl2`).

The `Fin d` statements keep their names and statements and are corollaries of the `ι` forms: `eq_smul_one_of_comm_unitary` (its hypothesis `0 < d` is now the unused `_hd`), `eq_of_invariant`, `integral_conj_invariant`, `twirl_conj_invariant`, `trace_twirl`, `twirl_eq` (`_hd` unused), `twirl2_operator`, `twirl2g_eq`, `twirl2_eq`, `twirl2_traceless`, `haarU_map_mul_right`, `trace_cj`, `cj_cj`, `continuous_cj`. `haarU`, `cj`, `twirl`, `twirl2g`, `twirl2` keep their bodies.
