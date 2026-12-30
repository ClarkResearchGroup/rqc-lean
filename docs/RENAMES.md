# Renames and moves of modules, namespaces and declarations

Map from old to new module paths, namespaces and declaration names, for old links and imports. Paths are relative to the repository root, except that project libraries now sit in group folders: read `ExactEntropy/X` as `Monitored/ExactEntropy/X`, `PcgLean/X` as `Misc/PcgLean/X`, and so on (see `CLAUDE.md`). Headline theorem names, the namespaces `ExactEntropyStatement`, `NoisyStatement`, `NoisyA`, `PCG`, `Rqc`, and all theorem statements are unchanged. Sections 1 to 6 map the split of the rate notes into the library `EntropyRates` and the renaming of history-named modules; section 7 maps the later moves into the core, section 8 the declarations that changed module.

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

### 2.4 Modules of the rate notes that stayed in `ExactEntropy`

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
| `HaarTwirl` | `HaarStep` (now `Rqc.HaarStep`, section 7) | `ExactEntropy/HaarStep` (now `RqcLean/Channel/HaarStep`) |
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
| `Rate.cj_stepEig` | `OneStep.cj_stepEig` | stay-side module |
| `Rate.continuous_piv` | `OneStep.continuous_piv` | stay-side module |
| `Rate.diag_stepEig` | `OneStep.diag_stepEig` | stay-side module |
| `Rate.piv` | `OneStep.piv` | stay-side module |
| `Rate.piv_one` | `OneStep.piv_one` | stay-side module |
| `Rate.pivots_zero_stepEig` | `OneStep.pivots_zero_stepEig` | stay-side module |
| `Rate.schurPivot_one` | `OneStep.schurPivot_one` | stay-side module |
| `Final.S_le_log` | `EntropyBounds.S_le_log` | stay-side module |
| `Final.S_nonneg` | `EntropyBounds.S_nonneg` | stay-side module |
| `Final.integral_S_le_log` | `EntropyBounds.integral_S_le_log` | stay-side module |
| `Final.integral_S_nonneg` | `EntropyBounds.integral_S_nonneg` | stay-side module |
| `Final.D_le_log` | `DBounds.D_le_log` | stay-side module |
| `Final.D_nonneg` | `DBounds.D_nonneg` | stay-side module |
| `CChannel.zeta_nonneg_of_close` | `Fluct.zeta_nonneg_of_close` | stay-side module |
| `Rate2.zeta3` | `OneStep.zeta3` | new module `OneStep/Zeta3` |
| `Rate2.zeta21` | `OneStep.zeta21` | new module `OneStep/Zeta3` |
| `Rate2.zeta111` | `OneStep.zeta111` | new module `OneStep/Zeta3` |
| `Rate2.zeta3_eq_integral` | `OneStep.zeta3_eq_integral` | new module `OneStep/Zeta3` |
| `Rate2.zeta21_eq_integral` | `OneStep.zeta21_eq_integral` | new module `OneStep/Zeta3` |
| `Rate2.zeta111_eq_integral` | `OneStep.zeta111_eq_integral` | new module `OneStep/Zeta3` |
| `Rate2.piv_zero` | `OneStep.piv_zero` | new module `OneStep/Zeta3` |
| `Rate2.piv_prod_two` | `OneStep.piv_prod_two` | new module `OneStep/Zeta3` |
| `Rate2.piv_prod_three` | `OneStep.piv_prod_three` | new module `OneStep/Zeta3` |
| `Rate2.zeta3_val` | `OneStep.zeta3_val` | new module `OneStep/Zeta3` |
| `Rate2.zeta21_val` | `OneStep.zeta21_val` | new module `OneStep/Zeta3` |
| `Rate2.zeta111_val` | `OneStep.zeta111_val` | new module `OneStep/Zeta3` |
| `Rate2.{lab2, lab11, labM2, labM11, labM2_zero_one, labM2_one_one, labM11_zero_one, labM11_two_one, psi_labM2_eq, psi_labM2_zero_eq, psi_labM11_eq, psi_labM11_one_eq}` | `Rqc.Spectral.<same>` | new core module `Spectral/PartitionPivots` |
| `Final.EB_{eig_nonneg, S_eq_sum_negMulLog, entropy_le_log}` (private) | `EntropyBounds.EB_<same>` | stay-side module |
| `Final.DBounds_<name>` (the 14 private helpers of `Analysis/DBounds`) | `DBounds.DBounds_<name>` | stay-side module |
| `Rate2.os3_one_add_u_pos`, `Rate2.os3_schurPivot_two` (private) | `OneStep.os3_<same>` | new module `OneStep/Zeta3` |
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

Docstrings and comments use "moment variance bound" and "`log²` variance bound" (files `Variance/MomentBound`, `Variance/LogSqBound`) for what used to be "Tier 2" and "Tier 1", and "rate note k" for the provenance of a file of `EntropyRates` (`Covariance`: rate note 1, `Coefficient`: 2, `FirstOrderTerm`: 3, `AllTau`: 4); the `writeups/` and `notes/` files they cite are in a separate source repository.

## 7. Later moves and renames

### 7.1 Modules

| old | new |
|---|---|
| `ExactEntropy/HaarStep.lean` (namespace `HaarStep`) | `RqcLean/Channel/HaarStep.lean` (module `RqcLean.Channel.HaarStep`, namespace `Rqc.HaarStep`; declarations unchanged: `step`, `Ex`, `Ex_zero`, `Ex_succ`, `Ex_const_mul`, `trace_step`, `trace_step_sq`, `zetaP`, `zetaM`, `Ex_trace`, `Ex_trace_sq`, `var_Z`) |
| `import ExactEntropy.HaarStep` (in the `Variance/`, `ThetaFree/`, `LogFree/`, `Walk/` files that use it, in `EntropyRates/Covariance/ZStep`, `Noisy/SingleKrausProof`; `ExactEntropy.lean` lost the line) | `import RqcLean.Channel.HaarStep`; `Noisy/ExactMomentsProof` imports `RqcLean.Haar.Twirl2` and `RqcLean.Circuit.Chain` instead |
| `HaarStep.<name>` in `ExactEntropy`, `EntropyRates`, `Noisy` (`open Rqc` makes the short form resolve; `LogFree/Normalised` writes `Rqc.HaarStep.step`) | `Rqc.HaarStep.<name>` |

New modules without an old path: `RqcLean/Matrix/Adjoint` (eight lemmas, Mathlib only) and `RqcLean/Spectral/Pieri` (the Pieri rule: `cLab`, `altRatio`, `altRatio_diag`, `altRatio_staircase`, `pieri_simple`, `pieri`, `specSum_id_eq_altRatio`).

### 7.2 Adjoint lemmas: `conjTranspose_*` in place of `star_*`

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

### 7.3 Duplicates merged and master formulas

| old | new |
|---|---|
| `OneStep.kappa_le` | `Rqc.PowerSums.κ_le_four_thirds` (core; deleted) |
| `CleanFromExplicit.deltaD`, `CleanFromExplicit.Kem` | `EulerMaclaurin.δD`, `EulerMaclaurin.K` (deleted) |
| `CleanFromExplicit.abs_deltaD_le`, `CleanFromExplicit.Kem_le` | `CleanFromExplicit.abs_δD_le`, `CleanFromExplicit.K_le` |
| `Main.Main_δD`, `Main.Main_K` | deleted (no longer needed) |
| `Covariance.master1_simple`, `Covariance.master1_pointwise`, `Covariance.sum_mul_alternant_staircase`; `Coefficient.master2_simple`, `Coefficient.master2_pointwise`, `Coefficient.sum_sq_mul_alternant_staircase` | deleted; `Rqc.Spectral.pieri` (+ `pieri_simple`, `altRatio_diag`, `specSum_id_eq_altRatio`, `trace_sq_eq_altRatio`) and the core `Rqc.Spherical.sum_mul_alternant_staircase`, `sum_sq_mul_alternant_staircase`; `Covariance.master1`, `Coefficient.master2` keep their names and statements |

## 8. Declarations that changed module (names and namespaces unchanged)

| declaration | old module | new module |
|---|---|---|
| `Rqc.UGι`, `Rqc.instCompactSpaceUGι`, `Rqc.instNonemptyUGι`, `Rqc.instSecondCountableMatrixι`, `Rqc.instSecondCountableUGι`, `Rqc.map_mul_right_of_haar_prob`, `Rqc.inv_of_haar_prob`, `Rqc.haarι`, `Rqc.haarU_eq_haarι`, `Rqc.instIsHaarMeasureHaarι`, `Rqc.instIsProbabilityMeasureHaarι`, `Rqc.instIsMulLeftInvariantHaarι`, `Rqc.instIsMulRightInvariantHaarι`, `Rqc.instIsInvInvariantHaarι` | `RqcLean/Haar/Index` | `RqcLean/Haar/Basic` |
| `Rqc.cjι`, `Rqc.cj_eq_cjι` | `RqcLean/Haar/Index` | `RqcLean/Haar/Conj` |
| `Rqc.twirl_eq_twirlι` | `RqcLean/Haar/Index` | `RqcLean/Haar/Twirl1` |
| `Rqc.Spectral.alt_ratio_eq_psi` | `RqcLean/Spectral/Master` | `RqcLean/Spectral/Pieri` |
| `Rqc.Spectral.trace_sq_eq_altRatio` | `RqcLean/Spectral/Pieri` | `RqcLean/Spectral/Master` |

Deleted: `Rqc.instCompactSpaceUG`, `Rqc.instNonemptyUG`, `Rqc.instSecondCountableMatrix`, `Rqc.instSecondCountableUG` (`Haar/Basic`); the generic instances `instCompactSpaceUGι`, `instNonemptyUGι`, `instSecondCountableMatrixι`, `instSecondCountableUGι` apply to `UG d` and `Matrix (Fin d) (Fin d) ℂ` by unification.

## 9. Strong k-design tools (2026-12-03)

Machinery that serves only the strong k-design proof left the core for the project folder
`Designs/Lift/StrongKDesign/Tools/` (module names `StrongKDesign.Tools.<Name>`). The moved declarations changed
namespace from `Rqc` (or `Rqc.Weingarten`) to `StrongKDesign`; their short names are unchanged. Generic helpers of
the moved files went back to core modules (section 9.2, names and namespace `Rqc` unchanged).

### 9.1 Modules

| old | new |
|---|---|
| `RqcLean/Entropy/SweepProduction.lean` (namespace `Rqc`) | `Designs/Lift/StrongKDesign/Tools/SweepProduction.lean` (module `StrongKDesign.Tools.SweepProduction`, namespace `StrongKDesign`) |
| `RqcLean/Entropy/SweepProductionJS.lean` (namespace `Rqc`) | `Designs/Lift/StrongKDesign/Tools/SweepProductionJS.lean` (namespace `StrongKDesign`) |
| `RqcLean/Haar/MixedPairing.lean` (namespace `Rqc.Weingarten`) | `Designs/Lift/StrongKDesign/Tools/MixedPairing.lean` (namespace `StrongKDesign`) |
| `RqcLean/Haar/SlotTwirl.lean` (namespaces `Rqc`, `Rqc.Weingarten`) | `Designs/Lift/StrongKDesign/Tools/SlotTwirl.lean` (namespace `StrongKDesign`) |
| `RqcLean/Haar/MixedDefect.lean` (namespace `Rqc`) | `Designs/Lift/StrongKDesign/Tools/MixedDefect.lean` (namespace `StrongKDesign`) |
| `RqcLean/Entropy/SectorDefect.lean`, sections Lemma 5.3 and `SectorDefectData.pull` | `Designs/Lift/StrongKDesign/Tools/SectorDefect.lean` (namespace `StrongKDesign`); the rest stays in `RqcLean/Entropy/SectorDefect.lean` |
| `RqcLean/Entropy/GapFactor.lean`, slice, conjugation and transfer sections | `Designs/Lift/StrongKDesign/Tools/GapSlices.lean` (namespace `StrongKDesign`); the rest stays in `RqcLean/Entropy/GapFactor.lean` |
| `import RqcLean.Entropy.SweepProductionJS` (`Middle/SweepBrickwork`) | `import StrongKDesign.Tools.SweepProductionJS` |
| `import RqcLean.Haar.MixedDefect` (`Middle/MixedLemmas`) | `import StrongKDesign.Tools.MixedDefect` |
| `import RqcLean.Entropy.GapFactor` (`Middle/PathBlockReg`) | `import StrongKDesign.Tools.GapSlices` |

### 9.2 Declarations

| declaration | old | new |
|---|---|---|
| `sweepConst`, `sweepState`, `sweepComp`, `sweepNonComm`, `mem_sweepNonComm`, `comm_of_not_mem_sweepNonComm`, `sweepState_posDef_trace`, `sweepComp_props`, `sweepComp_comm`, `sweep_telescope`, `Drel_sweep_last_le_of_later`, `Drel_sweep_last_le`, `sum_Drel_sweep_le_of_overlap`, `sum_Drel_sweep_le_vnEntropy_of_overlap`, `sum_Drel_sweep_le`, `sum_Drel_sweep_le_vnEntropy` | `Rqc.*`, `RqcLean/Entropy/SweepProduction` | `StrongKDesign.*`, `Tools/SweepProduction` |
| `sweepConstJS`, `Drel_sweep_last_le_of_later_js`, `sum_Drel_sweep_le_of_overlap_js`, `sum_Drel_sweep_le_vnEntropy_of_overlap_js` | `Rqc.*`, `RqcLean/Entropy/SweepProductionJS` | `StrongKDesign.*`, `Tools/SweepProductionJS` |
| all declarations of `MixedPairing` (`pairAlpha`, `pairKerCompl_le_pairSum_div`, `posSemidef_pairSum_sub_pairKerCompl`, `SharesReplica`, `sqTerm`, ...) | `Rqc.Weingarten.*` | `StrongKDesign.*`, `Tools/MixedPairing` |
| `tpow_eq_tensorProd`, `conjTranspose_tensorProd`, `slotOp_one'`, `slotOp_sum`, `slotOp_smul`, `tpow_mul_slotOp_mul`, `pairOp_eq_sum_kron_slotOp` | `Rqc.Weingarten.*`, `RqcLean/Haar/SlotTwirl` | `StrongKDesign.*`, `Tools/SlotTwirl` |
| `MReg`, `fwdRepA`, `conjRepA`, `mixedRepA`, `fwdCE`, `conjCE`, `indepCE`, `mixedCE`, `isCondExp_indepCE`, `indepCE_pairOp_kron_one`, `sum_kronecker_right`, `posSemidef_smul_indepCE_sub`, ... | `Rqc.*`, `RqcLean/Haar/SlotTwirl` | `StrongKDesign.*`, `Tools/SlotTwirl` |
| `inRepCommutant_kronRep_one_iff`, `pairKerProjA`, `pairZeta`, `exists_indepCE_compress`, `sectorDefectData_mixedCE`, `Drel_mixedCE_indepCE_le`, `Drel_mixedCE_indepCE_le'`, ... | `Rqc.*`, `RqcLean/Haar/MixedDefect` | `StrongKDesign.*`, `Tools/MixedDefect` |
| `posSemidef_map_sub_of_sector`, `Drel_condExp_sector_le`, `Drel_condExp_sector_le'`, `SectorDefectData`, `SectorDefectData.Drel_le`, `SectorDefectData.pull` | `Rqc.*`, `RqcLean/Entropy/SectorDefect` | `StrongKDesign.*`, `Tools/SectorDefect` |
| `sliceMap`, `sliceMap_apply`, `sum_trace_sliceMap`, `sliceMap_mint`, `submatrix_conj`, `blk_kron_one_conj`, `ptSwap`, `ptSwap_kron_conj`, `copySplit`, `copySplit_apply`, `hsGap_of_slices` | `Rqc.*`, `RqcLean/Entropy/GapFactor` | `StrongKDesign.*`, `Tools/GapSlices` |
| `Rqc.isCondExp_linearMap_id`, `Rqc.IsCondExp.map_mul_mul_of_fixed`, `Rqc.IsCondExp.re_trace_sub_map_sq_le` | `RqcLean/Entropy/SweepProduction` | `RqcLean/Channel/CondExp` |
| `Rqc.IsCondExp.comp_of_comm`, `Rqc.IsCondExp.comp_eq_of_comp_eq` | `RqcLean/Haar/SlotTwirl` | `RqcLean/Channel/CondExp` |
| `Rqc.bkm_zero_right`, `Rqc.bkm_neg`, `Rqc.sqrt_bkm_sum_le`, `Rqc.bkm_sum_le` | `RqcLean/Entropy/SweepProduction` | `RqcLean/Entropy/Chi2` |
| `Rqc.sum_sum_le_mul_sum_of_card_le` | `RqcLean/Entropy/SweepProduction` | `RqcLean/Analysis/Sums` |
| `Rqc.sub_kronecker'`, `Rqc.blk_kron_one_mul`, `Rqc.blk_mul_kron_one`, `Rqc.blk_ext`, `Rqc.ofBlk`, `Rqc.blk_ofBlk`, `Rqc.commute_kron_one_of_blk`, `Rqc.blk_kron_one_mul_mul` | `RqcLean/Haar/MixedDefect` | `RqcLean/Haar/PauliTwirl` |

References in the project: `Rqc.sweepState` etc. are now written `sweepState` (inside `namespace StrongKDesign`), and
`Rqc.Weingarten.pairAlpha`, `Rqc.MReg`, `Rqc.sum_kronecker_right`, ... likewise; the selective `open Rqc (...)` of
`Middle/PathBlock` and `Middle/PathBlockReg` no longer lists the slice tools.


## 10. Designs folder, Architectures library and Misc (2026-12-13)

Namespaces and declaration names did not change anywhere in this section. Paths cited in Lean docstrings and older documents read as in the tables below.

### 10.1 Library folders

| old folder | new folder |
|---|---|
| `SecondMoment/BlockEquilibration/`, `SecondMoment/BlockEquilibrationAudit.lean` (+ `BlockEquilibration.lean`) | `Designs/K2/` (srcDir `Designs/K2`; same module names) |
| `SecondMoment/StrongDesign/` (+ `StrongDesign.lean`) | `Designs/K2/` (srcDir `Designs/K2`; same module names) |
| `HigherMoment/StrongKDesign/` (+ `StrongKDesign.lean`) | `Designs/Lift/` (srcDir `Designs/Lift`; same module names) |
| `SecondMoment/PcgLean/`, `HigherMoment/NewEigenvalues/` | `Misc/PcgLean/`, `Misc/NewEigenvalues/` (see 10.3) |
| `HigherMoment/BrickworkGap/`, `HigherMoment/BrauerLevels/` | unchanged |
| (new) | `Designs/Architectures/<Arch>/` with root `Designs/Architectures.lean`: library `Architectures`, srcDir `Designs` |

`SecondMoment/` no longer exists. The import order is `K2` <- `Lift` <- `Architectures`; `K2` and `Lift` never import `Architectures`. Many architecture-specific files (brickwork headline statements, grids, random-edge `k = 2` results, all-to-all and expander Statement files) still sit in `K2` and `Lift` because general machinery imports them; a later pass will split them.

### 10.2 Modules moved into `Architectures` (36)

File `<old module as path>.lean` in `Designs/K2/` or `Designs/Lift/` became `Designs/<new module as path>.lean`.

| old module | new module |
|---|---|
| `StrongDesign.CutUniform` | `Architectures.AllToAll.CutUniform` |
| `StrongDesign.MatchingLayer` | `Architectures.Matchings.MatchingLayer` |
| `StrongDesign.ProofRandomEdgeProfile` | `Architectures.RandomEdges.ProofRandomEdgeProfile` |
| `StrongDesign.RandomEdgeProfileStatement` | `Architectures.RandomEdges.RandomEdgeProfileStatement` |
| `StrongDesign.TheoremVMatch` | `Architectures.Matchings.TheoremVMatch` |
| `StrongKDesign.Annealed.Assembly` | `Architectures.AllToAll.Annealed.Assembly` |
| `StrongKDesign.Annealed.IidK2` | `Architectures.AllToAll.Annealed.IidK2` |
| `StrongKDesign.Annealed.MiddleFree` | `Architectures.AllToAll.Annealed.MiddleFree` |
| `StrongKDesign.Annealed.MixSandwich` | `Architectures.AllToAll.Annealed.MixSandwich` |
| `StrongKDesign.Annealed.Sectors` | `Architectures.AllToAll.Annealed.Sectors` |
| `StrongKDesign.Annealed.Step1` | `Architectures.AllToAll.Annealed.Step1` |
| `StrongKDesign.BlockMiddle.Assembly` | `Architectures.Expander.BlockMiddle.Assembly` |
| `StrongKDesign.Cells.QSector` | `Architectures.Expander.Cells.QSector` |
| `StrongKDesign.Complete.PathCover` | `Architectures.CompleteGraph.PathCover` |
| `StrongKDesign.Complete.RandomMatchings` | `Architectures.Matchings.Complete.RandomMatchings` |
| `StrongKDesign.Complete.Seed` | `Architectures.CompleteGraph.Seed` |
| `StrongKDesign.Expander.Quotient` | `Architectures.Expander.Quotient` |
| `StrongKDesign.Expander.TileTree` | `Architectures.Expander.TileTree` |
| `StrongKDesign.ExpanderLogProof` | `Architectures.Expander.ExpanderLogProof` |
| `StrongKDesign.ExpanderSingleLog` | `Architectures.Expander.ExpanderSingleLog` |
| `StrongKDesign.ExpanderSingleLogFree` | `Architectures.Expander.ExpanderSingleLogFree` |
| `StrongKDesign.RandomEdge.Headline` | `Architectures.RandomEdges.RandomEdge.Headline` |
| `StrongKDesign.RandomEdgeExp.AnyGraph` | `Architectures.RandomEdges.RandomEdgeExp.AnyGraph` |
| `StrongKDesign.RandomEdgeExp.ArbMiddle` | `Architectures.RandomEdges.RandomEdgeExp.ArbMiddle` |
| `StrongKDesign.RandomEdgeExp.ArbQSectorW` | `Architectures.RandomEdges.RandomEdgeExp.ArbQSectorW` |
| `StrongKDesign.RandomEdgeExp.Assembly` | `Architectures.Expander.RandomEdgeExp.Assembly` |
| `StrongKDesign.RandomEdgeExp.Middle` | `Architectures.Expander.RandomEdgeExp.Middle` |
| `StrongKDesign.RandomEdgeExp.QSectorW` | `Architectures.Expander.RandomEdgeExp.QSectorW` |
| `StrongKDesign.RandomEdgeExpanderFree` | `Architectures.RandomEdges.RandomEdgeExpanderFree` |
| `StrongKDesign.RandomEdgeGraphFree` | `Architectures.RandomEdges.RandomEdgeGraphFree` |
| `StrongKDesign.RandomEdgeGraphStatement` | `Architectures.RandomEdges.RandomEdgeGraphStatement` |
| `StrongKDesign.RandomLayer.QuenchedK2` | `Architectures.AllToAll.RandomLayer.QuenchedK2` |
| `StrongKDesign.Star.Compare` | `Architectures.Star.Compare` |
| `StrongKDesign.StarFree` | `Architectures.Star.StarFree` |
| `StrongKDesign.StarStatement` | `Architectures.Star.StarStatement` |
| `StrongKDesign.Witness.Assembly` | `Architectures.AllToAll.Witness.Assembly` |

#### 10.2.1 Brickwork (stage 2)

Whole modules moved (rows as above):

| old module | new module |
|---|---|
| `StrongKDesign.BrickworkFree` | `Architectures.Brickwork.BrickworkFree` |
| `StrongKDesign.BrickworkGapStatement` | `Architectures.Brickwork.BrickworkGapStatement` |
| `StrongKDesign.BrickworkProof` | `Architectures.Brickwork.BrickworkProof` |
| `StrongKDesign.BrickworkStatement` | `Architectures.Brickwork.BrickworkStatement` |
| `StrongKDesign.Numeric` | `Architectures.Brickwork.Numeric` |
| `StrongKDesign.WeakLogProof` | `Architectures.Brickwork.WeakLogProof` |
| `StrongKDesign.WeakLogStatement` | `Architectures.Brickwork.WeakLogStatement` |

General declarations split out of them into new `Lift` modules (names and namespace `StrongKDesign` unchanged):

| declarations | old module | new module |
|---|---|---|
| `kEpsTwo`, `kTheta`, `kEpsL` | `StrongKDesign.BrickworkStatement` | `StrongKDesign.LadderStatement` (Statement file) |
| `seg_eq_iff`, `ofFn_seg_cat`, `mErrLe_mono` | `StrongKDesign.BrickworkProof` | `StrongKDesign.LadderLemmas` |
| `ladder_eq`, `kEpsTwo_eq`, `kTheta_eq`, `kEpsL_mem` | `StrongKDesign.Numeric` | `StrongKDesign.LadderLemmas` |
| `kTheta_pos`, `kEpsL_136` | `StrongKDesign.BrickworkFree` | `StrongKDesign.LadderLemmas` |
| `weakLog_arg_eq`, `weakLog_log_pos` | `StrongKDesign.WeakLogProof` | `StrongKDesign.WeakLogCount` |

Brickwork declarations split out of a general module:

| declarations | old module | new module |
|---|---|---|
| `brickwork_kDesign_blocks_noOS`, `brickwork_kDesign_ceil_noOS`, `brickworkKSweeps_noOS`, `brickworkKDepth_noOS`, `brickworkKSweeps`, `brickworkKDepth` | `StrongKDesign.NoOS` | `Architectures.Brickwork.NoOS` |

`StrongKDesign.MiddleConst` and `StrongKDesign.MiddleConstStatement` (`Nmid`, `etaMid`) stay in `Lift`: the general middle machinery (`Middle/Recursion`, `Middle/Gluing`, `Middle/PathBlock`, `MiddleArbConst`) uses them.

#### 10.2.2 Grids (stage 3)

Whole modules moved (rows as above; `GridProof`, `GridDIso`, `GridDProof` lost the declarations listed below):

| old module | new module |
|---|---|
| `StrongDesign.GridStatement` | `Architectures.Grid.GridStatement` |
| `StrongDesign.GridIso` | `Architectures.Grid.GridIso` |
| `StrongDesign.GridMatch` | `Architectures.Grid.GridMatch` |
| `StrongDesign.GridProof` | `Architectures.Grid.GridProof` |
| `StrongDesign.GridDLW` | `Architectures.Grid.GridDLW` |
| `StrongDesign.GridDIso` | `Architectures.Grid.GridDIso` |
| `StrongDesign.GridDProof` | `Architectures.Grid.GridDProof` |

Renamed inside `K2`: `StrongDesign.GridDBrickworkProof` → `StrongDesign.GridDBrick` (it keeps the general brickwork lemmas
of namespace `StrongDesign.GridDBrick`; `StrongKDesign` imports it).

General declarations split out into `K2` modules (names and namespaces unchanged):

| declarations | old module | new module |
|---|---|---|
| `Grid.HW`, `Grid.HW_succ`, `Grid.HW_append`, `Grid.HW_reverse`, `Grid.ofFn_rev`, `Grid.voterGate_sum`, `Grid.list_prod_row_sum`, `Grid.voterKernel_row_sum`, `Grid.alphaAt_eq_alphaFrom`, `Grid.everyTouched_of` | `StrongDesign.GridProof` | `StrongDesign.WindowLists` |
| `GridD.adjF`, `GridD.adjF_symm`, `GridD.adjF_ne`, `GridD.gridDAdj_iff`, `GridD.gridDAdj_symm`, `GridD.gridDAdj_ne` | `StrongDesign.GridDIso` | `StrongDesign.GridDAdj` |
| `GridD.adj_gate`, `GridD.reach_zero`, `GridD.isWindow_of_gridD`, `GridD.two_le_pow` | `StrongDesign.GridDProof` | `StrongDesign.GridDAdj` |

Grid declarations split out of general modules (all in namespace `StrongDesign` unless stated):

| declarations | old module | new module |
|---|---|---|
| `GridDBrickwork`, `GridDBrickworkMeas`, `GridDLightcone`, `GridDBrickworkDepth`, `GridDBrickworkDepthMeas`, `GridDBrickworkDepthLower` | `StrongDesign.GridDStatement` | `Architectures.Grid.GridDBrickworkStatement` (Statement file) |
| `StrongDesignGrid` | `StrongDesign.StrongStatement` | `Architectures.Grid.StrongStatement` (Statement file) |
| `StrongDesignGridMeas` | `StrongDesign.MeasurableStatement` | `Architectures.Grid.StrongStatement` (Statement file) |
| `LightconeGrid` | `StrongDesign.LightconeStatement` | `Architectures.Grid.LightconeStatement` (Statement file) |
| `gridBrickwork` | `StrongDesign.Proof` | `Architectures.Grid.GridProof` |
| `strongDesignGrid_of` | `StrongDesign.StrongAssembly` | `Architectures.Grid.StrongProof` |
| `strongDesignGrid` | `StrongDesign.ProofStrong` | `Architectures.Grid.StrongProof` |
| `strongDesignGridMeas` | `StrongDesign.ProofMeasurable` | `Architectures.Grid.StrongProof` |
| `gridAdj_potential`, `lightconeGrid` | `StrongDesign.LightconeProof` | `Architectures.Grid.LightconeProof` |
| `GridDBrick.depth_bound`, `gridDBrickworkDepth`, `gridDBrickworkDepthMeas`, `gridDBrickworkDepthLower` | `StrongDesign.GridDBrickworkProof` | `Architectures.Grid.GridDBrickworkProof` |
| `StrongKDesign.brickworkDepth_k2` | `StrongKDesign.Bridge2` | `Architectures.Brickwork.BrickworkK2` |

`StrongDesign.GridDStatement` keeps the definitions (`gridDAdj`, `IsGridDWindow`, `brickGate`, `brickLayer`, `brickwork`,
`IsBrickOrder`, `finFunctionFinEquiv_update_succ`): the brickwork `k`-design statements and the middle machinery of
`StrongKDesign` use them. Likewise `StrongDesign.GridDBrick` (layers, periods, `isGridDWindow_period`,
`hasWindows_brickwork`) stays in `K2`.

#### 10.2.3 Hypercube (stage 4)

Whole modules moved (rows as above):

| old module | new module |
|---|---|
| `StrongDesign.HypercubeWall` | `Architectures.Hypercube.HypercubeWall` |
| `StrongDesign.TheoremVHypercube` | `Architectures.Hypercube.TheoremVHypercube` |

Hypercube declarations split out of general modules (all in namespace `StrongDesign`):

| declarations | old module | new module |
|---|---|---|
| `hcLayer`, `hcBlock`, `HypercubeWall`, `StrongDesignHypercube` | `StrongDesign.TheoremVStatement` | `Architectures.Hypercube.HypercubeStatement` (Statement file) |
| `StrongDesignHypercubeMeas` | `StrongDesign.MeasurableStatement` | `Architectures.Hypercube.HypercubeStatement` (Statement file) |
| `strongDesignHypercube_of` | `StrongDesign.TheoremVCor` | `Architectures.Hypercube.TheoremVHypercube` |
| `strongDesignHypercubeMeas` | `StrongDesign.ProofMeasurable` | `Architectures.Hypercube.TheoremVHypercube` |

Nothing hypercube-specific is left in `K2`.

#### 10.2.4 All-to-all (stage 5)

No whole module moved. All-to-all headline declarations split out of the core Statement files (all in namespace
`StrongKDesign`):

| declarations | old module | new module |
|---|---|---|
| `annDepth`, `AllToAllKDesignAnnealed` | `StrongKDesign.AllToAllAnnealedStatement` | `Architectures.AllToAll.AllToAllAnnealedStatement` (Statement file) |
| `witDepth`, `AllToAllKDesignWitness` | `StrongKDesign.AllToAllWitnessStatement` | `Architectures.AllToAll.AllToAllWitnessStatement` (Statement file) |

The core files keep their names and now hold only definitions used by the general machinery and by other Statement
files: `unifW`, `iidLaw` (`StrongKDesign.AllToAllStatement`; random-edge and star statements, `Annealed/*`,
`RandomEdgeExp/*`), `annA`, `annA0`, `annNord`, `annNq`, `Nann`, `annT2` (`StrongKDesign.AllToAllAnnealedStatement`;
`Annealed/*`, `Witness/*`, the star statement), `witW`, `witM1`, `witM`, `witKleaf`, `witGamma`, `witA`, `witNord`,
`Nwit`, `etaWit`, `witLarge` (`StrongKDesign.AllToAllWitnessStatement`; `Witness/*`, `MiddleArbPinchConst`, the star
statement).

#### 10.2.5 Expanders and the complete graph (stage 6)

Whole modules moved (rows as above; `ExpanderLogStatement` lost the declarations listed below):

| old module | new module |
|---|---|
| `StrongKDesign.ExpanderLogStatement` | `Architectures.Expander.ExpanderLogStatement` |
| `StrongKDesign.Expander.WinStatement` | `Architectures.Expander.WinStatement` |
| `StrongKDesign.Expander.TileDefs` | `Architectures.Expander.TileDefs` |
| `StrongKDesign.Expander.Tiles` | `Architectures.Expander.Tiles` |
| `StrongKDesign.Expander.BlockSweep` | `Architectures.Expander.BlockSweep` |

Declarations split out (all in namespace `StrongKDesign`):

| declarations | old module | new module |
|---|---|---|
| `MaxDegLe`, `EdgeExpansionGe` | `StrongKDesign.ExpanderLogStatement` | `StrongKDesign.ExpanderDefs` (new core Statement file, Mathlib-only) |
| `knMatchLayers`, `knSeedDepth`, `knDepth`, `CompleteKDesignLogGap` | `StrongKDesign.ExpanderLogStatement` | `Architectures.CompleteGraph.CompleteLogStatement` (Statement file) |
| `isMatchingLayer_top`, `flatten_pathPair`, `mem_pathPair`, `completeKDesignLogGap` | `StrongKDesign.ExpanderLogProof` (already `Architectures.Expander.ExpanderLogProof`) | `Architectures.CompleteGraph.CompleteLogProof` |
| `sleRstar`, `sleRmid`, `MiddleGraphGapS`, `ExpanderGraphKGapS`, `ExpanderGraphKGapAll` | `StrongKDesign.ExpanderSingleLogStatement` | `Architectures.Expander.ExpanderSingleLogStatement` (Statement file) |
| `reDepthAll`, `RandomEdgeExpanderKGapAll` | `StrongKDesign.RandomEdgeExpanderStatement` | `Architectures.Expander.RandomEdgeExpanderStatement` (Statement file) |

The core files `StrongKDesign.ExpanderSingleLogStatement` (`GraphWin`, `sleWallH`, `SleLarge`, the other `sle*`
constants; `Cells/*`, `RandomEdgeExp/*`), `StrongKDesign.ExpanderSingleLogConst` (bounds on the `sle*` constants;
`Cells/TheoremM`, `RandomEdgeExp/Const`) and `StrongKDesign.RandomEdgeExpanderStatement` (`reEdges`, `reE`, `reW`,
the other `re*` constants; `RandomEdgeExp/*`, the star and random-edge-graph statements) keep their names and the
definitions that the general machinery uses. `StrongKDesign.Expander.{Sweep, Coloring, WallMatching}` stay in `Lift`:
`Cells/GraphWindow` and `Cells/BlocksToGates` import them.

### 10.3 Modules moved into `Misc`

Every module moved into `Misc/` is renamed `X` -> `Misc.X`, where `X` is the old module name; the file is `Misc/<Lib>/<Path>.lean` instead of `<Group>/<Lib>/<Path>.lean`. The library folders concerned:

| old group and library | new folder |
|---|---|
| `SecondMoment/BlockEquilibration/` (module `BlockEquilibration.X`) | `Misc/BlockEquilibration/` (`Misc.BlockEquilibration.X`) |
| `SecondMoment/StrongDesign/` (`StrongDesign.X`) | `Misc/StrongDesign/` |
| `SecondMoment/PcgLean/`, root `SecondMoment/PcgLean.lean` (`PcgLean.X`) | `Misc/PcgLean/`, `Misc/PcgLean.lean` |
| `HigherMoment/StrongKDesign/` (`StrongKDesign.X`) | `Misc/StrongKDesign/` |
| `HigherMoment/BrickworkGap/`, `HigherMoment/BrauerLevels/` | `Misc/BrickworkGap/`, `Misc/BrauerLevels/` |
| `HigherMoment/NewEigenvalues/`, root `HigherMoment/NewEigenvalues.lean` | `Misc/NewEigenvalues/`, `Misc/NewEigenvalues.lean` |
| `Monitored/ExactEntropy/`, `Monitored/EntropyRates/`, `Monitored/Noisy/` | `Misc/ExactEntropy/`, `Misc/EntropyRates/`, `Misc/Noisy/` |

The files concerned are listed in [Misc/README.md](../Misc/README.md). A `Misc.StrongKDesign.X` module is not an `Architectures` module: the two moves (10.2 and this one) are different sets of files.

### 10.4 Subfolders by model and architecture (2026-12-13)

Inside `Designs/K2` (libraries `StrongDesign`, `BlockEquilibration`) and `Designs/Lift` (`StrongKDesign`), random-edge-model files moved into `RandomEdge/` subfolders, brickwork-specific lemmas into `Brickwork/` and graph-window and expander machinery into `Graph/` (`Lift`). Files used by both models stay at the top level. Namespaces and declaration names did not change. The file of a module is `<srcDir>/<module with dots as slashes>.lean`, with srcDir `Designs/K2` for `StrongDesign` and `BlockEquilibration` and `Designs/Lift` for `StrongKDesign` (76 modules).

| old module | new module |
|---|---|
| `StrongDesign.RandomEdgeStatement` | `StrongDesign.RandomEdge.Statement` |
| `StrongDesign.RandomStrongStatement` | `StrongDesign.RandomEdge.StrongStatement` |
| `StrongDesign.RandomEdgeVolStatement` | `StrongDesign.RandomEdge.VolStatement` |
| `StrongDesign.ProofRandomEdge` | `StrongDesign.RandomEdge.Proof` |
| `StrongDesign.ProofRandomEdgeVol` | `StrongDesign.RandomEdge.ProofVol` |
| `StrongDesign.ProofRandomStrong` | `StrongDesign.RandomEdge.ProofStrong` |
| `StrongDesign.Annealed` | `StrongDesign.RandomEdge.Annealed` |
| `StrongDesign.AnnealedLyap` | `StrongDesign.RandomEdge.AnnealedLyap` |
| `StrongDesign.RandomSame` | `StrongDesign.RandomEdge.Same` |
| `StrongDesign.TheoremU` | `StrongDesign.RandomEdge.TheoremU` |
| `StrongDesign.LemmaBb` | `StrongDesign.RandomEdge.LemmaBb` |
| `StrongDesign.GridDStatement` | `StrongDesign.Brickwork.GridDStatement` |
| `StrongDesign.GridDAdj` | `StrongDesign.Brickwork.GridDAdj` |
| `StrongDesign.GridDBrick` | `StrongDesign.Brickwork.GridDBrick` |
| `BlockEquilibration.RandomEdgeStatement` | `BlockEquilibration.RandomEdge.Statement` |
| `StrongKDesign.AllToAllStatement` | `StrongKDesign.RandomEdge.AllToAllStatement` |
| `StrongKDesign.AllToAllAnnealedStatement` | `StrongKDesign.RandomEdge.AllToAllAnnealedStatement` |
| `StrongKDesign.AllToAllWitnessStatement` | `StrongKDesign.RandomEdge.AllToAllWitnessStatement` |
| `StrongKDesign.WeakRandomEdgeStatement` | `StrongKDesign.RandomEdge.WeakStatement` |
| `StrongKDesign.RandomEdgeExpanderStatement` | `StrongKDesign.RandomEdge.ExpanderStatement` |
| `StrongKDesign.ExpanderDefs` | `StrongKDesign.Graph.ExpanderDefs` |
| `StrongKDesign.ExpanderSingleLogStatement` | `StrongKDesign.Graph.ExpanderSingleLogStatement` |
| `StrongKDesign.ExpanderSingleLogConst` | `StrongKDesign.Graph.ExpanderSingleLogConst` |
| `StrongKDesign.Rows.Expander` | `StrongKDesign.Graph.Rows.Expander` |
| `StrongKDesign.Rows.Brick` | `StrongKDesign.Brickwork.Rows.Brick` |
| `StrongKDesign.Middle.Snake` | `StrongKDesign.Brickwork.Middle.Snake` |
| `StrongKDesign.Middle.Cor45` | `StrongKDesign.Brickwork.Middle.Cor45` |
| `StrongKDesign.Middle.ReductionBrick` | `StrongKDesign.Brickwork.Middle.Reduction` |
| `StrongKDesign.Middle.OrdinaryLog` | `StrongKDesign.Brickwork.Middle.OrdinaryLog` |
| `StrongKDesign.RandomEdge.PathFactor` | `StrongKDesign.Middle.PathFactor` |
| `StrongKDesign.Annealed.Base` | `StrongKDesign.RandomEdge.Annealed.Base` |
| `StrongKDesign.Annealed.Chan` | `StrongKDesign.RandomEdge.Annealed.Chan` |
| `StrongKDesign.Annealed.Const` | `StrongKDesign.RandomEdge.Annealed.Const` |
| `StrongKDesign.Annealed.Engine` | `StrongKDesign.RandomEdge.Annealed.Engine` |
| `StrongKDesign.Annealed.IidInterval` | `StrongKDesign.RandomEdge.Annealed.IidInterval` |
| `StrongKDesign.Annealed.Ordinary` | `StrongKDesign.RandomEdge.Annealed.Ordinary` |
| `StrongKDesign.Annealed.QSector` | `StrongKDesign.RandomEdge.Annealed.QSector` |
| `StrongKDesign.Annealed.SchedDist` | `StrongKDesign.RandomEdge.Annealed.SchedDist` |
| `StrongKDesign.Annealed.Weight` | `StrongKDesign.RandomEdge.Annealed.Weight` |
| `StrongKDesign.Witness.Dom` | `StrongKDesign.RandomEdge.Witness.Dom` |
| `StrongKDesign.Witness.DomSectors` | `StrongKDesign.RandomEdge.Witness.DomSectors` |
| `StrongKDesign.Witness.PairWeightW` | `StrongKDesign.RandomEdge.Witness.PairWeightW` |
| `StrongKDesign.Witness.QSectorW` | `StrongKDesign.RandomEdge.Witness.QSectorW` |
| `StrongKDesign.Cells.BadWeight` | `StrongKDesign.Graph.Cells.BadWeight` |
| `StrongKDesign.Cells.BlocksToGates` | `StrongKDesign.Graph.Cells.BlocksToGates` |
| `StrongKDesign.Cells.CellTwirl` | `StrongKDesign.Graph.Cells.CellTwirl` |
| `StrongKDesign.Cells.Congestion` | `StrongKDesign.Graph.Cells.Congestion` |
| `StrongKDesign.Cells.Defs` | `StrongKDesign.Graph.Cells.Defs` |
| `StrongKDesign.Cells.Expansion` | `StrongKDesign.Graph.Cells.Expansion` |
| `StrongKDesign.Cells.Gluing` | `StrongKDesign.Graph.Cells.Gluing` |
| `StrongKDesign.Cells.GraphWindow` | `StrongKDesign.Graph.Cells.GraphWindow` |
| `StrongKDesign.Cells.LeafBound` | `StrongKDesign.Graph.Cells.LeafBound` |
| `StrongKDesign.Cells.LeafCE` | `StrongKDesign.Graph.Cells.LeafCE` |
| `StrongKDesign.Cells.PairWeightGen` | `StrongKDesign.Graph.Cells.PairWeightGen` |
| `StrongKDesign.Cells.Route` | `StrongKDesign.Graph.Cells.Route` |
| `StrongKDesign.Cells.TheoremM` | `StrongKDesign.Graph.Cells.TheoremM` |
| `StrongKDesign.Cells.Transport` | `StrongKDesign.Graph.Cells.Transport` |
| `StrongKDesign.Cells.Witness` | `StrongKDesign.Graph.Cells.Witness` |
| `StrongKDesign.Expander.Coloring` | `StrongKDesign.Graph.Expander.Coloring` |
| `StrongKDesign.Expander.Sweep` | `StrongKDesign.Graph.Expander.Sweep` |
| `StrongKDesign.Expander.WallMatching` | `StrongKDesign.Graph.Expander.WallMatching` |
| `StrongKDesign.RandomEdgeExp.ArbLevelsW` | `StrongKDesign.RandomEdge.Exp.ArbLevelsW` |
| `StrongKDesign.RandomEdgeExp.ArbWeightW` | `StrongKDesign.RandomEdge.Exp.ArbWeightW` |
| `StrongKDesign.RandomEdgeExp.BadWeightW` | `StrongKDesign.RandomEdge.Exp.BadWeightW` |
| `StrongKDesign.RandomEdgeExp.Base` | `StrongKDesign.RandomEdge.Exp.Base` |
| `StrongKDesign.RandomEdgeExp.Const` | `StrongKDesign.RandomEdge.Exp.Const` |
| `StrongKDesign.RandomEdgeExp.Graph` | `StrongKDesign.RandomEdge.Exp.Graph` |
| `StrongKDesign.RandomEdgeExp.IidK2W` | `StrongKDesign.RandomEdge.Exp.IidK2W` |
| `StrongKDesign.RandomEdgeExp.IntervalW` | `StrongKDesign.RandomEdge.Exp.IntervalW` |
| `StrongKDesign.RandomEdgeExp.LevelsW` | `StrongKDesign.RandomEdge.Exp.LevelsW` |
| `StrongKDesign.RandomEdgeExp.SandwichW` | `StrongKDesign.RandomEdge.Exp.SandwichW` |
| `StrongKDesign.RandomEdgeExp.SchedW` | `StrongKDesign.RandomEdge.Exp.SchedW` |
| `StrongKDesign.RandomEdgeExp.SectorsW` | `StrongKDesign.RandomEdge.Exp.SectorsW` |
| `StrongKDesign.RandomEdgeExp.Static` | `StrongKDesign.RandomEdge.Exp.Static` |
| `StrongKDesign.RandomEdgeExp.Step1W` | `StrongKDesign.RandomEdge.Exp.Step1W` |
| `StrongKDesign.RandomEdgeExp.WeightW` | `StrongKDesign.RandomEdge.Exp.WeightW` |

## Tree files (22 Dec 2026)

The complete `d`-ary tree files left `Architectures/RandomEdges/` for `Architectures/Tree/`. Namespaces and
declaration names are unchanged. `TreeTime` (superseded by `Tree/Scales/TimeV`) went to `Misc/`.

| old | new |
|---|---|
| `Architectures.RandomEdges.TreeGraphStatement` | `Architectures.Tree.GraphStatement` |
| `Architectures.RandomEdges.TreeFillStatement` | `Architectures.Tree.FillStatement` |
| `Architectures.RandomEdges.TreeLowerStatement` | `Architectures.Tree.LowerStatement` |
| `Architectures.RandomEdges.TreeDesignStatement` | `Architectures.Tree.DesignStatement` |
| `Architectures.RandomEdges.TreeGraph` | `Architectures.Tree.Graph` |
| `Architectures.RandomEdges.TreeLower` | `Architectures.Tree.Lower` |
| `Architectures.RandomEdges.TreeDesign` | `Architectures.Tree.Design` |
| `Architectures.RandomEdges.TreeDesignProof` | `Architectures.Tree.DesignProof` |
| `Architectures.RandomEdges.TreeChain` | `Architectures.Tree.Chain.Basic` |
| `Architectures.RandomEdges.TreeWord` | `Architectures.Tree.Chain.Word` |
| `Architectures.RandomEdges.TreeWordSub` | `Architectures.Tree.Chain.WordSub` |
| `Architectures.RandomEdges.TreeEmbed` | `Architectures.Tree.Chain.Embed` |
| `Architectures.RandomEdges.TreeStar` | `Architectures.Tree.Star.Basic` |
| `Architectures.RandomEdges.TreeEst` | `Architectures.Tree.Star.Est` |
| `Architectures.RandomEdges.TreeActStep` | `Architectures.Tree.Active.ActStep` |
| `Architectures.RandomEdges.TreeActChild` | `Architectures.Tree.Active.ActChild` |
| `Architectures.RandomEdges.TreeAct` | `Architectures.Tree.Active.Act` |
| `Architectures.RandomEdges.TreeSeedAct` | `Architectures.Tree.Active.SeedAct` |
| `Architectures.RandomEdges.TreeFirstFibre` | `RqcLean.Probability.IIDFibre` |
| `Architectures.RandomEdges.TreeFirstBlock` | `Architectures.Tree.FirstLife.Block` |
| `Architectures.RandomEdges.TreeFirstGates` | `Architectures.Tree.FirstLife.Gates` |
| `Architectures.RandomEdges.TreeFirstEvents` | `Architectures.Tree.FirstLife.Events` |
| `Architectures.RandomEdges.TreeFirstTerms` | `Architectures.Tree.FirstLife.Terms` |
| `Architectures.RandomEdges.TreeFirst` | `Architectures.Tree.FirstLife.Main` |
| `Architectures.RandomEdges.TreeDescentPath` | `Architectures.Tree.FirstLife.DescentPath` |
| `Architectures.RandomEdges.TreeDescent` | `Architectures.Tree.FirstLife.Descent` |
| `Architectures.RandomEdges.TreeSeedGen` | `RqcLean.Probability.IIDPulse` |
| `Architectures.RandomEdges.TreeSeedPath` | `Architectures.Tree.Pulse.Path` |
| `Architectures.RandomEdges.TreeSeedStart` | `Architectures.Tree.Pulse.Start` |
| `Architectures.RandomEdges.TreeSeedWindow` | `Architectures.Tree.Pulse.Window` |
| `Architectures.RandomEdges.TreeSeed` | `Architectures.Tree.Pulse.Main` |
| `Architectures.RandomEdges.TreeSpreadSkip` | `Architectures.Tree.Pulse.SpreadSkip` |
| `Architectures.RandomEdges.TreeSpread` | `Architectures.Tree.Pulse.Spread` |
| `Architectures.RandomEdges.TreeOneStep` | `Architectures.Tree.Recursion.OneStep` |
| `Architectures.RandomEdges.TreeBudgetDefs` | `Architectures.Tree.Recursion.BudgetDefs` |
| `Architectures.RandomEdges.TreeBudgetArith` | `Architectures.Tree.Recursion.BudgetArith` |
| `Architectures.RandomEdges.TreeBudget` | `Architectures.Tree.Recursion.Budget` |
| `Architectures.RandomEdges.TreeTimeV` | `Architectures.Tree.Scales.TimeV` |
| `Architectures.RandomEdges.TreeBig` | `Architectures.Tree.Scales.Big` |
| `Architectures.RandomEdges.TreeDesignArith` | `Architectures.Tree.Scales.DesignArith` |
| `Architectures.RandomEdges.TreeClimb` | `Architectures.Tree.Fill.Climb` |
| `Architectures.RandomEdges.TreeCompl` | `Architectures.Tree.Fill.Compl` |
| `Architectures.RandomEdges.TreeAbsorb` | `Architectures.Tree.Fill.Absorb` |
| `Architectures.RandomEdges.TreeEnd` | `Architectures.Tree.Fill.End` |
| `Architectures.RandomEdges.TreeFillChain` | `Architectures.Tree.Fill.FillChain` |
| `Architectures.RandomEdges.TreeTime` | `Misc.Architectures.RandomEdges.TreeTime` |

## Random-edge files (23 Dec 2026)

Random edges have one proof route, through `randomEdgeMatchedLog`. The results it supersedes moved to `Misc`. Declaration names and namespaces are unchanged.

Renamed on the main line:

| old module | new module |
|---|---|
| `Architectures.RandomEdges.MatchedArith` | `StrongKDesign.RandomEdge.MatchedLog.Counts` |
| `Architectures.RandomEdges.MatchedConstArith` | `StrongKDesign.RandomEdge.MatchedLog.SeedLower` |
| `Architectures.RandomEdges.MatchedFree` | `StrongKDesign.RandomEdge.MatchedLog.TwoSites` |
| `Architectures.RandomEdges.MatchedLogArith` | `StrongKDesign.RandomEdge.MatchedLog.Arith` |
| `Architectures.RandomEdges.MatchedLogDeg` | `StrongKDesign.RandomEdge.MatchedLog.Degree` |
| `Architectures.RandomEdges.MatchedLogFree` | `StrongKDesign.RandomEdge.MatchedLog.Main` |
| `Architectures.RandomEdges.MatchedLogStatement` | `StrongKDesign.RandomEdge.MatchedLog.Statement` |
| `Architectures.RandomEdges.RandomEdgeExp.CutOrdinary` | `StrongKDesign.RandomEdge.MatchedLog.CutOrdinary` |
| `Architectures.RandomEdges.RandomEdgeExp.CutQSectorW` | `StrongKDesign.RandomEdge.MatchedLog.CutQSector` |
| `Architectures.RandomEdges.RandomEdgeExp.SingleQSectorW` | `StrongKDesign.RandomEdge.MatchedLog.SingleQSector` |
| `Architectures.RandomEdges.RandomEdge.Headline` | `StrongKDesign.RandomEdge.WeakCut` |
| `Architectures.RandomEdges.RandomEdgeProfileStatement` | `StrongDesign.RandomEdge.ProfileStatement` |
| `Architectures.RandomEdges.ProofRandomEdgeProfile` | `StrongDesign.RandomEdge.ProofProfile` |

Moved as a whole to `Misc.<old module>`:

- `Architectures.AllToAll.AllToAllAnnealedStatement`
- `Architectures.AllToAll.AllToAllWitnessStatement`
- `Architectures.AllToAll.Annealed.Assembly`
- `Architectures.AllToAll.Annealed.IidK2`
- `Architectures.AllToAll.Annealed.MiddleFree`
- `Architectures.AllToAll.Annealed.MixSandwich`
- `Architectures.AllToAll.Annealed.Sectors`
- `Architectures.AllToAll.Annealed.Step1`
- `Architectures.AllToAll.CutUniform`
- `Architectures.AllToAll.Witness.Assembly`
- `Architectures.Expander.RandomEdgeExp.Assembly`
- `Architectures.Expander.RandomEdgeExp.Middle`
- `Architectures.Expander.RandomEdgeExp.QSectorW`
- `Architectures.Expander.RandomEdgeExpanderStatement`
- `Architectures.RandomEdges.MatchedConstStatement`
- `Architectures.RandomEdges.MatchedStatement`
- `Architectures.RandomEdges.RandomEdgeCutFree`
- `Architectures.RandomEdges.RandomEdgeCutStatement`
- `Architectures.RandomEdges.RandomEdgeExp.AnyGraph`
- `Architectures.RandomEdges.RandomEdgeExp.ArbMiddle`
- `Architectures.RandomEdges.RandomEdgeExp.ArbQSectorW`
- `Architectures.RandomEdges.RandomEdgeExp.CutMiddle`
- `Architectures.RandomEdges.RandomEdgeExp.SingleMiddle`
- `Architectures.RandomEdges.RandomEdgeExpanderFree`
- `Architectures.RandomEdges.RandomEdgeGraphFree`
- `Architectures.RandomEdges.RandomEdgeGraphStatement`
- `Architectures.RandomEdges.RandomEdgeSingleFree`
- `Architectures.RandomEdges.RandomEdgeSingleStatement`
- `Architectures.Star.Compare`
- `Architectures.Star.StarFree`
- `Architectures.Star.StarStatement`
- `StrongKDesign.RandomEdge.AllToAllAnnealedStatement`
- `StrongKDesign.RandomEdge.AllToAllWitnessStatement`
- `StrongKDesign.RandomEdge.Annealed.Base`
- `StrongKDesign.RandomEdge.Annealed.Engine`
- `StrongKDesign.RandomEdge.Annealed.Ordinary`
- `StrongKDesign.RandomEdge.Annealed.QSector`
- `StrongKDesign.RandomEdge.Annealed.Weight`
- `StrongKDesign.RandomEdge.Exp.ArbLevelsW`
- `StrongKDesign.RandomEdge.Exp.ArbWeightW`
- `StrongKDesign.RandomEdge.Exp.BadWeightW`
- `StrongKDesign.RandomEdge.Exp.LevelsW`
- `StrongKDesign.RandomEdge.Exp.SectorsW`
- `StrongKDesign.RandomEdge.Exp.Static`
- `StrongKDesign.RandomEdge.Exp.Step1W`
- `StrongKDesign.RandomEdge.Exp.WeightW`
- `StrongKDesign.RandomEdge.Witness.Dom`
- `StrongKDesign.RandomEdge.Witness.DomSectors`
- `StrongKDesign.RandomEdge.Witness.PairWeightW`
- `StrongKDesign.RandomEdge.Witness.QSectorW`
- `StrongKDesign.Tools.BellDefect.SeedWeight`
- `StrongKDesign.Witness.Avg`
- `StrongKDesign.Witness.QSector`
- `StrongKDesign.Witness.Static`
- `Architectures.RandomEdges.MatchedExpander` (the main-line module of that name has the lower bound `me_lower` and the
  assembly `me_assemble`)
- `Architectures.RandomEdges.MatchedExpanderStatement`

Split: the part used only by superseded results is in `Misc.<old module>`:

- `Architectures.AllToAll.RandomLayer.QuenchedK2`
- `Architectures.PathGapFree`
- `Architectures.PathGapFreeStatement`
- `Architectures.RandomEdges.MatchedArith`
- `Architectures.RandomEdges.MatchedConstArith`
- `Architectures.RandomEdges.MatchedFree`
- `Architectures.RandomEdges.RandomEdgeExp.CutQSectorW`
- `Architectures.RandomEdges.RandomEdgeExp.SingleQSectorW`
- `StrongKDesign.RandomEdge.Annealed.Chan`
- `StrongKDesign.RandomEdge.Annealed.Const`
- `StrongKDesign.RandomEdge.Annealed.IidInterval`
- `StrongKDesign.RandomEdge.Annealed.SchedDist`
- `StrongKDesign.RandomEdge.Exp.Base`
- `StrongKDesign.RandomEdge.Exp.Const`
- `StrongKDesign.RandomEdge.ExpanderStatement`
- `StrongKDesign.Tools.BellDefect.BlockFamily`
- `StrongKDesign.Tools.BellDefect.SeedBoundary`
- `StrongKDesign.Tools.BellDefect.SingleDecay`
- `StrongKDesign.Witness.Const`
- `StrongKDesign.Witness.Leaf`
- `StrongKDesign.Witness.PairWeight`

The definitions still needed from the moved Statement files are in `StrongKDesign.RandomEdge.MatchedLog.CountDefs`; the constants of the theorems
are in `StrongKDesign.RandomEdge.MatchedLog.ConstStatement`.

## Weak designs and the repeated expander sweep (23 Dec 2026)

Superseded by `relKDesign`, `relRandomEdge` (weak designs) and `sweepExpanderK` (expanders). Namespaces and declaration names did not change.

| Old module | New module |
|---|---|
| `Architectures.Brickwork.WeakLogStatement` | `Misc.Architectures.Brickwork.WeakLogStatement` |
| `Architectures.Brickwork.WeakLogProof` | `Misc.Architectures.Brickwork.WeakLogProof` |
| `Architectures.Expander.ExpanderSweepStatement` | `Misc.Architectures.Expander.ExpanderSweepStatement` |
| `Architectures.Expander.ExpanderSweepFree` | `Misc.Architectures.Expander.ExpanderSweepFree` |
| `StrongKDesign.WeakLogCount` | `Misc.StrongKDesign.WeakLogCount` |
| `StrongKDesign.WeakLogRouteStatement` | `Misc.StrongKDesign.WeakLogRouteStatement` |
| `StrongKDesign.RandomEdge.WeakCut` | `Misc.StrongKDesign.RandomEdge.WeakCut` |
| `StrongKDesign.WeakLogRouteProof` (`winBound_treeR`, `secLe_ordinary_arb_logR`) | `StrongKDesign.Middle.OrdinaryRoute` |
| `StrongKDesign.WeakLogRouteProof` (the rest) | `Misc.StrongKDesign.WeakLogRouteProof` |

Moved out of files that stay in the main line:

| Declarations | Old module | New module |
|---|---|---|
| `WeakRandomEdgeCutGap`, `randEdgeC` | `StrongKDesign.RandomEdge.WeakStatement` | `Misc.StrongKDesign.WeakRandomEdgeStatement` |
| `weakErrLe_iidLawW_of_tree`, `weakErrLe_iidLawW_of_packing`, `weakRandomEdgeCutGap_of_packing`, `log_natCast_mul` | `StrongKDesign.RandomEdge.Assembly` | `Misc.StrongKDesign.RandomEdge.Assembly` |
| `WeakBrickworkSweepsLogGapPos`, `WeakRandomEdgeCutGapPos`, `WeakGSweepLogGapRPos` and their proofs | `Architectures.PathGapFree{Statement,}` | `Misc.Architectures.PathGapFree{Statement,}` |

## Expander conditions (24 Dec 2026)

Moved so that 2-design statements can use them. The namespace changed as well.

| Old | New |
|---|---|
| module `StrongKDesign.Graph.ExpanderDefs` | `StrongDesign.ExpanderDefs` |
| `StrongKDesign.MaxDegLe`, `StrongKDesign.EdgeExpansionGe` | `StrongDesign.MaxDegLe`, `StrongDesign.EdgeExpansionGe` |

## Path-gap hypothesis removed (24 Dec 2026)

`0 < pathGap q k` was removed from 42 statements and from `windowTwoPart`; their proofs use `pathGap_pos`. The second versions `<Name>Pos` / `<name>Pos` are therefore
gone, and `<Name>` / `<name>` now has the statement that `<Name>Pos` / `<name>Pos` had. `MiddleGSweepGapP` has `2 ≤ q` and `1 ≤ k` in place of the hypothesis. It was also removed from the 20 other statements of `Misc/` that had it (`ArbGap*`, `WeakGSweepGap`, `AllToAllKDesignGap`, ...), which had no second version. Deleted modules:

- `Architectures.PathGapFree`
- `Architectures.PathGapFreeStatement`
- `Misc.Architectures.PathGapFree`
- `Misc.Architectures.PathGapFreeStatement`

## Versions with a constant depending on `k` (24 Dec 2026)

Moved to `Misc/`; names, namespaces and statements unchanged (all in namespace `StrongKDesign`).

| from | to | declarations |
|---|---|---|
| `Designs/Architectures/Sweeps/HeadlineStatement` | `Misc/Architectures/Sweeps/HeadlineStatement` | `PeriodicDesignFixedK` |
| `Designs/Architectures/Sweeps/Headline` | `Misc/Architectures/Sweeps/Headline` | `periodicDesignFixedK` |
| `Designs/Architectures/Sweeps/RowsSharpStatement` | `Misc/Architectures/Sweeps/RowsSharpStatement` | `Row{Diam, PathCycle, Tree, DaryTree, Expander, Grid}FixedK` |
| `Designs/Architectures/Sweeps/RowsSharp` | `Misc/Architectures/Sweeps/RowsSharp` | the six proofs; `rowK`, `one_le_rowK`, `rowA_le`, `fixedK_bound` |
| `Designs/Architectures/Sweeps/ChosenRowsStatement` | `Misc/Architectures/Sweeps/ChosenRowsStatement` | `Chosen.ChosenRow{Tree, Expander, Complete}FixedK` |
| `Designs/Architectures/Sweeps/ChosenRows` | `Misc/Architectures/Sweeps/ChosenRows` | the three proofs; `Chosen.chosenRow_fixedK` |
| `Designs/Lift/StrongKDesign/Chosen/HeadlineStatement` | `Misc/StrongKDesign/Chosen/HeadlineStatement` | `Chosen.ChosenDesignGap` |
| `Designs/Architectures/Sweeps/ChosenDesign` | `Misc/Architectures/Sweeps/ChosenDesign` | `Chosen.chosenDesignGap` |
| `Designs/Lift/StrongKDesign/IntervalProj/Statement` | `Misc/StrongKDesign/IntervalProj/Statement` | `IntervalProj.WeakRelSweepGap` |
| `Designs/Lift/StrongKDesign/IntervalProj/Proof` | `Misc/StrongKDesign/IntervalProj/Proof` | `IntervalProj.weakRelSweepGap` |
| `Designs/Lift/StrongKDesign/Matching/HeadlineStatement` | `Misc/StrongKDesign/Matching/HeadlineStatement` | `MatchingDesignGap` |
| `Designs/Architectures/Matchings/Complete/MatchingDesign` | `Misc/Architectures/Matchings/Complete/MatchingDesign` | `matchingDesignGap` |

## Superseded 2-design results (24 Dec 2026)

Moved to `Misc/`; names, namespaces and statements unchanged. `whole file` means that the main-line file is gone.

| from | to | declarations |
|---|---|---|
| `Designs/Architectures/Grid/GridDBrickworkProof` | `Misc/Architectures/Grid/GridDBrickworkProof` | `GridDBrick.depth_bound`, `gridDBrickworkDepth`, `gridDBrickworkDepthMeas` |
| `Designs/Architectures/Grid/GridDBrickworkStatement` | `Misc/Architectures/Grid/GridDBrickworkStatement` | `GridDBrickwork`, `GridDBrickworkMeas`, `GridDBrickworkDepth`, `GridDBrickworkDepthMeas` |
| `Designs/Architectures/Grid/GridDProof` | `Misc/Architectures/Grid/GridDProof` | `GridD.hasWindows_gridD`, `GridD.bound_gridD`, `gridDBrickwork`, `gridDBrickworkMeas` |
| `Designs/Architectures/Grid/GridIso` | `Misc/Architectures/Grid/GridIso` | `Grid.adjP`, `Grid.bdP`, `Grid.bdG`, `Grid.gridAdj_symm`, `Grid.row_edge`, `Grid.col_edge`, `Grid.arith_core`, `Grid.iso_P`, `Grid.gridAdj_iff`, `Grid.card_bdG`, `Grid.iso_G`, `Grid.card_bdG_compl`, `Grid.iso_grid` |
| `Designs/Architectures/Grid/GridMatch` | `Misc/Architectures/Grid/GridMatch` | whole file |
| `Designs/Architectures/Grid/GridProof` | `Misc/Architectures/Grid/GridProof` | whole file |
| `Designs/Architectures/Grid/GridStatement` | `Misc/Architectures/Grid/GridStatement` | whole file |
| `Designs/Architectures/Grid/LightconeProof` | `Misc/Architectures/Grid/LightconeProof` | whole file |
| `Designs/Architectures/Grid/LightconeStatement` | `Misc/Architectures/Grid/LightconeStatement` | whole file |
| `Designs/Architectures/Grid/StrongProof` | `Misc/Architectures/Grid/StrongProof` | whole file |
| `Designs/Architectures/Grid/StrongStatement` | `Misc/Architectures/Grid/StrongStatement` | whole file |
| `Designs/Architectures/Matchings/MatchingLayer` | `Misc/Architectures/Matchings/MatchingLayer` | `sum_wallCost_matchLayer`, `matchingLayerMean` |
| `Designs/Architectures/Matchings/TheoremVMatch` | `Misc/Architectures/Matchings/TheoremVMatch` | whole file |
| `Designs/K2/StrongDesign/Coins` | `Misc/StrongDesign/Coins` | `Coins.alphaFrom_of_absorbed`, `Coins.wt`, `Coins.extC`, `Coins.wt_nonneg`, `Coins.wt_cons`, `Coins.extC_cons`, `Coins.extC_cons_shift`, `Coins.ex_eq_sum`, `Coins.cyl`, `Coins.mem_cyl`, `Coins.sum_wt_cyl`, `Coins.ex_ge_pow`, `Coins.ex_flat`, `Coins.ex_windows` |
| `Designs/K2/StrongDesign/DepthStatement` | `Misc/StrongDesign/DepthStatement` | `coefEta`, `Theorem3a`, `Corollary3a`, `Corollary3aNumeric`, `bandCount`, `Theorem3b`, `Corollary3b`, `Theorem3b'` |
| `Designs/K2/StrongDesign/MeasurableStatement` | `Misc/StrongDesign/MeasurableStatement` | `StrongDesignTheoremMeas`, `StrongDesignRandomEdgeMeas` |
| `Designs/K2/StrongDesign/ProofMeasurable` | `Misc/StrongDesign/ProofMeasurable` | `strongDesignTheoremMeas`, `strongDesignRandomEdgeMeas` |
| `Designs/K2/StrongDesign/ProofStrong` | `Misc/StrongDesign/ProofStrong` | `strongDesignTheorem` |
| `Designs/K2/StrongDesign/RandomEdge/AnnealedLyap` | `Misc/StrongDesign/RandomEdge/AnnealedLyap` | `annVoter_apply_sum_card` |
| `Designs/K2/StrongDesign/RandomEdge/FillStatement` | `Misc/StrongDesign/RandomEdge/FillStatement` | whole file |
| `Designs/K2/StrongDesign/RandomEdge/Hit` | `Misc/StrongDesign/RandomEdge/Hit` | `annVoter_sum_card`, `annVoter_sum_card_sdiff`, `annVoter_sum_not_subset`, `annVoter_pow_succ_apply_sum`, `sum_card_sdiff_le`, `sum_not_subset_le`, `annVoter_pow_absorbed`, `HitHyp`, `hitHyp_of_fill`, `HitHyp.of_mem`, `HitHyp.le_cut`, `HitHyp.contract`, `HitHyp.contract_iterate`, `HitHyp.abarFrom_le`, `annAdvantage_le_of_cut`, `hit_windows`, `strongDesignRandomEdgeHit` |
| `Designs/K2/StrongDesign/RandomEdge/HitStatement` | `Misc/StrongDesign/RandomEdge/HitStatement` | whole file |
| `Designs/K2/StrongDesign/RandomEdge/Proof` | `Misc/StrongDesign/RandomEdge/Proof` | whole file |
| `Designs/K2/StrongDesign/RandomEdge/ProofStrong` | `Misc/StrongDesign/RandomEdge/ProofStrong` | `sparsestTau_le_randMixedTime`, `isCutBound_gateW`, `randSameTimeCut_eq`, `theoremR_threshold_le`, `sum_offSite_pow_le`, `strongDesignRandomEdge` |
| `Designs/K2/StrongDesign/RandomEdge/Restart` | `Misc/StrongDesign/RandomEdge/Restart` | `annVoter_apply_sum_mono`, `annVoter_pow_apply_sum_mono`, `annVoter_pow_univ_mono`, `notAbs_le_one`, `abarFrom_eq_sum`, `abarFrom_le_notAbs`, `abarFrom_add_le`, `abarFrom_tau_le`, `abarFrom_restart`, `abarFrom_le_exp`, `strongDesignRandomEdgeFill` |
| `Designs/K2/StrongDesign/RandomEdge/Statement` | `Misc/StrongDesign/RandomEdge/Statement` | `kappaA`, `TheoremU`, `LemmaBa`, `TheoremUTau`, `TheoremUSparsestTau` |
| `Designs/K2/StrongDesign/RandomEdge/StrongStatement` | `Misc/StrongDesign/RandomEdge/StrongStatement` | `randMixedTime`, `StrongDesignRandomEdge` |
| `Designs/K2/StrongDesign/RandomEdge/TheoremU` | `Misc/StrongDesign/RandomEdge/TheoremU` | `theoremU`, `lemmaBa`, `theoremUTau_of`, `theoremUSparsestTau` |
| `Designs/K2/StrongDesign/StrongAssembly` | `Misc/StrongDesign/StrongAssembly` | `matchingBound_reverse`, `tau_le_of_alphaAt`, `one_le_of_ge_510`, `sigmaF_nonneg`, `tau_le_3b`, `strongDesignTheorem_of` |
| `Designs/K2/StrongDesign/StrongStatement` | `Misc/StrongDesign/StrongStatement` | `StrongDesignTheorem` |
| `Designs/K2/StrongDesign/Theorem3a` | `Misc/StrongDesign/Theorem3a` | whole file |
| `Designs/K2/StrongDesign/Theorem3b` | `Misc/StrongDesign/Theorem3b` | whole file |
| `Designs/K2/StrongDesign/Theorem3bBands` | `Misc/StrongDesign/Theorem3bBands` | whole file |
| `Designs/K2/StrongDesign/Theorem3bPath` | `Misc/StrongDesign/Theorem3bPath` | whole file |
| `Designs/K2/StrongDesign/Theorem3bRun` | `Misc/StrongDesign/Theorem3bRun` | `Thm3b.runC_append`, `Thm3b.le_runC_snd`, `Thm3b.runC_of_absorbed`, `Thm3b.runC_inv`, `Thm3b.sum_wt_eq_one`, `Thm3b.ex_eq_sum_runC`, `Thm3b.xv`, `Thm3b.csum`, `Thm3b.csum_self`, `Thm3b.csum_add`, `Thm3b.card_step_conflict`, `Thm3b.card_runC` |
| `Designs/K2/StrongDesign/Theorem3bTail` | `Misc/StrongDesign/Theorem3bTail` | whole file |
| `Designs/K2/StrongDesign/TheoremV` | `Misc/StrongDesign/TheoremV` | `VProof.ex_chain`, `theoremV` |
| `Designs/K2/StrongDesign/TheoremVBlock` | `Misc/StrongDesign/TheoremVBlock` | `VProof.ex_psi_le_self`, `VProof.ex_Pc_le_self`, `VProof.ex_Pc_block_rho`, `VProof.ex_FW_le_adm`, `VProof.ex_FW_block`, `VProof.rho_le_one` |
| `Designs/K2/StrongDesign/TheoremVCor` | `Misc/StrongDesign/TheoremVCor` | `randomMatchings_of` |
| `Designs/K2/StrongDesign/TheoremVStatement` | `Misc/StrongDesign/TheoremVStatement` | `TheoremV`, `MatchingLayerMean`, `RandomMatchings` |
| `Designs/K2/StrongDesign/WallBasic` | `Misc/StrongDesign/WallBasic` | `minConf_le_runC` |
| `Designs/K2/StrongDesign/WallProof` | `Misc/StrongDesign/WallProof` | whole file |
| `Designs/K2/StrongDesign/WindowLists` | `Misc/StrongDesign/WindowLists` | `Grid.voterGate_sum`, `Grid.list_prod_row_sum`, `Grid.voterKernel_row_sum`, `Grid.alphaAt_eq_alphaFrom` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/IidK2W` | `Misc/StrongKDesign/RandomEdge/Exp/IidK2W` | `k2_iidLawW` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Bell` | `Misc/StrongKDesign/RandomEdge/Window/Bell` | `win_embedRegion_eq_submatrix`, `win_kron_conj_embedRegion`, `winSub`, `win_forall_not_mem_iff`, `win_regionEpr_eq`, `win_regionCE_latPair_eq`, `win_two_le_card`, `win_regionCE_latPair_self`, `win_regionCE_latPair_aux`, `win_bellU_union`, `win_trace_latPair`, `win_latPair_mul_of_subset`, `win_regionCE_latPair`, `win_regionCE_latPair_gen`, `win_cap_gateCE`, `win_cap_regionCE`, `win_cap_gateMix`, `win_bellCap_gateCE`, `win_bellCap_regionCE`, `win_bellCap_gateMix`, `win_localPair_le`, `win_posSemidef_proj_mul`, `win_re_trace_effect`, `win_coarsen` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Defs` | `Misc/StrongKDesign/RandomEdge/Window/Defs` | `winP`, `winEv_one_apply`, `winEv_winP_apply`, `winAvg_combo`, `GateMix.nonneg`, `GateMix.mul_one'`, `gateMix_winP`, `WinSplits`, `WinSplits.one`, `WinSplits.mul`, `WinSplits.pow`, `WinEq`, `WinEq.refl`, `WinEq.symm`, `WinEq.trans`, `WinEq.mul`, `WinEq.add`, `WinEq.smul`, `WinErr.mono`, `WinEq.winErr`, `WinErr.symm`, `WinErr.trans`, `Coarse`, `BellCap`, `bellCap_succ_iff`, `bellCap_of_ordinary`, `WinStaticAt`, `WinStatic`, `WinTail`, `pushW`, `winAvg_pushW`, `IsProbW.pushW`, `WinSplit.winAvg_eq`, `WinSplit.isProbW`, `winOne`, `winOneC` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/GateMix` | `Misc/StrongKDesign/RandomEdge/Window/GateMix` | `GateMix.ev_haarCE`, `GateMix.Drel_haarCE_le`, `GateMix.winE_mul`, `win_quiet_split`, `win_first_cross`, `win_one_succ`, `win_oneC_succ`, `win_oneCross_split`, `win_P_P`, `win_P_gate`, `win_eq_sum`, `win_P_inner`, `win_inner_P`, `win_P_inner_pow`, `win_inner_P_pow`, `win_oneCross_eq`, `win_seed_eq`, `win_retry` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/MapErr` | `Misc/StrongKDesign/RandomEdge/Window/MapErr` | `MapErr.of_effect`, `WinErr.add`, `WinErr.sum`, `WinErr.smul`, `WinErr.mul_left`, `WinErr.mul_right`, `WinErr.pow`, `win_re_trace_mem`, `win_err_le_one`, `winErr_of_aFwdLe` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Mix` | `Misc/StrongKDesign/RandomEdge/Window/Mix` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Sector` | `Misc/StrongKDesign/RandomEdge/Window/Sector` | `win_seed_coarse'`, `win_tail_pinsker`, `win_qblock`, `win_coherence`, `win_sector_step`, `win_sector` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Static` | `Misc/StrongKDesign/RandomEdge/Window/Static` | whole file |

`StrongDesign.Grid.exists_change` moved from `Designs/Architectures/Grid/GridIso` to `Designs/Architectures/Grid/GridDIso`. `brickworkDepth_k2` is now proved from
`twoDesignBrickwork`. `StrongKDesign.K2wMeasErrLe`, `k2w_wordErrLe_two`, `k2w_sErrLe_two` and `k2w_parErrLe11` are no longer private.

## Older `k`-design route and older random-edge versions (24 Dec 2026)

Moved to `Misc/`; names and namespaces are unchanged. The main line proves strong `k`-designs through `cascadeLift`.
`StrongKDesign.windowsKDesign` replaces `arbWindowsKGapP` for general fixed circuits, and the random-edge theorems with
the suffix `ConstCasc` replace those without it.

| Old module | New module | Declarations |
|---|---|---|
| `Designs/Architectures/Brickwork/BrickworkFree` | `Misc/Architectures/Brickwork/BrickworkFree` | whole file |
| `Designs/Architectures/Brickwork/BrickworkGapStatement` | `Misc/Architectures/Brickwork/BrickworkGapStatement` | whole file |
| `Designs/Architectures/Brickwork/BrickworkProof` | `Misc/Architectures/Brickwork/BrickworkProof` | whole file |
| `Designs/Architectures/Brickwork/BrickworkStatement` | `Misc/Architectures/Brickwork/BrickworkStatement` | whole file |
| `Designs/Architectures/Brickwork/NoOS` | `Misc/Architectures/Brickwork/NoOS` | whole file |
| `Designs/Architectures/Brickwork/Numeric` | `Misc/Architectures/Brickwork/Numeric` | whole file |
| `Designs/Architectures/Expander/BlockMiddle/Assembly` | `Misc/Architectures/Expander/BlockMiddle/Assembly` | whole file |
| `Designs/Architectures/Expander/BlockSweep` | `Misc/Architectures/Expander/BlockSweep` | whole file |
| `Designs/Architectures/Expander/Cells/QSector` | `Misc/Architectures/Expander/Cells/QSector` | whole file |
| `Designs/Architectures/Expander/ExpanderLogProof` | `Misc/Architectures/Expander/ExpanderLogProof` | whole file |
| `Designs/Architectures/Expander/ExpanderLogStatement` | `Misc/Architectures/Expander/ExpanderLogStatement` | whole file |
| `Designs/Architectures/Expander/ExpanderSingleLog` | `Misc/Architectures/Expander/ExpanderSingleLog` | whole file |
| `Designs/Architectures/Expander/ExpanderSingleLogFree` | `Misc/Architectures/Expander/ExpanderSingleLogFree` | whole file |
| `Designs/Architectures/Expander/ExpanderSingleLogStatement` | `Misc/Architectures/Expander/ExpanderSingleLogStatement` | whole file |
| `Designs/Architectures/Expander/Quotient` | `Misc/Architectures/Expander/Quotient` | `card_le_of_expanding`, `quotGraph_compCount` |
| `Designs/Architectures/Expander/TileTree` | `Misc/Architectures/Expander/TileTree` | whole file |
| `Designs/Architectures/Expander/WinStatement` | `Misc/Architectures/Expander/WinStatement` | whole file |
| `Designs/Architectures/RandomEdges/Depth` | `Misc/Architectures/RandomEdges/Depth` | `forward_quarter`, `exists_forward_quarter`, `randomEdgeC_pos`, `randomEdgeExpansionConst`, `randomEdgeExpansion`, `randomEdgeExpansionDegConst`, `randomEdgeExpansionDeg`, `randomEdgeAllToAllConst`, `randomEdgeAllToAll`, `randomEdgeStarConst`, `randomEdgeStar`, `randomEdgeDiamC_pos`, `randomEdgeDiamConst`, `randomEdgeDiam` |
| `Designs/Architectures/RandomEdges/DepthStatement` | `Misc/Architectures/RandomEdges/DepthStatement` | `RandomEdgeExpansion`, `RandomEdgeExpansionDeg`, `RandomEdgeAllToAll`, `RandomEdgeStar`, `RandomEdgeDiam`, `forwardQuarterC`, `randomEdgeC`, `randomEdgeDiamC`, `RandomEdgeExpansionConst`, `RandomEdgeExpansionDegConst`, `RandomEdgeAllToAllConst`, `RandomEdgeStarConst`, `RandomEdgeDiamConst` |
| `Designs/Architectures/RandomEdges/MatchedExpander` | `Misc/Architectures/RandomEdges/MatchedExpander` | `one_le_matchedExpanderC`, `randomEdgeMatchedExpanderExConst`, `randomEdgeMatchedExpanderEx`, `randomEdgeMatchedAllToAllExConst`, `randomEdgeMatchedAllToAllEx` |
| `Designs/Architectures/RandomEdges/MatchedExpanderStatement` | `Misc/Architectures/RandomEdges/MatchedExpanderStatement` | `matchedExpanderC`, `RandomEdgeMatchedExpanderExConst`, `RandomEdgeMatchedAllToAllExConst` |
| `Designs/Architectures/Sweeps/Profile` | `Misc/Architectures/Sweeps/Profile` | `profileSweepK` |
| `Designs/Architectures/Sweeps/ProfileStatement` | `Misc/Architectures/Sweeps/ProfileStatement` | `ProfileSweepK` |
| `Designs/Architectures/Sweeps/SweepRows` | `Misc/Architectures/Sweeps/SweepRows` | `sweepAnyGraphK`, `maxDegLe_of_graphSweep`, `LogB.const_mul_abs`, `sweepExpanderK`, `sweepBrickworkK` |
| `Designs/Architectures/Sweeps/SweepRowsStatement` | `Misc/Architectures/Sweeps/SweepRowsStatement` | whole file |
| `Designs/Architectures/TwoDesign` | `Misc/Architectures/TwoDesign` | `TwoDesign.reE_grid_le`, `twoDesignTypicalAllToAll`, `twoDesignExpanderSweeps`, `twoDesignBrickworkLine`, `twoDesignGridRandomSites` |
| `Designs/Architectures/TwoDesignStatement` | `Misc/Architectures/TwoDesignStatement` | `TwoDesignTypicalAllToAll`, `TwoDesignExpanderSweeps`, `TwoDesignBrickworkLine`, `TwoDesignGridRandomSites` |
| `Designs/Lift/StrongKDesign/ArbGapPinchFree` | `Misc/StrongKDesign/ArbGapPinchFree` | `arbBlocksKGapP`, `arbWindowsKGapP` |
| `Designs/Lift/StrongKDesign/ArbGapPinchStatement` | `Misc/StrongKDesign/ArbGapPinchStatement` | `ArbBlocksKGapP`, `ArbWindowsKGapP` |
| `Designs/Lift/StrongKDesign/ArbProof` | `Misc/StrongKDesign/ArbProof` | `blockCount_succ`, `exists_blocks`, `listSeg`, `ofFn_listSeg`, `ofFn_run_listSeg`, `arb_blocks`, `arbBlocksK_ofOS`, `blocks_count_le_ceil`, `arbWindowsK_ofOS` |
| `Designs/Lift/StrongKDesign/ArbStatement` | `Misc/StrongKDesign/ArbStatement` | `ArbBlocksK`, `ArbWindowsK` |
| `Designs/Lift/StrongKDesign/BlockMiddle/GlueChain` | `Misc/StrongKDesign/BlockMiddle/GlueChain` | `TileTree.tile_subset_block`, `TileTree.tile_subset_block_par`, `TileTree.disjoint_block_of_layer`, `TileTree.t_le`, `TileTree.upTo`, `GlueFamily.cpLe_smul`, `cpLe_ceComp_chain`, `pullMap_eq_comp`, `isCP_pullMap`, `cpLe_pullMap`, `pullMap_smul`, `GlueFamily.pull`, `glueFamily_latFwdCE`, `glueFamily_latConjCE`, `ceComp_comm_of_comm`, `ceComp_comp_of_comm`, `cpLe_ceComp_regionCE`, `cpLe_ceComp_latIndepCE` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Middle` | `Misc/StrongKDesign/BlockMiddle/Middle` | whole file |
| `Designs/Lift/StrongKDesign/BlockMiddle/MixedIndep` | `Misc/StrongKDesign/BlockMiddle/MixedIndep` | `tvLe_regionCE_latIndepCE` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Sectors` | `Misc/StrongKDesign/BlockMiddle/Sectors` | whole file |
| `Designs/Lift/StrongKDesign/BlockMiddle/Tv` | `Misc/StrongKDesign/BlockMiddle/Tv` | `DiffLe.smul`, `DiffLe.neg`, `TvLe.symm`, `sum_re_trace_povm`, `diffLe_of_posSemidef`, `diffLe_sub_of_posSemidef`, `diffLe_of_lower`, `DiffLe.subPovm`, `DiffLe.of_isometry`, `TvContr`, `IsCondExp.tvContr`, `tvContr_id`, `TvContr.comp`, `TvContr.tvLe`, `ceComp_append`, `tvContr_ceComp`, `tvLe_ceComp_hybrid`, `tvLe_of_cpLe`, `abs_re_trace_mul_le_sqrt`, `sum_abs_re_trace_le_sqrt` |
| `Designs/Lift/StrongKDesign/Brickwork/Middle/Cor45` | `Misc/StrongKDesign/Brickwork/Middle/Cor45` | `mem_pathSites_iff_exists`, `regionCE_pathSites_eq_blockTwirl`, `haarCE_eq_blockTwirl_snake`, `Drel_haarCE_le_index`, `snakeEdgeDrel`, `snakeEdgeDrel_nonneg`, `edgeSum`, `edgeSum_eq_sum_range`, `edgeSum_nonneg`, `Drel_blockTwirl_snakeInterval_le`, `Drel_haarCE_le_edgeSum_large`, `Drel_haarCE_le_edgeSum_small`, `brickwork_two_mul_succ`, `brickState`, `brickState_succ`, `posDef_brickState`, `trace_brickState`, `Drel_brickState_eq`, `psweepJS_eq_midPsweep`, `edgeSum_le_midPsweep_mul`, `midPsweep_pos`, `Drel_brickState_le_large`, `Drel_brickState_le_small`, `midTmin_le_two_sq`, `entropyLe_brickwork_ordinary`, `entropyLe_brickwork_small`, `entropyLe_zero_sector` |
| `Designs/Lift/StrongKDesign/Brickwork/Middle/OrdinaryLog` | `Misc/StrongKDesign/Brickwork/Middle/OrdinaryLog` | whole file |
| `Designs/Lift/StrongKDesign/Brickwork/Middle/Reduction` | `Misc/StrongKDesign/Brickwork/Middle/Reduction` | `not_touches_of_gateDisjoint`, `gateCE_chanList_comm`, `chanList_reverse_of_pairwise`, `chanList_flatMap_congr`, `revOrder`, `isBrickOrder_add_mul`, `revOrder_of_lt`, `isBrickOrder_revOrder`, `chanList_brickLayer_reverse`, `chanList_brickwork_reverse`, `entropyLe_append_congr`, `middleBrickwork_of_entropy` |
| `Designs/Lift/StrongKDesign/Brickwork/Middle/Snake` | `Misc/StrongKDesign/Brickwork/Middle/Snake` | `digVal`, `digVal_eq`, `digVal_symm`, `digVal_injective`, `digVal_succ`, `carry_cases`, `snakeDig`, `snakeDig_succ`, `adjF_cons_same`, `adjF_cons_tail`, `adjF_snakeDig`, `snakeDig_injective`, `snakeDigEquiv`, `snake`, `snake_apply`, `gridDAdj_snake`, `snakeEdge`, `gridDAdj_snakeEdge`, `snakeEdge_mem_period`, `snakeEdge_mem_brickwork_sweep`, `period_isGSweep_snake`, `tile_unique`, `pathSites`, `card_pathSites`, `snake_mem_pathSites`, `blockSites`, `card_blockSites`, `snakeEdge_mem_blockSites` |
| `Designs/Lift/StrongKDesign/Cells/Ladder` | `Misc/StrongKDesign/Cells/Ladder` | `interval_win`, `arb_blocks_win`, `arbWindowsK_win` |
| `Designs/Lift/StrongKDesign/Graph/Cells/BadWeight` | `Misc/StrongKDesign/Graph/Cells/BadWeight` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/BlocksToGates` | `Misc/StrongKDesign/Graph/Cells/BlocksToGates` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/CellTwirl` | `Misc/StrongKDesign/Graph/Cells/CellTwirl` | `latIndepCE_latQ_mul_comm`, `latIndepCE_localPairProj_mul_eq`, `latIndepCE_localPairProj_mul_ge`, `latIndepCE_localPairProj_mul_le` |
| `Designs/Lift/StrongKDesign/Graph/Cells/Congestion` | `Misc/StrongKDesign/Graph/Cells/Congestion` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/Defs` | `Misc/StrongKDesign/Graph/Cells/Defs` | `cellStart`, `cellSites`, `cellOf`, `cellStart_succ`, `cellStart_mono`, `cellStart_top`, `cellStart_le`, `card_cellSites_le`, `card_cellSites`, `disjoint_cellSites`, `cellOf_spec`, `cellStart_le_iff`, `lt_cellStart_iff`, `mem_cellSites_iff`, `cellOf_mono`, `cellOf_succ_le`, `cellQ`, `cellQ_apply`, `isProjFamily_cellQ`, `cellGraph`, `instDecidableRelFinHDivNatAdjCellGraph`, `cellGraph_adj`, `cellGraph_degree_le`, `leafCells`, `leafSites`, `mem_leafCells`, `card_leafCells_le`, `card_leafCells`, `mem_leafSites_iff_exists`, `mem_leafSites_iff`, `leafSites_eq_pathSitesV`, `card_leafSites_le`, `vEdge_mem_leafSites`, `card_leaves_mem_le`, `card_leaves_vEdge_le`, `leafBadProj`, `one_sub_leafBadProj_eq`, `posSemidef_leafBadProj`, `one_sub_leafBadProj_posSemidef`, `conjTranspose_leafBadProj`, `leafBadProj_mul_self` |
| `Designs/Lift/StrongKDesign/Graph/Cells/Expansion` | `Misc/StrongKDesign/Graph/Cells/Expansion` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/Gluing` | `Misc/StrongKDesign/Graph/Cells/Gluing` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/GraphWindow` | `Misc/StrongKDesign/Graph/Cells/GraphWindow` | `degLe_of_maxDegLe`, `edgeBoundary_eq_filter`, `edgeExpansion_of_ge`, `isConflict_iff_of_edgeSym_eq`, `touches_iff_of_edgeSym_eq`, `eq_of_edgeSym_eq_of_mem_gEdges`, `GraphWin.isGSweep`, `sum_gEdges_qjs_le_gates`, `graphWin_expanderSweep`, `k2Windows_graphWin` |
| `Designs/Lift/StrongKDesign/Graph/Cells/LeafBound` | `Misc/StrongKDesign/Graph/Cells/LeafBound` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/LeafCE` | `Misc/StrongKDesign/Graph/Cells/LeafCE` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/PairWeightGen` | `Misc/StrongKDesign/Graph/Cells/PairWeightGen` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/Route` | `Misc/StrongKDesign/Graph/Cells/Route` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/TheoremM` | `Misc/StrongKDesign/Graph/Cells/TheoremM` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/Transport` | `Misc/StrongKDesign/Graph/Cells/Transport` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Cells/Witness` | `Misc/StrongKDesign/Graph/Cells/Witness` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Expander/Coloring` | `Misc/StrongKDesign/Graph/Expander/Coloring` | `incEdges`, `card_incEdges_le`, `card_touching_le`, `ProperCol`, `exists_proper_coloring_aux`, `exists_proper_coloring`, `exists_matching_layers` |
| `Designs/Lift/StrongKDesign/Graph/Expander/Sweep` | `Misc/StrongKDesign/Graph/Expander/Sweep` | whole file |
| `Designs/Lift/StrongKDesign/Graph/Expander/WallMatching` | `Misc/StrongKDesign/Graph/Expander/WallMatching` | whole file |
| `Designs/Lift/StrongKDesign/Graph/ExpanderSingleLogConst` | `Misc/StrongKDesign/Graph/ExpanderSingleLogConst` | whole file |
| `Designs/Lift/StrongKDesign/Graph/ExpanderSingleLogStatement` | `Misc/StrongKDesign/Graph/ExpanderSingleLogStatement` | `sleP`, `SleCellCond`, `sleM0Bound`, `sleM0`, `sleM1`, `sleDc`, `sleXb`, `sleKappa`, `sleTinv`, `sleOmega`, `sleK3`, `sleCT2`, `sleA1`, `sleA2`, `sleHc`, `sleMc`, `sleKJ`, `sleKcell`, `sleKblk`, `sleW`, `sleCpath`, `sleCM`, `sleBL`, `sleBn`, `sleSp`, `sleSstar`, `sleEtaM`, `sleEta`, `sleNQ`, `sleNstar`, `SleLarge`, `sleWallH`, `sleNmid`, `sleEtaMid` |
| `Designs/Lift/StrongKDesign/Graph/Rows/Expander` | `Misc/StrongKDesign/Graph/Rows/Expander` | whole file |
| `Designs/Lift/StrongKDesign/Interval` | `Misc/StrongKDesign/Interval` | whole file |
| `Designs/Lift/StrongKDesign/LadderLemmas` | `Misc/StrongKDesign/LadderLemmas` | `seg_eq_iff`, `ofFn_seg_cat`, `kEpsL_mem`, `kEpsL_136` |
| `Designs/Lift/StrongKDesign/LadderStatement` | `Misc/StrongKDesign/LadderStatement` | `kEpsL` |
| `Designs/Lift/StrongKDesign/Middle/ArbOrdinary` | `Misc/StrongKDesign/Middle/ArbOrdinary` | `middleGSweep_of_partsG`, `middleGSweep_of_parts` |
| `Designs/Lift/StrongKDesign/Middle/ArbSectors` | `Misc/StrongKDesign/Middle/ArbSectors` | whole file |
| `Designs/Lift/StrongKDesign/Middle/ArbStatic` | `Misc/StrongKDesign/Middle/ArbStatic` | `_private.StrongKDesign.Middle.ArbStatic.0.StrongKDesign.vEdgeSum_chanList_le`, `_private.StrongKDesign.Middle.ArbStatic.0.StrongKDesign.sum_blocksV_chanList_le`, `winBlk_arb`, `winCoh_arb`, `winBound_small`, `winBound_large` |
| `Designs/Lift/StrongKDesign/Middle/Gluing` | `Misc/StrongKDesign/Middle/Gluing` | `mem_pathSites_iff_symm`, `pathSites_union_pathSites`, `disjoint_pathSites_pathSites`, `pathSites_zero_full`, `regionCE_block_glue_cpLe`, `Drel_haarCE_le_sum_blocks`, `Drel_haarCE_le_sum_blocks_midEll` |
| `Designs/Lift/StrongKDesign/Middle/IndepGlue` | `Misc/StrongKDesign/Middle/IndepGlue` | `Drel_latFwdCE_le_sum_blocks`, `Drel_latConjCE_le_sum_blocks`, `Drel_latIndepCE_le_sum_blocks`, `indepGlue_of_bridges` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52` | `Misc/StrongKDesign/Middle/Lemma52` | `brickState_chanList_eq`, `trajWeight_le_general`, `trajWeight_le`, `qsector_weight_le`, `submatrix_sum_equiv` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52Bridge` | `Misc/StrongKDesign/Middle/Lemma52Bridge` | `pairWeightLe_of_mErrLe`, `qsector_weight_le_regions`, `pairWeightLe_coherence`, `mixedInputs_coherence_etaMid` |
| `Designs/Lift/StrongKDesign/Middle/LocalProj` | `Misc/StrongKDesign/Middle/LocalProj` | `cohLe_of_pairWeightLe`, `cohLe_of_pairWeightLe_sqrt`, `coherence_of_pairWeightLe` |
| `Designs/Lift/StrongKDesign/Middle/MixedDischarge` | `Misc/StrongKDesign/Middle/MixedDischarge` | `qsecLe_of_mErrLe`, `mixedInputs_of_pathGap` |
| `Designs/Lift/StrongKDesign/Middle/OrdinaryRoute` | `Misc/StrongKDesign/Middle/OrdinaryRoute` | whole file |
| `Designs/Lift/StrongKDesign/Middle/PathBlock` | `Misc/StrongKDesign/Middle/PathBlock` | `snakeInterval`, `blockEdge_snakeInterval`, `Drel_snakeBlock_le_Kblk` |
| `Designs/Lift/StrongKDesign/Middle/QSector` | `Misc/StrongKDesign/Middle/QSector` | `IndepTwirlData.casesOn`, `IndepGlue`, `sum_Drel_regionCE_blocks_le`, `Drel_haarCE_le_of_indep`, `Drel_brickState_le_qsector`, `indepTwirlData_of_bridges`, `Drel_brickState_le_qsector_explicit`, `Drel_brickState_le_two_sq_qsector` |
| `Designs/Lift/StrongKDesign/Middle/Recursion` | `Misc/StrongKDesign/Middle/Recursion` | `midStep_large`, `midStep_small`, `midCor45_large`, `midCor45_small`, `le_of_midNq_le`, `le_of_midNord_le` |
| `Designs/Lift/StrongKDesign/Middle/RegionBridge` | `Misc/StrongKDesign/Middle/RegionBridge` | `Drel_brickState_le_qsector_regions` |
| `Designs/Lift/StrongKDesign/Middle/RegionIndep` | `Misc/StrongKDesign/Middle/RegionIndep` | `indepGlue_regions`, `Drel_brickState_le_qsector_glued` |
| `Designs/Lift/StrongKDesign/Middle/SectorInduction` | `Misc/StrongKDesign/Middle/SectorInduction` | `CohLe`, `CohLe.mono`, `cohLe_of_localProj`, `Drel_brickState_le_large_nord`, `secLe_ordinary`, `secLe_step`, `secLe_level`, `entropyLe_mixed`, `MixedInputs.casesOn`, `middleBrickwork_of_inputs`, `middleBrickwork_explicit` |
| `Designs/Lift/StrongKDesign/Middle/SweepBrickwork` | `Misc/StrongKDesign/Middle/SweepBrickwork` | `sum_Drel_gateSweep_le`, `sum_Drel_gateSweep_le_vnEntropy`, `sweepConstJSLog_pow`, `psweepJS`, `psweepJS_eq`, `sum_Drel_brickworkSweep_le_vnEntropy`, `snakeEdge_edgeSym_inj`, `sum_Drel_snakeEdge_le`, `sum_Drel_snakeEdge_brickworkSweep_le_vnEntropy` |
| `Designs/Lift/StrongKDesign/Middle/SweepLog` | `Misc/StrongKDesign/Middle/SweepLog` | whole file |
| `Designs/Lift/StrongKDesign/Middle/SweepMiddle` | `Misc/StrongKDesign/Middle/SweepMiddle` | `hasWindowsL_append_right`, `MiddleWinAt.tiled`, `exists_tiled_blocks`, `EntropyLe.append_right`, `one_le_gsNord`, `middleSweep_large`, `middleSweep_explicit`, `middleSweep`, `gsEta_pos`, `gsEtaMid_pos`, `kTheta_mem`, `sweepDesignK` |
| `Designs/Lift/StrongKDesign/Middle/SweepQSector` | `Misc/StrongKDesign/Middle/SweepQSector` | `qsec_sweep_of_cap`, `qsecLe_sweep` |
| `Designs/Lift/StrongKDesign/MiddleArbFree` | `Misc/StrongKDesign/MiddleArbFree` | whole file |
| `Designs/Lift/StrongKDesign/MiddleArbPinchConst` | `Misc/StrongKDesign/MiddleArbPinchConst` | `lvlM_eq_witM1`, `le_lvlN`, `lvlN_le_arbNqG`, `arbNordR_eq_G`, `NarbP_le_NarbR`, `NarbP_pathGap_le_NarbR`, `etaArbP_eq_etaArb`, `etaArbP_kTheta_pos`, `kEpsL_136_arbP` |
| `Designs/Lift/StrongKDesign/MiddleArbRoute` | `Misc/StrongKDesign/MiddleArbRoute` | `NarbR_eq_G`, `NarbR_le_Narb`, `NarbR_pathGap_le_Narb`, `middleGSweep_explicitR`, `middleGSweep_pathGapR` |
| `Designs/Lift/StrongKDesign/MiddleArbRouteStatement` | `Misc/StrongKDesign/MiddleArbRouteStatement` | `arbNqR`, `NarbR` |
| `Designs/Lift/StrongKDesign/MiddleConst` | `Misc/StrongKDesign/MiddleConst` | `midPsweep_nonneg`, `midA0_nonneg`, `midA0_le_midA`, `two_mul_midA0_le_midA`, `sweepConstJSLog_le_midPsweep`, `le_midNord`, `le_midNq`, `midNord_le_Nmid`, `midNq_le_Nmid` |
| `Designs/Lift/StrongKDesign/MiddleConstStatement` | `Misc/StrongKDesign/MiddleConstStatement` | `midG`, `midPsweep`, `midA0`, `midA`, `midNord`, `midNq`, `Nmid` |
| `Designs/Lift/StrongKDesign/NoOS` | `Misc/StrongKDesign/NoOS` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/Annealed/Const` | `Misc/StrongKDesign/RandomEdge/Annealed/Const` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/Const` | `Misc/StrongKDesign/RandomEdge/Exp/Const` | `reSeed_mem` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/CouponLower` | `Misc/StrongKDesign/RandomEdge/Matched/CouponLower` | `Coupon.sum_outS`, `Coupon.couponLower_all` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/ConstStatement` | `Misc/StrongKDesign/RandomEdge/MatchedLog/ConstStatement` | `matchedDegC` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Degree` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Degree` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Main` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Main` | `randomEdgeMatchedLog`, `randomEdgeMatchedDegAnyConst`, `randomEdgeMatchedDegAny` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Statement` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Statement` | `RandomEdgeMatchedDegAny`, `RandomEdgeMatchedDegAnyConst` |
| `Designs/Lift/StrongKDesign/Rows/Path` | `Misc/StrongKDesign/Rows/Path` | `sameTypeCount_nonneg`, `pathR₂_nonneg`, `k2Windows_path` |
| `Designs/Lift/StrongKDesign/Rows/Statement` | `Misc/StrongKDesign/Rows/Statement` | `pathR₂`, `expanderR₂`, `ExpanderSweep` |
| `Designs/Lift/StrongKDesign/Sandwich/Assembly3` | `Misc/StrongKDesign/Sandwich/Assembly3` | `integral_prod_perm3`, `wordErrLe_sandwich_adj`, `oneSidedSandwich` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourBurn` | `Misc/StrongKDesign/SweepSharp/ColourBurn` | `SweepColour.trace_mul_chanList`, `SweepColour.effClose_chanList`, `SweepColour.proj_mul_eq_zero_of_trace`, `SweepColour.trace_globalPair_chanList`, `SweepColour.harmonic_chanList`, `SweepColour.seed_burn_in` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourLemma` | `Misc/StrongKDesign/SweepSharp/ColourLemma` | `SweepColour.simultaneous_bell` |
| `Designs/Lift/StrongKDesign/SweepSharp/LocalSweep` | `Misc/StrongKDesign/SweepSharp/LocalSweep` | `sum_blocks_Drel_latIndepCE_le`, `sum_edgeDF_le_sum_blocks`, `srcL`, `edgeQJSF_prefix_le`, `Drel_latIndepCE_prefix_le_source`, `sum_srcL_le` |
| `Designs/Lift/StrongKDesign/SweepStatement` | `Misc/StrongKDesign/SweepStatement` | `gsAS`, `gsB`, `gsC0`, `gsMuInv`, `gsZ0`, `gsY`, `gsL`, `gsEtaQ`, `gsNQ`, `gsCpath`, `gsNord`, `gsN`, `gsEta`, `SweepLarge`, `gsNmid`, `gsEtaMid`, `sweepR`, `MiddleSweep`, `MiddleSweepLog`, `SweepDesignK` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepConst` | `Misc/StrongKDesign/Tools/BellDefect/SweepConst` | `gsAS_nonneg`, `gsB_nonneg`, `gsC0_pos`, `forty_le_gsMuInv`, `gsMuInv_pos`, `gsZ0_pos`, `gsY_pos`, `gs_mu`, `gs_coef_le`, `gs_small2`, `amax_lt_gsL`, `gsL_div_le`, `gs_term2`, `gs_term1` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepDecay` | `Misc/StrongKDesign/Tools/BellDefect/SweepDecay` | `swA`, `qsec_decay_of_family_sweep` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepWindow` | `Misc/StrongKDesign/Tools/BellDefect/SweepWindow` | `sum_edgeDE_le_production` |
| `Designs/Lift/StrongKDesign/Tools/SweepProductionJS` | `Misc/StrongKDesign/Tools/SweepProductionJS` | `sweepConstJSLog`, `Drel_sweep_last_le_of_later_of_qjs_le`, `Drel_sweep_last_le_of_later_js`, `Drel_sweep_last_le_of_later_js_log`, `sum_Drel_sweep_le_of_overlap_of_qjs_le`, `sum_Drel_sweep_le_of_overlap_js`, `sum_Drel_sweep_le_of_overlap_js_log`, `sum_Drel_sweep_le_vnEntropy_of_overlap_js`, `sum_Drel_sweep_le_vnEntropy_of_overlap_js_log` |
| `Designs/Lift/StrongKDesign/Witness/Commutant` | `Misc/StrongKDesign/Witness/Commutant` | `mixedPermOp_sumCongr_mem_indepSpan`, `commute_locOp`, `coe_latFwdRep_eq_locOp_of_subset`, `coe_latConjRep_eq_locOp_of_subset`, `commute_latFwdRep_locOp_sumCongr`, `commute_latConjRep_locOp_sumCongr`, `latPair_mul_locOp_mixedPermOp_of_cross`, `latQ_mul_locOp_mixedPermOp_of_cross`, `latQ_mul_locOp_mixedPermOp_eq_zero_or_commute` |
| `Designs/Lift/StrongKDesign/Witness/K1` | `Misc/StrongKDesign/Witness/K1` | `latQ_isProj`, `regionCE_latQ_of_disjoint`, `latFwdCE_latQ_of_disjoint`, `latConjCE_latQ_of_disjoint`, `latIndepCE_latQ_of_disjoint`, `regionCE_pinch_latQ`, `pinch_latQ_regionCE_of_subset`, `latFwdCE_latQ_mul_mul_specOp`, `latConjCE_latQ_mul_mul_specOp`, `latIndepCE_latQ_mul_mul_specOp`, `latIndepCE_latQ_mul_regionCE_union`, `Drel_witness_le` |
| `Designs/Lift/StrongKDesign/Witness/PosDrel` | `Misc/StrongKDesign/Witness/PosDrel` | whole file |
| `Designs/Lift/StrongKDesign/Witness/Support` | `Misc/StrongKDesign/Witness/Support` | `AgreeOffP.trans`, `AgreeOffP.mono`, `AgreeOnP.trans`, `AgreeOnP.mono`, `AgreeOnP.transfer`, `FixesOn.mono`, `locOp_add`, `locOp_sub`, `locOp_neg`, `locOp_smul`, `specOp_mul_locOp` |
| `Designs/Architectures/AllToAll/RandomLayer/QuenchedK2` | `Misc/Architectures/AllToAll/RandomLayer/QuenchedK2` | the rest of the file |
| `Designs/Architectures/RandomEdges/MatchedExpanderStatement` | `Misc/Architectures/RandomEdges/MatchedExpanderStatement` | the rest of the file |
| `Designs/Lift/StrongKDesign/Graph/Cells/Defs` | `Misc/StrongKDesign/Graph/Cells/Defs` | the rest of the file |
| `Designs/Lift/StrongKDesign/LargeQStatement` | `Misc/StrongKDesign/LargeQStatement` | `thK`, `LargeQSandwich`, `LargeQTheorem`, `LargeQTradeoff` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Statement` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Statement` | `RandomEdgeMatchedLog` |

## `influenceBlocks` through the core criteria (24 Dec 2026)

`InfluenceBlocks` and `StrongDesignTree` have simpler statements with larger constants. The versions with better constants are in
`Misc/Sharpenings/`.

| from | to | declarations |
|---|---|---|
| `Designs/K2/StrongDesign/Core/Voter` | `Misc/Sharpenings/InfluenceBlocks` | `mean_concat_notAbs_le`, `mean_concat_rev`, `mean_concat_rev_notAbs_le` |
| `Designs/K2/StrongDesign/Core/InfluenceDecay` | `Designs/K2/StrongDesign/Core/Proof` | `influence_deficit_concat_le`; `advantage_mixed_le_of_influences` is removed (use `influenceBlocks`) |
| `influenceBlocks` with the old constants | `Misc/Sharpenings/InfluenceBlocks`, `Misc/Sharpenings/InfluenceBlocksStatement` | `influenceBlocksSharp`, `InfluenceBlocksSharp` |
| `Misc/Architectures/Tree/DesignSharp`, `Misc/Architectures/Tree/DesignSharpStatement` | `Misc/Sharpenings/TreeDesign`, `Misc/Sharpenings/TreeDesignStatement` | whole file |
| `Misc/StrongDesign/RandomEdge/PoissonHit` | `Misc/Sharpenings/PoissonHit` | whole file |

## The library `Trees` (24 Dec 2026)

The detailed results on random edges of the complete `d`-ary tree are now a library of their own, `Designs/Trees/`. Names and
namespaces are unchanged. `Architectures/Tree/Graph` and `Architectures/Tree/GraphStatement` stay where they are.

| Old module | New module |
|---|---|
| `Architectures.Tree.X` (except `Graph`, `GraphStatement`) | `Trees.X` |
| `StrongDesign.RandomEdge.Local.X` | `Trees.Local.X` |
| `StrongDesign.RandomEdge.QuietBranch` | `Trees.QuietBranch` |
| `StrongDesign.RandomEdge.FirstMoment` | `Trees.FirstMoment`; `coefP_ge_half` is in `StrongDesign.RandomEdge.AnnealedLyap` |

## k-designs from `k − 1` strong 2-designs (24 Dec 2026)

`randomEdgeMatchedLogLog` and `randomEdgeMatchedErrDivN(Const)` are now proved with `cascadeLift`. They hold for `k ≥ 2` and need only the
parallel 2-error of the `T₂` gates (`AFwdLe` in place of `SErrLe`). The constant of `RandomEdgeMatchedErrDivNConst` is
`25 * matchedLogCascC q k` (it was `25 * matchedLogC q k`). `matchedLogLog_middle` and `matchedLogLog_middle_of_engine` have a general target
accuracy `τ` in place of `kTheta 136 θ k`; `log_midTmin_mlDel_le` is `log_midTmin_mlDelAt_le`. The recursion over the number of queries has no
use on the main line any more and is in `Misc/`. `sErrLe_mono` (from `Recursion`) and `mErrLe_mono` (from `LadderLemmas`) are in
`StrongKDesign.Mono`.

| from | to | declarations |
|---|---|---|
| `Designs/Lift/StrongKDesign/Sandwich/` | `Misc/StrongKDesign/Sandwich/` | whole folder |
| `Designs/Architectures/RandomEdges/MatchedExpander` | `Misc/Architectures/RandomEdges/MatchedExpander` | `me_assemble`, `me_maEps1_reps` |
| `Designs/Lift/StrongKDesign/Cells/Ladder` | `Misc/StrongKDesign/Cells/Ladder` | whole file |
| `Designs/Lift/StrongKDesign/Hyp` | `Misc/StrongKDesign/Hyp` | `OneSidedSandwich` |
| `Designs/Lift/StrongKDesign/LadderLemmas` | `Misc/StrongKDesign/LadderLemmas` | whole file |
| `Designs/Lift/StrongKDesign/LadderStatement` | `Misc/StrongKDesign/LadderStatement` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/Annealed/IidInterval` | `Misc/StrongKDesign/RandomEdge/Annealed/IidInterval` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/IntervalW` | `Misc/StrongKDesign/RandomEdge/Exp/IntervalW` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/SandwichW` | `Misc/StrongKDesign/RandomEdge/Exp/SandwichW` | whole file |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/SchedW` | `Misc/StrongKDesign/RandomEdge/Exp/SchedW` | `IidLevelW` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/Convert` | `Misc/StrongKDesign/RandomEdge/Matched/Convert` | `sErrLe_one_iff_aFwdLe_one_iidLawW`, `sErrLe_one_iidLawW_of_aFwdLe`, `sErrLe_two_iidLawW_of_aFwdLe`, `sErrLe_two_iidLawW_of_aFwdLe_at`, `sErrLe_zero_iidLawW` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Arith` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Arith` | `log_mlDel_le`, `mlDel`, `mlDel_le`, `mlDel_pos`, `mlDel_spec`, `mlM_ge_one`, `one_le_log_mlDel`, `three_mlDel` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/ConstStatement` | `Misc/StrongKDesign/RandomEdge/MatchedLog/ConstStatement` | `maK`, `matchedLogC`, `mlAM`, `mlM`, `mlMidC` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Counts` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Counts` | `kTheta_le_self`, `le_log_kTheta`, `log_kTheta_le`, `log_maEps1_le`, `maEps1`, `maEps1_level`, `maEps1_lt_one`, `maEps1_pos`, `maK_ge_one`, `maTL`, `maTL_le`, `ma_log_ladder` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Main` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Main` | `matchedLogC_pos`, `matchedLog_middle`, `randomEdgeMatchedLogConst` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/MiddleAt` | `Misc/StrongKDesign/RandomEdge/MatchedLog/MiddleAt` | `mlAM_eq_mlAMK`, `mlM_eq_mlMK`, `mlMidC_eq_mlMidCK` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SeedLower` | `Misc/StrongKDesign/RandomEdge/MatchedLog/SeedLower` | `mc_amplify` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Statement` | `Misc/StrongKDesign/RandomEdge/MatchedLog/Statement` | `RandomEdgeMatchedLogConst` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/TwoSites` | `Misc/StrongKDesign/RandomEdge/MatchedLog/TwoSites` | `aFwdLe_two` |
| `Designs/Lift/StrongKDesign/Recursion` | `Misc/StrongKDesign/Recursion` | whole file |

## Same-type bound for random edges through Theorem R (24 Dec 2026)

The main line bounds queries of the same type through the connectivity criterion, so the route through the averaged kernel of
`BlockEquilibration` is only used in `Misc/`.

| from | to | declarations |
|---|---|---|
| `Designs/K2/StrongDesign/RandomEdge/Same` | `Misc/StrongDesign/RandomEdge/Same` | `sum_accept_le_of_posSemidef`, `mp_sub_sum`, `choi_posSemidef_of_kernel`, `toGateEquiv`, `gateW`, `avgKernel_gateW`, `cutWeight_gateW`, `sum_schedWeight_schedKernel`, `gateKernel_nonneg`, `schedKernel_nonneg`, `isConflict_singleton`, `sum_offSite`, `sum_untouched_le`, `annAdvantage_same_le` |
| `Designs/K2/StrongDesign/RandomEdge/ProofStrong` | `Misc/StrongDesign/RandomEdge/ProofStrong` | `isCutBound_gateW_of_le`, `theoremR_threshold_le_cut`, `sum_offSite_pow_le_cut` |

## Relative error of the reduced chain for random edges (25 Dec 2026)

Superseded by the circuit-level theorem `StrongDesign.relativeDesignEdges` (`Designs/Architectures/RelativeTwoDesign.lean`). Names,
namespaces and statements are unchanged.

| from | to | declarations |
|---|---|---|
| `Designs/K2/BlockEquilibration/RandomEdge/Statement` | `Misc/BlockEquilibration/RandomEdgeStatement` | `avgKernel`, `kappaR`, `deltaR`, `TheoremR`, `TheoremRDepth` |
| `Designs/K2/BlockEquilibration/RandomEdge/Main` | `Misc/BlockEquilibration/RandomEdge/Main` | whole file |
| `Designs/K2/BlockEquilibration/RandomEdge/Depth` | `Misc/BlockEquilibration/RandomEdge/Depth` | `theoremRDepth` |

## Library of lower bounds (24 Dec 2026)

Lower bounds that no upper-bound proof uses are in the new library `LowerBounds` (`Designs/LowerBounds/`). Namespaces are unchanged.

| from | to | declarations |
|---|---|---|
| `Designs/Lift/StrongKDesign/OrderLower/{Haar,Proof,Statement}` | `Designs/LowerBounds/Order/{Haar,Proof,Statement}` | whole files; `OrderRankBound` and `OrderGateLower` now cover random schedules, `finrank_outSpan_le` is replaced by `finrank_setSpan_le` |
| `Designs/Architectures/Sweeps/TreeSlow{Statement,Support,Recursion,Proof}` | `Designs/LowerBounds/TreeSlow/{Statement,Support,Recursion,Proof}` | whole files |

## Groups in `Misc/` (24 Dec 2026)

The design results in `Misc/` have their own folder. Names, namespaces and statements are unchanged. Entries above this section give the
path before this move.

| from | to |
|---|---|
| `Misc/{Architectures,BlockEquilibration,Sharpenings,StrongDesign,StrongKDesign}/<Path>` | `Misc/Designs/{Architectures,BlockEquilibration,Sharpenings,StrongDesign,StrongKDesign}/<Path>` |

## Adaptive tests (24 Dec 2026)

The main line no longer uses the general theory of adaptive tests. A few small lemmas that it does use stay in the core.

| from | to | declarations |
|---|---|---|
| `RqcLean/Channel/{Strategy,StrategyDuality,CoStrategyConj,Link,LinkAvg,PositiveLink,TesterRepresent,TesterRealize,TesterPerturb,EffectFactor}` | `Misc/AdaptiveTests/<same name>` | everything not listed below |
| `RqcLean/Channel/{TesterPerturb,EffectFactor,TesterRealize}` | `RqcLean/Matrix/Factorization` | `exists_eq_conjTranspose_mul_self_of_posSemidef`, `exists_hermitian_penrose_of_isHermitian`, `exists_hermitian_sqrt`, `exists_contraction_mul_eq` |
| `RqcLean/Channel/Link` | `RqcLean/Matrix/KronPi` | `kronPi`, `kronPi_apply`, `kronPi_mul` |
| `RqcLean/Channel/LinkAvg` | `RqcLean/Haar/MatrixIntegral` | `mint_kronecker_one` |

## Unused parts of the core and of the design libraries (25 Dec 2026)

No main-line result uses these declarations. Names, namespaces and statements are unchanged. A file in `Misc/` that holds part of a
main-line file imports it.

| from | to | declarations |
|---|---|---|
| `RqcLean/Graph/{ClusterWalk,ClusterCongestion}` | `Misc/RqcLean/Graph/<same name>` | whole files |
| `RqcLean/Probability/IIDSkipCount` | `Misc/RqcLean/Probability/IIDSkipCount` | whole file |
| `RqcLean/Entropy/PatternCE` | `Misc/RqcLean/Entropy/PatternCE` | whole file |
| `RqcLean/Entropy/{TwoPoint,Transport}` | `Misc/RqcLean/Entropy/<same name>` | everything not listed below |
| `RqcLean/Entropy/{TwoPoint,Transport}` | `RqcLean/Entropy/CornerJS` | `qjs_le_two_mul_add`, `PosDefOn.real_smul`, `drelU_smul_smul` |
| `RqcLean/Entropy/Transport` | `RqcLean/Channel/CondExp` | `IsCondExp.inv_fixed`, `posDef_of_posSemidef_sub_smul_one` |
| `RqcLean/Entropy/BlockCE` | `Misc/RqcLean/Entropy/BlockCE` | `proj_mul_compl_block`, `compl_block_mul_proj`, `mul_add_mul_of_supp`, `compl_mul_add_mul_of_supp`, `IsCondExp.proj_mul_map_block`, `IsCondExp.map_block_mul_proj`, `blockCE`, `blockCE_apply`, `blockCE_add_of_supp`, `blockCE_mul_left_of_supp`, `blockCE_mul_right_of_supp`, `isCondExp_blockCE`, `blockCE_of_fixed`, `pinch_blockCE`, `Drel_compress_le`, `posDef_proj_mul_mul_add`, `IsCondExp.Drel_pad_proj`, `IsCondExp.Drel_block_nonneg`, `IsCondExp.Drel_block_le_log`, `IsCondExp.Drel_sum_of_orthogonal` |
| `RqcLean/Entropy/FamilyPinch` | `Misc/RqcLean/Entropy/FamilyPinch` | `proj_mul_block`, `block_mul_proj`, `IsCondExp.map_projSel`, `patCount`, `sum_patCount_mul`, `exists_powersetCard_of_bad`, `sum_le_patCount_add_bad`, `IsCondExp.map_patProj`, `IsProjFamily.isHermitian_block`, `IsProjFamily.famPinch_comm`, `IsProjFamily.patProj_mul_famPinch_mul`, `IsProjFamily.mul_famPinch_mul`, `IsProjFamily.Drel_sum_patProj`, `badProj`, `re_trace_badProj_mul`, `IsProjFamily.posSemidef_badProj`, `IsProjFamily.re_trace_badProj_mul_nonneg`, `IsProjFamily.re_trace_badProj_mul_le_trace`, `IsProjFamily.Drel_famPinch_le_witness`, `IsProjFamily.re_trace_badProj_mul_le` |
| `Designs/Lift/StrongKDesign/Tools/SweepProduction` | `Misc/Designs/StrongKDesign/Tools/SweepProduction` | `sweepConst`, `sweep_telescope`, `Drel_sweep_last_le_of_later`, `Drel_sweep_last_le`, `sum_Drel_sweep_le_of_overlap`, `sum_Drel_sweep_le_vnEntropy_of_overlap`, `sum_Drel_sweep_le`, `sum_Drel_sweep_le_vnEntropy` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/WeightedCount` | `Misc/Designs/StrongKDesign/Tools/SetChain/WeightedCount` | `edge_cut_self`, `weighted_count` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Engine` | `Misc/Designs/StrongKDesign/Tools/SetChain/Engine` | `setChain_decay` |
| `Designs/Lift/StrongKDesign/RandomEdge/Chan` | `Misc/Designs/StrongKDesign/RandomEdge/Chan` | `Drel_haarCE_annChanW_le_exp`, `parErrLe_iidLawW_of_static`, `weakErrLe_iidLawW_of_static` |
| `Designs/Lift/StrongKDesign/RandomEdge/Assembly` | `Misc/Designs/StrongKDesign/RandomEdge/Assembly` | `Drel_gateCE_nonneg`, `Drel_haarCE_le_count`, `Drel_haarCE_le_gAvgW_of_tree`, `Drel_haarCE_le_gAvgW_of_packing` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52` | `Misc/Designs/StrongKDesign/Middle/Lemma52` | `etaMid_le_eta2`, `coh_weight_le`, `coh_weight_le_traj` |
| `Designs/Lift/StrongKDesign/MiddleConst` | `Misc/Designs/StrongKDesign/MiddleConst` | `blockCoeff_le_midKblk` |
| `Designs/K2/BlockEquilibration/RandomEdge/Labels` | `Misc/Designs/BlockEquilibration/RandomEdge/Labels` | `g_eq_zero_of_h`, `sgn_move`, `parts_move`, `same_of_parts_eq_one`, `parts_mul_cut_le`, `cut_le_one` |
| `Designs/K2/BlockEquilibration/RandomEdge/Algebra` | `Misc/Designs/BlockEquilibration/RandomEdge/Algebra` | `base_const_le`, `bernoulli_step`, `exp_sub_one_le`, `constA_pos`, `two_le_constA` |
| `Designs/Trees/Star/Est` | `Misc/Designs/Trees/Star/Est` | `riseEv`, `wkAt_mono`, `wkAt_of_le`, `wkAt_half_mid`, `wkAt_mid_wide`, `IsDaryTree.riseEv_le`, `IsDaryTree.riseEv_half_le`, `IsDaryTree.riseEv_mid_le`, `IsDaryTree.wkAt_of_not_riseEv` |

## The value of the path gap in place of a symbol (25 Dec 2026)

Main-line constants now contain `((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)` where they had `pathGap q k`. For `q ≥ 2` and `k ≥ 2` the two are
equal (`pathGap_eq`). The hypothesis `PathGapGe q k Δ` of the middle theorems is unchanged. Statements in `Misc/` keep `pathGap q k`.

| from | to | declarations |
|---|---|---|
| `Designs/Lift/StrongKDesign/Middle/PathGap` | `Misc/Designs/StrongKDesign/Middle/PathGap` | `pathGap` |
| `Designs/Lift/StrongKDesign/Middle/PathGapSanity` | `Misc/Designs/StrongKDesign/Middle/PathGapSanity` | `pathGapGe_zero`, `isClosed_setOf_pathGapGe`, `bddAbove_setOf_pathGapGe`, `nonempty_setOf_pathGapGe`, `pathGapGe_pathGap`, `pathGap_nonneg`, `pathGap_le_one`, `le_pathGap`, `pathGapGe_iff_le_pathGap`, `pathGap_zero_right` |
| `Designs/Lift/StrongKDesign/Middle/PathGapValue` | `Misc/Designs/StrongKDesign/Middle/PathGapValue` | `pathGap_eq_pathGap`, `pathGap_eq` |
| `Designs/Lift/StrongKDesign/Middle/{PathGapPos, PathGapPos/*}` | `Misc/Designs/StrongKDesign/Middle/<same name>` | everything not listed below |
| `Designs/Lift/StrongKDesign/Middle/PathGapPos/Defs` | `Designs/Lift/StrongKDesign/Middle/LawCERegion` | `edgeConf`, `gateLocal_edgeConf` |
| `Designs/Lift/StrongKDesign/Middle/PathGapPos/Overlap` | `Designs/Lift/StrongKDesign/Middle/PathFactor` | `exists_regionRep_eq_of_subset` |
| `RqcLean/Entropy/ProjectionGap` | `Misc/RqcLean/Entropy/ProjectionGap` | whole file |

- Changed constants: `matchedLogCascC`, `randomEdgeCascC`, `randomEdgeDiamCascC`, `forwardQuarterCascC` and those defined from them; the
  counts in `MiddleGSweepGapP` and `WindowsKDesign`.
- `middleGSweep_pathGapP` has the hypothesis `2 ≤ q` in place of `0 < pathGap q k`.
- `MiddleGSweepGapP` assumes `2 ≤ k` in place of `1 ≤ k`.
- `hsN_chanList_le`, `annK_singlesP_le`, `hsN_annChanW_le`, `relIidDesignLe_of_scales` and `relIidDesignLe_of_classes` no longer have the
  hypothesis `1 ≤ k`; their weight for small blocks is `18/100` in place of `min (pathGap q k) (18/100)`.
- New: `pathGapAt_value`, `pathGapGe_value_pos`, `one_fifth_le_pathGapGe_value`.

## One error for strong 2-designs (25 Dec 2026)

Statement files changed, with the owner's approval. The strong 2-design theorems outside `Designs/K2` now conclude `SErrLe μ 2 ε`, where `μ` is the law of the circuit. Before, they bounded the advantage of every two-query experiment by `ε`. The two forms are equivalent (`Designs/Lift/StrongKDesign/RandomSchedule/TwoQuery.lean`, `Designs/Architectures/Matchings/Complete/TwoQuery.lean`). Theorem names, hypotheses and constants are unchanged.

| statement | law `μ` |
|---|---|
| `TwoDesignRandomEdges`, `TwoDesignStar`, `TwoDesignPath`, `TwoDesignGridRandom`, `TwoDesignDiam` | `iidLawW n q (reW G) T` |
| `TwoDesignAllToAll` | `iidLawW n q (unifW n) T` |
| `StrongDesignTree`, `StrongDesignTreeModerate` | `iidLawW n q (treeW root par) T` |
| `TwoDesignBrickworkWindows`, `TwoDesignBrickwork`, `TwoDesignDiamSweeps`, `DiameterDesign`, `RepeatedSweepDesign`, `TwoDesignChosen` | `lawAvg S` |
| `TwoDesignTypical` (the event inside the probability; was `IsStrongTwoDesign q (List.ofFn S) ε`) | `lawAvg S` |
| `TwoDesignHypercube` | `randLaw q (RandomSchedule.concat Bs)` |
| `TwoDesignMatchings` | `matchLaw n q R` |
| `TwoDesignGridRandomSites` (`Misc`) | `iidLawW (L ^ D) q (reW G) T` |

`TwoDesignWeak`, `TwoDesignWeakTree` (queries in the same direction) and `TreeDesignLower` (queries in opposite directions) still bound advantages.

The conjunct `MErrLe S ε'` is gone from `K2Windows`, `K2Tiled` and `brickworkDepth_k2`: it follows from the strong 2-error (`mErrLe_of_sErrLe_two`). So `ProfileK2`, `DiameterSweeps`, `PathPowerK2`, `MatchingProfileK2`, `k2Windows_path`, `k2Windows_expander` and `k2Windows_graphWin` conclude the strong 2-error only. `TwoDesignChosen` no longer takes the instance `[NeZero q]`, which follows from `2 ≤ q`.

| from | to | declarations |
|---|---|---|
| `Designs/Architectures/Sweeps/{ChosenStatement,ChosenProof}` | `Misc/Designs/Architectures/Sweeps/ChosenSchedule` | `ChosenSchedule`, `chosenSchedule` (use `twoDesignChosen`) |
| `Designs/Architectures/Sweeps/DiamUnified` | `Misc/Designs/Architectures/Sweeps/ChosenSchedule` | `sErrLe_and_mErrLe` (use `sErrLe_lawAvg_two_iff`) |
| `Designs/Architectures/TwoDesignStatement` | `Designs/Architectures/Matchings/Complete/TwoQuery` | `StrongDesign.matchingBlock` |
| `Designs/LowerBounds/TreeSlow/Proof` | `Designs/Lift/StrongKDesign/RandomSchedule/TwoQuery` | `StrongDesign.TreeSlow.advantage_le_of_sErrLe`, now `StrongKDesign.advantage_le_of_sErrLe` (any ancilla) |

## One definition of relative error (25 Dec 2026)

The theorems on relative error outside `Designs/K2` are stated with the definitions of
`Designs/Lift/StrongKDesign/RelErrorStatement.lean`: `WeakRelLe μ k ε` for a design, `SecRelUpper μ p p' C` for the upper half in one
sector. Theorem names are unchanged. The earlier definitions are equivalent to these (`StrongKDesign/RelDesign/ErrorForms.lean` and the two
`Misc` files below).

| from | to | declarations |
|---|---|---|
| `Designs/Lift/StrongKDesign/RelDesignStatement` | `Designs/Lift/StrongKDesign/RelDesign/ChoiForms` | `RelDesignLe` |
| `Designs/Lift/StrongKDesign/RelDesignRandomStatement` | `Designs/Lift/StrongKDesign/RelDesign/ChoiForms` | `iidChoi`, `RelIidDesignLe` |
| `Designs/Lift/StrongKDesign/IntervalProj/Statement` | `Misc/Designs/StrongKDesign/IntervalProj/Statement` | `IntervalProj.WeakRelLe` |
| `Designs/Architectures/RelativeTwoDesignStatement` | `Misc/Designs/Architectures/RelativeWindowsStatement` | `RandomSchedule.IsRelativeTwoDesign` |
| `Designs/LowerBounds/RelativeMixed/Statement` | `Designs/LowerBounds/RelativeMixed/Proof` | `MixedIdx`, `mixedChoi` |
| `Designs/LowerBounds/RelativeOrder/Statement` | `Misc/Designs/LowerBounds/RelErrorForms` | `IidChoiLe` |
| `Designs/LowerBounds/RelativeMixed/Statement` | `Misc/Designs/LowerBounds/RelErrorForms` | `MixedRelLe` |

| statement | earlier form | now |
|---|---|---|
| `RelKDesign` | `RelDesignLe q t S ε` for all `t ≤ k` | `WeakRelLe (lawAvg S) k ε` |
| `RelRandomEdge` | `RelIidDesignLe q t w T ε` for all `t ≤ k` | `WeakRelLe (iidLawW n q w T) k ε` |
| `RelRandomEdgeMatched` | `RelIidDesignLe` at order 2 implies it for all `t ≤ k` | `WeakRelLe` at order 2 implies `WeakRelLe` at order `k` |
| `RelRandomEdgeMatchedAdd` | conclusion `RelIidDesignLe` for all `t ≤ k` | conclusion `WeakRelLe` at order `k` |
| `IntervalProj.WeakRelSweep` | `IntervalProj.WeakRelLe q k S ε` (order `k` only) | `WeakRelLe (lawAvg S) k ε` (all orders up to `k`) |
| `RelativeDesign{Blocks,Edges,Tree,AllToAll,Thinned}` | `X.IsRelativeTwoDesign q ε` | `WeakRelLe (randLaw q X) 2 ε` |
| `RelIidCutBound`, `RelIidCutGeom`, `RelIidOrderLower`, `RelRandomEdgeOrderLower` | `IidChoiLe q k w T C` | `SecRelUpper (iidLawW n q w T) k 0 C` |
| `RelIidDesignOrderLower` | `RelIidDesignLe q k w T ε` | `WeakRelLe (iidLawW n q w T) k ε` |
| `Mixed{Cut,Fixed,Random,Iid}Bound` | `MixedRelLe μ C` | `SecRelUpper μ 1 1 C` |

New: `RelativeDesignFixedSchedule` (`Architectures/RelativeTwoDesignStatement`), the statement of `BlockEquilibration.DesignCorollary` for
the common circuit and error. `BlockEquilibration.designCorollary` is unchanged; `README.md` and `HeadlineAudit.lean` cite the new one.

## Strong relative error: one definition (25 Dec 2026)

`StrongKDesign.secChoi` and `StrongKDesign.StrongRelLe` were declared twice, in `Designs/Lift/StrongKDesign/RelErrorStatement.lean` (`StrongRelLe`
takes the expectation functional `μ : Avg n q`) and in `StrongRelStatement.lean` (it took a complex expectation). The first version stays.
Theorem names are unchanged. The complex averages are tools of the proofs, connected to the laws through their Choi matrices
(`strongRelLe_iff_of_secChoi` in `StrongRelAdaptive.lean`).

| statement | earlier form | now |
|---|---|---|
| `MatchingRelDesign`, `MatchingRelOrder` | `StrongRelLe (matchAvgC n q T) k ε` | `StrongRelLe (matchLaw n q T) k ε` |
| `BrickworkRelDesign`, `BrickworkRelOrder` | `StrongRelLe (circuitAvgC q (chainBrickwork n s T)) k ε` | `StrongRelLe (lawAvg (chainBrickwork n s T).get) k ε` |
| `StrongRelDepthLower`, `StrongRelDepthHalf` (`Misc`) | `StrongRelLe (scheduleAvgC q X) k ε` | `StrongRelLe (randLaw q X) k ε` |

| from | to | declarations |
|---|---|---|
| `Designs/Lift/StrongKDesign/StrongRelStatement` | `Designs/Lift/StrongKDesign/StrongRelAdaptive` | `circuitAvgC`, `haarAvgC` |
| `Designs/Lift/StrongKDesign/Matching/RelStatement` | `Designs/Architectures/Matchings/Complete/MatchingRelDesign` | `matchAvgC` |
| `Misc/Designs/StrongKDesign/StrongRelLowerStatement` | `Misc/Designs/StrongKDesign/StrongRelTest` | `scheduleAvgC` |
| `Designs/LowerBounds/RelativeDepth/Proof` | `Misc/Designs/LowerBounds/RelErrorForms` | `mixedRelLe_of_strongRelLe` (now for `μ : Avg n q`), `secChoi_circuitAvgC_one_one`, `secChoi_matchAvgC_one_one` |

## Operational definitions in the design theorems (25 Dec 2026)

The design theorems outside `Designs/K2` are stated with the definitions of `Designs/K2/ApproxDesign/`, applied to the law of the random
unitary. Theorem names are unchanged. The earlier forms are equivalent (`Designs/Lift/StrongKDesign/Operational/`), except that
`IsWeakDesign` allows adaptive queries to `U` and only implies `WeakErrLe`.

| earlier form | now |
|---|---|
| `SErrLe μ k ε` | `IsStrongDesign ν k ε` |
| `WeakRelLe μ k ε` | `IsRelativeDesign ν k ε` |
| `StrongRelLe μ k ε` | `IsStrongRelativeDesign ν k ε` |
| `WeakErrLe μ k ε` | `IsWeakDesign ν k ε` |
| `μ = lawAvg S` | `ν = circuitLaw q S` |
| `μ = iidLawW n q w T` | `ν = randomEdgeLaw q w T` |
| `μ = iidLaw n q T` | `ν = randomEdgeLaw q (unifW n) T` |
| `μ = matchLaw n q T` | `ν = scheduleLaw q (matchingSchedule n T)` |
| `μ = randLaw q X` | `ν = scheduleLaw q X` |

| statement | change |
|---|---|
| `TwoDesign*`, `StrongDesignTree`, `StrongDesignTreeModerate`, `K2Windows`, `K2Tiled`, `WindowsKDesign`, `SweepSharpDesign`, `SweepSharpDesignPoly`, `PeriodicDesign`, `PeriodicProfileDesign`, `DiameterDesign`, `RepeatedSweepDesign`, `Row*`, `Chosen.ChosenDesign`, `Chosen.ChosenRow*`, `MatchingDesign`, `RandomEdge*ConstCasc` without a hypothesis on a 2-design, `NestedCutsDesign`, `TreeSlowSegment`, `TreeSlowDesign`, `RandomEdgeLowerPath` | `SErrLe` → `IsStrongDesign` |
| `RandomEdgeMatched{LogConstCasc, DegAnyConstCasc, ExpanderExConstCasc, AllToAllExConstCasc, ErrDivN, ErrDivNConst, LogLog}` | conclusion `SErrLe` → `IsStrongDesign`; hypothesis `AFwdLe _ 2 _` → `IsStrongDesign _ 2 _` |
| `RelativeDesign*`, `IntervalProj.WeakRelSweep`, `RelKDesign`, `RelRandomEdge`, `RelRandomEdgeMatched`, `RelIidDesignOrderLower` | `WeakRelLe` → `IsRelativeDesign` |
| `RelRandomEdgeMatchedAdd` | conclusion `WeakRelLe` → `IsRelativeDesign`; hypothesis `ParErrLe _ 2 0 ε` → `IsWeakDesign _ 2 ε` |
| `MatchingRelDesign`, `BrickworkRelDesign`, `MatchingRelOrder`, `BrickworkRelOrder` | `StrongRelLe` → `IsStrongRelativeDesign` |
| `WeakDepthLowerErr`, `WeakDepthLowerQubit`, `WeakDepthNecessary`, `Order{RankBound, GateLower, DepthLower, IidLower, GraphLower, MatchingLower}`, `GateCountLower`, `MatchingDepthLower`, `RandomEdgeLowerComplete`, `RandomEdgeLowerStar` | `WeakErrLe` → `IsWeakDesign` |
| `RandomEdgeLower` | weak half `WeakErrLe` → `IsWeakDesign`, strong half `SErrLe` → `IsStrongDesign` |

The versions with the weaker hypothesis are kept as lemmas in the proof files: `matchedLog_of_aFwdLe`, `matchedDegAny_of_aFwdLe`,
`matchedLog_of_le_inv`, `matchedLogLog_of_aFwdLe`, `matchedExpander_of_aFwdLe`, `matchedAllToAll_of_aFwdLe`,
`weakRelLe_of_parErrLe_two`, `OrderLower.rankBound_of_weakErrLe`, `OrderLower.gateLower_of_weakErrLe`, `gateCount_of_weakErrLe`,
`randomEdgeForwardBounds_of_weakErrLe`, `randomEdgeLowerComplete_of_weakErrLe`, `randomEdgeLowerStar_of_weakErrLe`,
`matchingDepth_of_weakErrLe`, `OrderLower.{depthLower, iidLower, graphLower, matchingLower}_of_weakErrLe`,
`not_weakErrLe_of_isLayered`, `not_weakErrLe_of_isLayered_two`, `depthNecessary_of_weakErrLe`. `randomEdgeMatchedLogLog_of_engine` is now `matchedLogLog_of_engine`.

| from | to | declarations |
|---|---|---|
| `Designs/Lift/StrongKDesign/RandomSchedule/Law` | `Designs/Lift/StrongKDesign/Matching/Statement` | `matchingSchedule` |
| `Designs/Lift/StrongKDesign/StrongRelStatement` | `Misc/Designs/StrongKDesign/StrongRelStatement` | `StrongRelProbLe` |
| `Designs/Lift/StrongKDesign/StrongRelAdaptive` | `Misc/Designs/StrongKDesign/StrongRelAdaptive` | `strongRelProbLe_of_strongRelLe`, `strongRelProbLe_of_circuitAvgC` |
| `Designs/Lift/StrongKDesign/Matching/RelStatement` | `Misc/Designs/StrongKDesign/Matching/RelStatement` | `MatchingRelDesignAdaptive` (use `MatchingRelDesign`) |
| `Designs/Lift/StrongKDesign/Brickwork/RelStatement` | `Misc/Designs/StrongKDesign/Brickwork/RelStatement` | `BrickworkRelDesignAdaptive` (use `BrickworkRelDesign`) |
| `Designs/Lift/StrongKDesign/RelDesignStatement` | `Misc/Designs/StrongKDesign/RelDesignStatement` | `RelKDesignWeak` (use `RelKDesign` and `ApproxDesign.IsRelativeDesign.isWeakDesign`) |
| `Designs/Lift/StrongKDesign/RelDesign/Proof` | `Misc/Designs/StrongKDesign/RelDesign/Proof` | `relKDesignWeak` |
| `Designs/Architectures/Matchings/Complete/MatchingRelDesign` | `Misc/Designs/Architectures/Matchings/Complete/MatchingRelDesign` | `matchAvgC_eq_integral`, `matchingRelDesignAdaptive` |
| `Designs/Architectures/Brickwork/BrickworkRelDesign` | `Misc/Designs/Architectures/Brickwork/BrickworkRelDesign` | `brickworkRelDesignAdaptive` |

## General files of `StrongKDesign` in the core, and folders in `RqcLean/Entropy` (25 Dec 2026)

Whole files that mention no circuit moved from `Designs/Lift/StrongKDesign/` to `RqcLean/`. Theorem names and namespaces are unchanged
(`StrongKDesign` or `Rqc`, as before the move). This reverses part of the earlier move of the same tools out of the core.

| from | to |
|---|---|
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SkewMid` | `RqcLean/Entropy/JensenShannon/Skew` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/FrenkelHell` | `RqcLean/Entropy/JensenShannon/Hellinger` |
| `Designs/Lift/StrongKDesign/SweepSharp/LocalCore` | `RqcLean/Entropy/Factorization/JensenShannon` |
| `Designs/Lift/StrongKDesign/Tools/GapSlices` | `RqcLean/Entropy/Factorization/GapSlices` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/WeightedDiv` | `RqcLean/Entropy/Weighted/Divergence` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/WeightedHell` | `RqcLean/Entropy/Weighted/Hellinger` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/FilterDamage` | `RqcLean/Entropy/Pinching/PatternDamage` |
| `Designs/Lift/StrongKDesign/SweepSharp/ReassembleAbstract` | `RqcLean/Entropy/Pinching/Reassembly` |
| `Designs/Lift/StrongKDesign/Tools/SectorDefect` | `RqcLean/Entropy/Sector/CentralDefect` |
| `Designs/Lift/StrongKDesign/Tools/MixedDefect` | `RqcLean/Entropy/Sector/MixedTwirl` |
| `Designs/Lift/StrongKDesign/Tools/MixedPairing` | `RqcLean/Haar/Mixed/Pairing` |
| `Designs/Lift/StrongKDesign/Tools/SlotTwirl` | `RqcLean/Haar/Mixed/IndependentTwirl` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Mixed11Op` | `RqcLean/Haar/Mixed/Twirl11Operator` |
| `Designs/Lift/StrongKDesign/BlockMiddle/HsSweepDefs` | `RqcLean/Matrix/HSNorm` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/OpTools` | `RqcLean/Matrix/OperatorJensen` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourAtoms` | `RqcLean/Matrix/ProjectionAtoms` |
| `Designs/Lift/StrongKDesign/Tools/CellDep` | `RqcLean/Channel/CellDepolariser` |
| `Designs/Lift/StrongKDesign/BlockMiddle/LocalTvBound` | `RqcLean/Channel/HSToTotalVariation` |
| `Designs/Lift/StrongKDesign/RelDesign/RelSandwich` | `RqcLean/Channel/HSToRelativeError` |
| `Designs/Lift/StrongKDesign/Chosen/Geometry` | `RqcLean/Graph/TreeBlockCover` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Basic` | `RqcLean/Graph/EdgeBoundary` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Resolvent` | `RqcLean/Graph/WalkResolvent` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DetectTools` | part of `RqcLean/Entropy/Weighted/Klein` |

`RqcLean/Entropy/` has a folder per topic, and the twirls over `U^{⊗p} ⊗ Ū^{⊗p'}` are in `RqcLean/Haar/Mixed/`:

| from | to |
|---|---|
| `RqcLean/Entropy/JensenShannon` | `RqcLean/Entropy/JensenShannon/Basic` |
| `RqcLean/Entropy/SDivergence` | `RqcLean/Entropy/JensenShannon/SDivergence` |
| `RqcLean/Entropy/JSMetric` | `RqcLean/Entropy/JensenShannon/Metric` |
| `RqcLean/Entropy/JSBounds` | `RqcLean/Entropy/JensenShannon/Bounds` |
| `RqcLean/Entropy/JSLog` | `RqcLean/Entropy/JensenShannon/LogBound` |
| `RqcLean/Entropy/JSRoute` | `RqcLean/Entropy/JensenShannon/Route` |
| `RqcLean/Entropy/CornerJS` | `RqcLean/Entropy/JensenShannon/Corner` |
| `RqcLean/Entropy/WeightedKlein` | `RqcLean/Entropy/Weighted/Klein` |
| `RqcLean/Entropy/BlockFactor` | `RqcLean/Entropy/Factorization/BlockFactor` |
| `RqcLean/Entropy/GapFactor` | `RqcLean/Entropy/Factorization/GapFactor` |
| `RqcLean/Entropy/AdditiveGluing` | `RqcLean/Entropy/Factorization/AdditiveGluing` |
| `RqcLean/Entropy/QuasiFactor` | `RqcLean/Entropy/Factorization/QuasiFactor` |
| `RqcLean/Entropy/CPContraction` | `RqcLean/Entropy/Factorization/CPContraction` |
| `RqcLean/Entropy/Pinching` | `RqcLean/Entropy/Pinching/Binary` |
| `RqcLean/Entropy/BlockCE` | `RqcLean/Entropy/Pinching/BlockCE` |
| `RqcLean/Entropy/BlockSum` | `RqcLean/Entropy/Pinching/BlockSum` |
| `RqcLean/Entropy/FamilyPinch` | `RqcLean/Entropy/Pinching/Family` |
| `RqcLean/Entropy/PinchCoherence` | `RqcLean/Entropy/Pinching/Coherence` |
| `RqcLean/Entropy/PatternFilter` | `RqcLean/Entropy/Pinching/PatternFilter` |
| `RqcLean/Entropy/PatternOp` | `RqcLean/Entropy/Pinching/PatternOp` |
| `RqcLean/Entropy/SectorDefect` | `RqcLean/Entropy/Sector/PositiveLift` |
| `RqcLean/Haar/MixedCommutant` | `RqcLean/Haar/Mixed/Commutant` |
| `RqcLean/Haar/MixedTwirl11` | `RqcLean/Haar/Mixed/Twirl11` |

| declaration | change |
|---|---|
| `StrongKDesign.IntervalProj.norm_trace_sq_le` | from `StrongKDesign/IntervalProj/ChoiFloor` to `RqcLean/Matrix/HSNorm`, same name |
| `Rqc.msqrt_mul_self` | removed, use `Rqc.msqrt_mul_msqrt_of_posSemidef` (same statement) |
| `Rqc.posDef_map_of_posDef` | removed, use `Rqc.posDef_map_of_unital` (same statement) |
| `Rqc.re_trace_conjTranspose_mul_eq` | removed, use `StrongKDesign.re_trace_conjTranspose_mul_eq_sum`, now stated for rectangular matrices |

## General lemmas split off files of `StrongKDesign` (25 Dec 2026)

The parts of `Designs/Lift/StrongKDesign/` that mention no circuit moved to `RqcLean/`; the rest of each file stays where it was. Full
names are unchanged; names without a namespace below are in `StrongKDesign`, and a prefix `Rqc.` holds for its whole row. The matrix
square root has its own file, and the trace Jensen inequality is in `Entropy/`.

| from | to | declarations |
|---|---|---|
| `RqcLean/Entropy/Weighted/Hellinger` | `RqcLean/Matrix/SquareRoot` | `Rqc.msqrt`, `msqrt_conjTranspose`, `msqrt_eq_eig` |
| `RqcLean/Matrix/OperatorJensen` | `RqcLean/Matrix/SquareRoot` | `Rqc.commute_msqrt`, `msqrt_eq_isHermitian_cfc`, `msqrt_eq_cfc_sqrt`, `msqrt_mul_msqrt_of_posSemidef`, `msqrt_posSemidef` |
| `RqcLean/Matrix/OperatorJensen` | `RqcLean/Entropy/TraceJensen` | `Rqc.commute_mlog`, `conjDiag_eq_sum_eigProj`, `mul_mlog_eq_sum_eigProj`, `re_trace_mul_mlog_map_le` |
| `Designs/Lift/StrongKDesign/SweepSharp/Reassemble` | `RqcLean/Matrix/SquareRoot` | `msqrt_eq_of_sq`, `msqrt_smul_nonneg` |
| `Designs/Lift/StrongKDesign/SweepSharp/Reassemble` | `RqcLean/Matrix/BlockDiagonal` | `blockIncl`, `mul_blockIncl`, `blockDiagonal'_mul_blockIncl`, `blockDiagonal'_eq_sum_incl`, `posSemidef_blockDiag`, `msqrt_blockDiagonal'`, `sigmaRep`, `coe_sigmaRep`, `blockDiagonal'_mul_apply` |
| `Designs/Lift/StrongKDesign/SweepSharp/Reassemble` | `RqcLean/Entropy/Pinching/Reassembly` | `blockPinch_eq_blockDiagonal'` |
| `Designs/Lift/StrongKDesign/SweepSharp/Reassemble` | `RqcLean/Entropy/Weighted/HellingerDrel` | `continuousOn_msqrt_stateSet`, `hell_le_Drel`, `hell_le_Drel_of_posSemidef` |
| `Designs/Lift/StrongKDesign/SweepSharp/Reassemble` | `RqcLean/Channel/EffectDistance` | `abs_effect_le_of_povm` |
| `Designs/Lift/StrongKDesign/SweepSharp/SeedSumFilter` | `RqcLean/Channel/EffectDistance` | `effClose_map`, `sum_abs_povm_le_of_effClose` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Defs` | `RqcLean/Channel/EffectDistance` | `TvLe` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Tv` | `RqcLean/Channel/EffectDistance` | `DiffLe`, `tvLe_iff_diffLe`, `DiffLe.mono`, `DiffLe.add`, `diffLe_zero`, `TvLe.mono`, `TvLe.trans`, `tvLe_self` |
| `Designs/Lift/StrongKDesign/Chosen/MixedBlocks` | `RqcLean/Channel/EffectDistance` | `Chosen.effClose_trans`, `Chosen.effClose_refl`, `Chosen.effClose_symm`, `Chosen.effClose_mono` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Boundary` | `RqcLean/Entropy/Weighted/Bounds` | `Rqc.relEntFn_le_log_add`, `inv_eq_conjDiag`, `commute_inv_of_commute`, `re_trace_mul_drelDens_le`, `re_trace_mul_inv_mul_le`, `re_trace_sandwich_le` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Optimizer` | `RqcLean/Entropy/Weighted/Bounds` | `Rqc.IsCondExp.map_mul_comm`, `Rqc.whell_eq` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/CrossTransfer` | `RqcLean/Entropy/Weighted/Twirl` | the part in namespace `Rqc`: `wdLag_conj_gen` to `whell_groupTwirl_left_le` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/HellDefect` | `RqcLean/Entropy/Weighted/Hellinger` | `Rqc.hellFn_le_relEntFn`, `re_trace_mul_sq_nonneg`, `whell_triangle`, `whell_le_wdiv`, `whell_one_le_drelU` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/CrossEstimate` | `RqcLean/Entropy/Weighted/Hellinger` | `whell_swap` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Commute` | `RqcLean/Haar/Mixed/SymmetrizedSlot` | `symSlot` to `commute_pairSum_of_indepCE` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectConvex` | `RqcLean/Matrix/OperatorJensen` | `posDef_sum_smul_one` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/HsGap` | `RqcLean/Matrix/HSNorm` | `hsN_sum_smul_le` |
| `Designs/Lift/StrongKDesign/Mono` | `RqcLean/Matrix/KronPi` | `kron_one_mul` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleStatic` | `RqcLean/Analysis/Sums` | `sum_comp_le_of_injective` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/CloseRec` | `RqcLean/Analysis/Sums` | `sum_by_parts` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/OneStep` | `RqcLean/Graph/EdgeBoundary` | `SetChain.Qe` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Process` | `RqcLean/Graph/EdgeBoundary` | `SetChain.ind` |

| declaration | change |
|---|---|
| `StrongKDesign.SweepColour.EffClose` | now `StrongKDesign.EffClose` in `RqcLean/Channel/EffectDistance`, same arguments `EffClose ρ σ β` |
| `StrongKDesign.EffClose δ σ σ'` (`RandomEdge/MatchedLog/Filter`) | the same definition as the previous row; written `EffClose σ σ' δ` |

## Files of the `k`-design proof split by topic (25 Dec 2026)

Declarations that belong to another step of the proof than the rest of their file moved to a new or an existing file of
`Designs/Lift/StrongKDesign/`. Full names, statements and proofs are unchanged. All names below are in `StrongKDesign`. The module of
`Designs/Lift/StrongKDesign/X/Y` is `StrongKDesign.X.Y`. The file `BlockMiddle/Defs` no longer exists; the part of it that only
`Misc` uses is `Misc/Designs/StrongKDesign/BlockMiddle/TileTree`.

| from | to | declarations |
|---|---|---|
| `Designs/Lift/StrongKDesign/BlockMiddle/Defs` | `Designs/Lift/StrongKDesign/BlockMiddle/LocalTv` | `LocalApprox`, `IsBlockSweep` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Defs` | `Designs/Lift/StrongKDesign/BlockMiddle/Tv` | `ChanTvLe` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Defs` | `Misc/Designs/StrongKDesign/BlockMiddle/TileTree` | `TileTree`, `TileTree.children`, `TileTree.block`, `TileTree.layerList`, `bmV` |
| `Designs/Lift/StrongKDesign/BlockMiddle/GlueChain` | `Designs/Lift/StrongKDesign/BlockMiddle/Parallel` | `embedRegion_mul_apply_of_disjoint`, `embedRegion_comm_of_disjoint`, `coe_parRepA_comp_regionRep`, `regionCE_comm_of_disjoint` |
| `Designs/Lift/StrongKDesign/BlockMiddle/TreeGap` | `Designs/Lift/StrongKDesign/Middle/ArbBlock` | `hsF_gateCE_le_seg` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Tv` | `Designs/Lift/StrongKDesign/BlockMiddle/GlueChain` | `ceComp`, `ceComp_nil`, `ceComp_cons` |
| `Designs/Lift/StrongKDesign/Graph/Cells/CellTwirl` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `latIndepCE_apply`, `latFwdCE_comm_of_disjoint`, `latConjCE_comm_of_disjoint`, `latIndepCE_comm_of_disjoint`, `latFwdCE_latFwdCE_of_superset`, `latConjCE_latConjCE_of_superset`, `latIndepCE_comp_of_subset`, `latIndepCE_latIndepCE_of_subset` |
| `Designs/Lift/StrongKDesign/IntervalProj/SweepContraction` | `Designs/Lift/StrongKDesign/Brickwork/Rows/Brick` | `IntervalProj.SiteLe`, `IntervalProj.SiteLe.sublist`, `IntervalProj.SiteLe.reverse`, `IntervalProj.SiteLe.touch` |
| `Designs/Lift/StrongKDesign/Matching/Law` | `Designs/Lift/StrongKDesign/Segment` | `lawAvg_comp_cast`, `lawAvg_get_ofFn` |
| `Designs/Lift/StrongKDesign/Middle/ArbBase` | `Designs/Lift/StrongKDesign/Brickwork/Middle/Cor45` | `Drel_haarCE_le_index_n` |
| `Designs/Lift/StrongKDesign/Middle/ArbBase` | `Designs/Lift/StrongKDesign/Criteria/Definitions` | `CohLeR`, `WinBound`, `WinBlk`, `WinCoh` |
| `Designs/Lift/StrongKDesign/Middle/ArbBase` | `Designs/Lift/StrongKDesign/Middle/Reduction` | `vnEntropy_le_chanList`, `Drel_haarCE_eq_vnEntropy_sub`, `Drel_haarCE_chanList_le` |
| `Designs/Lift/StrongKDesign/Middle/ArbBase` | `Designs/Lift/StrongKDesign/Middle/SectorInduction` | `QSecLe.append`, `SecLe.append` |
| `Designs/Lift/StrongKDesign/Middle/ArbGluing` | `Designs/Lift/StrongKDesign/Middle/ArbBase` | `pathSitesV_union_pathSitesV`, `disjoint_pathSitesV_pathSitesV` |
| `Designs/Lift/StrongKDesign/Middle/ArbOrdinary` | `Designs/Lift/StrongKDesign/Brickwork/Middle/Cor45` | `secLe_zero_zero` |
| `Designs/Lift/StrongKDesign/Middle/ArbReverse` | `Designs/Lift/StrongKDesign/Brickwork/Middle/Reduction` | `middleGSweep_of_entropy` |
| `Designs/Lift/StrongKDesign/Middle/ArbRoute` | `Designs/Lift/StrongKDesign/Tools/SweepProductionJS` | `sum_qjs_gateSweep_le_vnEntropy` |
| `Designs/Lift/StrongKDesign/Middle/Gluing` | `Designs/Lift/StrongKDesign/Middle/LawCERegion` | `agreeOff_iff_compl`, `haarCE_eq_regionCE_univ` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52` | `Designs/Lift/StrongKDesign/Criteria/PairConstants` | `eta2`, `weight_const_le_midTmin`, `two_mul_pairs_le`, `coh_const_le` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52` | `Designs/Lift/StrongKDesign/KCopies/Pairs/PairOperators` | `pairSplit`, `parRep_kron_one_submatrix_pairSplit`, `trace_kron_conj_eq`, `posSemidef_one_sub_of_proj`, `trace_eq_one_of_mem_stateSet`, `pairRegionSplit`, `regionEpr`, `card_region`, `card_region_pos`, `conjTranspose_regionEpr`, `regionEpr_mul_self`, `latPair`, `globalPair`, `globalPair_eq`, `latPair_mul_self`, `conjTranspose_latPair`, `posSemidef_latPair`, `posSemidef_one_sub_latPair` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52` | `Designs/Lift/StrongKDesign/Middle/Lemma52Bridge` | `PairDominated`, `BridgePairCompat`, `pairDominated_of_compat` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52Bridge` | `Designs/Lift/StrongKDesign/Middle/Lemma52` | `pairWeightLe_of_parErrLe` |
| `Designs/Lift/StrongKDesign/Middle/MixedDischarge` | `Designs/Lift/StrongKDesign/Middle/Reduction` | `continuousWithinAt_Drel_chanList` |
| `Designs/Lift/StrongKDesign/Middle/MixedLemmas` | `Designs/Lift/StrongKDesign/Middle/RegionBridge` | `RegionMixedBridge`, `regionIndepCE` |
| `Designs/Lift/StrongKDesign/Middle/PathBlockReg` | `Designs/Lift/StrongKDesign/Tools/BellDefect/EdgeSet` | `mapEdge`, `blockEdge` |
| `Designs/Lift/StrongKDesign/Middle/PathFactor` | `Designs/Lift/StrongKDesign/Constants/PathFactor` | `pfKleaf`, `pfCpath`, `pfGamma_le`, `pfKleaf_ge_four` |
| `Designs/Lift/StrongKDesign/Middle/PathFactor` | `Designs/Lift/StrongKDesign/Middle/LawCERegion` | `subLocal`, `embedRegion_subLocal`, `subLocal_mem`, `subLocalU`, `regionRep_subLocalU`, `exists_regionRep_eq_of_subset`, `regionCE_regionCE_of_subset` |
| `Designs/Lift/StrongKDesign/Middle/QSector` | `Designs/Lift/StrongKDesign/Middle/RegionIndep` | `pullMap_mixedCE_regionIndepCE` |
| `Designs/Lift/StrongKDesign/Middle/SweepBrickwork` | `Designs/Lift/StrongKDesign/KCopies/Step1EntropyGrows/GateSequence` | `gateSeq`, `gateSeq_of_lt`, `gateSeq_cons_succ`, `gateSeq_cons_zero`, `isCondExp_gateSeq`, `sweepState_succ_eq`, `sweepState_gateSeq`, `gateSeq_comm`, `touches_of_mem_sweepNonComm`, `card_later_sweepNonComm_le`, `card_earlier_sweepNonComm_le` |
| `Designs/Lift/StrongKDesign/Middle/SweepQSector` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `Drel_latIndepCE_le_index` |
| `Designs/Lift/StrongKDesign/Middle/SweepQSector` | `Designs/Lift/StrongKDesign/KCopies/Step1EntropyGrows/GateSequence` | `sweepState_gateSeq_take`, `winState_eq_chanList` |
| `Designs/Lift/StrongKDesign/Middle/SweepQSector` | `Designs/Lift/StrongKDesign/Middle/SweepMiddle` | `winList` |
| `Designs/Lift/StrongKDesign/RandomEdge/Assembly` | `Designs/Lift/StrongKDesign/RandomEdge/Chan` | `edgeSwap_edgeSwap`, `gateCE_edgeSwap` |
| `Designs/Lift/StrongKDesign/RandomEdge/Cuts` | `Designs/Lift/StrongKDesign/Graphs/MinCuts` | `me_isEdgeConnected`, `me_exists_minCut`, `me_card_bd_compl` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/Base` | `Designs/Lift/StrongKDesign/RandomEdge/Chan` | `annChanW_one`, `trace_avgGateCEw_mul`, `trace_annChanW_mul`, `unitarySupp_iidLawW` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/Base` | `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SmallN` | `aFwdLe_iidLawW_of_secLeW` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/Graph` | `Designs/Lift/StrongKDesign/RandomEdge/Chan` | `sum_gEdges_Drel_eq` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/Links` | `Designs/Lift/StrongKDesign/CutBounds/CutFacts` | `X_of_design`, `cut_facts` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Counts` | `Designs/Lift/StrongKDesign/Constants/PolynomialBounds` | `ma_ceil_le`, `ma_log_n_nonneg`, `ma_log_four`, `ma_log_four_le` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Counts` | `Designs/Lift/StrongKDesign/Graphs/MinCuts` | `IsMinCut.bounds` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Growth` | `Designs/Lift/StrongKDesign/RandomEdge/Window/Bell` | `re_trace_latPair_le_one`, `re_trace_bellK_le_of_latPair` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/HsGap` | `Designs/Lift/StrongKDesign/RandomEdge/Chan` | `annChanW_mul_mul_of_fixed` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SeedLower` | `Designs/Lift/StrongKDesign/RandomEdge/Matched/ConeLower` | `mc_lower` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SingleQSector` | `Designs/Lift/StrongKDesign/Tools/BellDefect/IvBlocks` | `add_card_edgeFinset_le_sq`, `nonempty_of_connOn` |
| `Designs/Lift/StrongKDesign/RelDesign/Proof` | `Designs/Lift/StrongKDesign/RelDesign/Merge` | `pairGapAt_mono`, `pairGapAt_zero`, `pairGapAt_mergeP` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourLemma` | `Designs/Lift/StrongKDesign/KCopies/Step4PairsAreRare/PairMarginal` | `SweepColour.tauPair`, `SweepColour.PairMarg`, `SweepColour.two_le_card_reg`, `SweepColour.re_trace_regionEpr_tauPair_le`, `SweepColour.posSemidef_tauPair` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourSites` | `Designs/Lift/StrongKDesign/KCopies/Pairs/PairOperators` | `SweepColour.pairLift`, `SweepColour.latPair_eq_pairLift`, `SweepColour.globalPair_eq_pairLift`, `SweepColour.pairLift_mul`, `SweepColour.pairLift_one`, `SweepColour.pairLift_add`, `SweepColour.pairLift_sub`, `SweepColour.pairLift_zero`, `SweepColour.pairLift_sum`, `SweepColour.conjTranspose_pairLift`, `SweepColour.pairLift_injective`, `SweepColour.isProj_of_pairLift`, `SweepColour.card_reg_compl`, `SweepColour.trace_regionEpr`, `SweepColour.trace_regionEpr_mul_eprOp`, `SweepColour.regionEpr_univ`, `SweepColour.latPair_univ` |
| `Designs/Lift/StrongKDesign/SweepSharp/Const` | `Designs/Lift/StrongKDesign/Constants/PolynomialBounds` | `PolyBdd`, `polyBdd_const`, `polyBdd_cast`, `PolyBdd.add`, `PolyBdd.mul`, `PolyBdd.of_le`, `one_le_log_two_mul`, `PolyBdd.log_le`, `pfW_le_sq`, `pfW_le_log`, `polyBdd_pfW` |
| `Designs/Lift/StrongKDesign/SweepSharp/LocalSweep` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `Drel_latIndepCE_eq_add` |
| `Designs/Lift/StrongKDesign/SweepSharp/MainWiring` | `Designs/Lift/StrongKDesign/Constants/PolynomialBounds` | `mw_logs` |
| `Designs/Lift/StrongKDesign/SweepSharp/Ordinary` | `Designs/Lift/StrongKDesign/Constants/PolynomialBounds` | `pfW_le_twelve_log` |
| `Designs/Lift/StrongKDesign/SweepSharp/Ordinary` | `Designs/Lift/StrongKDesign/Middle/Reduction` | `Drel_regionCE_mono_sharp` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/BlockGlue` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `Drel_latIndepCE_mono'` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/BlockGlue` | `Designs/Lift/StrongKDesign/KCopies/Step3RegionsToAll/IntervalBlocks` | `Drel_latIndepCE_univ_le_blocks`, `Drel_haarCE_le_blocks` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/CrossEstimate` | `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStepArith` | `crossIdx`, `crossLam`, `crossLam_eq`, `one_le_crossIdx`, `crossIdx_mono`, `crossLam_nonneg`, `log_crossIdx_sq` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/CrossTransfer` | `Designs/Lift/StrongKDesign/RandomEdge/Window/Bell` | `posSemidef_bellK` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Crossing` | `Designs/Lift/StrongKDesign/KCopies/Step4PairsAreRare/OneGate` | `gateCE_latPair_cross`, `gateCE_latPair_cross'`, `smul_sum_sum_add`, `gateCE_latPair_of_subset` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Crossing` | `Designs/Lift/StrongKDesign/RandomEdge/Window/Bell` | `bellU`, `bellK`, `bellW`, `latIndepCE_bellK` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Defect` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `fixesOn_empty`, `latFwdCE_empty`, `latConjCE_empty`, `latIndepCE_empty`, `regionCE_latIndepCE`, `actsOn_gateRep`, `gateCE_latFwdCE_comm`, `gateCE_latConjCE_comm`, `gateCE_latIndepCE_comm` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Defect` | `Designs/Lift/StrongKDesign/RandomEdge/Window/Bell` | `bellU_nonneg`, `posSemidef_bellW` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Defect` | `Designs/Lift/StrongKDesign/Tools/BellDefect/Crossing` | `bellH_gateCE_le` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStep` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `Drel_latIndepCE_nonneg` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStep` | `Designs/Lift/StrongKDesign/RandomEdge/Exp/Graph` | `sum_edge_cross`, `sum_edge_cross'`, `sum_adj_const`, `sum_edge_bound`, `reE_eq_card_edgeFinset` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStep` | `Designs/Lift/StrongKDesign/RandomEdges/Step7SetProcess/OneGate` | `avgGateCEw_eq_sum_smul`, `bellHq_avgGateCEw_le`, `bellHq_annChanW_step`, `bellHq_hstep`, `bellHq_annChanW_empty`, `bellHq_annChanW_nonneg`, `Drel_annChanW_nonneg` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStep` | `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStepArith` | `crossLam_insert` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/GateReduce` | `Designs/Lift/StrongKDesign/KCopies/Pairs/PairOperators` | `regionEpr_apply` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/HellDefect` | `Designs/Lift/StrongKDesign/Tools/BellDefect/Crossing` | `bellG_gateCE_le` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/LocalCompare` | `Designs/Lift/StrongKDesign/Constants/PairDefectBasic` | `lcC_nonneg`, `lcE_nonneg`, `blockCoef_le_lcC` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/LocalCompare` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `Drel_latIndepCE_mono` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/LocalCompare` | `Designs/Lift/StrongKDesign/KCopies/Step3RegionsToAll/IndependentConnected` | `Drel_latIndepCE_le_connOn` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Optimizer` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `posSemidef_smul_latIndepCE_sub'` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Optimizer` | `Designs/Lift/StrongKDesign/RandomEdge/Window/Bell` | `bellU_pos` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SeedBoundary` | `Designs/Lift/StrongKDesign/Constants/PairDefectBasic` | `seedC1`, `seedC2`, `seedC1_nonneg`, `seedC2_nonneg` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleDecay` | `Designs/Lift/StrongKDesign/Constants/PairDefectBasic` | `sdR`, `sdB0`, `sdCS`, `sdB`, `one_le_sdR`, `sdB0_nonneg`, `sdCS_nonneg`, `sdB_nonneg` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleStatic` | `Designs/Lift/StrongKDesign/Constants/PairDefectBasic` | `lem7C`, `bellK0_nonneg`, `lem7C_mono`, `lem7C_nonneg`, `lcE_mono`, `lcF_nonneg` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleStatic` | `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStep` | `sum_bellH_le_bellHq`, `Drel_latIndepCE_le_good` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleStatic` | `Designs/Lift/StrongKDesign/Tools/BellDefect/LocalCompare` | `sum_edgeFinset_edgeDE`, `sum_edgeDF_le_blocks` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepDecay` | `Designs/Lift/StrongKDesign/KCopies/Step1EntropyGrows/GateSequence` | `winState` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepWindow` | `Designs/Lift/StrongKDesign/KCopies/Step7CloseRecursion/EdgeTerms` | `swK`, `swK_nonneg`, `edgeDF_prefix_le` |
| `Designs/Lift/StrongKDesign/Witness/IndepPath` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `latConjCE_latConjCE_of_subset`, `latFwdCE_latFwdCE_of_subset` |
| `Designs/Lift/StrongKDesign/Witness/IndepPath` | `Designs/Lift/StrongKDesign/Middle/RegionIndep` | `Drel_latFwdCE_eq`, `Drel_latConjCE_eq` |
| `Designs/Lift/StrongKDesign/Witness/K1` | `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `posSemidef_smul_latIndepCE_sub` |
| `Designs/Lift/StrongKDesign/Witness/PairWeight` | `Designs/Lift/StrongKDesign/KCopies/Pairs/PairSupport` | `latPair_empty` |
| `Designs/Lift/StrongKDesign/Witness/PairWeight` | `Designs/Lift/StrongKDesign/Mono` | `parErrLe_mono` |
| `Designs/Lift/StrongKDesign/Witness/Support` | `Designs/Lift/StrongKDesign/KCopies/Pairs/PairSupport` | `latQ`, `latQ_eq_locOp`, `actsOn_latQ`, `PairOn`, the instance of decidability of `PairOn`, `PairOn.mono`, `PairOn.of_agreeOnP`, `pairOn_union`, `pairOn_glueP_iff`, `locOp_pairOp_apply`, `latPair_eq_locOp`, `actsOn_latPair`, `latPair_apply_pairOn`, `latPair_mul_of_disjoint` |

## One library `Designs`, and folders in `RqcLean/Matrix` (25 Dec 2026)

The libraries `ApproxDesign`, `BlockEquilibration`, `StrongDesign` (`Designs/K2/`), `StrongKDesign` (`Designs/Lift/`), `Architectures`,
`LowerBounds` and `Trees` are now one library `Designs`, whose module names equal the file paths: the module of
`Designs/Model/ErrorStatement.lean` is `Designs.Model.ErrorStatement`. In the core, `RqcLean/Matrix/` has a subfolder for each topic, and
the files on Pauli operators and on entropy left it. Only files moved: namespaces, names of declarations and statements are the same as
before, and `Misc/` keeps its paths. The names that Lean makes up for instances without a name can change, because they may contain the
name of the library. Paths below are relative to the repository root, without `.lean`; sections above
use the old paths.

To find the old module name of an old path, drop `Designs/K2/`, `Designs/Lift/` or `Designs/`.

| old | new |
|---|---|
| `Designs/Architectures/Brickwork/BrickworkK2` | `Designs/Strong/Additive/SecondMoments/Sweeps/BrickworkErrorForm` |
| `Designs/Architectures/Brickwork/BrickworkRelDesign` | `Designs/Strong/Relative/BrickworkDesign` |
| `Designs/Architectures/Expander/Quotient` | `Designs/Graphs/TileQuotient` |
| `Designs/Architectures/Expander/TileDefs` | `Designs/Graphs/ConnectedTilesDefs` |
| `Designs/Architectures/Expander/Tiles` | `Designs/Graphs/ConnectedTiles` |
| `Designs/Architectures/Grid/GridDBrickworkProof` | `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLower` |
| `Designs/Architectures/Grid/GridDBrickworkStatement` | `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLowerStatement` |
| `Designs/Architectures/Grid/GridDIso` | `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/Isoperimetry` |
| `Designs/Architectures/Grid/GridDLW` | `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/LoomisWhitney` |
| `Designs/Architectures/Grid/GridDProof` | `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/MatchingIsoperimetry` |
| `Designs/Architectures/Hypercube/HypercubeStatement` | `Designs/Strong/Additive/SecondMoments/Sweeps/HypercubeStatement` |
| `Designs/Architectures/Hypercube/HypercubeWall` | `Designs/Strong/Additive/SecondMoments/Sweeps/HypercubeWall` |
| `Designs/Architectures/Matchings/Complete/MatchingDesign` | `Designs/Strong/Additive/HigherMoments/Matchings/Design` |
| `Designs/Architectures/Matchings/Complete/MatchingRelDesign` | `Designs/Strong/Relative/MatchingDesign` |
| `Designs/Architectures/Matchings/Complete/RandomMatchings` | `Designs/Strong/Additive/SecondMoments/Matchings/RandomMatchings` |
| `Designs/Architectures/Matchings/Complete/SeedLaw` | `Designs/Strong/Additive/SecondMoments/Matchings/SeedLaw` |
| `Designs/Architectures/Matchings/Complete/TwoQuery` | `Designs/Strong/Additive/SecondMoments/Matchings/TwoQuery` |
| `Designs/Architectures/Matchings/MatchingLayer` | `Designs/Strong/Additive/SecondMoments/Matchings/MatchingLayer` |
| `Designs/Architectures/RandomEdges/Depth` | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountTools` |
| `Designs/Architectures/RandomEdges/DepthCascProof` | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount` |
| `Designs/Architectures/RandomEdges/DepthCascStatement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountStatement` |
| `Designs/Architectures/RandomEdges/DepthStatement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountDefsStatement` |
| `Designs/Architectures/RandomEdges/MatchedExpander` | `Designs/Strong/Additive/HigherMoments/RandomEdges/ExpanderLower` |
| `Designs/Architectures/RandomEdges/MatchedExpanderCascProof` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Expander` |
| `Designs/Architectures/RandomEdges/MatchedExpanderCascStatement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/ExpanderStatement` |
| `Designs/Architectures/RelativeTwoDesign` | `Designs/Weak/Relative/SecondMoments/Architectures` |
| `Designs/Architectures/RelativeTwoDesignStatement` | `Designs/Weak/Relative/SecondMoments/ArchitecturesStatement` |
| `Designs/Architectures/Sweeps/ChosenBlock` | `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Block` |
| `Designs/Architectures/Sweeps/ChosenDesign` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Design` |
| `Designs/Architectures/Sweeps/ChosenDesignHalf` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Half` |
| `Designs/Architectures/Sweeps/ChosenDesignSweep` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/ColouredSweep` |
| `Designs/Architectures/Sweeps/ChosenProof` | `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Proof` |
| `Designs/Architectures/Sweeps/ChosenRows` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Architectures` |
| `Designs/Architectures/Sweeps/ChosenRowsStatement` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/ArchitecturesStatement` |
| `Designs/Architectures/Sweeps/ChosenStatement` | `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Statement` |
| `Designs/Architectures/Sweeps/ChosenTiles` | `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Tiles` |
| `Designs/Architectures/Sweeps/DiamMass` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamMass` |
| `Designs/Architectures/Sweeps/DiamPath` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamPath` |
| `Designs/Architectures/Sweeps/DiamPathProof` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamPathProof` |
| `Designs/Architectures/Sweeps/DiamPathStatement` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamPathStatement` |
| `Designs/Architectures/Sweeps/DiamPathWeight` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamPathWeight` |
| `Designs/Architectures/Sweeps/DiamProof` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamProof` |
| `Designs/Architectures/Sweeps/DiamRestart` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamRestart` |
| `Designs/Architectures/Sweeps/DiamStatement` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamStatement` |
| `Designs/Architectures/Sweeps/DiamSweep` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamSweep` |
| `Designs/Architectures/Sweeps/DiamUnified` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnified` |
| `Designs/Architectures/Sweeps/DiamUnifiedStatement` | `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnifiedStatement` |
| `Designs/Architectures/Sweeps/Headline` | `Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweep` |
| `Designs/Architectures/Sweeps/HeadlineStatement` | `Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweepStatement` |
| `Designs/Architectures/Sweeps/Profile` | `Designs/Strong/Additive/SecondMoments/Sweeps/Profile` |
| `Designs/Architectures/Sweeps/ProfileStatement` | `Designs/Strong/Additive/SecondMoments/Sweeps/ProfileStatement` |
| `Designs/Architectures/Sweeps/RowsSharp` | `Designs/Strong/Additive/HigherMoments/Sweeps/Architectures` |
| `Designs/Architectures/Sweeps/RowsSharpStatement` | `Designs/Strong/Additive/HigherMoments/Sweeps/ArchitecturesStatement` |
| `Designs/Architectures/Sweeps/SweepRows` | `Designs/Strong/Additive/HigherMoments/Sweeps/BrickworkPeriods` |
| `Designs/Architectures/Tree/Graph` | `Designs/Graphs/CompleteTree` |
| `Designs/Architectures/Tree/GraphStatement` | `Designs/Graphs/CompleteTreeStatement` |
| `Designs/Architectures/TwoDesign` | `Designs/Strong/Additive/SecondMoments/Architectures` |
| `Designs/Architectures/TwoDesignStatement` | `Designs/Strong/Additive/SecondMoments/ArchitecturesStatement` |
| `Designs/K2/ApproxDesign/Basic` | `Designs/ApproxDesign/Basic` |
| `Designs/K2/ApproxDesign/Equivalence` | `Designs/ApproxDesign/Equivalence` |
| `Designs/K2/ApproxDesign/EquivalenceStatement` | `Designs/ApproxDesign/EquivalenceStatement` |
| `Designs/K2/ApproxDesign/LawStatement` | `Designs/ApproxDesign/LawStatement` |
| `Designs/K2/ApproxDesign/MomentOrder` | `Designs/ApproxDesign/MomentOrder` |
| `Designs/K2/ApproxDesign/Parallel` | `Designs/ApproxDesign/Parallel` |
| `Designs/K2/ApproxDesign/ScheduleLawStatement` | `Designs/ApproxDesign/ScheduleLawStatement` |
| `Designs/K2/ApproxDesign/Statement` | `Designs/ApproxDesign/Statement` |
| `Designs/K2/ApproxDesign/StrongMono` | `Designs/ApproxDesign/StrongMono` |
| `Designs/K2/ApproxDesign/VariantStatement` | `Designs/ApproxDesign/VariantStatement` |
| `Designs/K2/BlockEquilibration/ClusterProcess` | `Designs/TwoCopies/ConnectedBlocks/ClusterProcess` |
| `Designs/K2/BlockEquilibration/Domination` | `Designs/TwoCopies/ConnectedBlocks/Domination` |
| `Designs/K2/BlockEquilibration/FK` | `Designs/TwoCopies/ConnectedBlocks/RandomCluster` |
| `Designs/K2/BlockEquilibration/Gate` | `Designs/TwoCopies/ConnectedBlocks/GateOnCharacters` |
| `Designs/K2/BlockEquilibration/Main` | `Designs/TwoCopies/ConnectedBlocks/Equilibration` |
| `Designs/K2/BlockEquilibration/Partition` | `Designs/TwoCopies/ConnectedBlocks/SetPartitions` |
| `Designs/K2/BlockEquilibration/Quantum/Chain` | `Designs/TwoCopies/ConnectedBlocks/MomentChain` |
| `Designs/K2/BlockEquilibration/Quantum/Circuit` | `Designs/TwoCopies/ConnectedBlocks/GateMeasure` |
| `Designs/K2/BlockEquilibration/Quantum/GateMoment` | `Designs/TwoCopies/ConnectedBlocks/GateMoment` |
| `Designs/K2/BlockEquilibration/Quantum/HaarGlobal` | `Designs/TwoCopies/ConnectedBlocks/HaarMoment` |
| `Designs/K2/BlockEquilibration/Quantum/Main` | `Designs/TwoCopies/ConnectedBlocks/CircuitDesign` |
| `Designs/K2/BlockEquilibration/Quantum/Ops` | `Designs/TwoCopies/ConnectedBlocks/TwoCopyOperators` |
| `Designs/K2/BlockEquilibration/Quantum/Statement` | `Designs/TwoCopies/ConnectedBlocks/CircuitDesignStatement` |
| `Designs/K2/BlockEquilibration/Quantum/Twirl` | `Designs/TwoCopies/ConnectedBlocks/TwoCopyTwirl` |
| `Designs/K2/BlockEquilibration/RandomEdge/Algebra` | `Designs/Weak/Relative/SecondMoments/SignChain/Algebra` |
| `Designs/K2/BlockEquilibration/RandomEdge/Defs` | `Designs/Weak/Relative/SecondMoments/SignChain/Defs` |
| `Designs/K2/BlockEquilibration/RandomEdge/GateSplit` | `Designs/Weak/Relative/SecondMoments/SignChain/GateSplit` |
| `Designs/K2/BlockEquilibration/RandomEdge/Labels` | `Designs/Weak/Relative/SecondMoments/SignChain/Labels` |
| `Designs/K2/BlockEquilibration/RandomEdge/Statement` | `Designs/Weak/Relative/SecondMoments/SignChain/Statement` |
| `Designs/K2/BlockEquilibration/Statement` | `Designs/TwoCopies/ConnectedBlocks/EquilibrationStatement` |
| `Designs/K2/BlockEquilibration/Voter` | `Designs/TwoCopies/ConnectedBlocks/VoterGenealogy` |
| `Designs/K2/BlockEquilibrationAudit` | `Designs/TwoCopies/ConnectedBlocksAudit` |
| `Designs/K2/StrongDesign/Basic` | `Designs/Model/TwoQueries/CircuitMeasure` |
| `Designs/K2/StrongDesign/BfsMatch` | `Designs/Graphs/BfsMatch` |
| `Designs/K2/StrongDesign/BfsTree` | `Designs/Graphs/BfsTree` |
| `Designs/K2/StrongDesign/BlockStatement` | `Designs/TwoCopies/ConflictCounts/BlockCriterionStatement` |
| `Designs/K2/StrongDesign/Brickwork/GridDAdj` | `Designs/Graphs/GridDAdj` |
| `Designs/K2/StrongDesign/Brickwork/GridDBrick` | `Designs/Graphs/GridDBrick` |
| `Designs/K2/StrongDesign/Brickwork/GridDStatement` | `Designs/Graphs/GridDStatement` |
| `Designs/K2/StrongDesign/BridgeBE` | `Designs/TwoCopies/VoterReduction/ConnectedBlocksBridge` |
| `Designs/K2/StrongDesign/BridgeBEWindows` | `Designs/TwoCopies/VoterReduction/ConnectedBlocksWindows` |
| `Designs/K2/StrongDesign/CircuitTwirl` | `Designs/Model/TwoQueries/CircuitTwirl` |
| `Designs/K2/StrongDesign/Coins` | `Designs/TwoCopies/VoterReduction/Coins` |
| `Designs/K2/StrongDesign/Core/Basic` | `Designs/TwoCopies/Criteria/ScheduleAverages` |
| `Designs/K2/StrongDesign/Core/BlockProof` | `Designs/TwoCopies/ConflictCounts/BlockCriterionProof` |
| `Designs/K2/StrongDesign/Core/Conflicts` | `Designs/TwoCopies/ConflictCounts/Conflicts` |
| `Designs/K2/StrongDesign/Core/CrossingRate` | `Designs/Weak/Relative/SecondMoments/CrossingRate` |
| `Designs/K2/StrongDesign/Core/CutBoundary` | `Designs/Strong/Additive/SecondMoments/RandomEdges/CutBoundary` |
| `Designs/K2/StrongDesign/Core/Merges` | `Designs/Weak/Relative/SecondMoments/Merges` |
| `Designs/K2/StrongDesign/Core/MixedLower` | `Designs/TwoCopies/Criteria/MixedLower` |
| `Designs/K2/StrongDesign/Core/OperatorInfluence` | `Designs/TwoCopies/Criteria/OperatorInfluence` |
| `Designs/K2/StrongDesign/Core/Proof` | `Designs/TwoCopies/Criteria/CriteriaProof` |
| `Designs/K2/StrongDesign/Core/RandomEdgeHit` | `Designs/Strong/Additive/SecondMoments/RandomEdges/HittingBound` |
| `Designs/K2/StrongDesign/Core/RelativeChain` | `Designs/Weak/Relative/SecondMoments/SignChain/JointBlocks` |
| `Designs/K2/StrongDesign/Core/RelativeChannel` | `Designs/Weak/Relative/SecondMoments/ChannelComparison` |
| `Designs/K2/StrongDesign/Core/RelativeConverse` | `Designs/Weak/Relative/SecondMoments/Converse` |
| `Designs/K2/StrongDesign/Core/SameKernel` | `Designs/TwoCopies/Criteria/SameKernel` |
| `Designs/K2/StrongDesign/Core/SameValue` | `Designs/TwoCopies/Criteria/SameValue` |
| `Designs/K2/StrongDesign/Core/Tail` | `Designs/TwoCopies/ConflictCounts/Tail` |
| `Designs/K2/StrongDesign/Core/Voter` | `Designs/TwoCopies/Criteria/InfluenceDecay` |
| `Designs/K2/StrongDesign/Core/Windows` | `Designs/TwoCopies/ConflictCounts/FixedSchedule` |
| `Designs/K2/StrongDesign/CoreStatement` | `Designs/Model/TwoQueries/CriteriaStatement` |
| `Designs/K2/StrongDesign/DepthStatement` | `Designs/Model/TwoQueries/WindowStatement` |
| `Designs/K2/StrongDesign/ExpanderDefs` | `Designs/Graphs/ExpansionStatement` |
| `Designs/K2/StrongDesign/GateTwirl` | `Designs/Model/TwoQueries/GateTwirl` |
| `Designs/K2/StrongDesign/LightconeProof` | `Designs/TwoCopies/VoterReduction/LightConeProof` |
| `Designs/K2/StrongDesign/LightconeStatement` | `Designs/Model/TwoQueries/LightConeStatement` |
| `Designs/K2/StrongDesign/Lumping` | `Designs/TwoCopies/VoterReduction/SupportChain` |
| `Designs/K2/StrongDesign/Marks` | `Designs/TwoCopies/VoterReduction/VoterCoupling` |
| `Designs/K2/StrongDesign/MeasurableStatement` | `Designs/TwoCopies/MeasurableError/Statement` |
| `Designs/K2/StrongDesign/MixedAlg` | `Designs/TwoCopies/VoterReduction/MixedAlg` |
| `Designs/K2/StrongDesign/MixedBell` | `Designs/TwoCopies/VoterReduction/MixedBell` |
| `Designs/K2/StrongDesign/MixedBound` | `Designs/TwoCopies/VoterReduction/MixedBound` |
| `Designs/K2/StrongDesign/MixedCaseAB` | `Designs/TwoCopies/VoterReduction/MixedCaseAB` |
| `Designs/K2/StrongDesign/MixedCaseCE` | `Designs/TwoCopies/VoterReduction/MixedCaseCE` |
| `Designs/K2/StrongDesign/MixedConj` | `Designs/TwoCopies/VoterReduction/MixedConj` |
| `Designs/K2/StrongDesign/MixedCov` | `Designs/TwoCopies/VoterReduction/MixedCov` |
| `Designs/K2/StrongDesign/MixedExp` | `Designs/TwoCopies/VoterReduction/MixedExp` |
| `Designs/K2/StrongDesign/MixedGeneric` | `Designs/TwoCopies/VoterReduction/MixedGeneric` |
| `Designs/K2/StrongDesign/MixedMain` | `Designs/TwoCopies/VoterReduction/MixedMain` |
| `Designs/K2/StrongDesign/MixedTwirl` | `Designs/TwoCopies/VoterReduction/MixedTwirl` |
| `Designs/K2/StrongDesign/MixedTypes` | `Designs/TwoCopies/VoterReduction/MixedTypes` |
| `Designs/K2/StrongDesign/MixedUnitary` | `Designs/TwoCopies/VoterReduction/MixedUnitary` |
| `Designs/K2/StrongDesign/MixedZero` | `Designs/TwoCopies/VoterReduction/MixedZero` |
| `Designs/K2/StrongDesign/OmegaDegree` | `Designs/TwoCopies/WeightFunction/VolumeFromDegree` |
| `Designs/K2/StrongDesign/Proof` | `Designs/TwoCopies/VoterReduction/ReductionProof` |
| `Designs/K2/StrongDesign/ProofMeasurable` | `Designs/TwoCopies/MeasurableError/Proof` |
| `Designs/K2/StrongDesign/ProofStrong` | `Designs/TwoCopies/WeightFunction/WindowDesigns` |
| `Designs/K2/StrongDesign/RandomEdge/Annealed` | `Designs/TwoCopies/Criteria/RandomEdgeReduction` |
| `Designs/K2/StrongDesign/RandomEdge/AnnealedLyap` | `Designs/TwoCopies/Criteria/RandomEdgeLyapunov` |
| `Designs/K2/StrongDesign/RandomEdge/Hit` | `Designs/TwoCopies/Criteria/HittingRate` |
| `Designs/K2/StrongDesign/RandomEdge/LemmaBb` | `Designs/TwoCopies/WeightFunction/CutGain` |
| `Designs/K2/StrongDesign/RandomEdge/ProofStrong` | `Designs/TwoCopies/WeightFunction/CutConstants` |
| `Designs/K2/StrongDesign/RandomEdge/ProofVol` | `Designs/Strong/Additive/SecondMoments/RandomEdges/Volume` |
| `Designs/K2/StrongDesign/RandomEdge/Restart` | `Designs/TwoCopies/Criteria/RandomEdgePowers` |
| `Designs/K2/StrongDesign/RandomEdge/Same` | `Designs/TwoCopies/Criteria/RandomEdgeSameTypes` |
| `Designs/K2/StrongDesign/RandomEdge/Statement` | `Designs/Model/TwoQueries/RandomEdgeStatement` |
| `Designs/K2/StrongDesign/RandomEdge/StrongStatement` | `Designs/Model/TwoQueries/SameTypeTimeStatement` |
| `Designs/K2/StrongDesign/RandomEdge/TheoremU` | `Designs/TwoCopies/WeightFunction/WeightRandomEdges` |
| `Designs/K2/StrongDesign/RandomEdge/VolStatement` | `Designs/Strong/Additive/SecondMoments/RandomEdges/VolumeStatement` |
| `Designs/K2/StrongDesign/RelativeProof` | `Designs/Weak/Relative/SecondMoments/CriterionProof` |
| `Designs/K2/StrongDesign/RelativeStatement` | `Designs/Weak/Relative/SecondMoments/CriterionStatement` |
| `Designs/K2/StrongDesign/SameTypes` | `Designs/TwoCopies/VoterReduction/SameTypes` |
| `Designs/K2/StrongDesign/Statement` | `Designs/Model/TwoQueries/Statement` |
| `Designs/K2/StrongDesign/StrongAssembly` | `Designs/TwoCopies/ConflictCounts/WindowTools` |
| `Designs/K2/StrongDesign/StrongStatement` | `Designs/Model/TwoQueries/DesignStatement` |
| `Designs/K2/StrongDesign/SuppDefs` | `Designs/TwoCopies/VoterReduction/SupportChainDefs` |
| `Designs/K2/StrongDesign/Theorem3bRun` | `Designs/TwoCopies/ConflictCounts/MatchingConflicts` |
| `Designs/K2/StrongDesign/TheoremV` | `Designs/TwoCopies/WeightFunction/WeightRandomBlocks` |
| `Designs/K2/StrongDesign/TheoremVBlock` | `Designs/TwoCopies/WeightFunction/WeightRandomBlockStep` |
| `Designs/K2/StrongDesign/TheoremVCor` | `Designs/TwoCopies/WeightFunction/WeightRandomBlocksUnit` |
| `Designs/K2/StrongDesign/TheoremVStatement` | `Designs/TwoCopies/WeightFunction/WeightRandomBlocksStatement` |
| `Designs/K2/StrongDesign/TheoremW` | `Designs/TwoCopies/WeightFunction/WeightWindows` |
| `Designs/K2/StrongDesign/TheoremWCharge` | `Designs/TwoCopies/WeightFunction/WeightWindowsCharge` |
| `Designs/K2/StrongDesign/UnifiedLemmaA` | `Designs/TwoCopies/WeightFunction/WeightOneGate` |
| `Designs/K2/StrongDesign/UnifiedStatement` | `Designs/Model/TwoQueries/WeightStatement` |
| `Designs/K2/StrongDesign/Voter` | `Designs/TwoCopies/VoterReduction/VoterBounds` |
| `Designs/K2/StrongDesign/WallBasic` | `Designs/TwoCopies/ConflictCounts/WallCost` |
| `Designs/K2/StrongDesign/WallStatement` | `Designs/TwoCopies/ConflictCounts/WallCostStatement` |
| `Designs/K2/StrongDesign/WindowLists` | `Designs/Model/TwoQueries/WindowLists` |
| `Designs/Lift/StrongKDesign/ArbGapPinchFree` | `Designs/Strong/Additive/HigherMoments/Criteria/Design` |
| `Designs/Lift/StrongKDesign/ArbGapPinchStatement` | `Designs/Strong/Additive/HigherMoments/Criteria/Statement` |
| `Designs/Lift/StrongKDesign/ArbProof` | `Designs/Model/Windows` |
| `Designs/Lift/StrongKDesign/ArbStatement` | `Designs/Model/WindowsStatement` |
| `Designs/Lift/StrongKDesign/BlockMiddle/GlueChain` | `Designs/KCopies/Step3RegionsToAll/GlueFamilies` |
| `Designs/Lift/StrongKDesign/BlockMiddle/HsSweep` | `Designs/KCopies/HilbertSchmidt/Sweep` |
| `Designs/Lift/StrongKDesign/BlockMiddle/LocalTv` | `Designs/KCopies/HilbertSchmidt/BlockSweeps` |
| `Designs/Lift/StrongKDesign/BlockMiddle/MixedIndep` | `Designs/KCopies/Pairs/SectorData` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Parallel` | `Designs/KCopies/Averages/DisjointGates` |
| `Designs/Lift/StrongKDesign/BlockMiddle/TreeGap` | `Designs/KCopies/HilbertSchmidt/WindowGap` |
| `Designs/Lift/StrongKDesign/BlockMiddle/Tv` | `Designs/KCopies/Averages/TotalVariation` |
| `Designs/Lift/StrongKDesign/Brickwork/Middle/Cor45` | `Designs/KCopies/Step2GatesToRegion/BlockAsRegion` |
| `Designs/Lift/StrongKDesign/Brickwork/Middle/Reduction` | `Designs/Strong/Additive/HigherMoments/Criteria/ReversedCircuit` |
| `Designs/Lift/StrongKDesign/Brickwork/Middle/Snake` | `Designs/Graphs/Tiles` |
| `Designs/Lift/StrongKDesign/Brickwork/RelNorm` | `Designs/Strong/Relative/BrickworkNorm` |
| `Designs/Lift/StrongKDesign/Brickwork/RelStatement` | `Designs/Strong/Relative/BrickworkStatement` |
| `Designs/Lift/StrongKDesign/Brickwork/Rows/Brick` | `Designs/Graphs/Brickwork` |
| `Designs/Lift/StrongKDesign/Bridge2` | `Designs/Model/TwoCopies` |
| `Designs/Lift/StrongKDesign/Cascade/Basic` | `Designs/KCopies/TwoHalves/Basic` |
| `Designs/Lift/StrongKDesign/Cascade/Hybrid` | `Designs/KCopies/TwoHalves/Hybrid` |
| `Designs/Lift/StrongKDesign/Cascade/Proof` | `Designs/KCopies/TwoHalves/Proof` |
| `Designs/Lift/StrongKDesign/Cascade/Sectors` | `Designs/KCopies/TwoHalves/ChargeSectors` |
| `Designs/Lift/StrongKDesign/Cascade/Statement` | `Designs/KCopies/TwoHalves/Statement` |
| `Designs/Lift/StrongKDesign/Chosen/GlueBlocks` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/GlueBlocks` |
| `Designs/Lift/StrongKDesign/Chosen/HeadlineStatement` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Statement` |
| `Designs/Lift/StrongKDesign/Chosen/Implement` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Implement` |
| `Designs/Lift/StrongKDesign/Chosen/MixedBlocks` | `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/MixedBlocks` |
| `Designs/Lift/StrongKDesign/Constants/PairDefectBasic` | `Designs/Constants/PairDefectBasic` |
| `Designs/Lift/StrongKDesign/Constants/PathFactor` | `Designs/Constants/PathFactor` |
| `Designs/Lift/StrongKDesign/Constants/PolynomialBounds` | `Designs/Constants/PolynomialBounds` |
| `Designs/Lift/StrongKDesign/Criteria/Definitions` | `Designs/Strong/Additive/HigherMoments/Criteria/Definitions` |
| `Designs/Lift/StrongKDesign/Criteria/PairConstants` | `Designs/Strong/Additive/HigherMoments/Criteria/PairConstants` |
| `Designs/Lift/StrongKDesign/CutBounds/CutFacts` | `Designs/CutBounds/CutFacts` |
| `Designs/Lift/StrongKDesign/Defs` | `Designs/Model/ErrorStatement` |
| `Designs/Lift/StrongKDesign/Graph/Cells/CellTwirl` | `Designs/KCopies/Pairs/IndependentPairs` |
| `Designs/Lift/StrongKDesign/Graph/Cells/GraphWindow` | `Designs/Graphs/GraphWindow` |
| `Designs/Lift/StrongKDesign/Graph/Expander/Coloring` | `Designs/Graphs/EdgeColouring` |
| `Designs/Lift/StrongKDesign/Graph/ExpanderSingleLogStatement` | `Designs/Model/GraphWindowStatement` |
| `Designs/Lift/StrongKDesign/Graphs/MinCuts` | `Designs/Graphs/MinCuts` |
| `Designs/Lift/StrongKDesign/Hyp` | `Designs/Model/MiddleStatement` |
| `Designs/Lift/StrongKDesign/IntervalProj/ChoiFloor` | `Designs/Weak/Relative/HigherMoments/Sweeps/RelativeBound` |
| `Designs/Lift/StrongKDesign/IntervalProj/DblBound` | `Designs/Weak/Relative/HigherMoments/Sweeps/NormBound` |
| `Designs/Lift/StrongKDesign/IntervalProj/DoubledWeight` | `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/TwoCopies` |
| `Designs/Lift/StrongKDesign/IntervalProj/Doubling` | `Designs/Weak/Relative/HigherMoments/Sweeps/ChoiState` |
| `Designs/Lift/StrongKDesign/IntervalProj/FourthMoment` | `Designs/Weak/Relative/HigherMoments/Sweeps/FourthMoment` |
| `Designs/Lift/StrongKDesign/IntervalProj/LightCone` | `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/LightCone` |
| `Designs/Lift/StrongKDesign/IntervalProj/Matching` | `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Matchings` |
| `Designs/Lift/StrongKDesign/IntervalProj/Numerics` | `Designs/Weak/Relative/HigherMoments/Sweeps/Numerics` |
| `Designs/Lift/StrongKDesign/IntervalProj/Operator` | `Designs/Weak/Relative/HigherMoments/Sweeps/Projections` |
| `Designs/Lift/StrongKDesign/IntervalProj/Proof` | `Designs/Weak/Relative/HigherMoments/Sweeps/Proof` |
| `Designs/Lift/StrongKDesign/IntervalProj/RegionBounds` | `Designs/Weak/Relative/HigherMoments/Sweeps/RegionBounds` |
| `Designs/Lift/StrongKDesign/IntervalProj/Smoothing` | `Designs/Weak/Relative/HigherMoments/Sweeps/Smoothing` |
| `Designs/Lift/StrongKDesign/IntervalProj/Statement` | `Designs/Weak/Relative/HigherMoments/Sweeps/Statement` |
| `Designs/Lift/StrongKDesign/IntervalProj/SweepContraction` | `Designs/Weak/Relative/HigherMoments/Sweeps/SweepContraction` |
| `Designs/Lift/StrongKDesign/IntervalProj/SweepSmoothing` | `Designs/Weak/Relative/HigherMoments/Sweeps/SweepSmoothing` |
| `Designs/Lift/StrongKDesign/IntervalProj/Weight` | `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Definition` |
| `Designs/Lift/StrongKDesign/IntervalProj/WeightPow` | `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Powers` |
| `Designs/Lift/StrongKDesign/KCopies/Averages/IndependentRules` | `Designs/KCopies/Averages/IndependentRules` |
| `Designs/Lift/StrongKDesign/KCopies/Pairs/PairOperators` | `Designs/KCopies/Pairs/PairOperators` |
| `Designs/Lift/StrongKDesign/KCopies/Pairs/PairSupport` | `Designs/KCopies/Pairs/PairSupport` |
| `Designs/Lift/StrongKDesign/KCopies/Step1EntropyGrows/GateSequence` | `Designs/KCopies/Step1EntropyGrows/GateSequence` |
| `Designs/Lift/StrongKDesign/KCopies/Step3RegionsToAll/IndependentConnected` | `Designs/KCopies/Step3RegionsToAll/IndependentConnected` |
| `Designs/Lift/StrongKDesign/KCopies/Step3RegionsToAll/IntervalBlocks` | `Designs/KCopies/Step3RegionsToAll/IntervalBlocks` |
| `Designs/Lift/StrongKDesign/KCopies/Step4PairsAreRare/OneGate` | `Designs/KCopies/Step4PairsAreRare/OneGate` |
| `Designs/Lift/StrongKDesign/KCopies/Step4PairsAreRare/PairMarginal` | `Designs/KCopies/Step4PairsAreRare/PairMarginal` |
| `Designs/Lift/StrongKDesign/KCopies/Step7CloseRecursion/EdgeTerms` | `Designs/KCopies/Step7CloseRecursion/EdgeTerms` |
| `Designs/Lift/StrongKDesign/LargeQAdaptive` | `Designs/Model/ChoiAdaptive` |
| `Designs/Lift/StrongKDesign/LargeQStatement` | `Designs/Model/ChoiStatement` |
| `Designs/Lift/StrongKDesign/LayeredSweep` | `Designs/Model/LayeredSweep` |
| `Designs/Lift/StrongKDesign/LayeredSweepStatement` | `Designs/Model/LayeredSweepStatement` |
| `Designs/Lift/StrongKDesign/Matching/Count` | `Designs/Strong/Additive/HigherMoments/Matchings/Count` |
| `Designs/Lift/StrongKDesign/Matching/CountStatic` | `Designs/Strong/Additive/HigherMoments/Matchings/CountOneState` |
| `Designs/Lift/StrongKDesign/Matching/Edge` | `Designs/Strong/Additive/HigherMoments/Matchings/OneLayer` |
| `Designs/Lift/StrongKDesign/Matching/HeadlineStatement` | `Designs/Strong/Additive/HigherMoments/Matchings/Statement` |
| `Designs/Lift/StrongKDesign/Matching/Law` | `Designs/Strong/Additive/HigherMoments/Matchings/Law` |
| `Designs/Lift/StrongKDesign/Matching/LawCap` | `Designs/Strong/Additive/HigherMoments/Matchings/PairWeight` |
| `Designs/Lift/StrongKDesign/Matching/LawSpace` | `Designs/Strong/Additive/HigherMoments/Matchings/LawSpace` |
| `Designs/Lift/StrongKDesign/Matching/LayerNorm` | `Designs/Strong/Relative/MatchingNorm` |
| `Designs/Lift/StrongKDesign/Matching/Main` | `Designs/Strong/Additive/HigherMoments/Matchings/Middle` |
| `Designs/Lift/StrongKDesign/Matching/MainConst` | `Designs/Strong/Additive/HigherMoments/Matchings/Constants` |
| `Designs/Lift/StrongKDesign/Matching/MainDecay` | `Designs/Strong/Additive/HigherMoments/Matchings/Decay` |
| `Designs/Lift/StrongKDesign/Matching/Ordinary` | `Designs/Strong/Additive/HigherMoments/Matchings/Ordinary` |
| `Designs/Lift/StrongKDesign/Matching/RelStatement` | `Designs/Strong/Relative/MatchingStatement` |
| `Designs/Lift/StrongKDesign/Matching/Small` | `Designs/Strong/Additive/HigherMoments/Matchings/SmallSystems` |
| `Designs/Lift/StrongKDesign/Matching/Statement` | `Designs/Model/MatchingStatement` |
| `Designs/Lift/StrongKDesign/Matching/Static` | `Designs/Strong/Additive/HigherMoments/Matchings/OneState` |
| `Designs/Lift/StrongKDesign/Matching/StaticAvg` | `Designs/Strong/Additive/HigherMoments/Matchings/SetAverages` |
| `Designs/Lift/StrongKDesign/Matching/StaticDefs` | `Designs/Strong/Additive/HigherMoments/Matchings/OneStateDefs` |
| `Designs/Lift/StrongKDesign/Matching/Transport` | `Designs/Strong/Additive/HigherMoments/Matchings/Relabel` |
| `Designs/Lift/StrongKDesign/Middle/ArbBase` | `Designs/Graphs/VirtualPath` |
| `Designs/Lift/StrongKDesign/Middle/ArbBlock` | `Designs/KCopies/Step2GatesToRegion/VirtualPairs` |
| `Designs/Lift/StrongKDesign/Middle/ArbCoherence` | `Designs/Strong/Additive/HigherMoments/Criteria/Coherence` |
| `Designs/Lift/StrongKDesign/Middle/ArbGluing` | `Designs/Strong/Additive/HigherMoments/Criteria/AdditiveGluing` |
| `Designs/Lift/StrongKDesign/Middle/ArbLevels` | `Designs/Strong/Additive/HigherMoments/Criteria/Levels` |
| `Designs/Lift/StrongKDesign/Middle/ArbOrdinary` | `Designs/Strong/Additive/HigherMoments/Criteria/Ordinary` |
| `Designs/Lift/StrongKDesign/Middle/ArbQSector` | `Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors` |
| `Designs/Lift/StrongKDesign/Middle/ArbReverse` | `Designs/Graphs/ReverseSweeps` |
| `Designs/Lift/StrongKDesign/Middle/ArbRoute` | `Designs/Strong/Additive/HigherMoments/Criteria/WindowBounds` |
| `Designs/Lift/StrongKDesign/Middle/ArbStatic` | `Designs/Strong/Additive/HigherMoments/Criteria/OneState` |
| `Designs/Lift/StrongKDesign/Middle/CellCoherence` | `Designs/Strong/Additive/HigherMoments/Criteria/CellCoherence` |
| `Designs/Lift/StrongKDesign/Middle/CellCost` | `Designs/Strong/Additive/HigherMoments/Criteria/CellCost` |
| `Designs/Lift/StrongKDesign/Middle/Gluing` | `Designs/KCopies/Step3RegionsToAll/TwoRegions` |
| `Designs/Lift/StrongKDesign/Middle/GluingLower` | `Designs/KCopies/Step3RegionsToAll/TwoRegionsLower` |
| `Designs/Lift/StrongKDesign/Middle/IndepGlue` | `Designs/KCopies/Averages/Independent` |
| `Designs/Lift/StrongKDesign/Middle/Iso` | `Designs/KCopies/Pairs/PairInsertion` |
| `Designs/Lift/StrongKDesign/Middle/LawCE` | `Designs/KCopies/Averages/Circuit` |
| `Designs/Lift/StrongKDesign/Middle/LawCERegion` | `Designs/KCopies/Averages/Region` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52` | `Designs/KCopies/Step4PairsAreRare/TwoDesign` |
| `Designs/Lift/StrongKDesign/Middle/Lemma52Bridge` | `Designs/KCopies/Pairs/PairBridge` |
| `Designs/Lift/StrongKDesign/Middle/LocalProj` | `Designs/KCopies/Pairs/LocalPairs` |
| `Designs/Lift/StrongKDesign/Middle/MiddleWin` | `Designs/Strong/Additive/HigherMoments/Criteria/FromLevels` |
| `Designs/Lift/StrongKDesign/Middle/MixedDischarge` | `Designs/Strong/Additive/HigherMoments/Criteria/StartValues` |
| `Designs/Lift/StrongKDesign/Middle/MixedLemmas` | `Designs/KCopies/Pairs/PairProjection` |
| `Designs/Lift/StrongKDesign/Middle/PairCentral` | `Designs/KCopies/Pairs/GlobalPairsCentral` |
| `Designs/Lift/StrongKDesign/Middle/PathBlock` | `Designs/KCopies/Step2GatesToRegion/PathBlock` |
| `Designs/Lift/StrongKDesign/Middle/PathBlockReg` | `Designs/KCopies/Step2GatesToRegion/PathBlockRegister` |
| `Designs/Lift/StrongKDesign/Middle/PathFactor` | `Designs/KCopies/Step3RegionsToAll/Bisection` |
| `Designs/Lift/StrongKDesign/Middle/PathFactorStatement` | `Designs/Constants/PathFactorStatement` |
| `Designs/Lift/StrongKDesign/Middle/PathGap` | `Designs/Model/PathGapStatement` |
| `Designs/Lift/StrongKDesign/Middle/PathGapSanity` | `Designs/KCopies/Step2GatesToRegion/PathGapBasic` |
| `Designs/Lift/StrongKDesign/Middle/PathGapValue` | `Designs/KCopies/Step2GatesToRegion/PathGapValue` |
| `Designs/Lift/StrongKDesign/Middle/Pinch` | `Designs/KCopies/Pairs/Pinching` |
| `Designs/Lift/StrongKDesign/Middle/QSector` | `Designs/Strong/Additive/HigherMoments/Criteria/LargeRegions` |
| `Designs/Lift/StrongKDesign/Middle/Recursion` | `Designs/Constants/PairRecursion` |
| `Designs/Lift/StrongKDesign/Middle/Reduction` | `Designs/KCopies/Averages/EntropyToError` |
| `Designs/Lift/StrongKDesign/Middle/RegionBridge` | `Designs/KCopies/Averages/RegionSplit` |
| `Designs/Lift/StrongKDesign/Middle/RegionIndep` | `Designs/KCopies/Averages/IndependentSplit` |
| `Designs/Lift/StrongKDesign/Middle/RouteSwap` | `Designs/Strong/Additive/HigherMoments/Criteria/SwapRouting` |
| `Designs/Lift/StrongKDesign/Middle/SectorInduction` | `Designs/KCopies/Pairs/Sectors` |
| `Designs/Lift/StrongKDesign/Middle/SweepBrickwork` | `Designs/KCopies/Averages/GateRules` |
| `Designs/Lift/StrongKDesign/Middle/SweepMiddle` | `Designs/Graphs/TiledSweeps` |
| `Designs/Lift/StrongKDesign/Middle/SweepQSector` | `Designs/KCopies/Step4PairsAreRare/AfterLaterGates` |
| `Designs/Lift/StrongKDesign/Middle/VPathExists` | `Designs/Graphs/VirtualPathExists` |
| `Designs/Lift/StrongKDesign/MiddleArbConst` | `Designs/Constants/AnyGraph` |
| `Designs/Lift/StrongKDesign/MiddleArbConstStatement` | `Designs/Constants/AnyGraphStatement` |
| `Designs/Lift/StrongKDesign/MiddleArbPinch` | `Designs/Strong/Additive/HigherMoments/Criteria/Middle` |
| `Designs/Lift/StrongKDesign/MiddleArbPinchConst` | `Designs/Strong/Additive/HigherMoments/Criteria/Constants` |
| `Designs/Lift/StrongKDesign/MiddleArbPinchStatement` | `Designs/Model/MiddleWinStatement` |
| `Designs/Lift/StrongKDesign/MiddleArbRoute` | `Designs/Strong/Additive/HigherMoments/Criteria/RouteConstants` |
| `Designs/Lift/StrongKDesign/MiddleArbRouteStatement` | `Designs/Constants/RoutedSweepStatement` |
| `Designs/Lift/StrongKDesign/MiddleConst` | `Designs/Constants/Basic` |
| `Designs/Lift/StrongKDesign/MiddleConstStatement` | `Designs/Constants/BasicStatement` |
| `Designs/Lift/StrongKDesign/Mono` | `Designs/Model/Compose` |
| `Designs/Lift/StrongKDesign/Operational/Graph` | `Designs/Operational/Graph` |
| `Designs/Lift/StrongKDesign/Operational/Relative` | `Designs/Operational/Relative` |
| `Designs/Lift/StrongKDesign/Operational/Strong` | `Designs/Operational/Strong` |
| `Designs/Lift/StrongKDesign/RandomEdge/AllToAllStatement` | `Designs/Model/AllToAllStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/Annealed/Chan` | `Designs/Model/RandomEdgeUniform` |
| `Designs/Lift/StrongKDesign/RandomEdge/Annealed/SchedDist` | `Designs/Model/RandomEdgeMeasure` |
| `Designs/Lift/StrongKDesign/RandomEdge/Assembly` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/EdgeSums` |
| `Designs/Lift/StrongKDesign/RandomEdge/CascadeProof` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Cascade` |
| `Designs/Lift/StrongKDesign/RandomEdge/CascadeStatement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/CascadeStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/Chan` | `Designs/KCopies/Averages/RandomEdge` |
| `Designs/Lift/StrongKDesign/RandomEdge/CutStatement` | `Designs/Model/MinCutStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/Cuts` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/MinCutLaw` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/Base` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/PathConstants` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/Const` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountUpperArith` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/CutStatic` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step3RegionsToAll/OneState` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/Graph` | `Designs/Graphs/EdgeWeight` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/IidK2W` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountUpper` |
| `Designs/Lift/StrongKDesign/RandomEdge/Exp/SchedW` | `Designs/Model/RandomEdgeSchedule` |
| `Designs/Lift/StrongKDesign/RandomEdge/ExpanderStatement` | `Designs/Model/GraphWeightStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/GraphPacking` | `Designs/Graphs/GraphPacking` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/BlocksInst` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Blocks` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/Instance` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/InstanceMixed` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/InstanceSingle` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/InstanceOrdinary` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/Links` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Links` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/Main` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Design` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/MainOfEngine` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/FromEngine` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/ManyCuts` | `Designs/CutBounds/ManyCuts` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/SeedStep` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/StartState` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/Statement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Statement` |
| `Designs/Lift/StrongKDesign/RandomEdge/LogLog/WallChain` | `Designs/CutBounds/SwapOperators` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/ConeLower` | `Designs/CutBounds/LightCone` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/Convert` | `Designs/Model/RandomEdgeErrors` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/CouponLower` | `Designs/CutBounds/UntouchedSites` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/CutLower` | `Designs/CutBounds/OneCut` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/CutLowerNorm` | `Designs/CutBounds/OneCutNorm` |
| `Designs/Lift/StrongKDesign/RandomEdge/Matched/Submult` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/Submultiplicative` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Arith` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Arith` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/CascProof` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Design` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/CascStatement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Statement` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/ConstStatement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/ConstantsStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/CountDefs` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountDefs` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Counts` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountArith` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/CutOrdinary` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step3RegionsToAll/Ordinary` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/CutQSector` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Mixed` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/ErrDivN` | `Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverN` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/ErrDivNStatement` | `Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverNStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Filter` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step4PairsAreRare/Filter` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Growth` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step4PairsAreRare/Growth` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/HsGap` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/HsGap` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Main` | `Designs/Strong/Additive/HigherMoments/RandomEdges/NoGlobalPair` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/MiddleAt` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Middle` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/PatternLaw` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step4PairsAreRare/PatternLaw` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SectorStep` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/SectorStep` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SeedLower` | `Designs/Strong/Additive/HigherMoments/RandomEdges/BoundedDegree` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SingleQSector` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/RemainderTerms` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/SmallN` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/SmallSystems` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Statement` | `Designs/Model/MinCutDefsStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/TwoSites` | `Designs/KCopies/Averages/TwoSites` |
| `Designs/Lift/StrongKDesign/RandomEdge/PackingDefs` | `Designs/Graphs/PackingDefs` |
| `Designs/Lift/StrongKDesign/RandomEdge/SingleStatement` | `Designs/Constants/PairDefectStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/TreePacking` | `Designs/Graphs/TreePacking` |
| `Designs/Lift/StrongKDesign/RandomEdge/WeakStatement` | `Designs/Model/RandomEdgeStatement` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Bell` | `Designs/KCopies/Pairs/PairWeightOperator` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Defs` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/Mixtures` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/GateMix` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/MixtureInvariance` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/MapErr` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/MixtureError` |
| `Designs/Lift/StrongKDesign/RandomEdge/Window/Sector` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/SectorReduction` |
| `Designs/Lift/StrongKDesign/RandomEdges/Step7SetProcess/OneGate` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/OneGate` |
| `Designs/Lift/StrongKDesign/RandomSchedule/Law` | `Designs/Model/RandomSchedule` |
| `Designs/Lift/StrongKDesign/RandomSchedule/LawStatement` | `Designs/Model/RandomScheduleStatement` |
| `Designs/Lift/StrongKDesign/RandomSchedule/TwoQuery` | `Designs/Operational/TwoQuery` |
| `Designs/Lift/StrongKDesign/RelDesign/CellAverage` | `Designs/Weak/Relative/HigherMoments/Merging/CellAverage` |
| `Designs/Lift/StrongKDesign/RelDesign/CellDep` | `Designs/Weak/Relative/HigherMoments/Merging/RegionDepolariser` |
| `Designs/Lift/StrongKDesign/RelDesign/ChoiBridge` | `Designs/Weak/Relative/HigherMoments/Merging/Choi` |
| `Designs/Lift/StrongKDesign/RelDesign/ChoiForms` | `Designs/Operational/ChoiForms` |
| `Designs/Lift/StrongKDesign/RelDesign/CopyPerm` | `Designs/Weak/Relative/HigherMoments/Merging/CopyPermutations` |
| `Designs/Lift/StrongKDesign/RelDesign/CutClasses` | `Designs/Weak/Relative/HigherMoments/RandomEdges/CutLevels` |
| `Designs/Lift/StrongKDesign/RelDesign/Defs` | `Designs/Weak/Relative/HigherMoments/Merging/Partitions` |
| `Designs/Lift/StrongKDesign/RelDesign/ErrorForms` | `Designs/Operational/RelativeForms` |
| `Designs/Lift/StrongKDesign/RelDesign/Index` | `Designs/Weak/Relative/HigherMoments/Merging/InitialCost` |
| `Designs/Lift/StrongKDesign/RelDesign/Iterate` | `Designs/Weak/Relative/HigherMoments/Merging/Iterate` |
| `Designs/Lift/StrongKDesign/RelDesign/LargePair` | `Designs/Weak/Relative/HigherMoments/Merging/LargePair` |
| `Designs/Lift/StrongKDesign/RelDesign/MatchedProof` | `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof` |
| `Designs/Lift/StrongKDesign/RelDesign/Merge` | `Designs/Weak/Relative/HigherMoments/Merging/Merge` |
| `Designs/Lift/StrongKDesign/RelDesign/OneGate` | `Designs/Weak/Relative/HigherMoments/Merging/OneGate` |
| `Designs/Lift/StrongKDesign/RelDesign/PathPair` | `Designs/Weak/Relative/HigherMoments/Merging/PathPair` |
| `Designs/Lift/StrongKDesign/RelDesign/Potential` | `Designs/Weak/Relative/HigherMoments/Merging/Potential` |
| `Designs/Lift/StrongKDesign/RelDesign/Proof` | `Designs/Weak/Relative/HigherMoments/Criteria/Proof` |
| `Designs/Lift/StrongKDesign/RelDesign/RandomChoi` | `Designs/Weak/Relative/HigherMoments/RandomEdges/Choi` |
| `Designs/Lift/StrongKDesign/RelDesign/RandomProof` | `Designs/Weak/Relative/HigherMoments/RandomEdges/Proof` |
| `Designs/Lift/StrongKDesign/RelDesign/RandomStep` | `Designs/Weak/Relative/HigherMoments/RandomEdges/OneGate` |
| `Designs/Lift/StrongKDesign/RelDesign/RandomTouch` | `Designs/Weak/Relative/HigherMoments/RandomEdges/UntouchedSites` |
| `Designs/Lift/StrongKDesign/RelDesign/SiteTwirls` | `Designs/Weak/Relative/HigherMoments/Merging/SiteTwirls` |
| `Designs/Lift/StrongKDesign/RelDesignMatchedStatement` | `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedStatement` |
| `Designs/Lift/StrongKDesign/RelDesignRandomStatement` | `Designs/Weak/Relative/HigherMoments/RandomEdges/Statement` |
| `Designs/Lift/StrongKDesign/RelDesignStatement` | `Designs/Weak/Relative/HigherMoments/Criteria/Statement` |
| `Designs/Lift/StrongKDesign/RelErrorStatement` | `Designs/Model/RelativeErrorStatement` |
| `Designs/Lift/StrongKDesign/Rows/Path` | `Designs/Graphs/Staircase` |
| `Designs/Lift/StrongKDesign/Rows/Statement` | `Designs/Graphs/StaircaseStatement` |
| `Designs/Lift/StrongKDesign/Sanity` | `Designs/Model/Sanity` |
| `Designs/Lift/StrongKDesign/Segment` | `Designs/Model/Segments` |
| `Designs/Lift/StrongKDesign/StrongRelAdaptive` | `Designs/Strong/Relative/Adaptive` |
| `Designs/Lift/StrongKDesign/StrongRelChannel` | `Designs/Strong/Relative/Contraction` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourBurn` | `Designs/Strong/Additive/HigherMoments/Sweeps/ColouringBurnIn` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourLemma` | `Designs/Strong/Additive/HigherMoments/Sweeps/Colouring` |
| `Designs/Lift/StrongKDesign/SweepSharp/ColourSites` | `Designs/Strong/Additive/HigherMoments/Sweeps/ColouringSites` |
| `Designs/Lift/StrongKDesign/SweepSharp/Const` | `Designs/KCopies/Step7CloseRecursion/Constants` |
| `Designs/Lift/StrongKDesign/SweepSharp/Filtration` | `Designs/KCopies/Step8PairsBack/PairInsertions` |
| `Designs/Lift/StrongKDesign/SweepSharp/FiltrationDecomp` | `Designs/KCopies/Step8PairsBack/Decomposition` |
| `Designs/Lift/StrongKDesign/SweepSharp/Glue` | `Designs/KCopies/Step3RegionsToAll/Chain` |
| `Designs/Lift/StrongKDesign/SweepSharp/GlueFamily` | `Designs/KCopies/Step3RegionsToAll/WeightedFamily` |
| `Designs/Lift/StrongKDesign/SweepSharp/Headline` | `Designs/Strong/Additive/HigherMoments/Sweeps/Design` |
| `Designs/Lift/StrongKDesign/SweepSharp/HeadlinePoly` | `Designs/Strong/Additive/HigherMoments/Sweeps/DesignPoly` |
| `Designs/Lift/StrongKDesign/SweepSharp/HeadlineSplit` | `Designs/KCopies/TwoHalves/Layout` |
| `Designs/Lift/StrongKDesign/SweepSharp/HeadlineStatement` | `Designs/Strong/Additive/HigherMoments/Sweeps/Statement` |
| `Designs/Lift/StrongKDesign/SweepSharp/Local` | `Designs/KCopies/Step2GatesToRegion/ConnectedRegion` |
| `Designs/Lift/StrongKDesign/SweepSharp/LocalSweep` | `Designs/KCopies/Step2GatesToRegion/OneSweep` |
| `Designs/Lift/StrongKDesign/SweepSharp/Main` | `Designs/Strong/Additive/HigherMoments/Sweeps/Middle` |
| `Designs/Lift/StrongKDesign/SweepSharp/MainWiring` | `Designs/Strong/Additive/HigherMoments/Sweeps/FromHarmonic` |
| `Designs/Lift/StrongKDesign/SweepSharp/Ordinary` | `Designs/Strong/Additive/HigherMoments/Sweeps/Ordinary` |
| `Designs/Lift/StrongKDesign/SweepSharp/QDecay` | `Designs/KCopies/Step7CloseRecursion/Decay` |
| `Designs/Lift/StrongKDesign/SweepSharp/Reassemble` | `Designs/KCopies/Step8PairsBack/Reassembly` |
| `Designs/Lift/StrongKDesign/SweepSharp/ReassembleDefs` | `Designs/KCopies/Step8PairsBack/Definitions` |
| `Designs/Lift/StrongKDesign/SweepSharp/SeedSumFilter` | `Designs/Strong/Additive/HigherMoments/Sweeps/SeedFilter` |
| `Designs/Lift/StrongKDesign/SweepSharp/SeedSumMain` | `Designs/Strong/Additive/HigherMoments/Sweeps/MiddleSeed` |
| `Designs/Lift/StrongKDesign/SweepSharp/SeedSumStatement` | `Designs/Strong/Additive/HigherMoments/Sweeps/MiddleSeedStatement` |
| `Designs/Lift/StrongKDesign/SweepSharp/Small` | `Designs/Strong/Additive/HigherMoments/Sweeps/SmallSystems` |
| `Designs/Lift/StrongKDesign/SweepSharp/Statement` | `Designs/Strong/Additive/HigherMoments/Sweeps/MiddleStatement` |
| `Designs/Lift/StrongKDesign/SweepStatement` | `Designs/Model/SweepStatement` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/BlockFamily` | `Designs/Graphs/BlockFamily` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/BlockGlue` | `Designs/Graphs/Intervals` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Boundary` | `Designs/KCopies/Step6DefectShrinks/SmallWeight` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Commute` | `Designs/KCopies/Step5OneUnitaryOrTwo/Commute` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/CrossEstimate` | `Designs/KCopies/Step6DefectShrinks/Crossing` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/CrossTransfer` | `Designs/KCopies/Step6DefectShrinks/Transfer` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Crossing` | `Designs/KCopies/Step6DefectShrinks/NonCrossing` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Defect` | `Designs/KCopies/Step5OneUnitaryOrTwo/Defect` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectConvex` | `Designs/KCopies/Step6DefectShrinks/Convex` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStep` | `Designs/KCopies/Step6DefectShrinks/Scaled` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/DefectStepArith` | `Designs/Constants/GateStep` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Detect` | `Designs/KCopies/Step5OneUnitaryOrTwo/Detect` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/EdgeSet` | `Designs/Graphs/ConnectedEdgeSets` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/GateReduce` | `Designs/KCopies/Step4PairsAreRare/TwoSiteTwirl` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/HellDefect` | `Designs/KCopies/Step6DefectShrinks/HellingerDefect` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/IvBlocks` | `Designs/Graphs/IntervalBlocks` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/LocalCompare` | `Designs/KCopies/Step2GatesToRegion/RelativeEntropyForm` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/Optimizer` | `Designs/KCopies/Step6DefectShrinks/Optimizer` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/PackFamily` | `Designs/Graphs/PackingFamily` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SeedBoundary` | `Designs/KCopies/Step6DefectShrinks/StartValue` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleArith` | `Designs/Constants/PairDefectArith` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleConst` | `Designs/Constants/PairDefect` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleDecay` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/MixedDecay` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SingleStatic` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step3RegionsToAll/BlockSums` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SubListing` | `Designs/Graphs/SubListing` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepConst` | `Designs/KCopies/Step7CloseRecursion/SweepConstants` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepDecay` | `Designs/KCopies/Step7CloseRecursion/DefectSum` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepStep` | `Designs/KCopies/Step7CloseRecursion/OneGate` |
| `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepWindow` | `Designs/Graphs/SweepIndex` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/BellProfile` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/PairProfile` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/ChangeOfScale` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/ChangeOfScale` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/ClassDefs` | `Designs/Graphs/CutClassDefs` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/Classes` | `Designs/Graphs/CutClasses` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/Data` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/Data` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/Engine` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/Engine` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/EngineCore` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/EngineCore` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/ExitLoad` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/ExitLoad` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/ExitProcess` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/ExitProcess` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/PotentialStep` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/PotentialStep` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/ProductStep` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/ProductStep` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/ScaleRecursion` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/ScaleRecursion` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/ScaleStatic` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/OneState` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/SiteFamily` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/SiteFamily` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/SiteWeights` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/SiteWeights` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/StepLoads` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/StepLoads` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/StepSums` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/StepSums` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/WeightDefs` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/WeightDefs` |
| `Designs/Lift/StrongKDesign/Tools/ScaleChain/Weights` | `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/Weights` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/CloseRec` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Close` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Count` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/CountClaim` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Engine` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Decay` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/OneStep` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/OneStep` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Potential` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/EdgePotential` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Process` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Process` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/SignChain` | `Designs/CutBounds/SignChain` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Stage` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Stages` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/StartBound` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/StartBound` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/SweepClose` | `Designs/KCopies/Step7CloseRecursion/Close` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/SweepCount` | `Designs/KCopies/Step7CloseRecursion/Count` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/Unroll` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Unroll` |
| `Designs/Lift/StrongKDesign/Tools/SetChain/WeightedCount` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/WeightedCount` |
| `Designs/Lift/StrongKDesign/Tools/SweepPrefix` | `Designs/KCopies/Step1EntropyGrows/Prefix` |
| `Designs/Lift/StrongKDesign/Tools/SweepProduction` | `Designs/KCopies/Step1EntropyGrows/SweepStates` |
| `Designs/Lift/StrongKDesign/Tools/SweepProductionJS` | `Designs/KCopies/Step1EntropyGrows/Production` |
| `Designs/Lift/StrongKDesign/WeakLower/Chain` | `Designs/LowerBounds/WeakDepth/Chain` |
| `Designs/Lift/StrongKDesign/WeakLower/Proof` | `Designs/LowerBounds/WeakDepth/Proof` |
| `Designs/Lift/StrongKDesign/WeakLower/Test` | `Designs/CutBounds/CollisionTest` |
| `Designs/Lift/StrongKDesign/WeakLowerStatement` | `Designs/LowerBounds/WeakDepth/Statement` |
| `Designs/Lift/StrongKDesign/WeakStatement` | `Designs/Model/WeakStatement` |
| `Designs/Lift/StrongKDesign/Witness/Commutant` | `Designs/KCopies/Pairs/Diagrams` |
| `Designs/Lift/StrongKDesign/Witness/Const` | `Designs/Strong/Additive/HigherMoments/Criteria/WitnessLength` |
| `Designs/Lift/StrongKDesign/Witness/IndepPath` | `Designs/KCopies/Step3RegionsToAll/IndependentBisection` |
| `Designs/Lift/StrongKDesign/Witness/K1` | `Designs/KCopies/Pairs/NoPair` |
| `Designs/Lift/StrongKDesign/Witness/Leaf` | `Designs/Strong/Additive/HigherMoments/Criteria/WitnessBlocks` |
| `Designs/Lift/StrongKDesign/Witness/PairWeight` | `Designs/Strong/Additive/HigherMoments/Criteria/WitnessWeight` |
| `Designs/Lift/StrongKDesign/Witness/Support` | `Designs/KCopies/Averages/Support` |
| `Designs/LowerBounds/Order/Haar` | `Designs/KCopies/HilbertSchmidt/TraceMoments` |
| `Designs/LowerBounds/Order/Proof` | `Designs/LowerBounds/AdditiveInK/Proof` |
| `Designs/LowerBounds/Order/Statement` | `Designs/LowerBounds/AdditiveInK/Statement` |
| `Designs/LowerBounds/RelativeOrder/Haar` | `Designs/LowerBounds/RelativeInK/Haar` |
| `Designs/LowerBounds/RelativeOrder/Proof` | `Designs/LowerBounds/RelativeInK/Proof` |
| `Designs/LowerBounds/RelativeOrder/Statement` | `Designs/LowerBounds/RelativeInK/Statement` |
| `Designs/LowerBounds/TreeSlow/Proof` | `Designs/Strong/Additive/SecondMoments/Trees/SlowSweeps/Proof` |
| `Designs/LowerBounds/TreeSlow/Recursion` | `Designs/Strong/Additive/SecondMoments/Trees/SlowSweeps/Recursion` |
| `Designs/LowerBounds/TreeSlow/Statement` | `Designs/Strong/Additive/SecondMoments/Trees/SlowSweeps/Statement` |
| `Designs/LowerBounds/TreeSlow/Support` | `Designs/Strong/Additive/SecondMoments/Trees/SlowSweeps/Support` |
| `Designs/Trees` | `Designs/Strong/Additive/SecondMoments/Trees` |
| `Designs/Trees/Active/Act` | `Designs/Strong/Additive/SecondMoments/Trees/Active/Act` |
| `Designs/Trees/Active/ActChild` | `Designs/Strong/Additive/SecondMoments/Trees/Active/ActChild` |
| `Designs/Trees/Active/ActStep` | `Designs/Strong/Additive/SecondMoments/Trees/Active/ActStep` |
| `Designs/Trees/Active/SeedAct` | `Designs/Strong/Additive/SecondMoments/Trees/Active/SeedAct` |
| `Designs/Trees/Chain/Basic` | `Designs/Strong/Additive/SecondMoments/Trees/Chain/Basic` |
| `Designs/Trees/Chain/Embed` | `Designs/Strong/Additive/SecondMoments/Trees/Chain/Embed` |
| `Designs/Trees/Chain/Word` | `Designs/Strong/Additive/SecondMoments/Trees/Chain/Word` |
| `Designs/Trees/Chain/WordSub` | `Designs/Strong/Additive/SecondMoments/Trees/Chain/WordSub` |
| `Designs/Trees/Design` | `Designs/Strong/Additive/SecondMoments/Trees/Design` |
| `Designs/Trees/DesignLower` | `Designs/Strong/Additive/SecondMoments/Trees/DesignLower` |
| `Designs/Trees/DesignLowerStatement` | `Designs/Strong/Additive/SecondMoments/Trees/DesignLowerStatement` |
| `Designs/Trees/DesignProof` | `Designs/Strong/Additive/SecondMoments/Trees/DesignProof` |
| `Designs/Trees/DesignStatement` | `Designs/Strong/Additive/SecondMoments/Trees/DesignStatement` |
| `Designs/Trees/Fill/Absorb` | `Designs/Strong/Additive/SecondMoments/Trees/Fill/Absorb` |
| `Designs/Trees/Fill/Climb` | `Designs/Strong/Additive/SecondMoments/Trees/Fill/Climb` |
| `Designs/Trees/Fill/Compl` | `Designs/Strong/Additive/SecondMoments/Trees/Fill/Compl` |
| `Designs/Trees/Fill/End` | `Designs/Strong/Additive/SecondMoments/Trees/Fill/End` |
| `Designs/Trees/Fill/FillChain` | `Designs/Strong/Additive/SecondMoments/Trees/Fill/FillChain` |
| `Designs/Trees/FillStatement` | `Designs/Strong/Additive/SecondMoments/Trees/FillStatement` |
| `Designs/Trees/FirstLife/Block` | `Designs/Strong/Additive/SecondMoments/Trees/FirstLife/Block` |
| `Designs/Trees/FirstLife/Descent` | `Designs/Strong/Additive/SecondMoments/Trees/FirstLife/Descent` |
| `Designs/Trees/FirstLife/DescentPath` | `Designs/Strong/Additive/SecondMoments/Trees/FirstLife/DescentPath` |
| `Designs/Trees/FirstLife/Events` | `Designs/Strong/Additive/SecondMoments/Trees/FirstLife/Events` |
| `Designs/Trees/FirstLife/Gates` | `Designs/Strong/Additive/SecondMoments/Trees/FirstLife/Gates` |
| `Designs/Trees/FirstLife/Main` | `Designs/Strong/Additive/SecondMoments/Trees/FirstLife/Main` |
| `Designs/Trees/FirstLife/Terms` | `Designs/Strong/Additive/SecondMoments/Trees/FirstLife/Terms` |
| `Designs/Trees/FirstMoment` | `Designs/Strong/Additive/SecondMoments/Trees/FirstMoment` |
| `Designs/Trees/Hit/Cert` | `Designs/Strong/Additive/SecondMoments/Trees/Hit/Cert` |
| `Designs/Trees/Hit/Design` | `Designs/Strong/Additive/SecondMoments/Trees/Hit/Design` |
| `Designs/Trees/Hit/Geometry` | `Designs/Strong/Additive/SecondMoments/Trees/Hit/Geometry` |
| `Designs/Trees/Hit/Hitting` | `Designs/Strong/Additive/SecondMoments/Trees/Hit/Hitting` |
| `Designs/Trees/Hit/Survive` | `Designs/Strong/Additive/SecondMoments/Trees/Hit/Survive` |
| `Designs/Trees/Local/BlockStep` | `Designs/Strong/Additive/SecondMoments/Trees/Local/BlockStep` |
| `Designs/Trees/Local/Defs` | `Designs/Strong/Additive/SecondMoments/Trees/Local/Defs` |
| `Designs/Trees/Local/Poisson` | `Designs/Strong/Additive/SecondMoments/Trees/Local/Poisson` |
| `Designs/Trees/Local/PoissonFixed` | `Designs/Strong/Additive/SecondMoments/Trees/Local/PoissonFixed` |
| `Designs/Trees/Local/Resolvent` | `Designs/Strong/Additive/SecondMoments/Trees/Local/Resolvent` |
| `Designs/Trees/Local/Semigroup` | `Designs/Strong/Additive/SecondMoments/Trees/Local/Semigroup` |
| `Designs/Trees/Local/Star` | `Designs/Strong/Additive/SecondMoments/Trees/Local/Star` |
| `Designs/Trees/Lower` | `Designs/Strong/Additive/SecondMoments/Trees/Lower` |
| `Designs/Trees/LowerStatement` | `Designs/Strong/Additive/SecondMoments/Trees/LowerStatement` |
| `Designs/Trees/ModerateStatement` | `Designs/Strong/Additive/SecondMoments/Trees/ModerateStatement` |
| `Designs/Trees/Pulse/Main` | `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Main` |
| `Designs/Trees/Pulse/Path` | `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Path` |
| `Designs/Trees/Pulse/Spread` | `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Spread` |
| `Designs/Trees/Pulse/SpreadSkip` | `Designs/Strong/Additive/SecondMoments/Trees/Pulse/SpreadSkip` |
| `Designs/Trees/Pulse/Start` | `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Start` |
| `Designs/Trees/Pulse/Window` | `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Window` |
| `Designs/Trees/QuietBranch` | `Designs/Strong/Additive/SecondMoments/Trees/QuietBranch` |
| `Designs/Trees/Recursion/Budget` | `Designs/Strong/Additive/SecondMoments/Trees/Recursion/Budget` |
| `Designs/Trees/Recursion/BudgetArith` | `Designs/Strong/Additive/SecondMoments/Trees/Recursion/BudgetArith` |
| `Designs/Trees/Recursion/BudgetDefs` | `Designs/Strong/Additive/SecondMoments/Trees/Recursion/BudgetDefs` |
| `Designs/Trees/Recursion/OneStep` | `Designs/Strong/Additive/SecondMoments/Trees/Recursion/OneStep` |
| `Designs/Trees/Scales/Big` | `Designs/Strong/Additive/SecondMoments/Trees/Scales/Big` |
| `Designs/Trees/Scales/DesignArith` | `Designs/Strong/Additive/SecondMoments/Trees/Scales/DesignArith` |
| `Designs/Trees/Scales/TimeV` | `Designs/Strong/Additive/SecondMoments/Trees/Scales/TimeV` |
| `Designs/Trees/Star/Basic` | `Designs/Strong/Additive/SecondMoments/Trees/Star/Basic` |
| `Designs/Trees/Star/Est` | `Designs/Strong/Additive/SecondMoments/Trees/Star/Est` |
| `RqcLean/Entropy/NegTrace` | `RqcLean/Matrix/Functions/NegativePart` |
| `RqcLean/Matrix/AffSq` | `RqcLean/Matrix/Positive/AffineInvariantForm` |
| `RqcLean/Matrix/Bicommutant` | `RqcLean/Matrix/HilbertSchmidt/Bicommutant` |
| `RqcLean/Matrix/Cholesky` | `RqcLean/Matrix/Pivots/Cholesky` |
| `RqcLean/Matrix/CommutingFamilies` | `RqcLean/Matrix/Projections/CommutingFamilies` |
| `RqcLean/Matrix/EntropyGrad` | `RqcLean/Entropy/Gradient` |
| `RqcLean/Matrix/Factorization` | `RqcLean/Matrix/Positive/Factorization` |
| `RqcLean/Matrix/FixedProj` | `RqcLean/Matrix/Projections/FixedVectors` |
| `RqcLean/Matrix/Frame` | `RqcLean/Matrix/Eigenvalues/Diagonalization` |
| `RqcLean/Matrix/Frobenius` | `RqcLean/Matrix/HilbertSchmidt/Norm` |
| `RqcLean/Matrix/HSNorm` | `RqcLean/Matrix/HilbertSchmidt/ConditionalExpectation` |
| `RqcLean/Matrix/HSProjection` | `RqcLean/Matrix/HilbertSchmidt/Projection` |
| `RqcLean/Matrix/JointEigenvector` | `RqcLean/Matrix/Projections/Eigenspaces` |
| `RqcLean/Matrix/Klein` | `RqcLean/Entropy/Klein` |
| `RqcLean/Matrix/KronPi` | `RqcLean/Matrix/KroneckerProduct` |
| `RqcLean/Matrix/KyFan` | `RqcLean/Matrix/Eigenvalues/KyFan` |
| `RqcLean/Matrix/LayerGap` | `RqcLean/Matrix/Projections/TwoLayers` |
| `RqcLean/Matrix/LinearMapTrace` | `RqcLean/Matrix/Eigenvalues/LinearMapTrace` |
| `RqcLean/Matrix/Loewner` | `RqcLean/Matrix/Positive/Loewner` |
| `RqcLean/Matrix/Log` | `RqcLean/Matrix/Functions/Log` |
| `RqcLean/Matrix/OperatorJensen` | `RqcLean/Matrix/Functions/OperatorJensen` |
| `RqcLean/Matrix/PathFamilies` | `RqcLean/Matrix/Projections/EvenOddChain` |
| `RqcLean/Matrix/PauliLabel` | `RqcLean/Pauli/Labels` |
| `RqcLean/Matrix/PauliLabelGraph` | `RqcLean/Pauli/AnticommutationGraph` |
| `RqcLean/Matrix/PauliLabelWitt` | `RqcLean/Pauli/Witt` |
| `RqcLean/Matrix/Penrose` | `RqcLean/Matrix/Positive/PseudoInverse` |
| `RqcLean/Matrix/Pivot` | `RqcLean/Matrix/Pivots/SchurPivot` |
| `RqcLean/Matrix/PowersStormer` | `RqcLean/Matrix/Functions/PowersStormer` |
| `RqcLean/Matrix/ProjectionAtoms` | `RqcLean/Matrix/Projections/Atoms` |
| `RqcLean/Matrix/ProjectionChain` | `RqcLean/Matrix/Projections/Chain` |
| `RqcLean/Matrix/QuadFormCert` | `RqcLean/Matrix/Positive/IntegerCertificate` |
| `RqcLean/Matrix/SpecSum` | `RqcLean/Matrix/Eigenvalues/SpectralSum` |
| `RqcLean/Matrix/SpecSumDeriv` | `RqcLean/Matrix/Eigenvalues/SpectralSumDeriv` |
| `RqcLean/Matrix/SpinTriangle` | `RqcLean/Matrix/Projections/SpinTriangle` |
| `RqcLean/Matrix/SquareRoot` | `RqcLean/Matrix/Functions/SquareRoot` |
| `RqcLean/Matrix/TracePower` | `RqcLean/Matrix/Eigenvalues/TracePower` |
| `RqcLean/Matrix/TwoProjections` | `RqcLean/Matrix/Projections/TwoProjections` |
| `RqcLean/Matrix/UnitaryInvariant` | `RqcLean/Matrix/Eigenvalues/UnitaryInvariant` |
| `RqcLean/Matrix/Weyl` | `RqcLean/Pauli/Weyl` |
| `Designs/Architectures` (umbrella file) | `Designs` |
| `Designs/K2/ApproxDesign` (umbrella file) | `Designs` |
| `Designs/K2/BlockEquilibration` (umbrella file) | `Designs` |
| `Designs/K2/StrongDesign` (umbrella file) | `Designs` |
| `Designs/Lift/StrongKDesign` (umbrella file) | `Designs` |
| `Designs/K2/BlockEquilibration/README.md` | `Designs/TwoCopies/ConnectedBlocks/README.md` |
| `Designs/K2/BlockEquilibration/note/weak_random_edges.md` | `Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md` |
| `Designs/K2/StrongDesign/README.md` | `Designs/TwoCopies/README.md` |
| `Designs/K2/StrongDesign/note/depth_proofs.md` | `Designs/TwoCopies/note/depth_proofs.md` |
| `Designs/K2/StrongDesign/note/lightcone_lower_bound.md` | `Designs/TwoCopies/note/lightcone_lower_bound.md` |
| `Designs/K2/StrongDesign/note/measurable_error.md` | `Designs/TwoCopies/note/measurable_error.md` |
| `Designs/K2/StrongDesign/note/random_edges.md` | `Designs/TwoCopies/note/random_edges.md` |
| `Designs/K2/StrongDesign/note/strong_additive.md` | `Designs/TwoCopies/note/strong_additive.md` |
| `Designs/K2/StrongDesign/note/theorem_v.md` | `Designs/TwoCopies/note/theorem_v.md` |
| `Designs/K2/StrongDesign/note/unified.md` | `Designs/TwoCopies/note/unified.md` |
| `Designs/K2/StrongDesign/note/wall_profile.md` | `Designs/TwoCopies/note/wall_profile.md` |
| `Designs/Lift/README.md` | `Designs/KCopies/README.md` |
| `Designs/Trees/README.md` | `Designs/Strong/Additive/SecondMoments/Trees/README.md` |

## General lemmas moved to the file of their topic (25 Dec 2026, after the move to one library `Designs`)

Names, statements and proofs are unchanged unless the second table says otherwise. Paths are without `.lean`.

| declarations | old file | new file |
|---|---|---|
| `StrongKDesign.inRepCommutant_kronRep_one_iff`, `tpow_map_conj` | `RqcLean/Entropy/Sector/MixedTwirl` | `RqcLean/Haar/Mixed/IndependentTwirl` |
| `Rqc.conjDiag_mul_conjDiag_real`, `one_eq_conjDiag_real` | `RqcLean/Entropy/Weighted/Hellinger` | `RqcLean/Matrix/Eigenvalues/Diagonalization` |
| `Rqc.one_eq_conjDiag` | `RqcLean/Entropy/Weighted/Divergence` | `RqcLean/Matrix/Eigenvalues/Diagonalization` |
| `Rqc.diagonal_eq_sum_single`, `eigProj`, `posSemidef_eigProj`, `trace_eigProj`, `sum_eigProj`, `eq_sum_eigProj` | `RqcLean/Entropy/Basic` | `RqcLean/Matrix/Eigenvalues/Diagonalization` |
| `Rqc.re_trace_eq_sum_eigenvalues` | `RqcLean/Matrix/Functions/NegativePart` | `RqcLean/Matrix/Eigenvalues/Diagonalization` |
| `Rqc.mlog_eq_cfc_log` | `RqcLean/Entropy/Pinching/BlockSum` | `RqcLean/Matrix/Functions/Log` |
| `Rqc.dualOf`, `trace_dualOf_mul`, `dualOf_sum`, `dualOf_one`, `posSemidef_dualOf` | `RqcLean/Entropy/Pinching/Reassembly` | `RqcLean/Channel/TraceAdjoint` (new) |
| `Rqc.IsCondExp.map_mul_comm` | `RqcLean/Entropy/Weighted/Bounds` | `RqcLean/Channel/CondExp` |
| `StrongKDesign.sigmaRep`, `coe_sigmaRep` | `RqcLean/Matrix/BlockDiagonal` | `RqcLean/Haar/GroupTwirl` |
| `StrongKDesign.posDef_sum_smul_one` | `RqcLean/Matrix/Functions/OperatorJensen` | `RqcLean/Matrix/Positive/Loewner` |
| `StrongKDesign.posSemidef_one_sub_of_proj` | `Designs/KCopies/Pairs/PairOperators` | `RqcLean/Matrix/Positive/Loewner` |
| `Rqc.exists_pos_posSemidef_sub_smul_one_of_posDef`, `posDef_of_posSemidef_sub_smul_one` | `RqcLean/Channel/CondExp` | `RqcLean/Matrix/Positive/Loewner` |
| `StrongKDesign.trace_eq_one_of_mem_stateSet` | `Designs/KCopies/Pairs/PairOperators` | `RqcLean/Entropy/Basic` |
| `StrongKDesign.smul_sum_sum_add` | `Designs/KCopies/Step4PairsAreRare/OneGate` | `RqcLean/Analysis/Sums` |
| `Rqc.HC.embedU`, `cj_embedU_eq`, `cj_embedU_zero_zero`, `schurC_cj_embedU` | `RqcLean/Matrix/Pivots/Cholesky` | `RqcLean/Spectral/HarishChandra/Peel` |
| `Rqc.exists_hermitian_penrose_of_isHermitian` | `RqcLean/Matrix/Positive/Factorization` | `RqcLean/Matrix/Positive/PseudoInverse` |
| `hsN`, `hsNorm` and their lemmas | `RqcLean/Matrix/HilbertSchmidt/ConditionalExpectation` (removed) | `RqcLean/Matrix/HilbertSchmidt/Norm` |
| `hsF`, `re_trace_map_conjTranspose_mul`, `hsN_pythagoras`, `hsN_map_le` and the other lemmas on conditional expectations | `RqcLean/Matrix/HilbertSchmidt/ConditionalExpectation` (removed) | `RqcLean/Channel/CondExp` |
| `Rqc.trace_submatrix_equiv` | `RqcLean/Channel/Dilation` | `RqcLean/Matrix/Basic` |
| `StrongKDesign.bellVec`, `bellOmega`, `posSemidef_bellOmega`, `kron_one_mulVec_bellVec`, `bellOmega_conj_apply` | `Designs/Strong/Relative/Contraction` | `RqcLean/Channel/Choi` |
| `StrongKDesign.SetChain.countConst` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/StartBound` | `Designs/Constants/GateStep` |
| `StrongKDesign.K2wMeasErrLe`, `k2w_wordErrLe_two`, `k2w_sErrLe_two`, `k2w_parErrLe11` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountUpper` | `Designs/Model/TwoCopies` |
| `StrongKDesign.me_reW_top` | `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/MinCutLaw` | `Designs/Graphs/EdgeWeight` |
| the whole file | `Designs/Strong/Relative/Adaptive` | `Designs/Operational/AdaptiveExperiments` |

Duplicates. The users of the removed lemma now use the one in the second column.

| removed | kept |
|---|---|
| `Rqc.commute_inv_of_commute` | `Rqc.commute_nonsing_inv_left` |
| `StrongKDesign.Touches.symm'` in `Designs/KCopies/Averages/DisjointGates` and `StrongKDesign.touches_comm` (two copies, there and in `Designs/KCopies/HilbertSchmidt/Sweep`) | one copy of each in `Designs/Graphs/EdgeColouring`; `touches_comm` has implicit arguments |
| `Rqc.sub_kronecker'` | `Rqc.sub_kron` |
| `Rqc.trace_mul_herm_real`, `Rqc.ofReal_re_trace_mul` | `Rqc.trace_mul_eq_ofReal` (now for any finite index type) |
| `Rqc.trace_re_eq_sum` | `Rqc.re_trace_eq_sum_eigenvalues` |
| `Rqc.trace_conj_unitary` | `Rqc.trace_conj_of_isometry` (now for any finite index type) |
| `Rqc.exists_shift_psd` | `Rqc.exists_pos_posSemidef_sub_smul_one_of_posDef` |
| `Rqc.trace_submatrix_equiv'` (two copies), `StrongKDesign.trace_submatrix_equiv` | `Rqc.trace_submatrix_equiv` |

## Statements of the design theorems in `Results/` (25 Dec 2026)

The 75 statements on unitary designs that `HeadlineAudit.lean` checks, the definitions of a design and the constants of the bounds moved
from the Statement files of `Designs/` to the folder `Results/`. The proofs stayed in `Designs/`. Names and namespaces of the declarations
are the same as before, apart from the constants in the second table. The module name equals the path. Paths are without `.lean`; old paths are
those after the step "One library `Designs`".

Files that moved as a whole:

| old | new |
|---|---|
| `Designs/ApproxDesign/Statement` | `Results/Definitions/Designs` |
| `Designs/ApproxDesign/VariantStatement` | `Results/Definitions/DesignVariants` |
| `Designs/ApproxDesign/LawStatement` | `Results/Definitions/Laws` |
| `Designs/ApproxDesign/ScheduleLawStatement` | `Results/Definitions/ScheduleLaw` |
| `Designs/ApproxDesign/EquivalenceStatement` | `Results/Definitions/Equivalence` |
| `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/{Architectures, ArchitecturesStatement}` (`Chosen.chosenRow{Tree, Expander, Complete}`, corollaries of `Chosen.chosenDesign`) | added to `Misc/Designs/Architectures/Sweeps/{ChosenRows, ChosenRowsStatement}` |

Constants that no longer exist, and their values. `middleC q k` is defined in `Results/Constants`.

| deleted | value |
|---|---|
| `matchedLogCascC q k` | `50 · middleC q k` |
| `matchedDegCascC q k D` | `50 · (16 D + 226) · middleC q k` |
| `randomEdgeCascC q k` | `350 · middleC q k` |
| `randomEdgeDiamCascC q k` | `6 (1 + q²) (mcS q + 1) · middleC q k` |
| `matchedLogCascC_pos` | replaced by `middleC_pos` |
| `randomEdgeCascC_pos` | replaced by `middleC_pos` |

The statements that used `exSeedC`, `matchRate` and `brickRate` contain their values instead; the three definitions still exist for the proofs.
New statement: `ApproxDesign.RelativeImpliesWeak`, with proof `ApproxDesign.relativeImpliesWeak` in `Designs/Operational/Strong`.
`StrongKDesign.relKDesignAdaptive` and `StrongKDesign.relRandomEdgeAdaptive` are no longer in `README.md`; the theorems exist as before.

Declarations by old file. "Deleted" means that nothing was left in the old file.

| old file | declarations | new file |
|---|---|---|
| `Designs/Constants/AnyGraphStatement` | `etaArb`, `arbLam`, `arbKblk`, `arbEll`, `arbK4`, `arbPsweep` | `Results/ConstantsInternal` |
| `Designs/Constants/BasicStatement` | `midT`, `midJ`, `midTmin` | `Results/ConstantsInternal` |
| `Designs/Constants/PairDefectStatement` | `rsP1`, `rsM`, `rsC0`, `rsY`, `rsCSk`, `rsBk`, `rsAS`, `rsB0`, `rsMuInv`, `rsR`, `lcC`, `rsC7k`, `lcE`, `lcF`, `rsZ0` | `Results/ConstantsInternal` |
| `Designs/Constants/PathFactorStatement` (deleted) | `pfGamma`, `pfW` | `Results/ConstantsInternal` |
| `Designs/Constants/RoutedSweepStatement` (deleted) | `arbNordR`, `arbAR`, `arbA0R` | `Results/ConstantsInternal` |
| `Designs/KCopies/TwoHalves/Statement` (deleted) | `CascadeLift` | `Results/Strong/Additive/HigherMoments/Criteria` |
| `Designs/LowerBounds/AdditiveInK/Statement` | `OrderDepthLower`, `OrderGraphLower`, `OrderMatchingLower` | `Results/LowerBounds/GateCount` |
| `Designs/LowerBounds/GateCount/Statement` (deleted) | `GateCountLower`, `MatchingDepthLower` | `Results/LowerBounds/GateCount` |
| `Designs/LowerBounds/NestedCuts/Statement` | `NestedCutsDesign` | `Results/LowerBounds/Geometry` |
| `Designs/LowerBounds/RandomEdge/Statement` (deleted) | `RandomEdgeLower`, `RandomEdgeLowerComplete`, `RandomEdgeLowerStar`, `RandomEdgeLowerPath`, `reBd`, `RandomEdgeForwardBounds`, `RandomEdgeDiameterBound` | `Results/LowerBounds/Geometry` |
| `Designs/LowerBounds/RelativeDepth/Statement` (deleted) | `MatchingRelOrder`, `BrickworkRelOrder` | `Results/Strong/Relative` |
| `Designs/LowerBounds/RelativeInK/Statement` | `RelRandomEdgeOrderLower`, `cutEdges` | `Results/LowerBounds/RelativeError` |
| `Designs/LowerBounds/RelativeMixed/Statement` | `MixedRandomBound`, `MixedFixedBound`, `siteGates`, `mixedGateBound` | `Results/LowerBounds/RelativeError` |
| `Designs/LowerBounds/WeakDepth/Statement` | `WeakDepthNecessary` | `Results/LowerBounds/GateCount` |
| `Designs/Model/MiddleWinStatement` | `NarbP`, `etaArbP` | `Results/Constants` |
| `Designs/Model/MiddleWinStatement` | `lvlS`, `arbNlvlP`, `lvlM`, `lvlAc`, `lvlN`, `etaLvl`, `lvlK`, `lvlA` | `Results/ConstantsInternal` |
| `Designs/Model/RandomEdgeStatement` | `randEdgeCpath`, `randTreeC` | `Results/ConstantsInternal` |
| `Designs/Model/TwoQueries/CriteriaStatement` | `InfluenceUpper`, `InfluenceLower`, `ConnectivityTheorem` | `Results/Strong/Additive/SecondMoments/Criteria` |
| `Designs/Model/TwoQueries/DesignStatement` | `StrongDesignUniversal` | `Results/Strong/Additive/SecondMoments/Criteria` |
| `Designs/Model/TwoQueries/RandomEdgeStatement` | `kappaB` | `Results/ConstantsInternal` |
| `Designs/Model/TwoQueries/WeightStatement` | `cU`, `m0U`, `omegaDeg`, `gamU` | `Results/ConstantsInternal` |
| `Designs/Strong/Additive/HigherMoments/Criteria/Statement` | `WindowsKDesign` | `Results/Strong/Additive/HigherMoments/Criteria` |
| `Designs/Strong/Additive/HigherMoments/Matchings/Statement` (deleted) | `MatchingDesign` | `Results/Strong/Additive/HigherMoments/Matchings` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverNStatement` | `RandomEdgeMatchedErrDivNConst` | `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountStatement` (deleted) | `RandomEdgeExpansionConstCasc`, `RandomEdgeExpansionDegConstCasc`, `RandomEdgeDiamConstCasc` | `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountStatement` (deleted) | `RandomEdgeAllToAllConstCasc`, `RandomEdgeStarConstCasc` | `Results/Strong/Additive/HigherMoments/RandomEdges/Architectures` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/ConstantsStatement` (deleted) | `mcS` | `Results/Constants` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/ConstantsStatement` (deleted) | `mlSmallC`, `mlA`, `filRate`, `mlAK`, `mlExp`, `maCY`, `maCL`, `filBit`, `mcLm`, `mlKap`, `maCQ` | `Results/ConstantsInternal` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Statement` (deleted) | `RandomEdgeMatchedLogLog` | `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Statement` (deleted) | `mlMK`, `maKCasc`, `mlAMK`, `mlMidCK` | `Results/ConstantsInternal` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Statement` (deleted) | `RandomEdgeMatchedLogConstCasc`, `RandomEdgeMatchedDegAnyConstCasc` | `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph` |
| `Designs/Strong/Additive/HigherMoments/Sweeps/ArchitecturesStatement` (deleted) | `rowA` | `Results/Constants` |
| `Designs/Strong/Additive/HigherMoments/Sweeps/ArchitecturesStatement` (deleted) | `RowDiam` | `Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph` |
| `Designs/Strong/Additive/HigherMoments/Sweeps/ArchitecturesStatement` (deleted) | `RowGrid`, `RowPathCycle`, `RowTree`, `RowDaryTree`, `RowExpander`, `daryGraph` | `Results/Strong/Additive/HigherMoments/Sweeps/Architectures` |
| `Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Statement` (deleted) | `ChosenDesign` | `Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph` |
| `Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweepStatement` (deleted) | `PeriodicDesign`, `PeriodicProfileDesign`, `sweepPhi` | `Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph` |
| `Designs/Strong/Additive/HigherMoments/Sweeps/Statement` | `SweepSharpDesign` | `Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph` |
| `Designs/Strong/Additive/SecondMoments/ArchitecturesStatement` | `TwoDesignMatchings` | `Results/Strong/Additive/SecondMoments/Matchings` |
| `Designs/Strong/Additive/SecondMoments/ArchitecturesStatement` | `TwoDesignRandomEdges`, `TwoDesignDiam` | `Results/Strong/Additive/SecondMoments/RandomEdges/AnyGraph` |
| `Designs/Strong/Additive/SecondMoments/ArchitecturesStatement` | `TwoDesignAllToAll`, `TwoDesignHypercube`, `TwoDesignStar`, `TwoDesignPath`, `TwoDesignGridRandom` | `Results/Strong/Additive/SecondMoments/RandomEdges/Architectures` |
| `Designs/Strong/Additive/SecondMoments/ArchitecturesStatement` | `TwoDesignBrickwork` | `Results/Strong/Additive/SecondMoments/Sweeps/Architectures` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Statement` (deleted) | `TwoDesignChosen` | `Results/Strong/Additive/SecondMoments/Sweeps/AnyGraph` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/DiamPathStatement` | `pathAlpha` | `Results/Constants` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnifiedStatement` (deleted) | `diamAlpha`, `diamCount` | `Results/Constants` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/DiamUnifiedStatement` (deleted) | `DiameterDesign`, `RepeatedSweepDesign` | `Results/Strong/Additive/SecondMoments/Sweeps/AnyGraph` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/DepthLowerStatement` | `GridDBrickworkDepthLower` | `Results/LowerBounds/Geometry` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/ProfileStatement` | `edgeProfile`, `boundarySum`, `boundaryR₂` | `Results/Constants` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/ProfileStatement` | `ProfileK2` | `Results/Strong/Additive/SecondMoments/Sweeps/AnyGraph` |
| `Designs/Strong/Additive/SecondMoments/Trees/DesignLowerStatement` (deleted) | `TreeDesignLower` | `Results/Strong/Additive/SecondMoments/Trees` |
| `Designs/Strong/Additive/SecondMoments/Trees/DesignStatement` | `StrongDesignTree`, `treeTau` | `Results/Strong/Additive/SecondMoments/Trees` |
| `Designs/Strong/Additive/SecondMoments/Trees/ModerateStatement` (deleted) | `StrongDesignTreeModerate` | `Results/Strong/Additive/SecondMoments/Trees` |
| `Designs/Strong/Additive/SecondMoments/Trees/SlowSweeps/Statement` | `TreeSlowDesign` | `Results/Strong/Additive/SecondMoments/Trees` |
| `Designs/Strong/Relative/BrickworkStatement` (deleted) | `BrickworkRelDesign`, `chainLayer`, `chainBrickwork` | `Results/Strong/Relative` |
| `Designs/Strong/Relative/MatchingStatement` (deleted) | `MatchingRelDesign` | `Results/Strong/Relative` |
| `Designs/TwoCopies/ConflictCounts/BlockCriterionStatement` | `BlockCriterion`, `InfluenceTime` | `Results/Strong/Additive/SecondMoments/Criteria` |
| `Designs/Weak/Relative/HigherMoments/Criteria/Statement` | `RelKDesign` | `Results/Weak/Relative/HigherMoments` |
| `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedStatement` (deleted) | `RelRandomEdgeMatchedAdd`, `RelRandomEdgeMatched` | `Results/Weak/Relative/HigherMoments` |
| `Designs/Weak/Relative/HigherMoments/RandomEdges/Statement` | `RelRandomEdge` | `Results/Weak/Relative/HigherMoments` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Statement` (deleted) | `WeakRelSweep`, `relCount` | `Results/Weak/Relative/HigherMoments` |
| `Designs/Weak/Relative/SecondMoments/ArchitecturesStatement` | `RelativeDesignFixedSchedule`, `RelativeDesignEdges`, `RelativeDesignTree` | `Results/Weak/Relative/SecondMoments` |
| `Designs/Weak/Relative/SecondMoments/CriterionStatement` | `RelativeCriterion`, `RelativeConverse` | `Results/Weak/Relative/SecondMoments` |

## One moving-weight lemma for the diameter bounds (25 Dec 2026)

`Designs/TwoCopies/WeightFunction/MovingWeights` replaces the potential `1/(m₀ + M_o)` in the proofs for windows, random edges and
tile rounds. The potential and what is proved with it moved to `Misc`.

| old module | new module |
|---|---|
| `Designs/TwoCopies/WeightFunction/CutGain` | `Misc/Designs/StrongDesign/Potential/CutGain` |
| `Designs/TwoCopies/WeightFunction/WeightRandomBlockStep` | `Misc/Designs/StrongDesign/Potential/BlockStep` |
| `Designs/TwoCopies/WeightFunction/WeightRandomBlocks` | `Misc/Designs/StrongDesign/Potential/Blocks` |
| `Designs/TwoCopies/WeightFunction/WeightRandomBlocksUnit` | `Misc/Designs/StrongDesign/Potential/BlocksUnit` |
| `Designs/TwoCopies/WeightFunction/WeightRandomBlocksStatement` | `Designs/Model/MatchingLayerStatement` (`matchLayer`); the rest is in `Misc/Designs/StrongDesign/TheoremVStatement` |
| `Designs/TwoCopies/WeightFunction/WeightWindowsCharge`, `Designs/Graphs/BfsMatch` | deleted; `outerPt`, `psiW` are in `Misc/Designs/StrongDesign/Potential/Defs` |

| name | place now |
|---|---|
| `LemmaA`, `LemmaBb`, `KappaBound`, `boundaryW`, `outer` | `Misc/Designs/StrongDesign/Potential/Statement` |
| `lemmaA`, `P_eq`, `massW_insert`, `massW_erase`, `card_compl_le_potential` | `Misc/Designs/StrongDesign/Potential/OneGate` |
| `WProof.{Pc, aW, FW}` and their lemmas | `Misc/Designs/StrongDesign/Potential/Defs` |
| `TU.*`, `theoremU_inactive`, `theoremU_aux` | `Misc/Designs/StrongDesign/Potential/RandomEdges` |
| `bfsTops`, `bfsEntries`, `bfsMiss` and their lemmas | `Misc/Designs/StrongDesign/Potential/CutGain` |
| `randomMatchings_inactive`, `randomMatchingsAll` | `Misc/Designs/Architectures/Matchings/RandomMatchings` |

On the main line `randomEdge_inactive` replaces `theoremU_inactive`, and `WProof.siteF` replaces `WProof.FW`. `tileRho` is a number and no
longer a function of `d`. `matchingSeed` follows from `twoDesignMatchings`; deleted with its old proof: `matchAvg_noCross_sq_le`,
`matchAvg_noWindow_eight`, `matchAvg_fail_le`, `tv_matchAvg_le`, `parErrLe_matchLaw_of_forall`, `sErrLe_matchLaw_of_forall`.

## Better constants (25 Dec 2026)

Statements in `Results/` that changed under the same name, and what became of the earlier version:

| statement | now | earlier version |
|---|---|---|
| `RandomEdgeAllToAllConstCasc` | `10¹⁴ (1 + log q)² n k log(2k) log(2nk/ε)` gates, proof in `Designs/Strong/Additive/HigherMoments/RandomEdges/AllToAll/Design` | `RandomEdgeAllToAllExplicit` (`Misc/Designs/Architectures/RandomEdges/AllToAllExplicit`) |
| `MatchingRelDesign` | rate `log(1/r)` with `r > 2/(q² + 1)`, for many sites, proof in `Designs/Strong/Relative/Matchings/Design` | `MatchingRelDesignAll`, proof `matchingRelDesign_all` (`Designs/Strong/Relative/MatchingDesign`) |
| `BrickworkRelDesign` | `(n + 2) k log q + ((n − 2)/2) log m_k` in place of `2 n k log q`, for `k ≥ 2` and `ε ≤ 1` | `BrickworkRelDesignAll`, proof `brickworkRelDesign_all` (`Designs/Strong/Relative/BrickworkDesign`) |

New statements in `Results/`: `RelativeDesignBrickwork1D`, `TwoDesignPerfectMatchings`, and the definitions `matchingRate`, `gateTraceMoment`. Private lemmas of
`Designs/TwoCopies/Criteria/SameKernel` that became public under a new name: `val` is `kernelVal`, `val_*` is `kernelVal_*`.

Lower bounds derived from more general ones (25 Dec 2026). `RandomEdgeForwardBounds` (sites of low degree), `RandomEdgeLowerComplete` and
`RandomEdgeLowerStar` changed under the same name: `(E/(4d)) (log m − 9)`, `(n/8) (log n − 9)` and `((n−1)/4) (log(n−1) − 9)`, before
`(E/(8d)) (log m − 6)`, `(n/16) (log n − 6)` and `((n−1)/8) (log(n−1) − 6)`. Moved, namespaces unchanged:

| was | is | declarations |
|---|---|---|
| `Designs/CutBounds/UntouchedSites` | `Misc/Designs/StrongKDesign/RandomEdge/Matched/UntouchedSites` | all; the main line uses `StrongKDesign.lowDegree_lower` (`Designs/CutBounds/ManyCuts`) |
| `Designs/Strong/Additive/SecondMoments/Trees/QuietBranch` | `Misc/Designs/Trees/CrossingBound` | `quietDen`, `quietKappa`, `quietKappa_nonneg`, `CrossPath`, `site_le_quiet`, `sum_notMem_erase_edgeW`, `quiet_inherit`, `path_site`, `path_step`, `crossing_*` |
| `Designs/Strong/Additive/SecondMoments/Trees/FirstMoment` | `Misc/Designs/Trees/CrossingBound` | `hit_le_occSum` |
| `Designs/Strong/Additive/SecondMoments/Trees/Lower` | deleted | `treeAnc`, `treeAnc_*`, `treePathSubs`, `quietDen_ge`, `quietKappa_le` |

## Weak relative error with constants that depend on `q` only (25 Dec 2026)

A gate that joins two blocks merges them with a weight of at least `9/25` for every `q`, `k` and every size of the blocks
(`pairGapAt_mergeP`). With this the constants of the theorems on weak relative error no longer depend on `k`.

These statements changed in place; the names are the same:

| statement | file | old count | new count, `C` depends on `q` only |
|---|---|---|---|
| `RelKDesign`, `RelKDesignAdaptive`, `RelKDesignWeak` | `Results/Weak/Relative/HigherMoments`, `Designs/Weak/Relative/HigherMoments/Criteria/Statement`, `Misc/Designs/StrongKDesign/RelDesignStatement` | `C(q, k) log (n/ε)` | `C relCount k n ε` |
| `RelRandomEdge`, `RelRandomEdgeAdaptive` | `Results/Weak/Relative/HigherMoments`, `Designs/Weak/Relative/HigherMoments/RandomEdges/Statement` | `(C(q, k)/c) log (n/ε)` | `(C/c) relCount k n ε` |
| `RelRandomEdgeMatchedAdd`, `RelRandomEdgeMatched` | `Results/Weak/Relative/HigherMoments` | `C(q, k) (1 + log (1 + log n)) T₂` | `C k log (2k) (1 + log (1 + log n)) T₂` |

`IntervalProj.relCount` is now `StrongKDesign.relCount`. `WeakRelSweep` is unchanged and follows from `RelKDesign`.

| old | new | reason |
|---|---|---|
| `Designs/Weak/Relative/HigherMoments/Sweeps/RelativeBound` | `Misc/Designs/StrongKDesign/IntervalProj/ChoiFloor` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/NormBound` | `Misc/Designs/StrongKDesign/IntervalProj/DblBound` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/TwoCopies` | `Misc/Designs/StrongKDesign/IntervalProj/DoubledWeight` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/ChoiState` | `Misc/Designs/StrongKDesign/IntervalProj/Doubling` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/FourthMoment` | `Misc/Designs/StrongKDesign/IntervalProj/FourthMoment` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/LightCone` | `Misc/Designs/StrongKDesign/IntervalProj/LightCone` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Matchings` | `Misc/Designs/StrongKDesign/IntervalProj/Matching` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Numerics` | `Misc/Designs/StrongKDesign/IntervalProj/Numerics` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Projections` | `Misc/Designs/StrongKDesign/IntervalProj/Operator` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Proof` | `Misc/Designs/StrongKDesign/IntervalProj/SmoothingProof` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/RegionBounds` | `Misc/Designs/StrongKDesign/IntervalProj/RegionBounds` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Smoothing` | `Misc/Designs/StrongKDesign/IntervalProj/Smoothing` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/SweepContraction` | `Misc/Designs/StrongKDesign/IntervalProj/SweepContraction` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/SweepSmoothing` | `Misc/Designs/StrongKDesign/IntervalProj/SweepSmoothing` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Definition` | `Misc/Designs/StrongKDesign/IntervalProj/Weight` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Powers` | `Misc/Designs/StrongKDesign/IntervalProj/WeightPow` | independent proof of `WeakRelSweep` |
| `Designs/Weak/Relative/HigherMoments/Merging/CellAverage` | `Misc/Designs/StrongKDesign/RelDesign/CellAverage` | large blocks, no longer needed |
| `Designs/Weak/Relative/HigherMoments/Merging/RegionDepolariser` | `Misc/Designs/StrongKDesign/RelDesign/CellDep` | large blocks, no longer needed |
| `Designs/Weak/Relative/HigherMoments/Merging/CopyPermutations` | `Misc/Designs/StrongKDesign/RelDesign/CopyPerm` | large blocks, no longer needed |
| `Designs/Weak/Relative/HigherMoments/Merging/LargePair` | `Misc/Designs/StrongKDesign/RelDesign/LargePair` | large blocks, no longer needed |
| `Designs/Weak/Relative/HigherMoments/Merging/OneGate` | `Misc/Designs/StrongKDesign/RelDesign/OneGate` | large blocks, no longer needed |
| `RqcLean/Channel/CellDepolariser` | `Misc/RqcLean/Channel/CellDepolariser` | large blocks, no longer needed |
| `RqcLean/Entropy/Factorization/CPContraction` | `Misc/RqcLean/Entropy/CPContraction` | only `Misc` uses it |

| old name | new name |
|---|---|
| `IntervalProj.weakRelSweep` (by smoothing) | `IntervalProj.weakRelSweep_smoothing` |
| `hasWindowsL_append_right` (`Misc/Designs/StrongKDesign/Middle/SweepMiddle`) | `hasWindowsL_append` (`Designs/Model/Windows`) |
| `hasWindowsL_append` (`Misc/Designs/Architectures/CompleteGraph/Seed`) | `hasWindowsL_append` (`Designs/Model/Windows`; the added list is the last argument) |
| `mul_nBlocks_le_potPhi` | `nBlocks_le_potPhi` (new potential) |
| `relIdx_nBlocks_cons` | `nBlocks_cons` (`Designs/Weak/Relative/HigherMoments/Merging/Partitions`) |

The lemmas on lists of disjoint gates and on the two layers of a path (`hsN_le_of_slices`, `chanList_gateCE_of_mem`,
`chanList_chanList_of_subset`, `parityIdx`, `parityLayer` and their lemmas, `sliceMap_parityLayer`,
`hsN_parityLayers_sub_blockTwirl_le`) moved from `Designs/Strong/Relative/MatchingNorm` to
`Designs/KCopies/Step2GatesToRegion/ParityLayers`, with the same names.

Deleted: `pairGapAt_of_pathGapGe`, `pairGapAt_zero`, `pairGapAt_mono`, `iter_log_div_le`, `iter_mergeP_mem`, `LawScales.one_le_unit`,
`nBlocks_singlesP`, and the lemmas on the old potential (`potH*`, `potEta_*`, `one_le_potRatio`, `one_add_potH_le_gain`, `potSum_card_eq`,
`potPsi_{succ, pred, add_le, gain_mono, sum_ge, sum_le}`).

## Second round of better constants (25 Dec 2026)

`RandomEdgeAllToAllConstCasc` (`Results/Strong/Additive/HigherMoments/RandomEdges/Architectures`) has the constant `3·10⁷` in place of `10¹⁴`.
The proof in `Designs/Strong/Additive/HigherMoments/RandomEdges/AllToAll/` uses the estimate for paths instead of the one for stars:

| old name | new name |
|---|---|
| `staticYH_le_gAvgW` | `StaticLe`, `staticLe_of_path`, `staticLe_lcC` |
| `staticYH_le_drop`, `staticY_le_drop` | `StaticLe.staticYH_le_drop`, `StaticLe.staticY_le_drop` |
| `aFwdLe_allToAll_large` | `aFwdLe_allToAll_of_static` |

Deleted: `allToAll_logs`, `allToAll_const_le`, `allToAllOrdC`, `allToAllOrdC_pos`.

Statements in `Results/` that changed under the same name:

| statement | now | earlier version |
|---|---|---|
| `RelKDesign` | the constant is `4·10¹¹ log q` | the same with an existential constant `C(q)` |
| `RelRandomEdge` | the constant is `2·10¹² log q` | the same with an existential constant `C(q)` |
| `BrickworkRelDesign` | main term `n k log q` and a burn-in of `10¹² log(q) relCount k n 1` layers, for `k ≥ 1` | `BrickworkRelDesignMoment`, proof `brickworkRelDesignMoment` |
| `MatchingRelDesign` | main term `n k log q` and a burn-in of `10¹³ log(q) relCount k n 1` layers, for `k ≥ 1` | `MatchingRelDesignMoment`, proof `matchingRelDesignMoment` |

New in `Results/Strong/Relative`: `RandomPairsRelDesign`. The earlier versions and `gateTraceMoment` are in
`Misc/Designs/Sharpenings/LayerMoment/Statement`.

| old module | new module |
|---|---|
| `Designs/Strong/Relative/Layers/{Conversion, GateMoment, InvariantNorm, LayerInvariance}` | the same names in `Misc/Designs/Sharpenings/LayerMoment/` |
| `Designs/Strong/Relative/Matchings/Conversion` | `Misc/Designs/Sharpenings/LayerMoment/MatchingConversion` |
| `Designs/Strong/Relative/Matchings/Count` | `Misc/Designs/Sharpenings/LayerMoment/Matchings` |
| `Designs/Strong/Relative/BrickworkDesign` (bounds with `gateTraceMoment`) | `Misc/Designs/Sharpenings/LayerMoment/Brickwork` |

`norm_trace_le_card` and `norm_trace_parRep` moved to `Designs/Strong/Relative/BurnIn`.

| old name | new name |
|---|---|
| `exists_step_count_scales` | `singlesP_le_of_scales` |
| `exists_step_count` | `singlesP_le_of_steps` |
| `exists_window_count` | `singlesP_le_of_windows` |

These three and `exists_startConst`, `hsN_chanList_le`, `annK_singlesP_le`, `hsN_annChanW_le`, `relIidDesignLe_of_scales` have explicit numbers
in place of existential constants. Deleted: `exists_matchingRelDesign_moment` (now part of `matchingRelDesignMoment`).
Other new theorems are in the folders `LayerMoment`, `Merge`, `Sharp1D`, `PairsLargeK`, `GridSpeed`, `PairsRelative` and `MatchingsHoles` and the file
`BurnInProduct` of `Misc/Designs/Sharpenings/`.

## The second-order mean entropy without the third moment (26 Dec 2026)

Deleted without replacement, because no theorem uses them: `Covariance.covDZ_eq`, `Covariance.Lambda_labL` and `Covariance.covB_eq_brownian`
(they identified the two covariances used inside the proof with their textbook forms).

`Main.main_eps4` is proved from the concentration of the entropy (`AllTau.entropy_split`, new file `EntropyRates/AllTau/Concentration`).
`Main.main_eps4`, `main_eps4_phi`, `main_eps4_envelope`, `main_eps4_all` have `9.5ε²` in place of `15.4ε²` and a smaller `AllTau.R4`; `Theorem4` is unchanged.

| old place | new place |
|---|---|
| `Main.main_eps2`, `main_eps2_envelope`, `fluct_eps2`; `FirstOrderTerm.{Rprime, Rprime_le, log_sq_bound}`; `Coefficient.{Rm, Rcoef, Rcoef_le, EDEM_bound}`; `Covariance.K_le_rate` | `Misc/EntropyRates/FifthPowerRemainder` (same names; now derived from `Main.main_eps4`) |
| `ExactEntropy/OneStep/Zeta3` | `Misc/ExactEntropy/OneStep/Zeta3` |
| `Coefficient.Mb_le_MT` (`Coefficient/Decomposition`) | `AllTau.Mb_le_MT` (`AllTau/Concentration`) |
| `Coefficient.tau3` (`Coefficient/BrownianComparisonBulk`) | `Coefficient/Defs` |

Deleted with everything that served only `E[D̂Z²]`, `E log Z` or `E[D̂Z^{-1}(Z−1)³]`: `AllTau/{Cubic, Holder, LogZ, LogZStep, Pointwise, Renyi, XiBound}`,
`Coefficient/{BrownianComparison, BrownianComparisonBulk, Bulk, BulkLabels, Decomposition, Deriv3, Deriv3Haar, Deriv3Scalar, ExactT2, Master2, Weights2}`,
`Covariance/{KBound, LogRatioBound}`, `FirstOrderTerm/{BoundaryG, BoundaryGAux, BulkInst, BulkInstScalar, Main, Theta}`. `FirstOrderTerm.bulk_gamma` is now in
`FirstOrderTerm/Bulk`, proved directly; the generic `bulk_comparison` is deleted.

## One-step fluctuations of the noisy chain (26 Dec 2026)

`NoisyA.Fluct.fluct_sq` keeps the first-order noise term in the remainder (`pathwise_first`), since `Δ₂` contains `η²`. Statements unchanged.

Deleted from `Noisy/TheoremA/Pathwise`: `pathwise_first_full`, `noiseL_bounds`, `noise_first_core`, `pathwise_monC`, `monC_core`;
from `Noisy/TheoremA/Fluct`: `LNf`, `continuous_LNf`, `pow4_le`; `sq_add4_le` is replaced by the three-term `sq_add3_le`.
## Shorter fourth-order bounds in `HigherMoment/PathGap/Sector` (26 Dec 2026)

The exact formula for the two weights and the trace corrections are replaced by two inequalities. `boundOne`, `QuarticBounds`, `quartic_arith`,
`quarticBounds`, `QuarticBounds.scaled` and `certificate_combine` keep their names; the constants in them changed.

| old name | new name |
|---|---|
| `LieRep.weight_eq`, `sum_sq_tracelessPart` | `LieRep.weight_le`, `sum_sq_tracelessPart_le` (upper bounds) |
| `UnitFamily.quad_ge`, `UnitFamily.sum_contract_quad_le` | `UnitFamily.swap_ge_quad` (in `QuarticSwap`) |
| `boundTwo` | `- a * L`, written out |

Deleted, with the module `PathGap.Sector.QuarticDefect`: `kappa`, `gammaC`, `slPart`, `sum_slPart`, `quadA`, `quadB`, `sum_quadA`, `sum_quadB`,
`UnitFamily.sum_partial_ge`, `UnitFamily.trace_left`, `UnitFamily.sum_quad_left`, `UnitFamily.sum_quad_right`, `UnitFamily.sum_sq_quad_left`,
`UnitFamily.sum_sq_quad_right`, the fields `nonneg_S`, `nonneg_A` of `QuarticBounds`, and the lemmas that only these used.
## One contracting block for general windows (26 Dec 2026)

The middle part of `WindowsKDesign` has a new proof. The form of the statement is the same; its constants are different.

| constant | new definition | old definition |
|---|---|---|
| `NarbP` | `arbNordR + arbNcon` | `NarbLvl = arbNordR + midJ k * arbNlvlP` (Misc) |
| `etaArbP` | `etaArb` | `etaArbLvl = min etaArb etaLvl` (Misc) |

New in `Results/ConstantsInternal`: `arbNcon`. The definitions `lvlM`, `lvlS`, `lvlK`, `lvlAc`, `lvlA`, `lvlN`, `arbNlvlP`, `etaLvl` moved from there to
`Misc/Designs/StrongKDesign/PairLevels/ConstantsStatement`, next to `NarbLvl` and `etaArbLvl`. Theorems of `Misc` that used the old values name
`NarbLvl` and `etaArbLvl`, except `ArbBlocksKGapP` and `ArbWindowsKGapP`, which hold with the new `NarbP` and `etaArbP`.

| old module | new module |
|---|---|
| `Designs/Strong/Additive/HigherMoments/Criteria/{Levels, CellCoherence, CellCost, Coherence, WitnessBlocks, WitnessLength, WitnessWeight, Constants, FromLevels}` | the same names in `Misc/Designs/StrongKDesign/PairLevels/` |
| `Designs/KCopies/Pairs/{LocalPairs, NoPair, PairInsertion, PairSupport, Pinching, Sectors}`, `Designs/KCopies/Averages/RegionSplit` (lemmas that only the removal of pairs uses) | `Misc/Designs/StrongKDesign/PairLevels/SectorLemmas` |

| moved declaration | new file |
|---|---|
| `middleWinAt_of_entropy` | `Designs/Strong/Additive/HigherMoments/Criteria/ReversedCircuit` |
| `etaArb_le_one` | `Designs/Constants/AnyGraph` |
| `hsN_chanList_le_hsN` | `Designs/KCopies/HilbertSchmidt/Sweep` |
| `CohLeR`, `coh_const_le` | `Misc/Designs/StrongKDesign/PairLevels/Coherence` |

| old name | new name |
|---|---|
| `NarbP_le_NarbR`, `NarbP_pathGap_le_NarbR` | `NarbLvl_le_NarbR`, `NarbLvl_pathGap_le_NarbR` |
| `etaArbP_eq_etaArb`, `etaArbP_le_etaArb`, `etaArbP_le_etaLvl`, `etaArbP_pos` | `etaArbLvl_eq_etaArb`, `etaArbLvl_le_etaArb`, `etaArbLvl_le_etaLvl`, `etaArbLvl_pos` |
| `reEtaMid_le_etaArbP`, `mc_log_inv_etaArbP`, `mc_etaArbP_le_one` | `reEtaMid_le_etaArbLvl`, `mc_log_inv_etaArbLvl`, `mc_etaArbLvl_le_one` |

`hsContr_sweeps` allows any gates between the sweeps. `middleWinAt_largeP`, `middleGSweep_explicitP` and `middleGSweep_pathGapP` assume `2 ≤ k`.
Deleted: `cohStep_of_condExp`, `cohStep_of_winCoh`, `lvlA_nonneg`, `arbNordR_le_NarbP`, `etaArbP_le_one`.
## Random edges: constants polynomial in `k` (26 Dec 2026)

The theorems for random edges of a graph follow from `sErrLe_of_seed_polyK` and `matchedLogPoly_of_aFwdLe`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/Design`). `P = randomEdgePolyC q = 10¹² (1 + log q)³`, `rowA k n ε = k log(2k) log(2nk/ε)`.

Statements in `Results/` that changed under the same name:

| statement | count | earlier count |
|---|---|---|
| `RandomEdgeMatchedErrDivNConst` | `625 P k log²(2k) T₂` | `1250 middleC q k T₂` |
| `RandomEdgeExpansionConstCasc` | `2 P (E/h) rowA k n ε` | `350 middleC q k (E/h) log(n/ε)` |
| `RandomEdgeExpansionDegConstCasc` | `P (d/h) n rowA k n ε` | `350 middleC q k (d/h) n log(n/ε)` |
| `RandomEdgeStarConstCasc` | `2 P n rowA k n ε` | `350 middleC q k n log(n/ε)` |
| `RandomEdgeDiamConstCasc` | `2 (1 + q²) (mcS q + P) k log(2k) E (diam G + log(2k/ε))` | `6 (1 + q²) (mcS q + 1) middleC q k E (diam G + log(1/ε))` |

The old counts for stars and in terms of the diameter are not kept; those for edge expansion are `randomEdgeExpansion_middleC` and
`randomEdgeExpansionDeg_middleC` (`Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/CascProof`). Deleted: `parErrLe_of_relIidDesignLe`.

Moved, with the same names:

| old module | declarations | new module |
|---|---|---|
| `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph` | `randomEdgePolyC` | `Results/Constants` |
| `Results/Constants` | `middleC` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/CascProof` |
| `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph` | `RandomEdgeMatchedLogConstCasc`, `RandomEdgeMatchedDegAnyConstCasc` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/CascProof` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Design` | `middleC_pos`, `matchedLog_of_aFwdLe`, `matchedDegAny_of_aFwdLe`, `randomEdgeMatchedLogConstCasc`, `randomEdgeMatchedDegAnyConstCasc` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/CascProof` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount` | `depthCasc_core` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/CascProof` |
| `Results/ConstantsInternal` | `rsAS`, `rsC0`, `rsMuInv`, `rsZ0`, `rsY` | `Misc/Designs/StrongKDesign/RandomEdge/SingleStatement` |
| `Results/ConstantsInternal` | `maCQ`, `maCL`, `maCY` | `Misc/Designs/StrongKDesign/RandomEdge/CutStatement` |
| `Results/ConstantsInternal` | `mlAK`, `mlA`, `mlAMK`, `mlMidCK` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/ConstStatement` |
| `Designs/Constants/PairDefectStatement` (deleted) | `rsL`, `rsEta`, `rsNQ` | `Misc/Designs/StrongKDesign/RandomEdge/SingleStatement` |
| `Designs/Constants/PairDefect` | `rsAS_nonneg`, `rsC0_pos`, `forty_le_rsMuInv`, `rsMuInv_pos`, `rsZ0_pos`, `rsY_pos`, `rs_mu`, `amax_lt_rsL`, `rsL_div_le`, `term1_rs`, `term2_rs` | `Misc/Designs/StrongKDesign/Tools/BellDefect/SingleConst` |
| `Designs/Model/MinCutStatement` | `rcNQ` | `Misc/Designs/StrongKDesign/RandomEdge/CutStatement` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountDefs` | `rcN0` | `Misc/Designs/StrongKDesign/RandomEdge/CutStatement` |
| `Designs/KCopies/Step3RegionsToAll/IntervalBlocks` (deleted) | `Drel_latIndepCE_univ_le_blocks`, `Drel_haarCE_le_blocks` | `Misc/Designs/StrongKDesign/Tools/BellDefect/BlockGlue` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Step3RegionsToAll/BlockSums` | `static_blocks`, `haarCE_le_family`, `haarCE_le_family_mix` | `Misc/Designs/StrongKDesign/Tools/BellDefect/SingleStatic` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/MixedDecay` | `sd_static`, `qsec_decay_of_family_cap` | `Misc/Designs/StrongKDesign/Tools/BellDefect/SingleDecay` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Mixed` | `term1_rc`, `qsec_cut_of_cap` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/CutQSector` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/NoGlobalPair` | `ml_qblk` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/CutQSector` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Step4PairsAreRare/Growth` | `growth_gap_pos`, `growth_gap_le_one`, `re_trace_latPair_gateCE_of_not_cross`, `growth_cross_arith`, `re_trace_latPair_gateCE_cross_le`, `re_trace_latPair_avgGateCEw_le`, `re_trace_latPair_univ_annChanW`, `latPair_annChanW_growth`, `growth_transient_le`, `bellK_annChanW_le_of_weight`, `bellK_annChanW_cap_of_weight` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/Growth` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountArith` | `midTmin_scale`, `ma_log_scale`, `ma_le_abs_mul`, `arbLam_scale`, `arbLam_le_maCL`, `log_rsZ0_le_maCQ`, `rsL_le_maCY`, `maCQ_nonneg`, `maCL_nonneg`, `maCY_ge`, `rcN0_le` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/Counts` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Arith` | `mlK`, `mlK_spec`, `mlT0`, `ml_count` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/Arith` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Middle` | `one_le_log_mlDelAt`, `matchedLog_middleK` | `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/MiddleAt` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountTools` | `ex_log_le` | `Misc/Designs/Architectures/RandomEdges/Depth` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/ExpanderStatement` (deleted) | all | `Misc/Designs/Architectures/RandomEdges/MatchedExpanderCascStatement` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/Expander` (deleted) | all | `Misc/Designs/Architectures/RandomEdges/MatchedExpanderCascProof` |
| `Designs/Strong/Additive/HigherMoments/RandomEdges/ExpanderLower` (deleted) | `me_lower` | `Misc/Designs/Architectures/RandomEdges/MatchedExpanderLower` |
## Sweeps in any order at degree `q² + 1` (26 Dec 2026)

| statement | new form | old form |
|---|---|---|
| `DiameterDesign`, part (ii), `Δ = q² + 1` | consecutive sweeps that each fire every edge exactly once (`Tiled R (FiresOnce G)`), in any order, which may differ from sweep to sweep; constant `C(q, Δ)` | one `LayeredSweep G χ B₀` repeated `R` times; constant `C(q, Δ, χ)` |
| `RepeatedSweepDesign` | the same hypotheses, every `Δ`; constant `C(q, Δ)` | one `LayeredSweep G χ B₀` repeated; constant `C(q, Δ, χ)` |
| `DiameterSweeps` | the same hypotheses, `Δ ≤ q² + 1`; constant `C(q, Δ)` | one `LayeredSweep G χ B₀` repeated; constant `C(q, Δ, χ)` |

A layered sweep fires every edge once: `LayeredSweep.firesOnce`, now in `Designs/Model/LayeredSweep`.

| old name | new name |
|---|---|
| `StrongKDesign.IntervalProj.FiresOnce` (in `Misc/Designs/StrongKDesign/IntervalProj/SweepContraction`) | `StrongKDesign.FiresOnce` (in `Designs/Model/LayeredSweepStatement`) |
| `Diam.repeated_below` | `Diam.sweeps_below` |
| `Diam.block_contract` | `Diam.sweep_contract`, for one sweep and the potential `Diam.aheadMass` |

Deleted: the module `Designs/Strong/Additive/SecondMoments/Sweeps/DiamRestart` (`lyapunov_pow`, `lyapunov_tail`, `pow_entry_nonneg`,
`restart_contracts`) and, in `StrongKDesign.Diam`, `exists_layers`, `second_le_first`, `trace_le`, `sweep_two_le`, `ex_sum`, `cTwo`,
`cU`, `ex_ind_le`, `ex_ind_after`, `ind_step_self`, `Simple.sublist`.
## Lower bounds from a cut and from a distance (26 Dec 2026)

The bound from one cut compares the outcomes of a swap test for two inputs with the same Haar value, and the bound from a distance follows a
one-site Pauli operator through the circuit exactly, by the voter chain. Both constants improve.

| statement | now | earlier version |
|---|---|---|
| `RandomEdgeForwardBounds` (cut), and with it `RandomEdgeLower` | `(1/4) (E/b) log(1/ε)` | `(1/24) (E/b) log(1/ε)` |
| `RandomEdgeLowerComplete` | `(n/8) log(1/ε)` | `(n/48) log(1/ε)` |
| `RandomEdgeLowerStar` | `((n−1)/4) log(1/ε)` | `((n−1)/24) log(1/ε)` |
| `RandomEdgeDiameterBound`, and with it `RandomEdgeLower` | `(log 2 / 4) (E/D) diam G` | `(log 2 / 8) (E/D) diam G` |
| `RandomEdgeLowerPath` | `(log 2 / 8) (n−1)²` | `(log 2 / 16) (n−1)²` |
| `NestedCutsDesign`, `NestedCutsGraphSum`, `NestedCutsSum` | `(log 2 / 3) E ∑ 1/B_i`, `(log 2 / 3) ∑ 1/b_i` | `(E/10) ∑ 1/B_i`, `(1/10) ∑ 1/b_i` |
| `NestedCutsGraphUniform`, `NestedCutsUniform` | `(E/(2B)) (f y − f x)`, `(f y − f x)/(2b)` | `(E/(4B)) (f y − f x)`, `(f y − f x)/(4b)` |
| `cut_lower_of_parErrLe`, `graph_cut_lower_of_parErrLe` | `(1/2) (1 − c)^t ≤ ε` | `(3/10) (1 − c)^t ≤ ε` |
| `one_le_of_parErrLe` | for `ε < 1/2` | for `ε < 3/10` |
| `log_le_of_parErrLe` | `log(1/ε) ≤ 4 c t` | `log(1/ε) ≤ 24 c t` |
| `cone_lower_general` | `1 − 1/q² − ε` | `1 − 1/q − ε` |
| `cone_lower_dist` | `(log 2 / 4) (E/d) dist(x, y)` | `(log 2 / 8) (E/d) dist(x, y)` |
| `cone_lower_log`, `cone_lower_dist_exp`, `cone_lower_diam_exp` | additive constant `log 2` | additive constant `log 4` |

`graph_log_lower_of_parErrLe`, `cone_lower_diam` and `mc_lower` keep their constants `1/24`, `log 2 / 8` and `36`; the sharper versions are
`graph_log_lower_quarter`, `cone_lower_diam_quarter` and `diam_add_log_le`. `influence_lower_set` also states what its experiment measures.

| old name | new name |
|---|---|
| module `Designs/CutBounds/OneCutNorm` | `Designs/CutBounds/WallOperator` |
| `cone_error_lower` | `one_sub_le_hit` |
| `sum_schedWeight_potential_le`, `sum_schedWeight_coneSites_le` | `annVoter_potential_le`, `hit_mul_pow_dist_le` |
| `NestedCutsProof.sum_level_step_le`, `quarter_le_reach`, `reach_mul_le` | `annVoter_level_step_le`, `half_le_hit`, `hit_mul_le` |
| `NestedCutsProof.sum_coneSites_le_mul`, `sum_coneSites_le_add` | `annVoter_pow_apply_le_mul`, `annVoter_pow_apply_le_add` (`Designs/TwoCopies/Criteria/RandomEdgeLyapunov`) |
| `ConeLower.{sum_agree, siteOp_mul_apply, mul_siteOp_apply, IsTriv, isTriv_embedGate}` | the same names in `StrongKDesign.StrongRelativeOrder` (`Designs/LowerBounds/StrongRelativeOrder/SiteTest`) |
| `ConeLower.siteOp` | `StrongDesign.siteOp` |
| `ConeLower.{siteOp_mul_siteOp_apply, embedGate_eq_sum, commute_embedGate}` | the same names in `StrongKDesign.StrongRelativeOrder` (`Designs/LowerBounds/StrongRelativeOrder/CutProof`) |
| `StrongRelativeOrder.coneSites_of_uncrossed` | `isTriv_conj_circuit_of_uncrossed` |

Deleted with the old proofs: `hsForm*`, `pow_mul_le_moment`, `wall_arith`, `wall_proj_le`, `survival_le`, `wallDev*`, `wallZ*`,
`haarCE_wallDev`, `gateCE_wallDev`, `trace_one_sub_wallOp`, `wallTest_adv` (one cut); `coneSites`, `isTriv_circuit_conj`, `coneVec`, `coneTest`,
`parProb_coneTest*`, `haarLaw_coneTest_le`, `haar_normSq_conj_pauli`, `zAt` and their lemmas (distance).

## Gate count and weak depth from one exponential moment (26 Dec 2026)

The gate count and the depth of weak designs both use the sum of the swap signs of the `n` sites, with a bound on its exponential moment
that holds for every list of gates. The gate count therefore holds for every error below 1 (`gateCount_general`), and its rate improves.
`Designs/LowerBounds/WeakDepth/Statement.lean` and `WeakDepthNecessary` are unchanged.

| statement | now | earlier version |
|---|---|---|
| `GateCountLower`, `gateCount_of_weakErrLe` | `n (log n − 9) / (4 log((q² + 1)/2)) ≤ L` | `n (log n − 9) / (4 log(q² + 1)) ≤ L` |
| `MatchingDepthLower`, `matchingDepth_of_weakErrLe` | `(log n − 9) / (2 log((q² + 1)/2)) ≤ T` | `(log n − 9) / (2 log(q² + 1)) ≤ T` |
| `GateCount.sum_accept_haar_le` | Haar accepts with probability at most `2 e^{−g²/(16V)}` | at most `1/5` |
| `GateCount.le_sum_accept` | the circuit accepts with probability at least `1 − e^{−g²/(16V)}` | at least `3/5` |

| old name | new name |
|---|---|
| module `Designs/CutBounds/CollisionTest` | `Misc/Designs/StrongKDesign/RandomEdge/Matched/CollisionTest` |
| `WeakLower.{gateKernel_nonneg, gateKernel_off, gateKernel_on}` | the same names in `StrongKDesign.RelativeMixed` (`Designs/LowerBounds/RelativeMixed/Proof`) |

Deleted with the old proofs: `GateCount.{sum_siteDeg, gval*, one_div_le_gval, prod_le_pull, stepL_sq_sub_le, variance_char_le,
variance_sites_le, sum_siteSum_signLaw, sum_siteSum_sq_signLaw, haarSum, haarSum_le, le_sum_pow_siteDeg}`; the module
`Designs/LowerBounds/WeakDepth/Chain` with the lightcones (`cone*`, `layersCone`, `exists_packing`) and the weights of diagonal Pauli strings
(`dmass*`, `suppIn*`, `kappa`, `rho`); in `Designs/LowerBounds/WeakDepth/Proof` the law of the measured strings (`ket0`, `lawAvg_zsq`,
`haarLaw_zsq`, `pLaw`, `moment_pLaw`, `collStat`, `circuit_moment`, `gam`, `weakLowerExp_le` and their lemmas).
## The chosen schedule for 2-designs from a spanning tree (26 Dec 2026)

The statement `TwoDesignChosen` is unchanged. Its proof uses the families (a site and its children) of a breadth-first tree in place of connected
tiles: new modules `Designs/Graphs/FamilyWeights` and `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Families`.

| old module | new module |
|---|---|
| `Designs/Graphs/ConnectedTiles` | `Misc/Designs/Architectures/Expander/Tiles` |
| `Designs/Graphs/ConnectedTilesDefs` | `Misc/Designs/Architectures/Expander/TileDefs` |
| `Designs/Graphs/TileQuotient` | added to `Misc/Designs/Architectures/Expander/Quotient` |
| `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Tiles` | deleted |

| old name | new name |
|---|---|
| `Chosen.spans_blockEdges` | `Chosen.spans_fam` |
| `Chosen.exists_params` | `Chosen.exists_repetitions` |
| `Chosen.TileRound.round_contract`, `Chosen.TileRound.tile_tail` | `Families.Phi_contract`, `Families.families_tail` |
| `Moving.Fires`, `Moving.Fires.out_le`, `Moving.fires_gate` | `Moving.gate_out_le` |

`Chosen.GoodRound` has the factor 3 in place of 2, asks for a connected gate list (`IsWindow`) in place of `CoversG`, and says nothing about the
reversed round. In `Designs/TwoCopies/WeightFunction/MovingWeights`, `flow_le`, `list_le`, `window_le`, `below`, `pot` and `pot_contract` are about gates
on sites; the arguments `st`, `W`, `p` and `Q` of the general form are gone. `ex_finset_sum` (private in
`Designs/TwoCopies/Criteria/InfluenceDecay`) is now in `Designs/TwoCopies/VoterReduction/Coins`.

Deleted: the structure `Chosen.TileRound` with its lemmas, the structure `Chosen.Params` with its lemmas, `Chosen.tileRho`, `Chosen.tileRho_bounds`,
`Chosen.connIn_pair`, `Chosen.exists_colouring`, `Chosen.shuf_flatMap`, `Chosen.round_small`, `Chosen.round_large`, `Chosen.blockGates_reverse`,
`Chosen.Shuf.reverse`.

## The entropy modulus from concavity (26 Dec 2026)

| name | old bound | new bound |
|---|---|---|
| `Rqc.vnEntropy_loewner_log` (moved from `RqcLean/Entropy/Klein` to `RqcLean/Entropy/Basic`) | `(b/a − a/b) log d` | `(1 − a/b) log d` |
| `Variance.Modulus`, and the hypothesis of `Variance.g_lipschitz` | `(b/a − a/b) M` | `(1 − a/b) M` |
| `Variance.g_lipschitz` | `8εM / ((1 − ε)(1 − (2ε/(1 − ε))²))` | `4εM / (1 − ε)` |
| `Variance.var_S_logSq` | `138 t ε² log² d / d` | `35 t ε² log² d / d` |

The statements `TheoremVar1` and `TheoremVar1Final` in `Misc/ExactEntropy` keep the constant 138. Deleted: `Rqc.entAbsDev_le_two_log`.

## The Casimir lower bound from the weight of one entry (26 Dec 2026)

| old name | new name |
|---|---|
| module `RqcLean/Haar/Weingarten/CasimirSpread` (`le_casimir_of_weight`, `hsRe_genAct_sub`) | `RqcLean/Haar/Weingarten/CasimirBound` |
| `Rqc.Weingarten.sum_lt_sub_ge` | `Rqc.Weingarten.sum_abs_sub_ge` |

`Rqc.Weingarten.casimir_weight_ge` is about `∑ a, lam a ^ 2 + ½ ∑ a, ∑ b, |lam a - lam b|` (written with both sides doubled) for any weight `lam`; it
was about `∑ a, lam a ^ 2 + ∑ a < b, (lam a - lam b)` for an antitone `lam` on a linear order, where the two expressions agree. Deleted:
`Rqc.Weingarten.{genAct_genAct_of_highest, weight_le_of_highest, casimir_eigenvalue_eq}`.

## The half moment of the log-free variance bound from the exact formula (26 Dec 2026)

`LogFree.EdG_le` and `LogFree.Gam3` are unchanged. The input on `tr X^{1/2}` is `LogFree.sqrt_mul_E_halfTr_le` with `LogFree.E_invZSq_le`
(`Monitored/ExactEntropy/LogFree/HalfMoment.lean`).

| old | new |
|---|---|
| module `ExactEntropy/LogFree/StepMh` (`Emhn_le`, `P1_mhn_le`, ...) | deleted; `ExactEntropy/LogFree/HalfMoment` |
| module `ExactEntropy/Tools/SqrtResolvent` (namespace `SqrtResolvent`) | deleted |
| `LogFree.mhn` and its lemmas (`LogFree/Normalised`) | deleted; `LogFree.halfTr`, not normalised by the trace, and `LogFree.invZSq` |

Changed statements, same names: `LogFree.centring`, `LogFree.dG_le_P`, `LogFree.dGm_le_P_mat`, `LogFree.gam_scalar`. Deleted as unused:
`LogFree.log_sq_le_sqrt`, `LogFree.specSum_spectral`, and from `LogFree/Scalar` `ylog_sq_le`, `w`, `w_half_ge`, `mhalf`, `muhalf`, `nash_half`,
`bern_step`, `ode_step`, `betaH`, `inv_sqrt_taylor`, `gammaH`, `c1H`, `betaH_le`, `gamma_le`, `c1_ge`, `lam_le`, `ch_ge`, `bracket_le`.

## Random perfect matchings, two queries in the same direction, one class at a time (26 Dec 2026)

The bound follows one class of the partition behind `sameVal` through a layer (`Designs/TwoCopies/Criteria/ClassValue`, `oneClassVal`), and
the connectivity criterion `mean_sameVal_le_of_crossesCuts` uses the same lemma. `TwoDesignPerfectMatchings` is unchanged.

| statement | now | earlier version |
|---|---|---|
| `MatchingSameDirection`, `matchingSameDirection` | advantage at most `(n − 1) ρ^T` for even `n ≥ 2` and all `T` | at most `2 (n − 1)² ρ^T` for even `n ≥ 10` and `T ≥ 1` |

| old module | new module |
|---|---|
| `Designs/TwoCopies/LabelChain/{GateLists, EdgeCoupling, TotalVariation}` | `Misc/Designs/Sharpenings/LabelChain/` (same file names) |
| `Designs/Strong/Additive/SecondMoments/Matchings/Sharp/{SameMoments, SamePairs, SameLayer}` | `Misc/Designs/Sharpenings/MatchingsHoles/` (same file names) |
| `Designs/Strong/Additive/SecondMoments/Matchings/Sharp/SameInequality` | the lemmas still used (`labM2`, `labM4`, `flipProb_le`) are in `Misc/Designs/Sharpenings/MatchingsHoles/SameLayer` |

| old name | new name |
|---|---|
| `labelKernel_matchingBlock`, `labelKernel_matchingBlock_rev`, `labelKernel_matchingSchedule`, `labelKernel_matchingSchedule_rev`, `everyTouched_matchSched` (`Matchings/Sharp/SameDirection`) | the same names in `Misc/Designs/Sharpenings/MatchingsHoles/SameDirection` |
| `StrongDesign.SharpLower.sum_halves` (real values) | `StrongDesign.sum_halves` (any commutative monoid, `Matchings/MatchingLayer`) |
| `classSet`, `Crossed`, `numClasses_joinGates_add_le` (private in `Designs/TwoCopies/Criteria/SameValue`) | private in `Misc/Designs/Sharpenings/Connectivity` |

Deleted with the old proof: `spinOn_congr`, `abs_rest_sub_le`, `siteBound`, `potP`, `sum_siteBound`, `layer_typeP`, `meanPot`, `cubic_nonneg`,
`potC*`, `potB*_nonneg`, `labM6`, `meanPot_eq`, `meanPot_le`, `fibSum_potP`, `labelMoment_six`, `layerMean_typeP`, `layerMean_edgeBound`,
`matchingRate_mem`, `edge_after_layers`, `sum_pos_sector_sub_matching_le`.

## Theorem A for the noisy chain with one budget (26 Dec 2026)

The statements `TheoremA_a`, `TheoremA_b`, `TheoremA_entropy_a`, `TheoremA_entropy_b`, `HierExists` and `MuExists` are unchanged, and so are the
definitions `hA` and `hB`. The proof treats both cases together: it assumes a budget `(v + γ) ∑_{s<t} (1 − γ)^s ≤ H` and uses induction on the order of
the moment, for one system with small errors (`Apriori.SmallErr`). There is no Euler scheme and no hierarchy for products of moments.

| old module | new module |
|---|---|
| `Noisy/TheoremA/ProductHierarchy`, `Noisy/TheoremA/ProductRecursion`, `Noisy/TheoremA/ChainVsEuler`, `Noisy/TheoremA/EulerVsExact` | deleted; `Noisy/TheoremA/MomentProof` does not need them |

| old name | new name |
|---|---|
| `NoisyA.ChainVsEuler.{errScale, errScale_nonneg, Delta_le_errScale, vg_le_errScale, errScale_le}` | the same names in `NoisyA.Rates` |
| `NoisyA.ProductRecursion.mt_mono` | `NoisyA.mt_mono` (`ChainMarkov`) |
| `NoisyA.IsHier.{le_stat, le_exp, le_four_exp}` | `NoisyA.IsHier.le_catalan` (`m_n ≤ Cat_{n-1} m_2^{n-1}`), `IsHier.le_of_budget`, `hier_family_le` |
| `NoisyA.Apriori.{apriori, apriori_a', apriori_b'}` | `NoisyA.Apriori.Emt_le_of_budget` |
| `NoisyA.MomentProof.{bound_a, bound_b}` | `NoisyA.MomentProof.moment_claim` |
| `NoisyA.MomentProof.limits` | `NoisyA.MomentProof.errScale_tendsto` (second half), `eventually_smallErr` |
| `Rqc.{rec_stat, contr_le, tri_gronwall_unif, tri_gronwall_fin, fin_bound_le_exp, tri_gronwall_linear_unif, tri_gronwall_linear_fin}` | `Rqc.rec_budget` |

Deleted from `Noisy/TheoremA/Hierarchy`: `eulStep`, `eul`, `eul_succ`, `eulStep_eq`, `eul_zero`, `eul_one`, `eul_basic`, `eul_nonneg`,
`hB_eul_nonpos`, `statSup_super`, `eul_le_stat`, `noiseSup`, `hA_noiseSup`, `eul_le_noiseless`, `eul_le_noiseless_exp`; from `HierODE`: `expSup`,
`hasDerivAt_expSup`, `hA_expSup`, `one_le_expSup`, `expSup_le_succ`, `expSup_super`; from `Apriori`: `pos_of_trace`, `chain_step`, `boundA`,
`boundB`, `one_le_boundA`, `one_le_boundB`, `apriori_a_of`, `apriori_b_of`; from `ChainMarkov`: `mtProd` and its lemmas; from `MomentProof`:
`pair_mem_PW`, `single_mem_PW`, `final_bound`, `small_rates`.

## Random matchings: designs from the relative-error theorems (26 Dec 2026)

`MatchingRelDesign` is unchanged. Its proof takes the burn-in from `relMatching`; it does not count disjoint windows.

| old module | new module |
|---|---|
| `Designs/Strong/Relative/Matchings/Windows` (`matchAvg_fail_le`, `matchAvg_noWindow_le`, `permAvg_noCross_sq_le`, `failInd`, ...) | deleted |

Deleted from `Designs/Strong/Relative/Matchings/Design`: `formAvg_scheduleLaw`, `formAvg_matching_le`.

`aFwdLe_matchLaw_small` (few sites, additive error) is unchanged. It follows from `matchingRelDesign_all` and
`ApproxDesign.IsStrongRelativeDesign.isStrongDesign`: relative error `ε` implies additive error `ε / 2`. Deleted with its old proof:
`tv_matchOut_le`, `matchOut_natural` (`Matchings/SmallSystems`), `trace_matchOut` (`Matchings/SetAverages`).

## Matchings of conflicts without the factor 2 (26 Dec 2026)

A block has at least as many conflicts as it has pairwise disjoint gates in conflict (`matching_le_wallCost`). The constant of
`TwoDesignBrickwork` and `TwoDesignBrickworkWindows` is `34 D² L`; it was `67 D² L`.

| old | new |
|---|---|
| module `Designs/TwoCopies/ConflictCounts/MatchingConflicts` | `runC`, `runC_nil`, `runC_cons`, `runC_shift` in `Misc/Designs/StrongDesign/Theorem3bRun`; `Thm3b.matching_le_conflicts` (without the factor 2) in `Misc/Designs/StrongDesign/WallBasic` |
| `StrongDesign.card_le_two_mul_minConf` (`ConflictCounts/WallCost`) | `StrongDesign.matching_le_wallCost` (`ConflictCounts/Conflicts`) |

Deleted: `StrongDesign.exists_runC_eq_minConf`, `Thm3b.isConflict_step_iff`, `Thm3b.card_filter_mem_le_one`.

## Hypercube blocks from pairwise averaging (26 Dec 2026)

`HypercubeWall` and `TwoDesignHypercube` are unchanged. The proof compares the conflict count with pairwise averaging along the gates
(`Designs/TwoCopies/ConflictCounts/PairAveraging`: `pairAvg`, `listAvg`, `AveragesWithin`, `mul_min_card_le_wallCost`).

Deleted from `StrongDesign.Hypercube` (`Designs/Strong/Additive/SecondMoments/Sweeps/HypercubeWall`): `GDisj`, `LOut`, `confCount`,
`isConflict_iff`, `isConflict_congr`, `layer_aux`, `LayerSpec` and its lemmas, `hcLayer_spec`, `Bs`, `fib`, `gg`, `Phi` and their lemmas,
`sum_split`, `step_base`, `sum_cb_le`, `phi_le_minConf`, `phi_full`, `minConf_hypercube`, `flp_bit_ne`.

## Lower bound from many cuts by conditioning on the gates (26 Dec 2026)

The statements `manyCuts_lower`, `lowDegree_lower`, `lowDegree_lower_maxDeg` and `classes_log_le` are unchanged. The proof conditions on the list of
gates and counts the sets that no gate crosses; it uses the site swap test and the exponential tail bound of the gate-count lower bound.

| statement | now | earlier version |
|---|---|---|
| `card_le_of_parErrLe` | `card · ρ² ≤ 3600` | `card · ρ² ≤ 4000/3` |

| old place | new place (names unchanged) |
|---|---|
| `Designs/CutBounds/ManyCuts`: `wallOp_mul_wallOp`, `wallOp_univ`, `siteAnti`, `patSet`, `signLaw`, `siteTest` and their lemmas; `haar_mean`, `haarSwap_le_one`, `haarSwap_le` | `Designs/CutBounds/SiteTest` |
| `Designs/LowerBounds/GateCount/Proof`: `sum_filter_le_of_variance`, `sum_sub_le_tv`, `sum_filter_le_exp`, `listState` and its lemmas, `tv_siteTest_le` | `Designs/CutBounds/SiteTest` |
| `Designs/LowerBounds/ErrorDependence/SwapMean`: `gateOp_sub`, `gateOp_haarSwap`, `pull_cons_sub`, `haarSwap_le_pull` | `Designs/CutBounds/SiteTest` |
| `Designs/LowerBounds/GateCount/Sign`: `gateOp`, `pull`, the chain `flipP`, `stepL`, `evL`, and the exponential moment `char`, ..., `evL_exp_char_le` | `Designs/CutBounds/SignChain` |

| old name | new name |
|---|---|
| `StrongKDesign.ScaleChain.sum_deg_eq` (any finite type) | `StrongKDesign.sum_deg_eq` (`Fin n`, `Designs/CutBounds/ManyCuts`) |
| `GateCount.evL_exp_siteSum_le` | `GateCount.evL_exp_sum_le` (any family of disjoint sets) |

Deleted with the old proof: from `CutBounds/SignChain` the lemmas on `Qe` (`sum_nbr_eq_two_mul_bd`, `deg_le_card_edgeFinset`, `lazy`, `QeL`,
`monotone_Qe`, `iterate_Qe_*`, `Qe_sum_le`, `sum_iterate_Qe_le`, `Qe_one`, `sum_split_le`, ...) and the second-moment chain (`signOp`, `splitI`,
`signOp_variance_le`, ...); from `CutBounds/SwapOperators`: `trace_wallOp_avgGateCEw`, `trace_wallOp_annChanW`; from `CutBounds/ManyCuts`:
`circuit_mean`, `circuit_variance`, `pow_mul_le_iterate_Qe`, `iterate_Qe_haarSwap`, `mean_diff_ge`, `mean_diff_sq_le`; from
`LowerBounds/GateCount/Sign`: `evL_const`, `siteSum_eq_sum`, `evL_exp_siteSum_eq`.

## The entropy variance with the later gates fixed (26 Dec 2026)

`ThetaFree.cvar_step_le`, `ThetaFree.pvar_le_steps`, `ThetaFree.hs_Dinc_le`, `ThetaFree.D_hs_le` and all constants are unchanged. The proof of
`cvar_step_le` applies the Poincaré coupling to the entropy at fixed later gates, after removing its linear part, and then averages over these gates.

| old module | new module |
|---|---|
| `ExactEntropy/ThetaFree/RUpperGrad` | deleted; `ExactEntropy/ThetaFree/EntropyPath` (`remS`, `gradR`, `pathGrad_remS`, `var_remS_le`) takes its place |
| `ExactEntropy/Tools/SchurTest` | deleted; the bound for the logarithm term is in `ExactEntropy/ThetaFree/Increment` |

| old name | new name |
|---|---|
| `SchurTest.logterm_hs_le` | `ThetaFree.logterm_hs_le`, without the hypothesis `C ≤ ε` |
| `SchurTest.{schur_weight_le, schur_bound}` | `ThetaFree.log_sandwich_le` (`tr((log B − log A) A (log B − log A) B) ≤ ‖B − A‖₂²`) |
| `ThetaFree.{unitary_one_add, conj_add_smul, conj_sub_smul}` (`StepVar`) | the same names in `EntropyPath`, stated with `cj u C` |
| `ThetaFree.mink_two` (`Assembly`) | the same name in `StepVar` |
| `ThetaFree.int_Phi_le` | `ThetaFree.int_Dinc_sq_le` (one fixed frame `F`) |
| `ThetaFree.var_RR_le` | `ThetaFree.var_frame_le`, `ThetaFree.var_average_le` |

Deleted: `Cu` and `cj_eq_Cu` (use `Rqc.cj u C`), `Nst`, `hR`, `RR`, `GammaR`, `hs_pb` and the lemmas about them; from `Gradient`: `gradPk`,
`continuous_gradPk_integrand`, `continuousOn_gradPk`, `trace_mul_gradPk`, `Nw_gradPk_le`, `jensen_N`; from `StepVar`: `mint_conjTranspose`,
`gradPk_herm`, `Zbar_herm`, `trace_Zbar`, `trace_Zbar_sq_le`, `int_ellR_sq`, `push_Nst`, `Phi`, `Phi_eq`, `Phi_nonneg`, `hsp_sq`, `continuous_hsp`.

## Relative error in the sector (1, 1): one bound for every set (26 Dec 2026)

`mixedCutBound` and `chainRelLower` are both read off `RelativeMixed.mean_avoid_le` (`Designs/LowerBounds/RelativeMixed/Proof`), the bound on
the probability that the voter model started from the complement of `A` avoids `T ⊆ A`. The statements are unchanged.

| old name | new name |
|---|---|
| `StrongKDesign.mixedChoi` (`Designs/LowerBounds/RelativeMixed/Proof`) | the same name in `Misc/Designs/LowerBounds/RelErrorForms` |
| `ChainWall.sum_circuitKernel_inside` (one site) | `RelativeMixed.sum_inside_circuitKernel` (any set) |
| `ChainWall.mean_inside_le` | `RelativeMixed.mean_avoid_le` |

Deleted with the old proofs: from `RelativeMixed` the quadratic forms `continuous_entry`, `entryFun`, `continuous_entryFun`, `mk_integral`,
`quad_eq`, `quad_integral`, `mixedChoi_haar`, `quad_haar`, `integrable_entry`, `mixedChoi_rand`, `quad_rand` (use `IsLawOf.secRelUpper_iff`),
and the counting of Pauli strings `gateKernel_nonneg`, `gateKernel_off`, `gateKernel_on`, `card_le_sum_gate`, `sum_gate_inside`, `imass`,
`imass_nonneg`, `le_imass`, `le_sum_integral`; from `ChainWall`: `mem_inside_singleton`, `suppMap_eq_singleton_iff`.

## The log-free variance bound: second moment from the third (26 Dec 2026)

The bound on `E m̃₂` follows from that on `E m̃₃` by `m̃₂² ≤ m̃₃`, without a one-step analysis of `m̃₂`; the pointwise bound on `d G` splits the square
with weights `5`, `5/4`. The constants in `Gam3` and `VS3` (in `ExactEntropyStatement` and in `LogFree`) get better.

| statement | now | earlier version |
|---|---|---|
| `Gam3 d τ` | `48 (1+τ) e^{6.65 τ/d}` | `56.44 (1+τ) e^{6.65 τ/d}` |
| `VS3 d ε τ` | `τ Gam3 d τ (1 + 2.12 ε)²/d²` | `τ Gam3 d τ (1 + 2.04 ε)²/d²` |
| `LogFree.Em3n_le` | `E m̃₃ ≤ e^{6.65 τ/d} (1 + 1.6285 τ)²` | `E m̃₃ ≤ 1.732 (1+τ)² e^{6.65 τ/d}` |
| `LogFree.Em2n_le` (`LogFree/StepM3`) | `E m̃₂ ≤ e^{6.65 τ/d} (1 + 1.6285 τ)` | `E m̃₂ ≤ e^{0.125 τ/d} (1 + τ/(1−ε)²)` |

Other changed statements, same names: `LogFree.Em3n_le_prod`, `LogFree.centring`, `LogFree.dG_le_P`, `LogFree.dGm_le_P_mat`, `LogFree.gam_scalar`,
`LogFree.Gam3_ge`, `LogFree.kappa0_le`, `LogFree.scalar_bound`, `Variance.Pointwise.term_pw` (weights as parameters), `ExactEntropyStatement.gLim`.

| old name | new name |
|---|---|
| module `ExactEntropy/LogFree/StepM2` | `ExactEntropy/LogFree/StepTools` (the lemmas that do not concern `m̃₂`) |
| `LogFree.frame_facts` | `LogFree.re_trace_Gam_sq_le_one` (only `tr Γ² ≤ 1`) |
| `LogFree.dG_centred` | `Variance.Pointwise.dG_centred`, with weights as parameters |
| `LogFree.iter_quad` | `LogFree.iter_sq` |
| `LogFree.m2_to_M` | `LogFree.exp_mul_le_Gam3` |

Deleted from `LogFree`: `m2_scalar`, `re_trace_quad`, `m2n_path_le`, `m2_final`, `P1_m2n_le`, `Em2n_le_prod`, `m2n_one`, `m2n_step_centred`,
`trace_add_sq`, `re_trace_GMGM_nonneg`, `b3fn`, `b3_le`, `m3_poly_le`, `beta2_le`.

## The mean entropy against its limit by a derivative in τ (26 Dec 2026)

`EulerMaclaurin.EDbound_tilde` and `EulerMaclaurin.EDbound` are unchanged. The proof compares derivatives in `τ`
(`EDgap`, `phiRem` in `ExactEntropy/EulerMaclaurin`) and does not use the Euler-Maclaurin formula. The core file
`RqcLean/Analysis/EulerMaclaurin` is unchanged and has no user.

| statement | now | earlier version |
|---|---|---|
| `MeanChannel.gap`, `MeanChannel.comparison` | `E D̂_t − EulerMaclaurin.EDEM τ d` | `E D̂_t − Brownian.EDhatB d τ` (equal, by `Brownian.ED_brownian`) |

| old place | new place |
|---|---|
| `EulerMaclaurin.EDbound` (`ExactEntropy/EulerMaclaurin`) | `ExactEntropy/EulerMaclaurinJ` (same name) |
| `DBounds.DBounds_hasDerivAt_g`, `DBounds_integral_expNeg` (private) | `EulerMaclaurin.hasDerivAt_g_tau`, `integral_exp_neg_mul` (`ExactEntropy/EulerMaclaurin`) |
| `ExactEntropy/Brownian/Model` (namespace `Brownian`) | deleted |

Deleted from the namespace `EulerMaclaurin`: `EDbound_of_integral_bound`, `iteratedDeriv_four_g_nonpos`, `integral_abs_g4_eq`,
`integral_abs_g4_le`, `iteratedDeriv_four_g_bound`, `g4_bound`, `g_one`, `iteratedDeriv_g_zero`, `iteratedDeriv_{one, two, three, four}_g`,
`hasDerivAt_iteratedDeriv_g`, `continuous_iteratedDeriv_g`, `g2`, `g3`, `g4`, `hasDerivAt_g1`, `hasDerivAt_g2`, `hasDerivAt_g3`, `R`,
`hasDerivAt_R`, `R_nonneg`, `R_le`.

## Finite-`d` against limiting first-order profile with a cruder constant (26 Dec 2026)

`Main.main_eps4`, `main_eps4_all`, `main_eps2`, `main_eps2_all` and the propositions `Theorem3`, `Theorem3'`, `Theorem4` are unchanged.
The proof of the profile comparison bounds `|f''|` and the correction sum termwise, without the sign change of `f''`.

| statement | now | earlier version |
|---|---|---|
| `Profiles.abs_Phi_add_phiC_le` | `|φ_d − φ| ≤ τ(2.6 + τ/4)/d²` | `≤ τ/(2d²)` |
| `Profiles.PhiGap.trap_bounds` | `|S − φ/τ| ≤ (1/2 + τ/4)/D²` | `−1/4 ≤ D²(S − φ/τ) ≤ 1/8` |
| `AllTau.absorb4` | `16 ≤ d`, `c ≤ τ(2.6 + τ/4)`; `c` does not occur on the right | `1 ≤ d`, any `c ≥ 0`; `(P(1+log d) + c)²/(2d⁴)` on the right |
| `AllTau.d4_coeff_le` | `P²(1+L)²/2 + K̃ ≤ 9(1+τ)⁴(1+L)²` | `(P(1+L) + τ/2)²/2 + K̃ ≤` the same |
| `Main.main_eps4_phi` | the right-hand side of `main_eps4` | `(P(1+log d) + τ/2)²/2` in place of `P²(1+log d)²/2` |
| `Main.main_eps2_phi` (`Misc`) | `≤ 15.4ε² + R′(τ)/d³`, from `main_eps4_phi` | the same plus `τε/(2d²)`, from `main_eps2` |

New: `PhiGap.abs_f2_le`, `abs_cell_le`, `abs_Q_le`; `FirstOrderTerm.eps4_rhs_le` (`Misc/EntropyRates/FifthPowerRemainder`, a step of the proof of
`main_eps2`). Deleted from `Profiles.PhiGap`: `integral_f2`, `f1_zero`, `f1_one`, `cell_upper`, `cell_lower`, `neg_f1_le`, `f2_nonpos_of_le_one`,
`xi`, `xi_facts`, `integral_pos_neg_parts`, `sum_Icc_sq`, `Sw_nonneg`, `sumB_sub_Sw_ge`.

## 26 December: relative error with `k + log n`

`relCount` in `Results/Weak/Relative/HigherMoments` is now `k * min (log (2k)) n + log (2k) * log n + log (1/ε)`; the theorems that use it
keep their names. The old count is `mergeCount` in `Misc/Designs/Sharpenings/Merge/EveryCircuitStatement`.

The start of the merging proof is new (`Merging/LowerCopy`, `CopyRecursion` and `CopyChannels`, which use
`RqcLean/Haar/Weingarten/FirstCopyTwirl`), and `singlesP_le_of_start` replaces `singlesP_le_of_scales`, `singlesP_le_of_steps` and
`singlesP_le_of_windows`. Deleted with the old start: `StartConst` and its lemmas, `exists_startConst`, `startConst_relKappa`,
`iter_start_le`, `iter_phase_one`, `iter_phase_one_step`, `iter_phase_one_scales`, `iter_log_le`, `natCast_le_three_mul_count`,
`LawScales.unit_third_le`.

## Random edges, factor `log log n`: polynomial in `k` (26 December 2026)

`RandomEdgeMatchedLogLog` has the count `100 randomEdgeLogLogC q · k log²(2k) (1 + log(1 + log n)) T₂` in place of an existential constant
`C(q, k)`. New next to it: `RandomEdgeSharpLogLog`. The proofs are in
`Designs/Strong/Additive/HigherMoments/RandomEdges/LogLogPolynomialInK/`; the modules left in `LogLog/` hold the lemmas that both this proof and the
earlier one use.

| deleted | in its place |
|---|---|
| `LogLog/{Design, FromEngine, Links, StartState}`: `matchedLogLog_middle`, `matchedLogLog_of_aFwdLe`, `EngineStmt`, `ml_qblk_of_decay` | `LogLogPolynomialInK/{Design, Middle}`: `aFwdLe_of_seed_logLog`, `matchedLogLogSum_of_aFwdLe` |
| `LogLog/Scales/{Engine, EngineCore}`: `engine_decay` | `LogLogPolynomialInK/Engine`: `engine_decay_explicit` |
| `LogLog/Scales/Weights`: `exists_weightHyp` | `LogLogPolynomialInK/Weights`: `exists_weightHyp_explicit` |
| `potential_step`, `change_of_scale` | `LogLogPolynomialInK/LevelStep`: `level_step`, `level_change` |
| `scale_static` | `LogLogPolynomialInK/LevelBlocks`: `exists_levelBlocks`, `static_c` |
| `decayData_single` | `LogLogPolynomialInK/Instances`: `exists_treeData_oneKind` |

## Poincaré inequality for upper gradients, Euler–Maclaurin formula: moved to `Misc` (26 December 2026)

No main-line result uses them. Namespaces and declaration names are unchanged, and so is the body of `Rqc.PoincareU`.

| old | new |
|---|---|
| `RqcLean/Analysis/EulerMaclaurin` | `Misc/RqcLean/Analysis/EulerMaclaurin` |
| `RqcLean/Haar/Poincare/{Defs, Main, Mollifier, Smooth}` | `Misc/RqcLean/Haar/Poincare/` (same names) |
| `RqcLean/Haar/Poincare/Path`: `frobSq_diagonal`, `hs_exp_sub_one_le`, `hs_pathU_sub_le`, `hs_pathU_mul_IK`, `ug_path_slope`, `ug_path` | `Misc/RqcLean/Haar/Poincare/UpperGradientPath` |
| `varU`, `exists_bound` (`Poincare/Mollifier`) | `RqcLean/Haar/Poincare/Coupling` |
| `conjTranspose_exp_path`, `reTrCLM` (`Poincare/Smooth`) | `RqcLean/Haar/Poincare/Path` |
| `Monitored/ExactEntropy/Variance/{AffSq, LipschitzStep, LogSqBound, UpperGrad, ExpectedGradient}` | `Misc/ExactEntropy/Variance/` (same names) |
| the lemmas in these files that the main line uses: `step_swap`, `walk_setup`, `isUnit_det_of_BB`, `step_posDef`, `integrable_comp_step`, `WinReg` and its lemmas, `tower_W`, `var_telescope_W`, `IsSpectral.Pk`, `Pk_nonneg`, ... | `Monitored/ExactEntropy/Variance/SpectralWindows` |

## Random pairs: corollary on the main line, best constants in `Misc` (26 December 2026)

Statements that changed:

| statement | now | earlier version |
|---|---|---|
| `RandomEdgeAllToAllConstCasc` (`Results/Strong/Additive/HigherMoments/RandomEdges/Architectures`) | `2 randomEdgePolyC q · n k log(2k) log(2nk/ε)` gates, a corollary of `RandomEdgeExpansionConstCasc`; proof in `Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount` | `3·10⁷ (1 + log q)² n k log(2k) log(2nk/ε)` gates; `kDesignPairsSharp` is better |
| `RandomPairsLargeK`, `randomPairsLargeK` (`Misc/Designs/Sharpenings/PairsLargeK/`) | `KDesignPairsSharp`, `kDesignPairsSharp`: every `n ≥ 2`, count `pairsKCount` | `n ≥ 100 Λ` only |

Moved. Below, `RandomEdges/` is `Designs/Strong/Additive/HigherMoments/RandomEdges/` and `MatchedLog/` is
`Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/`.

| old | new |
|---|---|
| `RandomEdges/AllToAll/{Count, Decay, Middle, OneState, Ordinary, PairWeight}` | `Misc/Designs/Sharpenings/PairsLargeK/` (same names) |
| `card_bd_top`, `reE_top`, `reE_top_pos` (`AllToAll/Count`), `isEdgeConnected_top`, `reE_top_div`, `connected_top` (`AllToAll/Middle`), `permAvg_posEdge_eq` (`AllToAll/OneState`) | `RandomEdges/Law/CompleteGraph` |
| `mixChan_schedWeight`, `isMixWeight_sched`, `Drel_annChanW_le_of_mixId` (`AllToAll/Middle`) | `RandomEdges/Law/MixedChannel` |
| `locC_fifth`, `staticC_fifth`, `crossC_le`, `log_mqK_fifth` (`Matchings/Constants`), `mqB_fifth_le` (`AllToAll/Middle`) | `Misc/Designs/Sharpenings/PairsLargeK/Constants` |
| `setAvg_two_le_staticY` (`Matchings/OneState`) | `Misc/Designs/Sharpenings/PairsLargeK/OneState` |
| `RandomEdges/Step4PairsAreRare/{PatternLaw, Filter}`, `RandomEdges/Step8PairsBack/{SectorReduction, SectorStep}`, `RandomEdges/NoGlobalPair` | `MatchedLog/` (same names) |
| `RandomEdges/Middle` | `MatchedLog/BlockAccuracy` |

Deleted: `aFwdLe_allToAll_small`, `middleAllToAll`, `staticLe_lcC`, `mqC_fifth`, and the proof of the earlier count (`RandomEdges/AllToAll/Design`).

## Constant for random edges, polynomial in `k` (26 December 2026)

| name | new | old |
|---|---|---|
| `randomEdgePolyC q` (`Results/Constants`) | `2·10⁹ (1 + log q)²` | `10¹² (1 + log q)³` |
| the lower bound of `randomEdgePolyC q` (`PolynomialInK/Design`) | `le_randomEdgePolyC`: `2·10⁹ ≤ randomEdgePolyC q` | `ten_pow_le_randomEdgePolyC`: `10¹² ≤ randomEdgePolyC q` |

## Sweeps: one theorem for a general 2-design depth (27 December 2026)

`S/` is `Designs/Strong/Additive/HigherMoments/Sweeps/`.

Deleted, with the theorem that replaces each headline:

| deleted | use instead |
|---|---|
| `SweepSharpDesignPoly`, `sweepSharpDesignPoly`, `sweepSharpDesignPoly_of` (`S/Statement`, `S/DesignPoly`): seed accuracy `(ε/(2nk))^A` | `SweepSharpDesign`, `sweepSharpDesign`: seed accuracy `ε⁴/(160000 k⁶)`, constant `sweepC q g` |
| `MiddleSweepSharp`, `middleSweepSharp`, `middleSweepSharp_ge` (`S/MiddleStatement`, `S/Middle`) | `MiddleSweepSeed`, `middleSweepSeed` |
| `qs_bounds`, `gsM_le_log` (`Designs/KCopies/Step7CloseRecursion/Constants`) | `qsL_le`, `qsN_le`, `gsM_le` (`ConstantBounds` there) |

Also deleted: `qsec_sweep_sharp`, `qsecLe_sweep_sharp`, `one_le_qsN`, `polyBdd_gsP1`, `middleWinAt_sweeps_of_harm`, `pfW_le_log`,
`pfW_le_sq`, `PolyBdd` and its lemmas.

Changed: `headline_seed_log` (`S/RepeatedSweep`) is about the seed accuracy `ε⁴/(160000 k⁶)`; `log_le_rowA` moved from
`S/Architectures` to `S/RepeatedSweep`; `secLe_ordinary_sweepSharp` no longer states `24 ≤ ordSweepsC q g γ`.

## `k`-designs with additive error are coherent designs (27 December 2026)

`H/` is `Designs/Strong/Additive/HigherMoments/`. In `Results/Strong/Additive/HigherMoments/` every conclusion `IsStrongDesign ν k ε` about a
`k`-design is now `IsCoherentDesign ν k ε`: the experiment may choose the type of each query in superposition. `.isStrongDesign` gives the old
conclusion. The hypotheses on 2-designs are unchanged.

| changed | new form |
|---|---|
| `CascadeLift` | `S` has at least one gate; the conclusion is `IsCoherentDesign (circuitLaw q (cat S T)) k _`. Proof now in `Designs/KCopies/TwoHalves/Lift` |
| `RandomEdgeStrongOfParallel`, `RandomEdgeStrongTime` (`H/RandomEdges/CascadeStatement`) | `T' ≥ 1`; the conclusion is `IsCoherentDesign (randomEdgeLaw q w T') k _` |
| `RandomEdgeMatchedErrDivN`, `matchedLogPoly_of_aFwdLe`, `matchedLogLogSum_of_aFwdLe`, `matchedLog_of_le_inv`, `mc_two_sites` | the conclusion is `IsCoherentDesign`; `ApproxDesign.sErrLe_iidLawW_of_isStrongDesign` gives `SErrLe` |

| old | new |
|---|---|
| `sErrLe_of_middleWinAt` | `isCoherentDesign_of_middleWinAt` (`q ≥ 2`, `n ≥ 1`, `k ≥ 2`) |
| `sErrLe_of_seed_polyK`, `sErrLe_of_seed_logLog` | `isCoherentDesign_of_seed_polyK`, `isCoherentDesign_of_seed_logLog` |
| `sErrLe_matchLaw_of_aFwdLe` | `isCoherentDesign_matching_of_aFwdLe` |
| `headline_lawAvg_congr` | deleted; `circuitLaw_congr` is the same for `circuitLaw` |
| `ApproxDesign.avg_le_of_forall_le` | `Rqc.Cascade.FinLaw.avg_le_of_le` (`RqcLean/Channel/Cascade/SecondOrder`) |

## Theorem 19 and its consequences for every local dimension (29 December 2026)

`Theorem19` and the four statements below were for qubits only. They now hold for every `q ≥ 2`; the constants depend on
`q`.

| old | new |
|---|---|
| `StrongRelBrickworkQubits`, `strongRelBrickworkQubits` | `StrongRelBrickworkOrder`, `strongRelBrickworkOrder` |
| `strongRelBrickworkQubits_of_theorem19` | `strongRelBrickworkOrder_of_theorem19` |
| `StrongRelMatchingQubits`, `strongRelMatchingQubits` | `StrongRelMatchingOrder`, `strongRelMatchingOrder` |
| `StrongRelGridQubits`, `strongRelGridQubits` | `StrongRelGridOrder`, `strongRelGridOrder` |
| `RelBrickworkQubits`, `relBrickworkQubits` | `RelBrickworkLinear`, `relBrickworkLinear` |

## Merge of the public repository (29 December 2026)

Modules of the public repository `rqc-lean` (at e02f6246) that had no counterpart here. Everything else in it was already
here, under the names in the sections above, or is replaced as listed in the second table.

| public | here |
|---|---|
| `ApproxDesign.AdditiveStatement` | `Results.Definitions.AdditiveError` (definitions), `Results.Definitions.AdditiveEquivalence`, `Results.Weak.AdditiveFromRelative` |
| `ApproxDesign.Additive`, `ApproxDesign.ParallelTypes` | `Designs.ApproxDesign.Additive` |
| `ApproxDesign.Teleport`, `ApproxDesign.TraceNorm` | `Designs.ApproxDesign.Teleport`, `Designs.ApproxDesign.TraceNorm` |
| `ApproxDesign.LocalInvariance`: `LocallyInvariant`, `locallyInvariant_*` | `Designs.ApproxDesign.ProductInvariance`: `ProductInvariant`, `productInvariant_*` (`LocallyInvariant` is a condition on one site here) |
| `ApproxDesign.RoundTrip` | `Designs.Operational.AdditiveFromRelative` |
| `RqcLean.Matrix.FourthRoot` | `RqcLean.Matrix.Functions.FourthRoot` |

| public, not copied | here |
|---|---|
| `ApproxDesign.TwoQuery` | `Designs.Operational.{Strong, Relative, TwoQuery}` |
| `ApproxDesign.{CircuitStatement, Circuits, LowerBounds}`: circuit theorems restated with `IsStrongDesign`, `IsRelativeDesign` | the theorems that they restate, on the main line or in `Misc/Designs/`; the main-line bounds are stated with these definitions in `Results/` |
| `PathGap.Sector.QuarticDefect` and the longer proofs in `PathGap` | shorter proofs of the same theorems in `HigherMoment/PathGap/` |

## Boundaries of small sets (29 December 2026)

| old | new |
|---|---|
| `cutEdges` in `Results/LowerBounds/RelativeError` | same name, in `Designs/Model/GraphWeightStatement` |
| `hsN_partCE_add_le`, `hsN_regionCE_add_le`, `regionCE_cpLe_headTail`, `hsN_pullMap_head_tail`, `partCE_eq_regionCE_erase` (`Merging/LowerCopies`) | deleted; `hsN_partCE_le_dropCopies` (`Merging/CappedCopies`) replaces the first |
| `pullMap_eq_comp`, `isCP_pullMap`, `cpLe_pullMap`, `pullMap_smul`, `pullMap_id` in `StrongKDesign` (`Misc/Designs/StrongKDesign/BlockMiddle/GlueChain`) | in `Rqc` (`RqcLean/Channel/PullTwirl`) |
| `hsN_smul_real` (`Misc/Designs/StrongKDesign/IntervalProj/RegionBounds`) | `hsN_csmul` (`RqcLean/Entropy/Factorization/JensenShannon`) |
| `cutGates` in `Designs/LowerBounds/RelativeMixed/Statement` | same name, in `Results/LowerBounds/RelativeError` |
| `RelativeOrder.{flip, sum_filter_reW, card_adj, card_cross}` (`Designs/LowerBounds/RelativeInK/Proof`) | deleted; `sum_reW` and `cutW_reW` are taken from `Designs/Graphs/EdgeWeight` |
| `leftE`, `crossE`, `edgePot`, `window_claim_edges`, `window_claim_covers`, `mul_restCap_le_crossE`, `hsN_covers_le` (`Designs/Weak/Relative/HigherMoments/Criteria/Boundary`) | deleted; `crossMin`, `IsCrossingRun`, `hsN_stepChan_run_le` (`Steps/{CrossingWeight, RunGain}`) replace them |
| `sum_cutEdges_le`, `le_two_mul_degree`, `exists_covers_of_window`, `edgePot_nonneg` (same file) | deleted; `IsCrossingRun.le_two` replaces the second |
| `mem_leftE`, `card_leftE_nil`, `leftE_perm`, `leftE_eq_empty`, `leftE_inside`, `leftE_merge`, `card_leftE_split` (same file) | removed |

| changed | new form |
|---|---|
| `RelWindowsBoundary` | the condition on a window is `HasBoundary k h` (weights of its gates) in place of a graph `G` with `CoversG G`; the count has no factor `Δ`. The old form follows with `h / Δ` in place of `h` (`hasBoundary_of_coversG`) |
| `RelRandomEdgeBoundaryLower` | `n ≥ 3` in place of `cutW w A ≤ 1/2` |
| `RelMatchingOrderLower` | a second bound, `2 T log n`, for `n ≥ 3` |
| `CapGain` (`Merging/CappedRecursion`) | the potential may be different after every step |
| `exp_neg_two_mul_le` (`Designs/CutBounds/ManyCuts`) | for `w ≤ 2/3` in place of `w ≤ 1/2` |

## One theorem for independent steps (29 December 2026)

`HM/` is `Designs/Weak/Relative/HigherMoments/`. `RelIndependentSteps` (`Results/Weak/Relative/HigherMoments`, proof `relIndependentSteps` in
`HM/Steps/Proof`) is a statement on circuits with independent random steps. `RelKDesign`, `RelRandomEdge`, `RelRandomEdgeBoundary` and `RelWindowsBoundary`
follow from it (`HM/Steps/Corollaries`).

| statement | constant | before |
|---|---|---|
| `RelKDesign`, `EntryMomentsCircuit` | `2·10⁶` | `4·10¹¹` |
| `RelRandomEdge` | `2·10⁶` | `2·10¹²` |
| `RelMatching`, `RelMatchingRate` | `5·10⁶` | `3·10¹²`, `4·10¹²` |
| `BrickworkRelDesign`, `RandomPairsRelDesign`, `MatchingRelDesign` (burn-in term) | `5·10⁶`, `2·10⁶`, `10⁷` | `10¹²`, `2·10¹²`, `10¹³` |
| `StrongRelKDesign`, `GridBrickworkRelDesign` | `10⁷` | `2·10¹²` |
| `StrongRelRandomEdge`, `StrongRelRandomEdgeGraph` | `10⁷` | `10¹³` |
| `StrongRelRandomPairs` | `5·10⁶` | `5·10¹²` |

Since 30 December 2026 the statements in `Results/Weak/Relative/HigherMomentsBoundary`, except `RelRandomEdgeOrder`, have explicit
constants as well. Before, each said that for every `q` (and `D`) there is a constant `C > 0`. Now `q` (and `D`) are among the first
variables, and `2 ≤ q` (and `1 ≤ D`) among the hypotheses.

| statement | factor of the count |
|---|---|
| `RelRandomEdgeBoundary`, `RelWindowsBoundary`, `RelRandomPairsLinear` | `2·10⁶ log q` |
| `RelRandomEdgeMatchedCut` | `8·10⁶ log q` |
| `RelGridRandomEdge` | `4·10⁶ D² log q` |
| `RelGridBrickwork` | `8·10⁶ D² log q` |

| changed | new form |
|---|---|
| `RelWindowsBoundary` | in `HasBoundary` the weights of the gates may depend on the set `A` |
| `MergeRec` (`HM/Merging/Partitions`) | the weight of the merged partition is `mergeP a b = 1 - (splitLoss a + splitLoss b)`; after a failed merge the two sites of the gate form one block (`keepGateP`) |
| `potPhi` (`HM/Merging/Potential`) | sum of `log (potZ a)` over the block sizes `a`, a table of six numbers |
| `StepGain` (`HM/Merging/Iterate`) | for `0 ≤ a ≤ 1`, with the gain `r a / 58` per block |

| old | new |
|---|---|
| `HM/Merging/PathPair` | `Misc/Designs/Sharpenings/Merge/PathPair` |
| `relKappa_log_le` (`HM/Merging/InitialCost`), `le_two_mul_log`, `one_add_log_le` (`HM/Merging/Count`) | `Misc/Designs/Sharpenings/Merge/InitialCost`; the main line uses `log_relKappa_le` |
| `keepGateP`, `ValidP.keepGate` (`Misc/Designs/Sharpenings/Merge/{Statement, Recursion}`) | `HM/Merging/Partitions` |
| `symProj_inner_sub_ge`, `ProdSqLe.merge`, `RegionProj.corner`, `RegionProj.merge` (`Misc/Designs/Sharpenings/Merge/Merging`), `pairGapAt_mergeP` (`HM/Merging/SiteGap`) | `HM/Merging/BlockGap` |
| `CopyMaps` (`HM/Merging/CopyChannels`) | `HM/Merging/CappedRecursion` |
| `dropChan_annChanW` (`HM/RandomEdges/Boundary`), `hsN_annChanW_le_singles` (`HM/RandomEdges/UntouchedSites`) | `HM/RandomEdges/Proof`; both follow from the lemmas for `stepChan` by `annChanW_eq_stepChan` (`HM/Steps/Channel`) |
| `dropCopies_annChanW` (`HM/RandomEdges/Boundary`) | deleted; `(dropChan_annChanW ..).drop` |
| `cutW_eq_sum_ite`, `div_max_half_le` (`HM/RandomEdges/Boundary`) | `HM/Merging/CappedCuts`, `HM/Steps/Proof` |
| `iter_potPhi_perm`, `iter_potPhi_nonneg` (`HM/Merging/Iterate`) | `iter_potPhi_perm`, `potPhi_nonneg` (`HM/Merging/Potential`) |
| `matchOut_sandwich_of_counts` (`HM/Matchings/Proof`) | `matchOut_sandwich_of_hsN`; the hypotheses are the two norm bounds |
| `exists_removal_const` (`HM/Merging/CappedCopies`) | `hsN_partCE_le_dropCopies`, explicit constant |
| `profS`, `profLev`, `gainH`, `hsN_partCE_le_of_profile`, `exists_linProfile`, `exists_start_of_gain` (`HM/Merging/CappedRecursion`) | `levelSteps`, `levelAt`, `levelExcess`, `hsN_partCE_le_of_levels`, `start_of_levelGain`, `start_of_capGain` (`HM/Merging/LevelRecursion`), explicit constants |
| `CopyFamily`, `CopyFamily.singlesP_le`, `RateDecay` (`HM/Merging/CopyRecursion`), `CopyChan`, `NormFam`, `hsN_partCE_singlesP_le`, `hsN_partCE_singlesP_le_third` (`HM/Merging/CopyChannels`) | deleted with their files; use `DropChan` and `hsN_partCE_singlesP_le_of_rates`, `hsN_partCE_singlesP_le_of_rate` (`HM/Merging/{CappedRecursion, ManyRates}`) |
| `dropCopy_chanList`, `dropCopy_avgGateCEw`, `dropCopy_annChanW`, `copyChan_annChanW`, `dropCopy_matchOut`, `copyChan_matchOut`, `dropCopy_gateCE` | deleted; `DropChan` (`dropChan_annChanW`, `dropChan_matchOut`, `dropChan_stepChan`) replaces them |
| `SiteGap` and its lemmas, `threeCE_le`, `threeCE_improve` (`HM/Merging/SiteGap`) | deleted with the file; `RegionProj.merge` replaces them |
| `gateWt`, `GateWeights`, `Across`, `gatePot`, `window_claim_weights`, `hsN_window_le`, `capGain_window`, `exists_hsN_chanList_le` (`HM/Criteria/Boundary`) | deleted; `IsCrossingRun`, `crossMin`, `runPot`, `hsN_stepChan_run_le`, `capGain_stepChan_run`, `hsN_stepChan_le` (`HM/Steps/`) |
| `capGain_annChanW`, `exists_hsN_annChanW_le` (`HM/RandomEdges/Boundary`), `hsN_chanList_le` (`HM/Criteria/Proof`) | deleted; `hsN_stepChan_le` |
| `MergeRec.stepGain`, `iter_window_step`, `exists_window_prefixes`, `mul_nBlocks_le_sum_conflictBlocks`, `IsCutBoundE.lawScales`, `singleScale_count_le`, `relCount_le_of_le_three`, `relCount_nonneg`, `mul_min_le_relCount` | deleted, no users |
| `gateWt_*`, `exists_of_gateWt_pos`, `GateWeights.{pad, reverse, le_two, isWindow}`, `HasBoundary.exists_gateWeights`, `across_merge`, `across_split`, `sum_gateWt_le`, `mul_restCap_le_gateWt`, `exists_window_weights` (`HM/Criteria/Boundary`) | deleted; `IsCrossingRun` with `isCrossingRun_fixed`, `crossMin` and `mul_restCap_le_sum` (`HM/Steps/{Corollaries, CrossingWeight}`, `HM/Merging/CappedCuts`) replace the weights of the gates of a window |
| `gatePot_nonneg`, `gatePot_perm`, `merge_step_add` (`HM/Criteria/Boundary`) | deleted; `runPot_nonneg`, `hsN_partCE_stepAvg_le_of_merge` (`HM/Steps/RunGain`) |
| `dropChan_chanList` (`HM/Criteria/Boundary`) | deleted; `dropChan_stepChan` (`HM/Steps/Channel`) |
| `exists_split_half`, `IsCutBoundE.max_half` (`HM/RandomEdges/Boundary`) | deleted; `isRelativeDesign_stepSchedule_of` (`HM/Steps/Law`) for the two halves, `IsCrossingRun.max_half` |
| `potPsi`, `potPsi_*`, `one_le_potPsi`, `mergeP_comm`, `potPhi_singlesP` (`HM/Merging/Potential`), `potPsi_le_card` (`HM/Matchings/CopyRecursion`) | deleted; the table `potZ` with `one_le_potZ`, `le_potZ`, `potZ_le`, `potZ_merge_le` replaces `potPsi` |
| `removal_block_cost`, `removal_total_cost` (`HM/Merging/CappedCopies`) | `copies_block_cost`, `copies_total_cost`, explicit constants |
| `profLev_le`, `le_profLev`, `profS_profLev_le`, `profS_le`, `gainH_*` (`HM/Merging/CappedRecursion`) | `levelAt_le`, `le_levelAt`, `levelSteps_levelAt_le`, `levelSteps_le`, `levelExcess_*` (`HM/Merging/LevelRecursion`) |
| `sepInd_le_split`, `sepInd_split_le`, `sepSum_le_split`, `sepSum_split_univ_le` (`HM/Matchings/CrossingGain`) | `sepInd_le_keep`, `sepInd_keep_le`, `sepSum_le_keep`, `sepSum_keep_univ_le`, for the partition `keepGateP` |
| `RateDecay.*`, `exists_rateDecay`, `CopyFamily.{le_exp, le_decay, exists_start}`, `copy_pow_le`, `half_le_log_two_mul` (`HM/Merging/CopyRecursion`) | deleted with the file; `hsN_partCE_singlesP_le_of_rates` (`HM/Merging/ManyRates`) replaces the recursion they served |
| `CopyChan.*`, `copyChan_{id, gateCE, chanList}`, `normFam_mk`, `copyFamily_normFam` (`HM/Merging/CopyChannels`) | deleted with the file; `DropChan` replaces them |
| `siteGap_*`, `two_mul_overlap_le` (`HM/Merging/SiteGap`) | deleted with the file; `RegionProj.merge` (`HM/Merging/BlockGap`) replaces them |

## Windows of a fixed circuit, two copies (30 December 2026)

| statement | change |
|---|---|
| `RelativeDesignFixedSchedule` (`Results/Weak/Relative/SecondMoments`), `BlockEquilibration.DesignCorollary` | `log (2n/ε) / log ((q+1)²/(4q))` windows are enough; before, `(2/log ((q+1)²/(4q))) (log n + log (1/ε))` |
| `relErr_of_windows` (`Designs/TwoCopies/VoterReduction/ConnectedBlocksBridge`) | same change in the hypothesis; `sameTypeCount` and `SameTypeWindows` are as before |

## One-site twirls on two copies (30 December 2026)

| old | new |
|---|---|
| `TwoMat` (`Misc/Designs/ExactTwoDesigns/Basics`) and everything up to `ext_of_wallOp` in `Misc/Designs/ExactTwoDesigns/SiteTwirl` | `Designs/CutBounds/SiteTwirl` |
| `hsN_chanList_le_of_windows`, `hsN_chanList_sub_haarCE_le_of_windows` (`Designs/Weak/Relative/HigherMoments/Merging/WindowGap`) | same names; the hypothesis is the contraction of one window instead of a potential |

## Explicit constants for the average over one gate (30 December 2026)

The constants are `gateRootConst` and `siteGateConst`.

| old | new |
|---|---|
| `exists_gate_root_const_site` (`RqcLean/Haar/GateRoot`) | `gate_root_const_site`, for every `L ≥ gateRootConst G κ n C₁` |
| `GateRoot.exists_integral_le_scale` | `GateRoot.integral_le_scale`, with `GateRoot.scaleConst` |
| `LieAction.exists_integral_conj_le_site` (`RqcLean/Haar/Weingarten/GateAverage`) | `LieAction.integral_conj_le_site`, for every `L` above an explicit number |

## Anticoncentration and relative error: any layouts, and the minimum cut (30 December 2026)

`COL` is `Designs/Weak/Relative/SecondMoments/Collision`.

| statement | change |
|---|---|
| `AnticoncentrationRelative` (`Results/Weak/Relative/Anticoncentration`) | a list `Ws` of connected layouts, which may all be different; before, `m` copies of one layout `W`. Use `Ws = List.replicate m W` for the old form |
| `AnticoncentrationRelativeLayers` (same file) | added: a fixed sequence of layers, with the definition `layerGates` |
| `AnticoncentrationRelativeRandomEdges` (same file) | the count is `C (E/c) (1 + log⁺ (M/ε))` with `c` the minimum cut (`IsMinCut G c`); before, `C E (1 + log⁺ (M/ε))` |
| `BlockEquilibration.CollisionRelative` (`COL/Statement`) | a list of `L₀ + m` connected words; before, copies of one word |
| `BlockEquilibration.CollisionRelativeRandomEdges` (`COL/RandomEdges/Statement`) | `E/c` in place of `E`, for a `c`-edge-connected graph; `c = 1` is the old form |
| `looseRare_randomEdges` (`COL/RandomEdges/Loose`), `anticoncentrationRelativeRandomEdges_of` (`COL/RandomEdges/Circuit`) | same names, with `E/c` in place of `E` |
| `RandomEdges.relativeDesign_of_lengths`, `RandomEdges.abs_mean_kernel_le` (`COL/RandomEdges/Circuit`) | same names in the namespace `BlockEquilibration.Collision`, for any law of the edges and any real number `E` |

`AG` is `Misc/Designs/Sharpenings/AnticoncentrationGeneral`; no file of it is left.

| old | new |
|---|---|
| `AG/{Defs, RandomListing, UnitOrder, UnitWeight}` | `COL/Slices/{Defs, RandomListing, UnitOrder, UnitWeight}` |
| `AG/Slices` | `COL/Slices/CutCost` |
| `AG/TreeRounding` | `RqcLean/Graph/TreeRounding` |
| `AG/{GraphOrders, EdgeSlice}` | `COL/RandomEdges/{GraphOrders, EdgeSlice}` |
| `AnticoncentrationRelativeLayouts`, `CollisionRelativeWords` (`AG/Statement`) and their proofs (`AG/{LayoutCircuit, Words, Main}`) | `AnticoncentrationRelative`, `CollisionRelative`; proofs in `COL/{Circuit, Main}` |
| `AnticoncentrationRelativeLayers` and `layerGates` (`AG/Statement`), proof (`AG/LayoutCircuit`) | `Results/Weak/Relative/Anticoncentration`, proof in `COL/Layers` |
| `AnticoncentrationRelativeMinCut`, `CollisionRelativeMinCut` (`AG/Statement`) and their proofs (`AG/{MinCutCircuit, MinCutChain}`) | `AnticoncentrationRelativeRandomEdges`, `CollisionRelativeRandomEdges`; proofs in `COL/RandomEdges/{Circuit, Main}` |
| `looseRare_minCut`, `edgeStep_minCut_le`, `iterate_edgeStep_minCut_le`, `abs_mean_relDev_le_of_rate` (`AG/LooseMinCut`) | `looseRare_randomEdges` (`COL/RandomEdges/Loose`), `edgeStep_transient_le`, `iterate_edgeStep_le`, `abs_mean_relDev_le_of` (`COL/RandomEdges/Averages`) |
| `abs_mean_kernel_le_law`, `relativeDesign_of_lengths_real` (`AG/MinCutCircuit`), `exists_burn_in_minCut` (`AG/MinCutChain`) | `abs_mean_kernel_le`, `relativeDesign_of_lengths` (`COL/RandomEdges/Circuit`), `exists_burn_in` (`COL/RandomEdges/Main`) |
| `sum_map_eq_sum_count` (`COL/RandomEdges/Step`) | `COL/Slices/RandomListing` |
| lemmas of `COL/RandomEdges/Main` on averages over the schedule | `COL/RandomEdges/Averages`, namespace unchanged |
| `repeated`, `reverse_repeated`, `setAct_repeated_le`, `exists_words`, `relDev_repeated_append` and the other lemmas on powers of one word (`COL/Defs`, `COL/Main`) | deleted; `exists_words_weight`, `setAct_flatten_le`, `relDev_flatten_append` (`COL/Main`) |
| `reverse_map_repeated`, `mem_flatten_replicate` (`COL/Circuit`) | deleted; `reverse_map_flatten` |
| `unitList`, `colourWeight`, `exists_average_bound` and the lemmas on them (`COL/UnitAverage`, `COL/MainSteps`) | deleted; `exists_mixture_weight` (`COL/Slices/UnitWeight`) and `exists_unit_order` (`COL/Slices/UnitOrder`) |
| `abs_act_unitState_sub_le_average`, `abs_act_mixture_sub_le` (`COL/MainSteps`) | deleted; `exists_mixture_weight` |
| `guarded` and its lemmas, `iterate_le`, `cuts_cons_le`, `cuts_le_length` (`COL/Walks`) | deleted; `applySlices_le` (`COL/Slices/CutCost`) |
| `sep`, `sepPair`, `exists_order_graph`, `stepBound_edgeStep` and their lemmas (`COL/RandomEdges/Step`) | deleted; `exists_graph_orders` (`COL/RandomEdges/GraphOrders`) and `exists_sliceBound_edgeStep` (`COL/RandomEdges/EdgeSlice`) |
| `exists_burn_in`, `iterate_edgeStep_le`, `abs_mean_relDev_le_of` (`COL/RandomEdges/Main`), `LooseMean.cut_ge` (`COL/RandomEdges/Loose`) | same names with `E/c` (`COL/RandomEdges/{Main, Averages}`); `inv_edges_div_cut_le_cutW` (`COL/RandomEdges/CutProbability`) |
