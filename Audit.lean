import Designs
import ExactEntropy
import EntropyRates
import Noisy
import BrickworkGap
import PathGap
import BrauerLevels.Levels.Sharp
import BrauerLevels.Config.Moment
import BrauerLevels.Config.Jcomb
import BrauerLevels.Config.Split
import BrauerLevels.Generic.Basis
import BrauerLevels.Generic.ClosedForm

/-!
# Axiom audit (projects)

`lake build Audit` prints the axioms of every project theorem (`ExactEntropy`, `EntropyRates`, `Noisy`) that used to
carry a `#print axioms` line in its own file. Every report should read
`[propext, Classical.choice, Quot.sound]` (or a subset). The core library has its own audit file
`RqcLean/Audit.lean`, which `lake build RqcLean` compiles.
-/

-- EntropyRates/AllTau/Main.lean
#print axioms Main.main_eps4
#print axioms Main.main_eps4_envelope
#print axioms Main.main_eps4_all

-- EntropyRates/Covariance/Master1.lean
#print axioms Covariance.hasDerivAt_E_master1
#print axioms Covariance.hasDerivAt_psi_labL
#print axioms Covariance.hasDerivAt_psi_labL_zero

-- EntropyRates/Proof.lean
#print axioms ExactEntropyStatement.theorem4

-- ExactEntropy/Analysis/DClosedForm.lean
#print axioms DClosedForm.D_eq

-- ExactEntropy/CleanFromExplicit.lean
#print axioms CleanFromExplicit.cPivot_le
#print axioms CleanFromExplicit.clean_pivot

-- ExactEntropy/ConcLogFreeProof.lean
#print axioms ExactEntropyStatement.theoremConc3

-- ExactEntropy/EntropyIdentity.lean
#print axioms EntropyIdentity.entropy_identity
#print axioms EntropyIdentity.decomp0
#print axioms EntropyIdentity.abs_D_le

-- ExactEntropy/EulerMaclaurin.lean
#print axioms EulerMaclaurin.EDEM_exact

-- ExactEntropy/EulerMaclaurinJ.lean
#print axioms EulerMaclaurin.EDbound_tilde
#print axioms EulerMaclaurin.EDbound

-- ExactEntropy/Fluct/EntropyBounds.lean
#print axioms EntropyBounds.S_nonneg
#print axioms EntropyBounds.S_le_log
#print axioms EntropyBounds.integral_S_nonneg
#print axioms EntropyBounds.integral_S_le_log

-- ExactEntropy/Fluct/Process.lean
#print axioms Fluct.entropy_identity
#print axioms Fluct.det_floor
#print axioms Fluct.Λ0_nonneg
#print axioms Fluct.abs_Dhat_le_LA
#print axioms Fluct.zeta4_psi
#print axioms Fluct.Em2sq_le_process
#print axioms Fluct.varZ_le
#print axioms Fluct.Λ0_le_process
#print axioms Fluct.core
#print axioms Fluct.core_simple

-- ExactEntropy/Fluct/Scalar.lean
#print axioms Fluct.geom_le_arith
#print axioms Fluct.Λ0_le
#print axioms Fluct.V_le_Vb
#print axioms Fluct.zeta_nonneg_of_close

-- ExactEntropy/Fluct/VarZ.lean
#print axioms Fluct.intZsq_le

-- ExactEntropy/FluctSimple.lean
#print axioms FluctSimple.Phifl_simple

-- ExactEntropy/LogFree/MeanAllTau.lean
#print axioms LogFree.mean_vs_D_gen_tilde
#print axioms LogFree.ED_all_tau
#print axioms LogFree.mean_all_tau

-- ExactEntropy/LogFree/MeanIdentity.lean
#print axioms LogFree.mean_identity
#print axioms LogFree.mean_offset_le
#print axioms LogFree.mean_offset_le'

-- ExactEntropy/LogFree/HalfMoment.lean
#print axioms LogFree.cm_half
#print axioms LogFree.sum_halfP_pow_sq_le
#print axioms LogFree.psi_half_le
#print axioms LogFree.sqrt_mul_E_halfTr_le
#print axioms LogFree.E_invZSq_le

-- ExactEntropy/LogFree/Moments.lean
#print axioms LogFree.gam_scalar
#print axioms LogFree.EdG_le

-- ExactEntropy/LogFree/Normalised.lean
#print axioms LogFree.m2n_eq_mt
#print axioms LogFree.m3n_eq_mt
#print axioms LogFree.m2n_walk
#print axioms LogFree.m2n_sq_le_m3n
#print axioms LogFree.WinReg_m2n
#print axioms LogFree.WinReg_m3n
#print axioms LogFree.m2n_step
#print axioms LogFree.m3n_step
#print axioms LogFree.m3n_step_centred
#print axioms LogFree.re_trace_GGMGM_nonneg
#print axioms LogFree.P1_frame
#print axioms LogFree.m3n_frame
#print axioms LogFree.one_le_m2n
#print axioms LogFree.m3n_le

-- ExactEntropy/LogFree/Renyi.lean
#print axioms LogFree.renyi_lower
#print axioms LogFree.renyi_upper
#print axioms LogFree.dG_le_P

-- ExactEntropy/LogFree/Scalar.lean
#print axioms LogFree.kappa0_le
#print axioms LogFree.b1_le

-- ExactEntropy/LogFree/StepM3.lean
#print axioms LogFree.cubic_pathwise
#print axioms LogFree.m3n_path_le
#print axioms LogFree.P1_m3n_le
#print axioms LogFree.Em3n_le_prod
#print axioms LogFree.Em3n_le
#print axioms LogFree.Em2n_le

-- ExactEntropy/LogFree/VarianceBound.lean
#print axioms LogFree.var_S_logFree

-- ExactEntropy/MeanAllTauProof.lean
#print axioms ExactEntropyStatement.theoremMeanAllTau

-- ExactEntropy/MeanChannel.lean
#print axioms MeanChannel.mean_channel

-- ExactEntropy/MeanChannel/Process.lean
#print axioms MeanChannel.gap
#print axioms MeanChannel.comparison
#print axioms MeanChannel.mean_vs_D_gen
#print axioms MeanChannel.mean_vs_D

-- ExactEntropy/OneStep/PivotAlgebra.lean
#print axioms OneStep.pivA_quad_norm_le
#print axioms OneStep.pivA_topLeft_quad_norm_le
#print axioms OneStep.pivA_colAbove_normSq_le
#print axioms OneStep.pivA_pivot_identity
#print axioms OneStep.pivA_R_bounds
#print axioms OneStep.pivA_schurPivot_mem
#print axioms OneStep.pivA_cj_one_add
#print axioms OneStep.pivA_continuous_schurPivot

-- ExactEntropy/OneStep/PivotM1.lean
#print axioms OneStep.pm1F_bounds
#print axioms OneStep.m1P_rel
#print axioms OneStep.ρ₁P_term

-- ExactEntropy/OneStep/PivotRel.lean
#print axioms OneStep.pivot_rel
#print axioms OneStep.pivot_rel_log
#print axioms OneStep.ρmP_le
#print axioms OneStep.κρP_le_half

-- ExactEntropy/OneStep/Rel.lean
#print axioms OneStep.zeta_eq_zetaP
#print axioms OneStep.rel
#print axioms OneStep.rel_log
#print axioms OneStep.m1

-- ExactEntropy/OneStep/Zeta4Proof.lean
#print axioms OneStep.zeta4Facts

-- ExactEntropy/Theorem1Lim.lean
#print axioms ExactEntropyStatement.theorem1Lim

-- ExactEntropy/ThetaFree/Gradient.lean
#print axioms ThetaFree.Pk_eq_integral
#print axioms ThetaFree.EU_swap

-- ExactEntropy/ThetaFree/Increment.lean
#print axioms ThetaFree.D_split
#print axioms ThetaFree.S_diff_frame
#print axioms ThetaFree.Drel_frame_le
#print axioms ThetaFree.log_sandwich_le
#print axioms ThetaFree.logterm_hs_le
#print axioms ThetaFree.hs_Dinc_le
#print axioms ThetaFree.D_hs_le
#print axioms ThetaFree.trace_Y0_sq
#print axioms ThetaFree.q_le_one

-- ExactEntropy/ThetaFree/EntropyPath.lean
#print axioms ThetaFree.hasDerivAt_vnEntropy
#print axioms ThetaFree.pathGrad_remS
#print axioms ThetaFree.var_remS_le

-- ExactEntropy/ThetaFree/Scalar.lean
#print axioms ThetaFree.dGm_split_z23
#print axioms ThetaFree.Gbar_ge_two
#print axioms ThetaFree.Gbar_explicit
#print axioms ThetaFree.split_real_23

-- ExactEntropy/ThetaFree/StepVar.lean
#print axioms ThetaFree.var_frame_le
#print axioms ThetaFree.var_average_le
#print axioms ThetaFree.cvar_step_le

-- ExactEntropy/Tools/ChebSplit.lean
#print axioms ChebSplit.fluct
#print axioms ChebSplit.abs_integral_log_le'
#print axioms ChebSplit.abs_integral_DZ_le

-- ExactEntropy/Tools/ConfluentWeights.lean
#print axioms Spherical.cOne_hasDerivAt
#print axioms Spherical.cm_succ_hasDerivAt
#print axioms Spherical.Rfac_one'

-- ExactEntropy/Tools/DetFloor.lean
#print axioms DetFloor.neg_log_det_le
#print axioms DetFloor.det_floor
#print axioms LogRatioBound.logratio_bound

-- ExactEntropy/Tools/EulerMaclaurinKernel.lean
#print axioms EulerMaclaurin.phi_tail
#print axioms EulerMaclaurin.H_succ
#print axioms EulerMaclaurin.sum_inv_add_two

-- ExactEntropy/Tools/PivotPerturbation.lean
#print axioms PivotPerturbation.det_one_add_ne_zero
#print axioms PivotPerturbation.remainder_bounds
#print axioms PivotPerturbation.schurPivot_one_add_sub_one

-- ExactEntropy/Tools/PowerSumBounds.lean
#print axioms PowerSums.κ_le_eps

-- ExactEntropy/VarZBound.lean
#print axioms VarZBound.varZ_bound

-- ExactEntropy/Variance/SpectralWindows.lean
#print axioms Variance.tower_W
#print axioms Variance.var_telescope_W

-- ExactEntropy/Variance/Klein2.lean
#print axioms Variance.continuous_Gm_X
#print axioms Variance.mt_normEig
#print axioms Variance.Gbar_nonneg

#print axioms Variance.step_swap

-- ExactEntropy/Variance/Pointwise.lean
#print axioms Variance.Pointwise.G_le_Gbar
#print axioms Variance.Pointwise.dG_pointwise

-- ExactEntropy/Variance/Spectral.lean
#print axioms Variance.isSpectral_P1_step
#print axioms Variance.S_eq_Sm

-- ExactEntropy/Variance/Telescope.lean
#print axioms Variance.var_telescope
#print axioms Variance.tower
#print axioms Variance.pvar_eq

-- ExactEntropy/VarianceLogFreeProof.lean
#print axioms ExactEntropyStatement.theoremVar3_final

-- ExactEntropy/Walk/GramSchmidt.lean
#print axioms Walk.mult
#print axioms Walk.X_quad_bounds
#print axioms Walk.det_X

-- ExactEntropy/Walk/Moments.lean
#print axioms Walk.X_mem_specIn
#print axioms Walk.integrable_Dhat
#print axioms Walk.E_psi
#print axioms Walk.E_altRatio_trace_rpow
#print axioms Walk.E_trace_rpow
#print axioms Walk.EZ
#print axioms Walk.EZsq
#print axioms Walk.varZ
#print axioms Walk.zeta2_eq
#print axioms Walk.zeta11_eq
#print axioms Walk.Em2sq_exact
#print axioms Walk.hasDerivAt_psi_shift
#print axioms Walk.hasDerivAt_psi_first
#print axioms Walk.hasDerivAt_E_mul_trace_rpow
#print axioms Walk.hasDerivAt_E_trace_pow_mul_trace_rpow
#print axioms Walk.hasDerivAt_E_trace_rpow
#print axioms Walk.E_Dhat
#print axioms Walk.log_det_X

-- ExactEntropy/Walk/Process.lean
#print axioms Walk.X_posDef
#print axioms Walk.continuous_X

-- Noisy/BornTransfer.lean
#print axioms NoisyStatement.bornTransferProb
#print axioms NoisyStatement.bornTransferTV
#print axioms NoisyStatement.bornTransferExplicit
#print axioms NoisyStatement.bornTransferCrude

-- Noisy/Proof.lean
#print axioms NoisyStatement.theoremP
#print axioms NoisyStatement.theoremPineq
#print axioms NoisyStatement.theoremN1
#print axioms NoisyStatement.theoremN1explicit
#print axioms NoisyStatement.theoremN1start
#print axioms NoisyStatement.theoremN1startExplicit
#print axioms NoisyStatement.theoremN2
#print axioms NoisyStatement.corollaryN
#print axioms NoisyStatement.chainNonzero
#print axioms NoisyStatement.theoremN2'
#print axioms NoisyStatement.corollaryN'

-- Noisy/TheoremA/Apriori.lean
#print axioms NoisyA.Apriori.hA_mt_le
#print axioms NoisyA.Apriori.oneStep_le
#print axioms NoisyA.Apriori.Emt_succ_le
#print axioms NoisyA.Apriori.Emt_le_of_budget

-- Noisy/TheoremA/ChainMarkov.lean
#print axioms NoisyA.chain_succ_last
#print axioms NoisyA.integral_chain_succ
#print axioms NoisyA.measurable_Pstep
#print axioms NoisyA.chain_trace_re_pos_ae
#print axioms NoisyA.chain_trace_re_pos_ae_start
#print axioms NoisyA.measurable_mt
#print axioms NoisyA.mt_eq_logConvex
#print axioms NoisyA.mt_le_pow
#print axioms NoisyA.one_le_mt
#print axioms NoisyA.mt_mul_le
#print axioms NoisyA.mt_pow_le
#print axioms NoisyA.tower_mt

-- Noisy/TheoremA/EntropyProof.lean
#print axioms NoisyA.entropy_core
#print axioms NoisyA.entropy_of_budget
#print axioms NoisyA.entropy_b_of_moments
#print axioms NoisyA.entropy_a_of_moments

-- Noisy/TheoremA/Fluct.lean
#print axioms NoisyA.Fluct.fluct_pathwise
#print axioms NoisyA.Fluct.fluct_sq
#print axioms NoisyA.Fluct.fluct_sq'

-- Noisy/TheoremA/Frame.lean
#print axioms NoisyA.monC_bounds
#print axioms NoisyA.frame_monitor_bounds

-- Noisy/TheoremA/HaarExpectations.lean
#print axioms NoisyA.HaarExpectations.integral_trace_word
#print axioms NoisyA.HaarExpectations.integral_trace_noise
#print axioms NoisyA.HaarExpectations.integral_c1_CB
#print axioms NoisyA.HaarExpectations.integral_c2
#print axioms NoisyA.HaarExpectations.integral_cN
#print axioms NoisyA.HaarExpectations.integral_step2
#print axioms NoisyA.HaarExpectations.integral_re_step2
#print axioms NoisyA.HaarExpectations.abs_integral_re_step2_sub_le
#print axioms NoisyA.HaarExpectations.abs_integral_re_step2_sub_le_NF
#print axioms NoisyA.HaarExpectations.mt_eq_mtr
#print axioms NoisyA.HaarExpectations.integral_step2_pathwise
#print axioms NoisyA.HaarExpectations.abs_integral_step2_pathwise_sub_le

-- Noisy/TheoremA/HierODE.lean
#print axioms NoisyA.hierExists
#print axioms NoisyA.IsHier.unique
#print axioms NoisyA.IsHier.scale
#print axioms NoisyA.hier_family_eq
#print axioms NoisyA.IsHier.one_le
#print axioms NoisyA.IsHier.le_succ
#print axioms NoisyA.IsHier.le_catalan
#print axioms NoisyA.IsHier.two_le
#print axioms NoisyA.IsHier.abs_step_sub_le
#print axioms NoisyA.hier_family_le

-- Noisy/TheoremA/Hierarchy.lean
#print axioms NoisyA.hA_statSup

-- Noisy/TheoremA/MomentProof.lean
#print axioms NoisyA.MomentProof.step_pointwise
#print axioms NoisyA.MomentProof.moment_step
#print axioms NoisyA.MomentProof.moment_claim
#print axioms NoisyA.MomentProof.theoremA_b
#print axioms NoisyA.MomentProof.theoremA_a

-- Noisy/TheoremA/MuExists.lean
#print axioms NoisyA.MuEx.exists_measure_of_lists
#print axioms NoisyA.MuEx.aux_family
#print axioms NoisyA.MuEx.lists_of_theoremA
#print axioms NoisyA.muExists

-- Noisy/TheoremA/Normalise.lean
#print axioms NoisyA.Normalise.R2_eq
#print axioms NoisyA.Normalise.R2_nonneg
#print axioms NoisyA.Normalise.R2_le
#print axioms NoisyA.mt_succ_le_d
#print axioms NoisyA.integral_xi
#print axioms NoisyA.integral_xi_sq
#print axioms NoisyA.integral_xi_sq_mt
#print axioms NoisyA.integral_xi_mul_trace
#print axioms NoisyA.integral_xi_lmon
#print axioms NoisyA.integral_xi_sq_le
#print axioms NoisyA.abs_integral_xi_lmon_le
#print axioms NoisyA.integral_decomp
#print axioms NoisyA.integral_R2_mul_bounds
#print axioms NoisyA.abs_integral_xi_sub_le
#print axioms NoisyA.step3_bound

-- Noisy/TheoremA/OneStep.lean
#print axioms NoisyA.OneStep.trace_effStep_re
#print axioms NoisyA.OneStep.scalar_core
#print axioms NoisyA.OneStep.oneStep_rho
#print axioms NoisyA.OneStep.oneStep
#print axioms NoisyA.OneStep.lemma5

-- Noisy/TheoremA/Pathwise.lean
#print axioms NoisyA.effStep_kraus_herm
#print axioms NoisyA.trace_pow_unitary_conj
#print axioms NoisyA.pathwise_step1
#print axioms NoisyA.pathwise_zeroth
#print axioms NoisyA.pathwise_first

-- Noisy/TheoremA/Proof.lean
#print axioms NoisyA.theoremA_b
#print axioms NoisyA.theoremA_a
#print axioms NoisyA.theoremA_entropy_b
#print axioms NoisyA.theoremA_entropy_a

-- Noisy/TheoremA/Rates.lean
#print axioms NoisyA.Rates.errScale_le
#print axioms NoisyA.Rates.abs_vRate_sub_vB_le
#print axioms NoisyA.Rates.abs_vStar_sub_vB_le
#print axioms NoisyA.Rates.abs_vMix_sub_vB_le
#print axioms NoisyA.Rates.abs_vB_sub_vEff_le
#print axioms NoisyA.Rates.abs_vEff_sub_vRate_le
#print axioms NoisyA.Rates.abs_vStar_sub_vRate_le
#print axioms NoisyA.Rates.abs_vMix_sub_vRate_le
#print axioms NoisyA.Rates.sK_le
#print axioms NoisyA.Rates.gRate_le
#print axioms NoisyA.Rates.le_gRate
#print axioms NoisyA.Rates.abs_gEff_sub_gRate_le'
#print axioms NoisyA.Rates.abs_gPrime_sub_gRate_le
#print axioms NoisyA.Rates.abs_eta1_sub_gRate_le
#print axioms NoisyA.Rates.vRate_le
#print axioms NoisyA.Rates.vEff_le
#print axioms NoisyA.Rates.trace_Cstar_sq_div_le
#print axioms NoisyA.Rates.eps_eta_mul_le

-- Noisy/TheoremA/SpectralConvergence.lean
#print axioms NoisyA.SpectralConvergence.vNE_eq
#print axioms NoisyA.SpectralConvergence.mt_eq_sum
#print axioms NoisyA.SpectralConvergence.approx_det
#print axioms NoisyA.SpectralConvergence.approx_det_moments
#print axioms NoisyA.SpectralConvergence.prob_approx
#print axioms NoisyA.SpectralConvergence.entropy_prob
#print axioms NoisyA.SpectralConvergence.measure_Ioi_eq_zero_of_moments
#print axioms NoisyA.SpectralConvergence.mt_one_of_pos

-- Noisy/TheoremA/Tools/NoiseBounds.lean
#print axioms NoisyA.NoiseBounds.noise_pow_le
#print axioms NoisyA.NoiseBounds.noise_cross_le
#print axioms NoisyA.NoiseBounds.noise_add_le

-- Noisy/TheoremA/Tools/PolyMat.lean
#print axioms NoisyA.PolyMat.coeff_bound
#print axioms NoisyA.PolyMat.add_smul_pow
#print axioms NoisyA.PolyMat.trace_coef_one
#print axioms NoisyA.PolyMat.trace_coef_two
#print axioms NoisyA.PolyMat.IsPolyMat.mul
#print axioms NoisyA.PolyMat.IsPolyMat.pow
#print axioms NoisyA.PolyMat.poly_tail_le
#print axioms NoisyA.PolyMat.trace_re_tail_le
#print axioms NoisyA.PolyMat.IsPolyMat.trace_re_sub_le
#print axioms NoisyA.PolyMat.trace_re_add_smul_pow_tail_le

-- BrickworkGap/Coderanged/Proof.lean (arXiv 2411.13739)
#print axioms BrickworkGap.theorem34
#print axioms BrickworkGap.lemma59
#print axioms BrickworkGap.corollary33
#print axioms BrickworkGap.lemma28
#print axioms BrickworkGap.weingartenInv
#print axioms BrickworkGap.weingartenExistsUnique
#print axioms BrickworkGap.permStatesLinearIndependent
#print axioms BrickworkGap.gramFormula
#print axioms BrickworkGap.lemma28Labels
#print axioms BrickworkGap.not_linearIndependent_permState

-- PathGap: the theorems for `q ≥ 3`, without further hypotheses
#print axioms PathGap.threeSiteTheorem
#print axioms PathGap.gapTheorem
#print axioms PathGap.pathGapTheorem
#print axioms PathGap.brickworkTheorem
-- PathGap: components. `chainTheorem`, `brickworkChainTheorem` and `pathGapValue` have the three-site
-- bound as a hypothesis; `reductionTheorem` has the three-site bound at one order and `CasimirSectorBound` as
-- hypotheses. Both are proved for `q ≥ 3`.
#print axioms PathGap.chainTheorem
#print axioms PathGap.brickworkChainTheorem
#print axioms PathGap.pathGapAt_of_brickworkBound
#print axioms PathGap.sharpTheorem
#print axioms PathGap.pathGapValue
#print axioms PathGap.reductionTheorem
#print axioms PathGap.threeSiteBound_of_traceCriterion
#print axioms PathGap.traceCriterion_three
#print axioms PathGap.traceCriterion_five
#print axioms PathGap.casimirSectorBound_of_four_le
#print axioms PathGap.casimirSectorBound_three
-- PathGap/Qubit: `q = 2`, orders two and three; the lower bound `1/2` at three sites and order at least four
#print axioms PathGap.qubitBrickwork_low
#print axioms PathGap.qubitGap_low
#print axioms PathGap.pathGap_two_low
#print axioms PathGap.half_le_of_brickworkBound_three
-- PathGap/Qubit: `q = 2`, every order `t ≥ 2`, at least 16 sites
#print axioms PathGap.Qubit.opSystem_cliffordBound
#print axioms PathGap.Qubit.haarBound_of_layerForm
#print axioms PathGap.Qubit.labelCertificate_large
#print axioms PathGap.Qubit.qubitBrickworkLargeTheorem
#print axioms PathGap.Qubit.qubitGapLargeTheorem
-- PathGap/Qubit: `q = 2`, every order `t ≥ 2` and every length `n ≥ 2`; first the shorter chains, by length
#print axioms PathGap.Qubit.brickworkBound_three_half
#print axioms PathGap.Qubit.pairDefect_ge
#print axioms PathGap.Qubit.pairCertificate_four_252
#print axioms PathGap.Qubit.pairCertificate_four_234
#print axioms PathGap.Qubit.pairCertificate_five
#print axioms PathGap.Qubit.pairCertificate_six
#print axioms PathGap.Qubit.PauliSystem.haarBound_of_pairCertificate
#print axioms PathGap.Qubit.haarBound_of_jointForm
#print axioms PathGap.Qubit.brickworkBound_two_four
#print axioms PathGap.Qubit.brickworkBound_two_seven
#print axioms PathGap.Qubit.brickworkBound_two_eight
#print axioms PathGap.Qubit.brickworkBound_two_mid
#print axioms PathGap.Qubit.qubitBrickworkTheorem
#print axioms PathGap.Qubit.qubitGapTheorem
#print axioms PathGap.Qubit.qubitPathGapTheorem
-- PathGap/Qubit/FourSite: four qubits, the twirls over the sites {0,1} and {1,2,3}, every order
#print axioms PathGap.fourSiteTheorem

-- BrauerLevels/Levels (note §1; statements in BrauerLevels/Levels/Statement.lean)
#print axioms BrauerLevels.jEqSpan
#print axioms BrauerLevels.jAntitone
#print axioms BrauerLevels.jBot
#print axioms BrauerLevels.levelPartTop
#print axioms BrauerLevels.levelPartsOrthDecomp
#print axioms BrauerLevels.topLevelChar
#print axioms BrauerLevels.admissibleAdd
#print axioms BrauerLevels.admissibleComp
#print axioms BrauerLevels.admissibleSmul
#print axioms BrauerLevels.admissibleAdjoint
#print axioms BrauerLevels.levelsInvariant
#print axioms BrauerLevels.levelPartsInvariant
#print axioms BrauerLevels.topInvariant
#print axioms BrauerLevels.quotientTop
#print axioms BrauerLevels.levelPartCharpolyDvd
#print axioms BrauerLevels.levelPartCharpolyDvdSharp
#print axioms BrauerLevels.charpolyProd
#print axioms BrauerLevels.specSubset
#print axioms BrauerLevels.newSpecSubset
#print axioms BrauerLevels.rootMultiplicityTop

-- BrauerLevels/Config/Moment.lean (note §2.1; statements in BrauerLevels/Config/MomentStatement.lean)
#print axioms BrauerLevels.operatorTower_A2
#print axioms BrauerLevels.conjUAdmissible
#print axioms BrauerLevels.momentFinAdmissible
#print axioms BrauerLevels.momentAdmissible
#print axioms BrauerLevels.momentNewEigenvalues
#print axioms BrauerLevels.momentRootMultiplicityTop
#print axioms BrauerLevels.opTop_eq
#print axioms BrauerLevels.operatorTower_admissible
#print axioms BrauerLevels.opAdmissibleOne
#print axioms BrauerLevels.opAdmissibleAdd
#print axioms BrauerLevels.opAdmissibleComp
#print axioms BrauerLevels.opAdmissibleSmul
#print axioms BrauerLevels.opNewEigenvalues
#print axioms BrauerLevels.opRootMultiplicityTop
#print axioms BrauerLevels.momentFinNewEigenvalues
#print axioms BrauerLevels.momentFinRootMultiplicityTop

-- BrauerLevels/Config/{Tower,Jcomb,Split}.lean (note §2–3; statements in BrauerLevels/Config/Statement.lean)
#print axioms BrauerLevels.configObligationsHold
#print axioms BrauerLevels.configA2
#print axioms BrauerLevels.configTrEq
#print axioms BrauerLevels.configTrPtrace
#print axioms BrauerLevels.configInnerIota
#print axioms BrauerLevels.configIotaInjective
#print axioms BrauerLevels.configJcomb
#print axioms BrauerLevels.configJOne
#print axioms BrauerLevels.configTop
#print axioms BrauerLevels.configPadm
#print axioms BrauerLevels.splitProjComm
#print axioms BrauerLevels.splitSupInf
#print axioms BrauerLevels.splitOrth
#print axioms BrauerLevels.splitActive
#print axioms BrauerLevels.splitActiveImage
#print axioms BrauerLevels.splitPImage
#print axioms BrauerLevels.splitKill
#print axioms BrauerLevels.splitAlgebra
#print axioms BrauerLevels.wEqSpan
#print axioms BrauerLevels.uEqSpan

-- BrauerLevels/Generic (note §4, Theorem 4.1; statements in BrauerLevels/Generic/Statement.lean)
#print axioms BrauerLevels.genericF2
#print axioms BrauerLevels.genericDual
#print axioms BrauerLevels.genericBasisA
#print axioms BrauerLevels.genericProjDual
#print axioms BrauerLevels.genericBlockCfg
#print axioms BrauerLevels.genericGramOne
#print axioms BrauerLevels.genericGramBlock
#print axioms BrauerLevels.genericClosedForm
#print axioms BrauerLevels.genericClosedFormBeta
#print axioms BrauerLevels.genericY
#print axioms BrauerLevels.genericSum
#print axioms BrauerLevels.genericBasisBeta
#print axioms BrauerLevels.genericKernel
#print axioms BrauerLevels.genericEquivariance

-- StrongDesign (notes in Designs/TwoCopies/note/; statements in Designs/Model/TwoQueries/ and Designs/TwoCopies/)
#print axioms StrongDesign.theorem1Mixed
#print axioms StrongDesign.theorem1Same
#print axioms StrongDesign.haarPauliTwirl
#print axioms StrongDesign.circuitPauliTwirl
#print axioms StrongDesign.supportLumping
#print axioms StrongDesign.theorem2
#print axioms StrongDesign.gridDLightcone
#print axioms StrongDesign.gridDBrickworkDepthLower
#print axioms StrongDesign.omegaDegree
#print axioms StrongDesign.annealedReduction
#print axioms StrongDesign.theoremW
#print axioms StrongDesign.theoremWTau
#print axioms StrongDesign.sameTypeWindows
#print axioms StrongDesign.strongDesignUniversal
#print axioms StrongDesign.strongDesignBoundedDegree
#print axioms StrongDesign.theoremUVolTau
#print axioms StrongDesign.strongDesignRandomEdgeVol
#print axioms StrongDesign.annAdvantage_le_of_hit
#print axioms StrongDesign.exists_isDaryTree
#print axioms StrongDesign.mul_min_card_le_wallCost
#print axioms StrongDesign.hypercubeWall
#print axioms StrongDesign.lightconeLowerBound
-- random edges of the complete d-ary tree (statements in the Statement files of
-- Designs/Strong/Additive/SecondMoments/Trees/)
#print axioms StrongDesign.treeVoterLower
#print axioms StrongDesign.IsDaryTree.star_fills
#print axioms StrongDesign.IsDaryTree.persistEv_le
#print axioms StrongDesign.IsDaryTree.act_off_le
#print axioms StrongDesign.IsDaryTree.wordEx_ownW_sub_ilv
#print axioms StrongDesign.IsDaryTree.seed_count_le
#print axioms StrongDesign.IsDaryTree.wordProb_not_estBy_emb
#print axioms StrongDesign.IsDaryTree.spread_le
#print axioms StrongDesign.IsDaryTree.compl_all_le
#print axioms StrongDesign.IsDaryTree.absorb_le
#print axioms StrongDesign.IsDaryTree.tail_le_explicit
#print axioms StrongDesign.IsDaryTree.wordProb_estBy_head_ge
#print axioms StrongDesign.treeV_le_exp13
#print axioms StrongDesign.IsDaryTree.firstLife_ge
#print axioms StrongDesign.IsDaryTree.descent
#print axioms StrongDesign.IsDaryTree.oneStep_three_fifths_extend
#print axioms StrongDesign.IsDaryTree.climb_le
#print axioms StrongDesign.IsDaryTree.fillChain_annVoter_two_fifths
#print axioms StrongDesign.IsDaryTree.budget_seed_est
#print axioms StrongDesign.treeDesign_tau_le
#print axioms StrongDesign.treeVoterFill
#print axioms StrongDesign.strongDesignTree
#print axioms StrongDesign.local_survival
#print axioms StrongDesign.tree_hitting
#print axioms StrongDesign.strongDesignTreeModerate
#print axioms StrongDesign.Local.hit_fixed_of_poisson
#print axioms StrongDesign.treeDesignLower
-- influence and connectivity criteria (statements in Results/Strong/Additive/SecondMoments/Criteria.lean, variants in
-- Designs/Model/TwoQueries/CriteriaStatement.lean); relative-error criterion (statements in
-- Results/Weak/Relative/SecondMoments.lean, variants in
-- Designs/Weak/Relative/SecondMoments/CriterionStatement.lean)
#print axioms StrongDesign.influenceIndependent
#print axioms StrongDesign.influenceUpper
#print axioms StrongDesign.influenceLower
#print axioms StrongDesign.influenceLowerSet
#print axioms StrongDesign.connectivityTheorem
#print axioms StrongDesign.connectivityWindows
#print axioms StrongDesign.relativeCriterion
#print axioms StrongDesign.relativeCriterionQubit
#print axioms StrongDesign.relativeConverse
#print axioms StrongDesign.crossingRateConnected
#print axioms StrongDesign.crossingRateEdge
#print axioms StrongDesign.crossingRateThinned
#print axioms StrongDesign.influence_deficit_concat_le
#print axioms StrongDesign.influenceBlocks
-- independent random blocks (statements in Results/Strong/Additive/SecondMoments/Criteria.lean, special cases in
-- Designs/TwoCopies/ConflictCounts/BlockCriterionStatement.lean)
#print axioms StrongDesign.blockCriterion
#print axioms StrongDesign.blockCriterionTypical
#print axioms StrongDesign.wallBlocks
#print axioms StrongDesign.sweepBoundary
#print axioms StrongDesign.randomEdgeBoundary
#print axioms StrongDesign.influenceTime
-- explicit 2-designs per architecture (statements in Results/Strong/Additive/SecondMoments/, variants in
-- Designs/Strong/Additive/SecondMoments/ArchitecturesStatement.lean)
#print axioms StrongDesign.twoDesignRandomEdges
#print axioms StrongDesign.twoDesignAllToAll
#print axioms StrongDesign.twoDesignStar
#print axioms StrongDesign.twoDesignTypical
#print axioms StrongDesign.twoDesignBrickworkWindows
#print axioms StrongDesign.twoDesignBrickwork
#print axioms StrongDesign.twoDesignHypercube
#print axioms StrongDesign.twoDesignMatchings
#print axioms StrongDesign.twoDesignPerfectMatchings
#print axioms StrongDesign.matchingSameDirection
#print axioms StrongDesign.matchingOppositeDirection
#print axioms StrongDesign.RandomSchedule.advantage_opposite_le_siteLag
#print axioms StrongDesign.RandomSchedule.advantage_opposite_le_siteGap
#print axioms StrongDesign.advantage_opposite_le_of_touched
#print axioms StrongDesign.twoDesignWeak
#print axioms StrongDesign.twoDesignWeakTree
-- weak 2-designs with relative error (statements in Results/Weak/Relative/SecondMoments.lean, variants in
-- Designs/Weak/Relative/SecondMoments/ArchitecturesStatement.lean)
#print axioms StrongDesign.relativeDesignFixedSchedule
#print axioms StrongDesign.relativeDesignSharpWindows
-- The same for additive error, and mirrored brickwork, which needs that many connected blocks to leading order in n
-- (statements in Designs/Weak/ConnectedBlocks/Statement.lean)
#print axioms StrongDesign.additiveDesignConnectedBlocks
#print axioms StrongDesign.mirroredBrickworkRelativeLower
#print axioms StrongDesign.mirroredBrickworkAdditiveLower
#print axioms StrongDesign.relativeDesignBlocks
#print axioms StrongDesign.relativeDesignEdges
#print axioms StrongDesign.relativeDesignTree
#print axioms StrongDesign.relativeDesignBrickwork1D
#print axioms StrongDesign.relativeDesignAllToAll
#print axioms StrongDesign.half_le_crossingRate_matchingBlock
#print axioms StrongDesign.relativeDesignMatchings
#print axioms StrongDesign.relativeDesignThinned
#print axioms StrongDesign.twoDesignPath
#print axioms StrongDesign.twoDesignGridRandom
#print axioms StrongDesign.twoDesignDiam
#print axioms StrongDesign.twoDesignDiamSweeps
#print axioms StrongDesign.lightconeExperiment
#print axioms StrongDesign.lightconeGraph
#print axioms StrongDesign.lightconeLogDepth
-- measurable error (note Designs/TwoCopies/note/measurable_error.md; statements in
-- Designs/TwoCopies/MeasurableError/Statement.lean)
#print axioms StrongDesign.measurableEquivalence
#print axioms StrongDesign.annMeasurableReduction
#print axioms StrongDesign.strongDesignUniversalMeas
#print axioms StrongDesign.strongDesignBoundedDegreeMeas

-- StrongKDesign (Notes/02_12_strong_designs_brickwork_arbitrary.tex; definitions in Designs/Model/ErrorStatement.lean,
-- hypotheses in Designs/Model/MiddleStatement.lean)
#print axioms StrongKDesign.circuit_cat
#print axioms StrongKDesign.lawAvg_cat
#print axioms StrongKDesign.circuit_rev_adjGates
#print axioms StrongKDesign.sErrLe_haar
#print axioms StrongKDesign.aFwdLe_haar
#print axioms StrongKDesign.haar_entry_sq
#print axioms StrongKDesign.wordErr_probe
#print axioms StrongKDesign.not_sErrLe_empty
#print axioms StrongKDesign.parErr_probe11
#print axioms StrongKDesign.not_mErrLe_empty
#print axioms StrongKDesign.not_aFwdLe_empty
#print axioms StrongKDesign.wordErrLe_sand
#print axioms StrongKDesign.parErrLe_sand
#print axioms StrongKDesign.sErrLe_cat_sandwich
#print axioms StrongKDesign.aFwdLe_cat_left
#print axioms StrongKDesign.aFwdLe_cat_right
#print axioms StrongKDesign.aFwdLe_inv_cat_left
#print axioms StrongKDesign.aFwdLe_inv_cat_right
#print axioms StrongKDesign.mErrLe_cat_left
#print axioms StrongKDesign.mErrLe_cat_right
#print axioms StrongKDesign.wordErrLe_of_snoc
#print axioms StrongKDesign.sErrLe_two_of_measErrLe
#print axioms StrongKDesign.mErrLe_of_measErrLe
#print axioms StrongKDesign.sErrLe_randLaw_two_iff
#print axioms StrongKDesign.sErrLe_lawAvg_two_iff
#print axioms StrongKDesign.sErrLe_iidLawW_two_iff
#print axioms StrongKDesign.sErrLe_matchLaw_two_iff
#print axioms StrongKDesign.mErrLe_of_sErrLe_two
#print axioms StrongKDesign.lawInvAvg_eq_lawAvg_rev
#print axioms StrongKDesign.brickworkDepth_k2
#print axioms StrongKDesign.stair_isGSweep
#print axioms StrongKDesign.period_isGSweep
#print axioms StrongKDesign.hasWindows_brickwork_gSweep
#print axioms StrongKDesign.middleBrickwork_of_middleGSweep
-- Designs/Model/ChoiAdaptive.lean (adaptive step for large q; TEX Thm 11 and its hypothesis LargeQSandwich are in
-- Misc/Designs/StrongKDesign/LargeQStatement.lean)
#print axioms StrongKDesign.tv_le_of_lower
#print axioms StrongKDesign.foldl_rep
#print axioms StrongKDesign.avg_rep
#print axioms StrongKDesign.wordErrLe_of_choi_lower

-- StrongKDesign (snake Hamiltonian path through the D-dimensional grid, tiles and blocks)
#print axioms StrongKDesign.tileIdx_spec
#print axioms StrongKDesign.block_size
#print axioms StrongKDesign.exists_block_of_edge
#print axioms StrongKDesign.card_blocks_of_edge_le
-- StrongKDesign, wave 3 (P1 reduction, P4 Lemma 4.3, P6 Lemma 4.2 on brickwork, P7 recursion, constants)
#print axioms StrongKDesign.circChan_eq_chanList
#print axioms StrongKDesign.lawAvg_parProb
#print axioms StrongKDesign.haarLaw_parProb
#print axioms StrongKDesign.haarCE_chanList
#print axioms StrongKDesign.tv_chanList_le_of_Drel
#print axioms StrongKDesign.parErrLe_lawAvg_of_Drel
#print axioms StrongKDesign.parErrLe_lawInvAvg_of_Drel
#print axioms StrongKDesign.middle_of_Drel
#print axioms StrongKDesign.aFwdLe_lawAvg_of_Drel
#print axioms StrongKDesign.aFwdLe_lawInvAvg_of_Drel
#print axioms StrongKDesign.mErrLe_rev
#print axioms StrongKDesign.haarCE_regionCE
#print axioms StrongKDesign.regionCE_gateCE
#print axioms StrongKDesign.gateCE_regionCE
#print axioms StrongKDesign.parRep_embedGate_siteMajor
#print axioms StrongKDesign.parRep_kron_one_submatrix
#print axioms StrongKDesign.embedGate_mapEdge_eq
#print axioms StrongKDesign.twirlDim_blockRep_le
#print axioms StrongKDesign.sliceMap_groupTwirl_edge
#print axioms StrongKDesign.sliceMap_blockTwirl
#print axioms StrongKDesign.hsGap_blockTwirl
#print axioms StrongKDesign.groupTwirl_blockTwirl
#print axioms StrongKDesign.Drel_blockTwirl_le
#print axioms StrongKDesign.Drel_blockTwirl_le_Kblk
#print axioms StrongKDesign.Drel_blockTwirl_le_midKblk
#print axioms StrongKDesign.embedGate_comm_of_not_touches
#print axioms StrongKDesign.gateCE_comm_of_not_touches
#print axioms StrongKDesign.twirlDim_gateRep_le
#print axioms StrongKDesign.posSemidef_smul_gateCE_sub
#print axioms StrongKDesign.sweepState_gateSeq
#print axioms StrongKDesign.gateCE_revEdge
#print axioms StrongKDesign.le_pow_midEll
#print axioms StrongKDesign.two_mul_sq_le_pow_midEll
#print axioms StrongKDesign.midLam_pos
#print axioms StrongKDesign.etaMid_pos
#print axioms StrongKDesign.midRec_le_half
-- Wave 4: Designs/KCopies/Step3RegionsToAll/TwoRegions.lean (Eisert Lemma 4.4, ordinary sectors)
#print axioms StrongKDesign.groupTwirl_eq_regionTwirl_of_copyRange
#print axioms StrongKDesign.cpLe_glue_of_copyRange
#print axioms StrongKDesign.regionCE_glue_cpLe
#print axioms StrongKDesign.regionCE_glue_cpLe_lower
#print axioms StrongKDesign.regionCE_glue_cpLe_two_sided
#print axioms StrongKDesign.haarCE_eq_regionCE_univ
#print axioms StrongKDesign.gluingError_le_midTmin
-- Wave 4: Designs/KCopies/Step2GatesToRegion/BlockAsRegion.lean (Eisert Cor 4.5 on matrices)
#print axioms StrongKDesign.regionCE_eq_blockTwirl
#print axioms StrongKDesign.Drel_blockTwirl_le_index
#print axioms StrongKDesign.sum_blocks_le_two_mul
-- Wave 4: Designs/KCopies/Pairs/PairProjection.lean, Designs/Strong/Additive/HigherMoments/Criteria/LargeRegions.lean
-- (Eisert Lemma 5.3 on a region, Prop 5.4)
#print axioms StrongKDesign.Drel_regionCE_le
#print axioms StrongKDesign.Drel_regionCE_le'
#print axioms StrongKDesign.pairAlpha_ge_half
#print axioms StrongKDesign.pairZeta_le
#print axioms StrongKDesign.neg_log_one_sub_le_two_mul
#print axioms StrongKDesign.regionPairWeight_nonneg
#print axioms StrongKDesign.pullMap_mixedCE_regionIndepCE
#print axioms StrongKDesign.Drel_regionCE_le_explicit
-- Wave 4: Designs/KCopies/Pairs/PairInsertion.lean (Eisert §6.1)
#print axioms StrongKDesign.entropyLe_psd
#print axioms StrongKDesign.isSectorIntertwiner_eprIso
#print axioms StrongKDesign.eprIso_mul_conjTranspose
-- Wave 4: Designs/KCopies/Step2GatesToRegion/PathGapBasic.lean
#print axioms StrongKDesign.PathGapGe.le_one
#print axioms StrongKDesign.PathGapGe.mono
-- Wave 5: Designs/KCopies/Averages/RegionSplit.lean, Designs/KCopies/Pairs/GlobalPairsCentral.lean (region bridges,
-- Eisert (5.9))
#print axioms StrongKDesign.regionMixedBridge_regionEquiv
#print axioms StrongKDesign.regionMixedBridge
#print axioms StrongKDesign.pairProj_eq_one_sub_regionPairKerProj
#print axioms StrongKDesign.pairCentral
-- Wave 5: Designs/KCopies/Averages/Independent.lean, Designs/KCopies/Averages/IndependentSplit.lean (gluing of the
-- independent twirl)
#print axioms StrongKDesign.latFwdCE_latConjCE_comm
#print axioms StrongKDesign.pullMap_regionEquiv_fwdCE
#print axioms StrongKDesign.pullMap_regionEquiv_conjCE
#print axioms StrongKDesign.indepBridge_regionMixedEquiv
-- Wave 5: Designs/KCopies/Pairs/LocalPairs.lean (Eisert Lemma 6.2, local pairing projection)
#print axioms StrongKDesign.regionCE_mul_localPairProj
-- Wave 5: Designs/KCopies/Step4PairsAreRare/TwoDesign.lean, Designs/KCopies/Pairs/PairBridge.lean (Eisert Lemma 5.2)
#print axioms StrongKDesign.latPair_weight_le
#print axioms StrongKDesign.latPair_weight_le_of_Q
#print axioms StrongKDesign.proj_weight_le_of_Q
#print axioms StrongKDesign.weight_const_le_midTmin
#print axioms StrongKDesign.pairDominated_localPairProj
-- Wave 5: Designs/Strong/Additive/HigherMoments/Criteria/StartValues.lean
#print axioms StrongKDesign.two_mul_etaMid_le_eta2

-- Designs/KCopies/Averages/Independent.lean
#print axioms StrongKDesign.latConjCE_univ_latConjCE

-- Designs/Graphs/VirtualPathExists.lean, Designs/KCopies/Step2GatesToRegion/VirtualPairs.lean,
-- Designs/Strong/Additive/HigherMoments/Criteria/AdditiveGluing.lean,
-- Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean (arbitrary g-sweeps,
-- Notes/plans/ARB_BRIEF.md)
#print axioms StrongKDesign.vPath_exists
#print axioms StrongKDesign.sum_Drel_vEdge_le
#print axioms StrongKDesign.Drel_latIndepCE_le_sum_blocksV
#print axioms StrongKDesign.qsecLe_arb

-- StrongKDesign routed comparison of virtual pairs with gates (Lemma 3.1 routing; Notes/plans/NARB_LEMMA31_PLAN.md;
-- the rate arbA0R is defined in Results/ConstantsInternal.lean)
#print axioms StrongKDesign.embedGate_swap_conj
#print axioms StrongKDesign.gateCE_permEdge
#print axioms StrongKDesign.sqrt_qjs_gateCE_route
#print axioms StrongKDesign.qjs_gateCE_le_seg
#print axioms StrongKDesign.qjs_sweep_last_le_of_later
#print axioms StrongKDesign.sum_qjs_sweep_le_vnEntropy_of_overlap
#print axioms StrongKDesign.sum_qjs_gateSweep_le_vnEntropy
#print axioms StrongKDesign.sum_Drel_vEdge_le_route
#print axioms StrongKDesign.winBound_largeR
#print axioms StrongKDesign.winBound_smallR

-- StrongKDesign middle theorem for g-sweeps (NarbP, defined in Results/Constants.lean;
-- statements in Designs/Model/MiddleWinStatement.lean, Designs/Strong/Additive/HigherMoments/Criteria/Statement.lean)
#print axioms StrongKDesign.middleGSweep_explicitP
#print axioms StrongKDesign.middleGSweep_pathGapP
#print axioms StrongKDesign.middleGSweepGapP

-- StrongKDesign weak additive k-designs (error notion in Designs/Model/WeakStatement.lean)
-- depth lower bound for weak k-designs, Ω(log n) for every error < 1 (statements in
-- Designs/LowerBounds/WeakDepth/Statement.lean)
#print axioms StrongKDesign.WeakLower.exists_accept_of_isLayered
#print axioms StrongKDesign.weakDepthLower
#print axioms StrongKDesign.weakDepthLowerErr
#print axioms StrongKDesign.weakDepthLowerQubit
#print axioms StrongKDesign.weakDepthNecessary
#print axioms StrongKDesign.annChanW_eq_sum
#print axioms StrongKDesign.iidLawW_parProb
#print axioms StrongKDesign.Drel_haarCE_avgGateCEw_le
#print axioms StrongKDesign.regionCE_regionCE_of_subset
#print axioms StrongKDesign.pfGamma_le
#print axioms StrongKDesign.Drel_haarCE_le_pfCpath_vEdgeSum
#print axioms StrongKDesign.Drel_haarCE_le_tree
#print axioms StrongKDesign.gateCE_edgeSwap
#print axioms StrongKDesign.exists_connected_cost_le
#print axioms StrongKDesign.treePackingE_of_cutBound

-- Designs/KCopies/Step3RegionsToAll/IndependentBisection.lean (gluing of the independent twirl along a virtual order)
#print axioms StrongKDesign.indepF_glue

-- Designs/KCopies/HilbertSchmidt/BlockSweeps.lean (Notes/plans/EXPANDER_LOGDEPTH_PLAN.md)
#print axioms StrongKDesign.localApprox_sweeps

-- Designs/KCopies/Pairs/IndependentPairs.lean (cells of an order)
#print axioms StrongKDesign.latIndepCE_latPair

-- StrongKDesign (random edges of a graph: edge law, cuts, recursion over the number of queries)
#print axioms StrongKDesign.sum_reW_mul
#print axioms StrongKDesign.reChat_cut_le

-- Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountUpper.lean (2-design count for random edges at bounded
-- degree)
#print axioms StrongKDesign.k2_iidLawW_deg

-- StrongKDesign random edges of any connected graph, single-log middle (constants in
-- Results/ConstantsInternal.lean)
#print axioms StrongKDesign.Drel_regionCE_le_connOn
#print axioms StrongKDesign.Drel_latIndepCE_le_connOn

-- StrongKDesign random edges of a c-edge-connected graph (constants in Designs/Model/MinCutStatement.lean)
#print axioms StrongKDesign.SetChain.setChain_decay_cut
#print axioms StrongKDesign.graphPacking_rcSigma
#print axioms StrongKDesign.secLeW_ordinary_cut

-- StrongKDesign matched reduction from k to 2 for random edges (statement in
-- Designs/Model/MinCutDefsStatement.lean)
#print axioms StrongKDesign.iidLawW_reW_top
#print axioms StrongKDesign.parErrLe_iidLawW_add_mul
#print axioms StrongKDesign.aFwdLe_of_sErrLe
#print axioms StrongKDesign.cut_lower_of_parErrLe
#print axioms StrongKDesign.graph_log_lower_quarter
#print axioms StrongKDesign.graph_log_lower_of_parErrLe
#print axioms StrongKDesign.ConeLower.cone_lower_diam
#print axioms StrongKDesign.ConeLower.cone_lower_diam_quarter
#print axioms StrongKDesign.diam_add_log_le

-- StrongKDesign matched reduction from k to 2 with a factor log log n, random edges of any connected graph (statement
-- in Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean)
#print axioms StrongKDesign.manyCuts_lower
#print axioms StrongKDesign.lowDegree_lower
#print axioms StrongKDesign.classes_log_le
#print axioms StrongKDesign.decayData_mixed
#print axioms StrongKDesign.ScaleChain.exists_weightHyp_explicit
#print axioms StrongKDesign.ScaleChain.exists_levelBlocks
#print axioms StrongKDesign.ScaleChain.level_step
#print axioms StrongKDesign.ScaleChain.level_change
#print axioms StrongKDesign.ScaleChain.engine_decay_explicit
#print axioms StrongKDesign.aFwdLe_of_seed_logLog
#print axioms StrongKDesign.randomEdgeSharpLogLog
#print axioms StrongKDesign.randomEdgeMatchedLogLog

-- StrongKDesign matched reduction from k to 2 at 2-design error θ/n with a constant factor (statement in
-- Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean, with an existential constant in
-- Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverNStatement.lean)
#print axioms StrongKDesign.div_mul_log_le_of_inv
#print axioms StrongKDesign.matchedLog_of_le_inv
#print axioms StrongKDesign.randomEdgeMatchedErrDivN
#print axioms StrongKDesign.randomEdgeMatchedErrDivNConst

-- the path inequality with the value of the path gap (Designs/KCopies/Step2GatesToRegion/PathGapValue.lean, from the
-- library PathGap)
#print axioms StrongKDesign.pathGapAt_value
#print axioms StrongKDesign.pathGapGe_value
#print axioms StrongKDesign.exists_pathGapGe

-- StrongKDesign weak relative-error k-designs on every architecture (statements in
-- Results/Weak/Relative/HigherMoments.lean and Designs/Weak/Relative/HigherMoments/Criteria/Statement.lean)
#print axioms StrongKDesign.relKDesign
#print axioms StrongKDesign.relKDesignAdaptive
-- Every fixed circuit without the factor log(2k) (statement and proof in
-- Designs/Weak/Relative/HigherMoments/EveryCircuit/Theorem.lean)
#print axioms StrongKDesign.relKDesignLinear
-- The general theorem for independent steps behind them (Designs/Weak/Relative/HigherMoments/Steps/Proof.lean)
#print axioms StrongKDesign.relIndependentSteps
#print axioms StrongKDesign.hsN_stepChan_le
-- The merging step and the recursion in the number of copies behind it (Designs/Weak/Relative/HigherMoments/Merging/
-- {Merge, LowerCopy, LevelRecursion, ManyRates}.lean)
#print axioms StrongKDesign.mergeRec_procK
#print axioms StrongKDesign.hsN_partCE_succ_le
#print axioms StrongKDesign.start_of_levelGain
#print axioms StrongKDesign.hsN_partCE_singlesP_le_of_rates
-- The spectral gap of every circuit that connects all sites (statements in Results/SpectralGap.lean, proofs in
-- Designs/Weak/Relative/HigherMoments/Merging/WindowGap.lean)
#print axioms StrongKDesign.windowGap
#print axioms StrongKDesign.windowProductGap
#print axioms StrongKDesign.hsN_chanList_le_of_isWindow
-- The spectral gap of random gates is the smallest cut up to a constant (statements in Results/SpectralGap.lean, proofs
-- in Designs/Strong/Relative/RandomGateGap.lean)
#print axioms StrongKDesign.randomGateGap
#print axioms StrongKDesign.randomGateGapUpper
#print axioms StrongKDesign.hsN_annChanW_sub_haarCE_le_of_cut
-- The best constant for two copies, which one-dimensional brickwork attains (statements in Results/SpectralGap.lean,
-- proofs in Designs/Weak/Relative/SecondMoments/{WindowGap, BrickworkExtremal}.lean)
#print axioms StrongKDesign.twoCopyWindowGap
#print axioms StrongKDesign.twoCopyWindowProductGap
#print axioms StrongKDesign.brickworkTwoCopyNorm
#print axioms StrongKDesign.brickworkExtremalTwoCopies
-- The same constant for k copies (q ≥ 3, or q = 2 and k ≤ 3) and nearest-neighbour gates on an open chain, in any order
-- (statements in Designs/Weak/Relative/HigherMoments/ChainGap/Statement.lean)
#print axioms StrongKDesign.chainWindowGap
#print axioms StrongKDesign.chainWindowProductGap
#print axioms StrongKDesign.brickworkExtremalChain
-- Two copies control k copies, for every random circuit: with an exponent on every graph, with equality on an open chain
-- (statements in Designs/Weak/Relative/HigherMoments/TwoCopyControl/Statement.lean)
#print axioms StrongKDesign.gapOfTwoCopies
#print axioms StrongKDesign.gapOfTwoCopiesQubit
#print axioms StrongKDesign.chainGapEqTwoCopies
-- Its consequence for designs: about 4.8 k strong 2-designs in a row form a strong k-design with relative error, and the
-- version for 2-designs with an additive error (statements in Designs/Strong/Relative/FromTwoDesigns/Statement.lean)
#print axioms StrongKDesign.strongRelOfStrongTwoDesigns
#print axioms StrongKDesign.strongRelOfStrongTwoDesignsGeneral
#print axioms StrongKDesign.strongRelOfTwoDesigns
-- The same for random edges (statements in Results/Weak/Relative/HigherMoments.lean and
-- Designs/Weak/Relative/HigherMoments/RandomEdges/Statement.lean)
#print axioms StrongKDesign.relRandomEdge
#print axioms StrongKDesign.relRandomEdgeAdaptive
-- The same for random matchings (statements in Results/Weak/Relative/HigherMoments.lean)
#print axioms StrongKDesign.stepGain_of_mean
#print axioms StrongKDesign.hsN_matchOut_le
#print axioms StrongKDesign.relMatching
#print axioms StrongKDesign.relMatchingRate
#print axioms StrongKDesign.relMatchingLinear
-- One-dimensional brickwork without the factor log k (statements in Results/Weak/Relative/HigherMomentsBrickwork.lean
-- and Designs/Weak/Relative/HigherMoments/Brickwork/Statement.lean)
#print axioms StrongKDesign.pairNorm_dropCopies_le
#print axioms StrongKDesign.hsN_brickwork_le
#print axioms StrongKDesign.relBrickworkOfDegreeDecay
#print axioms StrongKDesign.relBrickworkLinear
#print axioms StrongKDesign.relRandomEdgeBoundary
#print axioms StrongKDesign.RelativeOrder.relRandomEdgeOrder
#print axioms StrongKDesign.relRandomEdgeMatchedCut
#print axioms StrongKDesign.relRandomPairsLinear
#print axioms StrongKDesign.relGridRandomEdge
#print axioms StrongKDesign.relWindowsBoundary
#print axioms StrongKDesign.relGridBrickwork
-- The forms of relative error agree (definitions in Designs/Model/RelativeErrorStatement.lean)
#print axioms StrongKDesign.relDesignLe_iff_weakRelLe
#print axioms StrongKDesign.relIidDesignLe_iff_weakRelLe
#print axioms StrongKDesign.momentLe_iff_secRelUpper
#print axioms StrongKDesign.momentGe_iff_secRelLower
#print axioms StrongKDesign.moment_iff_weakRelLe
#print axioms StrongKDesign.relErr_iff_weakRelLe
#print axioms StrongKDesign.momentBetween_iff_weakRelLe
-- The two-block lift (statement in Results/Strong/Additive/HigherMoments/Criteria.lean, proof in
-- Designs/KCopies/TwoHalves/Lift.lean), and its form for prescribed query types and arbitrary laws
#print axioms StrongKDesign.cascadeLift
#print axioms StrongKDesign.quadraticLift
#print axioms StrongKDesign.isCoherentDesign_cat_of_aFwdLe
-- The same from overlap errors of the halves
#print axioms StrongKDesign.isCoherentDesign_cat_of_aOvlLe
-- Strong k-designs for general fixed circuits (statement in
-- Results/Strong/Additive/HigherMoments/Criteria.lean)
#print axioms StrongKDesign.windowsKDesign
#print axioms StrongKDesign.sErrLe_of_measure
-- Random edges: strong k-designs from parallel error in every sector (statements in
-- Designs/Strong/Additive/HigherMoments/RandomEdges/CascadeStatement.lean)
#print axioms StrongKDesign.randomEdgeStrongOfParallel
#print axioms StrongKDesign.randomEdgeStrongTime
-- Random-edge headlines through the cascade lift, no path-gap hypothesis (statements in
-- Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean and
-- Results/Strong/Additive/HigherMoments/RandomEdges/Architectures.lean)
#print axioms StrongKDesign.randomEdgeExpansionConstCasc
#print axioms StrongKDesign.randomEdgeExpansionDegConstCasc
#print axioms StrongKDesign.randomEdgeAllToAllConstCasc
#print axioms StrongKDesign.randomEdgeStarConstCasc
#print axioms StrongKDesign.randomEdgeDiamConstCasc
-- Sweeps of a connected graph: strong k-designs in k log(2k) log(2nk/ε) sweeps (statements in
-- Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean and
-- Results/Strong/Additive/HigherMoments/Sweeps/Architectures.lean)
#print axioms StrongKDesign.periodicDesign
#print axioms StrongKDesign.periodicProfileDesign
#print axioms StrongKDesign.sweepSharpDesign
#print axioms StrongKDesign.rowDiam
#print axioms StrongKDesign.rowPathCycle
#print axioms StrongKDesign.rowTree
#print axioms StrongKDesign.rowDaryTree
#print axioms StrongKDesign.rowExpander
#print axioms StrongKDesign.rowGrid
-- Middle theorems for sweeps and harmonic reassembly (statements in Designs/Strong/Additive/HigherMoments/Sweeps/)
#print axioms StrongKDesign.middleSweepSeed
#print axioms StrongKDesign.middleSweepOverlap
#print axioms StrongKDesign.harmonicReassembly
-- Two-copy counts for sweeps (statements in Results/Strong/Additive/SecondMoments/Sweeps/AnyGraph.lean,
-- Designs/Strong/Additive/SecondMoments/Sweeps/ProfileStatement.lean,
-- Designs/Strong/Additive/SecondMoments/Sweeps/DiamStatement.lean,
-- Designs/Strong/Additive/SecondMoments/Sweeps/DiamPathStatement.lean)
#print axioms StrongKDesign.profileK2
#print axioms StrongKDesign.boundarySumHalf
#print axioms StrongKDesign.boundarySumLog
#print axioms StrongKDesign.diameterSweeps
#print axioms StrongKDesign.pathPowerK2
#print axioms StrongKDesign.twoDesignChosen
#print axioms StrongKDesign.diameterDesign
#print axioms StrongKDesign.repeatedSweepDesign
-- A designed schedule, weak relative error, and the seed of random matchings (statements in
-- Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean,
-- Results/Weak/Relative/HigherMoments.lean,
-- Designs/Model/MatchingStatement.lean)
#print axioms StrongKDesign.Chosen.chosenDesign
#print axioms StrongKDesign.IntervalProj.weakRelSweep
#print axioms StrongKDesign.matchingSeed
-- Strong k-designs from independent random matchings (statements in Designs/Model/MatchingStatement.lean and
-- Results/Strong/Additive/HigherMoments/Matchings.lean)
#print axioms StrongKDesign.middleMatching
#print axioms StrongKDesign.matchingDesign
-- Strong relative error for independent random matchings (statements in Results/Strong/Relative.lean,
-- definition in Results/Definitions/DesignVariants.lean)
#print axioms StrongKDesign.matchingRelDesign
#print axioms StrongKDesign.matchingRelDesign_all
-- Strong relative error for one-dimensional brickwork (statements in Results/Strong/Relative.lean)
#print axioms StrongKDesign.brickworkRelDesign
#print axioms StrongKDesign.brickworkRelDesign_all
-- Two brickwork layers on traceless operators of qubits (Theorem 19 of Li, arXiv 2612.28380), and strong relative error
-- in depth of order n k / log k (statements in Designs/Strong/Relative/DegreeDecay/Statement.lean and
-- Results/Strong/Relative.lean)
#print axioms StrongKDesign.exists_intervalDecay
#print axioms StrongKDesign.hsRe_chainLayerTwirl_le_of_blocks
#print axioms StrongKDesign.theorem19
#print axioms StrongKDesign.strongRelOfDegreeDecay
#print axioms StrongKDesign.strongRelBrickworkOrder
#print axioms StrongKDesign.strongRelMatchingOrder
#print axioms StrongKDesign.strongRelGridOrder
-- Strong relative error for uniformly random pairs, and the burn-in criterion behind the three designs
#print axioms StrongKDesign.randomPairsRelDesign
#print axioms StrongKDesign.isStrongRelativeDesign_of_burnIn
-- Strong relative error from weak relative error, and its consequences for every architecture
-- (statements in Results/Strong/Relative.lean)
#print axioms StrongKDesign.isStrongRelativeDesign_of_isRelativeDesign
#print axioms StrongKDesign.strongRelKDesign
#print axioms StrongKDesign.strongRelRandomEdge
#print axioms StrongKDesign.gridBrickworkRelDesign
#print axioms StrongKDesign.strongRelRandomEdgeGraph
#print axioms StrongKDesign.strongRelRandomPairs
-- Relative error: the operational definitions and the order of the Choi matrices
-- (Designs/Operational/Relative.lean)
#print axioms StrongKDesign.isRelativeDesign_circuitLaw_iff
#print axioms StrongKDesign.isRelativeDesign_randomEdgeLaw_iff
#print axioms StrongKDesign.isRelativeDesign_scheduleLaw_iff
#print axioms StrongKDesign.isStrongRelativeDesign_circuitLaw_iff
#print axioms StrongKDesign.isStrongRelativeDesign_randomEdgeLaw_iff
#print axioms StrongKDesign.isStrongRelativeDesign_scheduleLaw_iff
#print axioms StrongKDesign.isStrongRelativeDesign_matchingSchedule_iff
-- Lower bounds that no upper-bound proof uses (`Designs/LowerBounds/`)
#print axioms StrongKDesign.OrderLower.orderRankBound
#print axioms StrongKDesign.OrderLower.orderGateLower
#print axioms StrongKDesign.OrderLower.orderDepthLower
#print axioms StrongKDesign.OrderLower.orderIidLower
#print axioms StrongKDesign.OrderLower.orderGraphLower
#print axioms StrongKDesign.OrderLower.orderMatchingLower
#print axioms StrongDesign.TreeSlow.treeSlowSegment
#print axioms StrongDesign.TreeSlow.treeSlowDesign
#print axioms StrongKDesign.gateCountLower
#print axioms StrongKDesign.matchingDepthLower
#print axioms StrongKDesign.randomEdgeLower
#print axioms StrongKDesign.randomEdgeLowerComplete
#print axioms StrongKDesign.randomEdgeLowerStar
#print axioms StrongKDesign.randomEdgeLowerPath
#print axioms StrongKDesign.nestedCuts_uniform
#print axioms StrongKDesign.nestedCuts_sum
#print axioms StrongKDesign.nestedCuts_graph_uniform
#print axioms StrongKDesign.nestedCuts_graph_sum
#print axioms StrongKDesign.nestedCuts_design
#print axioms StrongKDesign.starSweepsLower
#print axioms StrongKDesign.mixedCutBound
#print axioms StrongKDesign.mixedFixedBound
#print axioms StrongKDesign.mixedRandomBound
#print axioms StrongKDesign.mixedIidBound
#print axioms StrongKDesign.matchingRelOrder
#print axioms StrongKDesign.brickworkRelOrder
#print axioms StrongKDesign.RelativeOrder.relIidCutBound
#print axioms StrongKDesign.RelativeOrder.relIidCutGeom
#print axioms StrongKDesign.RelativeOrder.relIidOrderLower
#print axioms StrongKDesign.RelativeOrder.relIidDesignOrderLower
#print axioms StrongKDesign.RelativeOrder.relRandomEdgeOrderLower
#print axioms StrongKDesign.RelativeOrder.relRandomEdgeBoundaryLower
#print axioms StrongKDesign.RelativeOrder.relCutSizeOrderLower
#print axioms StrongKDesign.RelativeOrder.relCutBound
#print axioms StrongKDesign.RelativeOrder.relCutMean
#print axioms StrongKDesign.RelativeOrder.relCutOrderLower
#print axioms StrongKDesign.RelativeOrder.relBrickworkOrderLower
#print axioms StrongKDesign.siteGatesErrorLower
#print axioms StrongKDesign.siteGatesErrorLowerFixed
#print axioms StrongKDesign.weakDepthErrorLower
#print axioms StrongKDesign.weakDepthError_fixed
#print axioms StrongKDesign.weakDepthError_matching
#print axioms StrongKDesign.gateCountErrorLower
#print axioms StrongKDesign.RelativeOrder.relCutGeomMean
#print axioms StrongKDesign.RelativeOrder.relSiteOrderLower
#print axioms StrongKDesign.RelativeOrder.relSiteOrder_of_isLayered
#print axioms StrongKDesign.RelativeOrder.relMatchingOrderLower
#print axioms StrongKDesign.StrongRelativeOrder.integral_corner_pow_le
#print axioms StrongKDesign.StrongRelativeOrder.strongRelIidOrder
#print axioms StrongKDesign.StrongRelativeOrder.strongRelRandomEdgeOrder
#print axioms StrongKDesign.strongRelRandomPairsOrder
#print axioms StrongKDesign.StrongRelativeOrder.strongRelIidCutOrder
#print axioms StrongKDesign.StrongRelativeOrder.strongRelGraphCutOrder
#print axioms StrongKDesign.strongRelCutOrder
#print axioms StrongKDesign.strongRelMinCutOrder
#print axioms StrongKDesign.StrongRelativeOrder.strongRelStayBound
#print axioms StrongKDesign.StrongRelativeOrder.strongRelOrderMean
#print axioms StrongKDesign.strongRelFixedOrder
#print axioms StrongKDesign.strongRelDepthOrder
#print axioms StrongKDesign.le_strongOrderBound
#print axioms StrongKDesign.strongRelOrder_matchings
#print axioms StrongKDesign.strongRelOrder_chainBrickwork
#print axioms StrongKDesign.strongRelOrder_gridBrickwork
#print axioms StrongDesign.SharpLower.chain_tail
#print axioms StrongDesign.SharpLower.mean_support_le
#print axioms StrongDesign.SharpLower.card_small_supp_le
#print axioms StrongDesign.SharpLower.depth_lower_of_chain
#print axioms StrongDesign.SharpLower.permAvg_var_pairIn_le
#print axioms StrongDesign.SharpLower.pairOp_card
#print axioms StrongDesign.twoDesignPerfectMatchingsLower
#print axioms StrongDesign.twoDesignPairsLower
#print axioms StrongKDesign.relativeGatesLowerSharp
#print axioms StrongKDesign.relativeDepthLowerSharp
#print axioms StrongKDesign.relativeDepthLowerCircuit
#print axioms StrongKDesign.relativeDepthLowerMatchings
#print axioms StrongKDesign.relativeDesignPairsLower
#print axioms StrongKDesign.relativeDesignPairsLowerCount
#print axioms StrongKDesign.chainDepthLower
#print axioms StrongKDesign.brickworkDepthLower
#print axioms StrongKDesign.chainRelLower
#print axioms StrongKDesign.chainRelDepthLower
#print axioms StrongKDesign.brickworkRelDepthLower

-- The operational definitions and the additive errors `SErrLe`, `WeakErrLe` (Designs/Operational/Strong.lean)
#print axioms ApproxDesign.isStrongDesign_iff_sErrLe
#print axioms ApproxDesign.isStrongDesign_scheduleLaw_iff
#print axioms ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe
#print axioms ApproxDesign.isStrongDesign_randomEdgeLaw_iff
#print axioms ApproxDesign.isStrongDesign_matchingSchedule_iff
#print axioms ApproxDesign.isStrongDesign_reW_iff
#print axioms ApproxDesign.isStrongDesign_unifW_iff
#print axioms ApproxDesign.isWeakDesign_iff_wordErrLe
#print axioms ApproxDesign.weakErrLe_of_isWeakDesign
#print axioms ApproxDesign.relativeImpliesWeak

-- Coherent queries (Designs/Operational/Coherent/): the lift for two arbitrary laws, and two queries for a locally
-- invariant law

-- Strong designs and additive error, the diamond norm for parallel queries (Designs/ApproxDesign/Additive.lean)
#print axioms ApproxDesign.additiveOfStrong
#print axioms ApproxDesign.strongIffAdditive
#print axioms ApproxDesign.strongIffAdditiveCircuit

-- Additive error from relative error at twice the depth (Designs/Operational/AdditiveFromRelative.lean)
#print axioms ApproxDesign.additiveOfRelativeRoundTrip
#print axioms ApproxDesign.additiveOfRelativeCircuit
#print axioms ApproxDesign.additiveOfRelativeDepth

-- Coherent queries (Designs/Operational/Coherent/): the lift for two arbitrary laws, and two queries for a locally invariant law
#print axioms ApproxDesign.coherent_tv_le_of_measure
#print axioms ApproxDesign.isCoherentDesign_of_measure
#print axioms ApproxDesign.isCoherentDesign_append
#print axioms ApproxDesign.isCoherentDesign_two_of_locallyInvariant

-- Forms of theorems in Results/ that assume only a small error against parallel queries. This is implied by the
-- hypothesis of the theorem in Results/, which includes adaptive queries.
#print axioms StrongKDesign.siteGatesError_of_weakErrLe
#print axioms StrongKDesign.depthError_of_weakErrLe
#print axioms StrongKDesign.gateCountError_of_weakErrLe
#print axioms StrongKDesign.matchedLogPoly_of_aFwdLe
#print axioms StrongKDesign.matchedLogLogSum_of_aFwdLe
#print axioms StrongKDesign.weakRelLe_of_parErrLe_two
#print axioms StrongKDesign.gateCount_general
#print axioms StrongKDesign.gateCount_of_weakErrLe
#print axioms StrongKDesign.matchingDepth_of_weakErrLe
#print axioms StrongKDesign.randomEdgeForwardBounds_of_weakErrLe
#print axioms StrongKDesign.randomEdgeLowerComplete_of_weakErrLe
#print axioms StrongKDesign.randomEdgeLowerStar_of_weakErrLe
#print axioms StrongKDesign.not_weakErrLe_of_isLayered
#print axioms StrongKDesign.not_weakErrLe_of_isLayered_two
#print axioms StrongKDesign.depthNecessary_of_weakErrLe
#print axioms StrongKDesign.OrderLower.rankBound_of_weakErrLe
#print axioms StrongKDesign.OrderLower.gateLower_of_weakErrLe
#print axioms StrongKDesign.OrderLower.depthLower_of_weakErrLe
#print axioms StrongKDesign.OrderLower.iidLower_of_weakErrLe
#print axioms StrongKDesign.OrderLower.graphLower_of_weakErrLe
#print axioms StrongKDesign.OrderLower.matchingLower_of_weakErrLe
