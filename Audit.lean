import Architectures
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
import StrongDesign
import StrongKDesign

/-!
# Axiom audit (projects)

`lake build Audit` prints the axioms of every project theorem (`ExactEntropy`, `EntropyRates`, `Noisy`) that used to
carry a `#print axioms` line in its own file, plus the PcgLean headline theorems. Every report should read
`[propext, Classical.choice, Quot.sound]` (or a subset). The core library has its own audit file
`RqcLean/Audit.lean`, which `lake build RqcLean` compiles.
-/

-- EntropyRates/AllTau/Main.lean
#print axioms Main.main_eps4
#print axioms Main.main_eps4_envelope
#print axioms Main.main_eps4_all

-- EntropyRates/Coefficient/Master2.lean
#print axioms Coefficient.hasDerivAt_E_master2

-- EntropyRates/ConcProof.lean

-- EntropyRates/ConcThetaFreeProof.lean

-- EntropyRates/Covariance/Master1.lean
#print axioms Covariance.hasDerivAt_E_master1
#print axioms Covariance.hasDerivAt_psi_labL
#print axioms Covariance.hasDerivAt_psi_labL_zero

-- EntropyRates/FirstOrderTerm/Main.lean
#print axioms Main.main_eps2
#print axioms Main.main_eps2_envelope
#print axioms Main.fluct_eps2

-- EntropyRates/Profiles/Main.lean

-- EntropyRates/Proof.lean
#print axioms ExactEntropyStatement.theorem4

-- ExactEntropy/Analysis/DClosedForm.lean
#print axioms DClosedForm.D_eq

-- ExactEntropy/Brownian/Model.lean
#print axioms Brownian.Lambda_single_one
#print axioms Brownian.hasDerivAt_Lambda_single_zero
#print axioms Brownian.ED_brownian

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
#print axioms EulerMaclaurin.EDbound_of_integral_bound
#print axioms EulerMaclaurin.EDbound

-- ExactEntropy/EulerMaclaurinJ.lean
#print axioms EulerMaclaurin.EDbound_tilde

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

-- ExactEntropy/LogFree/Moments.lean
#print axioms LogFree.gam_scalar
#print axioms LogFree.EdG_le

-- ExactEntropy/LogFree/Normalised.lean
#print axioms LogFree.m2n_eq_mt
#print axioms LogFree.m3n_eq_mt
#print axioms LogFree.mhn_eq_normEig
#print axioms LogFree.m2n_walk
#print axioms LogFree.m2n_sq_le_m3n
#print axioms LogFree.mhn_le_one
#print axioms LogFree.WinReg_m2n
#print axioms LogFree.WinReg_m3n
#print axioms LogFree.WinReg_mhn
#print axioms LogFree.m2n_step
#print axioms LogFree.m3n_step
#print axioms LogFree.m2n_step_centred
#print axioms LogFree.m3n_step_centred
#print axioms LogFree.re_trace_GGMGM_nonneg
#print axioms LogFree.P1_frame
#print axioms LogFree.m3n_frame
#print axioms LogFree.re_trace_GMGM_nonneg
#print axioms LogFree.mhn_spectral
#print axioms LogFree.one_le_m2n
#print axioms LogFree.m3n_le

-- ExactEntropy/LogFree/Renyi.lean
#print axioms LogFree.renyi_lower
#print axioms LogFree.renyi_upper
#print axioms LogFree.dG_le_P

-- ExactEntropy/LogFree/Scalar.lean
#print axioms LogFree.nash_half
#print axioms LogFree.ode_step
#print axioms LogFree.inv_sqrt_taylor
#print axioms LogFree.kappa0_le
#print axioms LogFree.bracket_le
#print axioms LogFree.b1_le
#print axioms LogFree.w_half_ge

-- ExactEntropy/LogFree/StepM2.lean
#print axioms LogFree.m2n_path_le
#print axioms LogFree.P1_m2n_le
#print axioms LogFree.Em2n_le_prod
#print axioms LogFree.Em2n_le

-- ExactEntropy/LogFree/StepM3.lean
#print axioms LogFree.cubic_pathwise
#print axioms LogFree.m3n_path_le
#print axioms LogFree.P1_m3n_le
#print axioms LogFree.Em3n_le_prod
#print axioms LogFree.Em3n_le

-- ExactEntropy/LogFree/StepMh.lean
#print axioms LogFree.int_mhn_frame_le
#print axioms LogFree.P1_mhn_le
#print axioms LogFree.Emhn_le_abs
#print axioms LogFree.Emhn_le

-- ExactEntropy/LogFree/VarianceBound.lean
#print axioms LogFree.var_S_logFree

-- ExactEntropy/Main.lean

-- ExactEntropy/MainCleanAll.lean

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

-- ExactEntropy/PoincareBridge.lean

-- ExactEntropy/Proof.lean

-- ExactEntropy/Theorem1Lim.lean
#print axioms ExactEntropyStatement.theorem1Lim

-- ExactEntropy/ThetaFree/Gradient.lean
#print axioms ThetaFree.Pk_eq_integral
#print axioms ThetaFree.continuousOn_gradPk
#print axioms ThetaFree.trace_mul_gradPk
#print axioms ThetaFree.Nw_gradPk_le
#print axioms ThetaFree.jensen_N
#print axioms ThetaFree.EU_swap

-- ExactEntropy/ThetaFree/Increment.lean
#print axioms ThetaFree.D_split
#print axioms ThetaFree.S_diff_frame
#print axioms ThetaFree.Drel_frame_le
#print axioms ThetaFree.hs_Dinc_le
#print axioms ThetaFree.D_hs_le
#print axioms ThetaFree.trace_Y0_sq
#print axioms ThetaFree.q_le_one

-- ExactEntropy/ThetaFree/RUpperGrad.lean
#print axioms ThetaFree.RR_upperGrad
#print axioms ThetaFree.continuous_RR
#print axioms ThetaFree.continuous_GammaR
#print axioms ThetaFree.RR_phase
#print axioms ThetaFree.GammaR_nonneg
#print axioms ThetaFree.hR_eq_step
#print axioms ThetaFree.hs_pb

-- ExactEntropy/ThetaFree/Scalar.lean
#print axioms ThetaFree.dGm_split_z23
#print axioms ThetaFree.Gbar_ge_two
#print axioms ThetaFree.Gbar_explicit
#print axioms ThetaFree.split_real_23

-- ExactEntropy/ThetaFree/StepVar.lean
#print axioms ThetaFree.cvar_step_le

-- ExactEntropy/ThetaFree/VarianceBound.lean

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
#print axioms EulerMaclaurin.iteratedDeriv_four_g_bound
#print axioms EulerMaclaurin.integral_abs_g4_le
#print axioms EulerMaclaurin.H_succ
#print axioms EulerMaclaurin.sum_inv_add_two

-- ExactEntropy/Tools/PivotPerturbation.lean
#print axioms PivotPerturbation.det_one_add_ne_zero
#print axioms PivotPerturbation.remainder_bounds
#print axioms PivotPerturbation.schurPivot_one_add_sub_one

-- ExactEntropy/Tools/PowerSumBounds.lean
#print axioms PowerSums.κ_le_eps

-- ExactEntropy/Tools/SchurTest.lean
#print axioms SchurTest.schur_weight_le
#print axioms SchurTest.schur_bound
#print axioms SchurTest.logterm_hs_le

-- ExactEntropy/Tools/SqrtResolvent.lean
#print axioms SqrtResolvent.weight_integral
#print axioms SqrtResolvent.sqrt_sub_sqrt_eq_integral
#print axioms SqrtResolvent.whalf_mul_ge
#print axioms SqrtResolvent.lemmaR_half_delta
#print axioms SqrtResolvent.lemmaR_half

-- ExactEntropy/VarZBound.lean
#print axioms VarZBound.varZ_bound

-- ExactEntropy/Variance/AffSq.lean
#print axioms Variance.affSq_step
#print axioms Variance.affSq_step_uv

-- ExactEntropy/Variance/ExpectedGradient.lean
#print axioms Variance.propA_S
#print axioms Variance.cvar_le
#print axioms Variance.tower_W
#print axioms Variance.var_telescope_W

-- ExactEntropy/Variance/Klein2.lean
#print axioms Variance.continuous_Gm_X
#print axioms Variance.mt_normEig
#print axioms Variance.Gbar_nonneg

-- ExactEntropy/Variance/LipschitzStep.lean
#print axioms Variance.quad_comm_bound
#print axioms Variance.step_loewner
#print axioms Variance.step_swap
#print axioms Variance.g_lipschitz
#print axioms Variance.g_phase

-- ExactEntropy/Variance/LogSqBound.lean
#print axioms Variance.modulus_P1
#print axioms Variance.var_S_logSq

-- ExactEntropy/Variance/MomentBound.lean

-- ExactEntropy/Variance/MomentsScalar.lean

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

-- ExactEntropy/Variance/UpperGrad.lean
#print axioms Variance.g_upperGrad
#print axioms Variance.continuous_Gamma_g
#print axioms Variance.continuous_g

-- ExactEntropy/VarianceConditionalProof.lean

-- ExactEntropy/VarianceLogFreeProof.lean
#print axioms ExactEntropyStatement.theoremVar3_final

-- ExactEntropy/VarianceThetaFreeProof.lean

-- ExactEntropy/VarianceUnconditionalProof.lean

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
#print axioms NoisyA.Apriori.chain_step
#print axioms NoisyA.Apriori.apriori_a_of
#print axioms NoisyA.Apriori.apriori_b_of
#print axioms NoisyA.Apriori.apriori
#print axioms NoisyA.Apriori.apriori_a'
#print axioms NoisyA.Apriori.apriori_b'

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
#print axioms NoisyA.mtProd_le
#print axioms NoisyA.mtProd_le_mt
#print axioms NoisyA.integrable_mtProd_chain
#print axioms NoisyA.tower_mtProd
#print axioms NoisyA.tower_mt

-- Noisy/TheoremA/ChainVsEuler.lean
#print axioms NoisyA.ChainVsEuler.errScale_le
#print axioms NoisyA.ChainVsEuler.integral_sq_sub_eq
#print axioms NoisyA.ChainVsEuler.prop11_b
#print axioms NoisyA.ChainVsEuler.prop11_a

-- Noisy/TheoremA/EntropyProof.lean
#print axioms NoisyA.entropy_core
#print axioms NoisyA.entropy_b_of_moments
#print axioms NoisyA.entropy_a_of_moments

-- Noisy/TheoremA/EulerVsExact.lean
#print axioms NoisyA.hasDerivAt_Q
#print axioms NoisyA.abs_odeErr_le
#print axioms NoisyA.prod_gronwall_a_fin
#print axioms NoisyA.bridge_b
#print axioms NoisyA.bridge_a
#print axioms NoisyA.bridge_b_family
#print axioms NoisyA.bridge_a_family
#print axioms NoisyA.bridge_b_family_moment
#print axioms NoisyA.bridge_a_family_moment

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
#print axioms NoisyA.IsHier.le_stat
#print axioms NoisyA.IsHier.le_exp
#print axioms NoisyA.IsHier.le_four_exp

-- Noisy/TheoremA/Hierarchy.lean
#print axioms NoisyA.eul_basic
#print axioms NoisyA.eul_le_stat
#print axioms NoisyA.eul_le_noiseless_exp

-- Noisy/TheoremA/MomentProof.lean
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
#print axioms NoisyA.pathwise_monC
#print axioms NoisyA.pathwise_first_full
#print axioms NoisyA.noiseL_bounds

-- Noisy/TheoremA/ProductHierarchy.lean
#print axioms NoisyA.mem_PW
#print axioms NoisyA.prod_expand_le
#print axioms NoisyA.prod_expand_unif
#print axioms NoisyA.prod_expand_finset
#print axioms NoisyA.alg_id
#print axioms NoisyA.Lop_eq_sum_PWp
#print axioms NoisyA.Lmat_diag
#print axioms NoisyA.Lmat_tri
#print axioms NoisyA.Lmat_offrow_le
#print axioms NoisyA.abs_Lmat_le
#print axioms NoisyA.prod_gronwall_b
#print axioms NoisyA.prod_gronwall_a
#print axioms NoisyA.abs_eulErr_le

-- Noisy/TheoremA/ProductRecursion.lean
#print axioms NoisyA.ProductRecursion.prodMoments
#print axioms NoisyA.ProductRecursion.chain_rec

-- Noisy/TheoremA/Proof.lean
#print axioms NoisyA.theoremA_b
#print axioms NoisyA.theoremA_a
#print axioms NoisyA.theoremA_entropy_b
#print axioms NoisyA.theoremA_entropy_a

-- Noisy/TheoremA/Rates.lean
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

-- PcgLean headline theorems (these had no `#print axioms` line of their own)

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

-- BrauerLevels/SmallQ (note §5, q < t; statements in BrauerLevels/SmallQ/Statement.lean)

-- BrauerLevels/SmallQ/Generic (Prop. strata (c), q ≥ t; statement in BrauerLevels/SmallQ/GenericStatement.lean)

-- NewEigenvalues (note HigherMoment/NewEigenvalues/note/main.tex; statements in NewEigenvalues/*/Statement.lean)

-- StrongDesign (notes SecondMoment/StrongDesign/note/*.md; statements in Statement.lean, DepthStatement.lean, Architectures/Grid/*Statement.lean, UnifiedStatement.lean, RandomEdgeStatement.lean, RandomStrongStatement.lean, StrongStatement.lean, WallStatement.lean, BlockFreeStatement.lean, TheoremVStatement.lean, LightconeStatement.lean, GridDStatement.lean)
#print axioms StrongDesign.theorem1Mixed
#print axioms StrongDesign.theorem1Same
#print axioms StrongDesign.haarPauliTwirl
#print axioms StrongDesign.circuitPauliTwirl
#print axioms StrongDesign.supportLumping
#print axioms StrongDesign.theorem2
#print axioms StrongDesign.theorem3a
#print axioms StrongDesign.corollary3a
#print axioms StrongDesign.corollary3aNumeric
#print axioms StrongDesign.theorem3b
#print axioms StrongDesign.corollary3b
#print axioms StrongDesign.theorem3b'
#print axioms StrongDesign.gridBrickwork
#print axioms StrongDesign.gridDBrickwork
#print axioms StrongDesign.gridDBrickworkMeas
#print axioms StrongDesign.gridDLightcone
#print axioms StrongDesign.gridDBrickworkDepth
#print axioms StrongDesign.gridDBrickworkDepthMeas
#print axioms StrongDesign.gridDBrickworkDepthLower
#print axioms StrongDesign.lemmaA
#print axioms StrongDesign.omegaDegree
#print axioms StrongDesign.annealedReduction
#print axioms StrongDesign.theoremU
#print axioms StrongDesign.lemmaBa
#print axioms StrongDesign.lemmaBb
#print axioms StrongDesign.theoremUTau
#print axioms StrongDesign.theoremUSparsestTau
#print axioms StrongDesign.theoremW
#print axioms StrongDesign.theoremWTau
#print axioms StrongDesign.sameTypeWindows
#print axioms StrongDesign.strongDesignTheorem
#print axioms StrongDesign.strongDesignUniversal
#print axioms StrongDesign.strongDesignGrid
#print axioms StrongDesign.strongDesignBoundedDegree
#print axioms StrongDesign.wallTheorem
#print axioms StrongDesign.wallMatching
#print axioms StrongDesign.wallTimeLe
#print axioms StrongDesign.strongDesignWall
#print axioms StrongDesign.blockFreeTheorem
#print axioms StrongDesign.strongDesignBlockFree
#print axioms StrongDesign.annAdvantage_same_le
#print axioms StrongDesign.strongDesignRandomEdge
#print axioms StrongDesign.theoremUVolTau
#print axioms StrongDesign.strongDesignRandomEdgeVol
#print axioms StrongDesign.profileAbar
#print axioms StrongDesign.strongDesignRandomEdgeProfile
#print axioms StrongDesign.strongDesignRandomEdgeFill
#print axioms StrongDesign.strongDesignRandomEdgeHit
#print axioms StrongDesign.Local.annAdvantage_le_of_poisson_hit
#print axioms StrongDesign.crossing_seed_hit
#print axioms StrongDesign.exists_isDaryTree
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
#print axioms StrongDesign.theoremV
#print axioms StrongDesign.theoremVAvg
#print axioms StrongDesign.corollaryE
#print axioms StrongDesign.hypercubeWall
#print axioms StrongDesign.matchingLayerMean
#print axioms StrongDesign.randomMatchings
#print axioms StrongDesign.strongDesignExpansion
#print axioms StrongDesign.strongDesignHypercube
#print axioms StrongDesign.lightconeLowerBound
-- influence and connectivity criteria (statements in StrongDesign/CoreStatement.lean)
#print axioms StrongDesign.influenceIndependent
#print axioms StrongDesign.influenceUpper
#print axioms StrongDesign.influenceLower
#print axioms StrongDesign.influenceLowerSet
#print axioms StrongDesign.connectivityTheorem
#print axioms StrongDesign.connectivityWindows
#print axioms StrongDesign.influenceBlocks
-- independent random blocks (statements in StrongDesign/BlockStatement.lean)
#print axioms StrongDesign.blockCriterion
#print axioms StrongDesign.blockCriterionTypical
#print axioms StrongDesign.wallBlocks
#print axioms StrongDesign.sweepBoundary
#print axioms StrongDesign.randomEdgeBoundary
#print axioms StrongDesign.influenceAmplification
#print axioms StrongDesign.treeDesignLower
-- explicit 2-designs per architecture (statements in Architectures/TwoDesignStatement.lean)
#print axioms StrongDesign.twoDesignExpansion
#print axioms StrongDesign.twoDesignAllToAll
#print axioms StrongDesign.twoDesignStar
#print axioms StrongDesign.twoDesignTypical
#print axioms StrongDesign.twoDesignTypicalAllToAll
#print axioms StrongDesign.twoDesignExpanderSweeps
#print axioms StrongDesign.twoDesignBrickworkWindows
#print axioms StrongDesign.twoDesignBrickwork
#print axioms StrongDesign.twoDesignBrickworkLine
#print axioms StrongDesign.twoDesignHypercube
#print axioms StrongDesign.twoDesignMatchings
#print axioms StrongDesign.twoDesignWeak
#print axioms StrongDesign.twoDesignWeakTree
#print axioms StrongDesign.lightconeExperiment
#print axioms StrongDesign.lightconeGraph
#print axioms StrongDesign.lightconeGrid
#print axioms StrongDesign.lightconeLogDepth
-- measurable error (note SecondMoment/StrongDesign/note/measurable_error.md; statements in MeasurableStatement.lean)
#print axioms StrongDesign.measurableEquivalence
#print axioms StrongDesign.annMeasurableReduction
#print axioms StrongDesign.strongDesignTheoremMeas
#print axioms StrongDesign.strongDesignUniversalMeas
#print axioms StrongDesign.strongDesignGridMeas
#print axioms StrongDesign.strongDesignBoundedDegreeMeas
#print axioms StrongDesign.strongDesignWallMeas
#print axioms StrongDesign.strongDesignBlockFreeMeas
#print axioms StrongDesign.strongDesignExpansionMeas
#print axioms StrongDesign.strongDesignHypercubeMeas
#print axioms StrongDesign.strongDesignRandomEdgeMeas

-- StrongKDesign (Notes/02_12_strong_designs_brickwork_arbitrary.tex; definitions in StrongKDesign/Defs.lean, hypotheses in StrongKDesign/Hyp.lean)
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
#print axioms StrongKDesign.lawInvAvg_eq_lawAvg_rev
#print axioms StrongKDesign.brickworkDepth_k2
#print axioms StrongKDesign.sErrLe_level
#print axioms StrongKDesign.ladder_step_le
#print axioms StrongKDesign.interval_sErrLe
#print axioms StrongKDesign.interval_ladder
#print axioms StrongKDesign.interval_gSweep
#print axioms StrongKDesign.ofFn_run_blocks
#print axioms StrongKDesign.brickwork_kDesign_blocks
#print axioms StrongKDesign.ladder_eq
#print axioms StrongKDesign.brickworkKSweeps
#print axioms StrongKDesign.brickworkKDepth
#print axioms StrongKDesign.arbBlocksK
#print axioms StrongKDesign.arbWindowsK
#print axioms StrongKDesign.arbBlocksK_ofOS
#print axioms StrongKDesign.arbWindowsK_ofOS
#print axioms StrongKDesign.brickworkKSweeps_ofOS
#print axioms StrongKDesign.brickworkKDepth_ofOS
#print axioms StrongKDesign.stair_isGSweep
#print axioms StrongKDesign.period_isGSweep
#print axioms StrongKDesign.hasWindows_brickwork_gSweep
#print axioms StrongKDesign.middleBrickwork_of_middleGSweep
-- StrongKDesign, large q (TEX Thm 11; statements in StrongKDesign/LargeQStatement.lean, Imported result 5 is the hypothesis LargeQSandwich)
#print axioms StrongKDesign.tv_le_of_lower
#print axioms StrongKDesign.foldl_rep
#print axioms StrongKDesign.avg_rep
#print axioms StrongKDesign.wordErrLe_of_choi_lower

-- StrongKDesign/Sandwich (Eisert notes section 3: link operators, Lemmas 3.3 and 3.4)
#print axioms StrongKDesign.reindex_canonWires_wordLink
#print axioms StrongKDesign.isStrategy_wordLink
#print axioms StrongKDesign.abs_sub_le_of_parErrLe
#print axioms StrongKDesign.exists_coStrategy_trace_posLink
#print axioms StrongKDesign.trace_posLink_mul_wordLink
#print axioms StrongKDesign.posSemidef_posLink
-- StrongKDesign/Sandwich, wave 2 (testers vs experiments, wire-order bridge, (3.21)-(3.24), tester core of A7)
#print axioms StrongKDesign.kProb_eq_trace_kTester
#print axioms StrongKDesign.isTester_sum_kTester
#print axioms StrongKDesign.isCoStrategy_sum_kTester
#print axioms StrongKDesign.exists_tester_kProb
#print axioms StrongKDesign.exists_kComb_of_isTester
#print axioms StrongKDesign.abs_sub_le_of_wordErrLe
#print axioms StrongKDesign.reindex_canonWires_outerOp
#print axioms StrongKDesign.wordLink_mul
#print axioms StrongKDesign.abs_sub_le_of_parErrLe_wires
#print axioms StrongKDesign.outerOp_conj_idLastOut
#print axioms StrongKDesign.posSemidef_posLink_avgLink_sub_avgConj
#print axioms StrongKDesign.isStrategy_avgLink
#print axioms StrongKDesign.haarNorm_eq
#print axioms StrongKDesign.commute_haarNorm_outerOp
#print axioms StrongKDesign.trace_haarNorm_mul_wordLink
#print axioms StrongKDesign.wordLink_mul_right
#print axioms StrongKDesign.isTester_conj_innerOp
#print axioms StrongKDesign.re_trace_mul_avgLink_sub_le
#print axioms StrongKDesign.abs_sub_le_sandwich_core

-- StrongKDesign/Middle (snake Hamiltonian path through the D-dimensional grid, tiles and blocks)
#print axioms StrongKDesign.gridDAdj_snake
#print axioms StrongKDesign.snakeEdge_mem_brickwork_sweep
#print axioms StrongKDesign.period_isGSweep_snake
#print axioms StrongKDesign.tileIdx_spec
#print axioms StrongKDesign.block_size
#print axioms StrongKDesign.exists_block_of_edge
#print axioms StrongKDesign.card_blocks_of_edge_le
#print axioms StrongKDesign.card_blockSites
#print axioms StrongKDesign.snakeEdge_mem_blockSites
-- StrongKDesign/Sandwich, wave 3 (A7: OneSidedSandwich proved)
#print axioms StrongKDesign.tv_le_of_sum_sub_le
#print axioms StrongKDesign.lawAvg_sum
#print axioms StrongKDesign.lawInvAvg_sum
#print axioms StrongKDesign.haarLaw_sum
#print axioms StrongKDesign.sum_integral_kProb
#print axioms StrongKDesign.wordErrLe_of_tester
#print axioms StrongKDesign.exists_posEnvelope_avgLink
#print axioms StrongKDesign.numFwd_add_numBwd
#print axioms StrongKDesign.abs_sub_le_sandwich_tester
#print axioms StrongKDesign.lawAvg_cat3
#print axioms StrongKDesign.wordErrLe_sandwich_fwd
#print axioms StrongKDesign.flipQ_apply
#print axioms StrongKDesign.wordLink_flipW
#print axioms StrongKDesign.kProb_flipW
#print axioms StrongKDesign.haarLaw_conjTranspose
#print axioms StrongKDesign.wordErrLe_flip
#print axioms StrongKDesign.integral_prod_perm3
#print axioms StrongKDesign.wordErrLe_sandwich_adj
#print axioms StrongKDesign.oneSidedSandwich
-- StrongKDesign/Middle, wave 3 (P1 reduction, P4 Lemma 4.3, P6 Lemma 4.2 on brickwork, P7 recursion, constants)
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
#print axioms StrongKDesign.chanList_reverse_of_pairwise
#print axioms StrongKDesign.chanList_brickwork_reverse
#print axioms StrongKDesign.isBrickOrder_revOrder
#print axioms StrongKDesign.mErrLe_rev
#print axioms StrongKDesign.middleBrickwork_of_entropy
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
#print axioms StrongKDesign.Drel_snakeBlock_le_Kblk
#print axioms StrongKDesign.embedGate_comm_of_not_touches
#print axioms StrongKDesign.gateCE_comm_of_not_touches
#print axioms StrongKDesign.twirlDim_gateRep_le
#print axioms StrongKDesign.posSemidef_smul_gateCE_sub
#print axioms StrongKDesign.sweepState_gateSeq
#print axioms StrongKDesign.sum_Drel_gateSweep_le
#print axioms StrongKDesign.sum_Drel_gateSweep_le_vnEntropy
#print axioms StrongKDesign.sum_Drel_brickworkSweep_le_vnEntropy
#print axioms StrongKDesign.gateCE_revEdge
#print axioms StrongKDesign.sum_Drel_snakeEdge_le
#print axioms StrongKDesign.sum_Drel_snakeEdge_brickworkSweep_le_vnEntropy
#print axioms StrongKDesign.le_pow_midEll
#print axioms StrongKDesign.two_mul_sq_le_pow_midEll
#print axioms StrongKDesign.midLam_pos
#print axioms StrongKDesign.etaMid_pos
#print axioms StrongKDesign.blockCoeff_le_midKblk
#print axioms StrongKDesign.sweepConstJSLog_le_midPsweep
#print axioms StrongKDesign.midRec_le_half
#print axioms StrongKDesign.midCor45_large
#print axioms StrongKDesign.midCor45_small
-- Wave 4: StrongKDesign/Middle/Gluing.lean (Eisert Lemma 4.4, ordinary sectors)
#print axioms StrongKDesign.groupTwirl_eq_regionTwirl_of_copyRange
#print axioms StrongKDesign.cpLe_glue_of_copyRange
#print axioms StrongKDesign.regionCE_glue_cpLe
#print axioms StrongKDesign.regionCE_glue_cpLe_lower
#print axioms StrongKDesign.regionCE_glue_cpLe_two_sided
#print axioms StrongKDesign.haarCE_eq_regionCE_univ
#print axioms StrongKDesign.regionCE_block_glue_cpLe
#print axioms StrongKDesign.Drel_haarCE_le_sum_blocks
#print axioms StrongKDesign.gluingError_le_midTmin
#print axioms StrongKDesign.Drel_haarCE_le_sum_blocks_midEll
-- Wave 4: StrongKDesign/Middle/Cor45.lean (Eisert Cor 4.5 on matrices)
#print axioms StrongKDesign.regionCE_eq_blockTwirl
#print axioms StrongKDesign.regionCE_pathSites_eq_blockTwirl
#print axioms StrongKDesign.haarCE_eq_blockTwirl_snake
#print axioms StrongKDesign.Drel_blockTwirl_le_index
#print axioms StrongKDesign.Drel_haarCE_le_index
#print axioms StrongKDesign.Drel_blockTwirl_snakeInterval_le
#print axioms StrongKDesign.sum_blocks_le_two_mul
#print axioms StrongKDesign.Drel_haarCE_le_edgeSum_large
#print axioms StrongKDesign.Drel_haarCE_le_edgeSum_small
#print axioms StrongKDesign.brickwork_two_mul_succ
#print axioms StrongKDesign.edgeSum_le_midPsweep_mul
#print axioms StrongKDesign.Drel_brickState_le_large
#print axioms StrongKDesign.Drel_brickState_le_small
#print axioms StrongKDesign.entropyLe_brickwork_ordinary
#print axioms StrongKDesign.entropyLe_brickwork_small
#print axioms StrongKDesign.entropyLe_zero_sector
-- Wave 4: StrongKDesign/Middle/MixedLemmas.lean, QSector.lean (Eisert Lemma 5.3 on a region, Prop 5.4)
#print axioms StrongKDesign.Drel_regionCE_le
#print axioms StrongKDesign.Drel_regionCE_le'
#print axioms StrongKDesign.pairAlpha_ge_half
#print axioms StrongKDesign.pairZeta_le
#print axioms StrongKDesign.neg_log_one_sub_le_two_mul
#print axioms StrongKDesign.regionPairWeight_nonneg
#print axioms StrongKDesign.pullMap_mixedCE_regionIndepCE
#print axioms StrongKDesign.sum_Drel_regionCE_blocks_le
#print axioms StrongKDesign.Drel_haarCE_le_of_indep
#print axioms StrongKDesign.Drel_brickState_le_qsector
#print axioms StrongKDesign.Drel_regionCE_le_explicit
#print axioms StrongKDesign.indepTwirlData_of_bridges
#print axioms StrongKDesign.Drel_brickState_le_qsector_explicit
#print axioms StrongKDesign.Drel_brickState_le_two_sq_qsector
-- Wave 4: StrongKDesign/Middle/Iso.lean, Pinch.lean (Eisert Lemmas 6.1, 6.2)
#print axioms StrongKDesign.entropyLe_psd
#print axioms StrongKDesign.Drel_chanList_le_of_intertwiner
#print axioms StrongKDesign.isSectorIntertwiner_eprIso
#print axioms StrongKDesign.eprIso_mul_conjTranspose
#print axioms StrongKDesign.Drel_chanList_le_of_paired
#print axioms StrongKDesign.pinch_chanList
#print axioms StrongKDesign.Drel_pinch_le_binEntropy_of_block
#print axioms StrongKDesign.Drel_haarCE_le_block_add_binEntropy
-- Wave 4: StrongKDesign/Middle/PathGapSanity.lean, NoOS.lean
#print axioms StrongKDesign.pathGapGe_zero
#print axioms StrongKDesign.PathGapGe.le_one
#print axioms StrongKDesign.PathGapGe.mono
#print axioms StrongKDesign.isClosed_setOf_pathGapGe
#print axioms StrongKDesign.pathGapGe_pathGap
#print axioms StrongKDesign.pathGap_nonneg
#print axioms StrongKDesign.pathGap_le_one
#print axioms StrongKDesign.le_pathGap
#print axioms StrongKDesign.pathGapGe_iff_le_pathGap
#print axioms StrongKDesign.pathGap_zero_right
#print axioms StrongKDesign.arbBlocksK_noOS
#print axioms StrongKDesign.arbWindowsK_noOS
#print axioms StrongKDesign.brickworkKSweeps_noOS
#print axioms StrongKDesign.brickworkKDepth_noOS
-- Wave 4: StrongKDesign/Middle/SectorInduction.lean, BrickworkFree.lean (Eisert §6, P12, headline;
-- since wave 5, brickworkK*_free have no MixedInputs hypothesis: only 0 < Δ and PathGapGe q k Δ)
#print axioms StrongKDesign.Drel_chanList_le_weight
#print axioms StrongKDesign.Drel_pinch_chanList_le
#print axioms StrongKDesign.cohLe_of_localProj
#print axioms StrongKDesign.Drel_brickState_le_large_nord
#print axioms StrongKDesign.secLe_ordinary
#print axioms StrongKDesign.secLe_step
#print axioms StrongKDesign.secLe_level
#print axioms StrongKDesign.entropyLe_mixed
#print axioms StrongKDesign.middleBrickwork_of_inputs
#print axioms StrongKDesign.middleBrickwork_explicit
#print axioms StrongKDesign.kTheta_pos
#print axioms StrongKDesign.brickworkKSweeps_free
#print axioms StrongKDesign.brickworkKDepth_free
#print axioms StrongKDesign.brickworkKSweeps_of_le_pathGap
#print axioms StrongKDesign.brickworkKDepth_of_le_pathGap
#print axioms StrongKDesign.brickworkKSweeps_pathGap
#print axioms StrongKDesign.brickworkKDepth_pathGap
#print axioms StrongKDesign.kEpsL_136
#print axioms StrongKDesign.brickworkKSweepsGap
#print axioms StrongKDesign.brickworkKDepthGap
-- Wave 5: StrongKDesign/Middle/RegionBridge.lean, PairCentral.lean (region bridges, Eisert (5.9))
#print axioms StrongKDesign.regionMixedBridge_regionEquiv
#print axioms StrongKDesign.regionMixedBridge
#print axioms StrongKDesign.Drel_brickState_le_qsector_regions
#print axioms StrongKDesign.pairProj_eq_one_sub_regionPairKerProj
#print axioms StrongKDesign.pairCentral
-- Wave 5: StrongKDesign/Middle/IndepGlue.lean, RegionIndep.lean (gluing of the independent twirl)
#print axioms StrongKDesign.latFwdCE_latConjCE_comm
#print axioms StrongKDesign.Drel_latIndepCE_le_sum_blocks
#print axioms StrongKDesign.indepGlue_of_bridges
#print axioms StrongKDesign.pullMap_regionEquiv_fwdCE
#print axioms StrongKDesign.pullMap_regionEquiv_conjCE
#print axioms StrongKDesign.indepBridge_regionMixedEquiv
#print axioms StrongKDesign.indepGlue_regions
#print axioms StrongKDesign.Drel_brickState_le_qsector_glued
-- Wave 5: StrongKDesign/Middle/LocalProj.lean (Eisert Lemma 6.2, local pairing projection)
#print axioms StrongKDesign.pairProj_mul_localPairProj
#print axioms StrongKDesign.regionCE_mul_localPairProj
#print axioms StrongKDesign.cohLe_of_pairWeightLe
#print axioms StrongKDesign.coherence_of_pairWeightLe
-- Wave 5: StrongKDesign/Middle/Lemma52.lean, Lemma52Bridge.lean (Eisert Lemma 5.2)
#print axioms StrongKDesign.latPair_weight_le
#print axioms StrongKDesign.latPair_weight_le_of_Q
#print axioms StrongKDesign.proj_weight_le_of_Q
#print axioms StrongKDesign.trajWeight_le
#print axioms StrongKDesign.trajWeight_le_general
#print axioms StrongKDesign.qsector_weight_le
#print axioms StrongKDesign.etaMid_le_eta2
#print axioms StrongKDesign.weight_const_le_midTmin
#print axioms StrongKDesign.coh_const_le
#print axioms StrongKDesign.coh_weight_le_traj
#print axioms StrongKDesign.pairDominated_localPairProj
#print axioms StrongKDesign.pairWeightLe_of_mErrLe
#print axioms StrongKDesign.qsector_weight_le_regions
#print axioms StrongKDesign.pairWeightLe_coherence
#print axioms StrongKDesign.mixedInputs_coherence_etaMid
-- Wave 5: StrongKDesign/Middle/MixedDischarge.lean, BrickworkFree.lean (MixedInputs discharged; headline)
#print axioms StrongKDesign.two_mul_etaMid_le_eta2
#print axioms StrongKDesign.qsecLe_of_mErrLe
#print axioms StrongKDesign.mixedInputs_of_pathGap
#print axioms StrongKDesign.brickworkKSweeps_ofMixedInputs
#print axioms StrongKDesign.brickworkKDepth_ofMixedInputs

-- StrongKDesign/Tools (machinery of the strong k-design proof; moved from the core on 2026-12-03)
-- Tools/GapSlices.lean
#print axioms StrongKDesign.sum_trace_sliceMap
#print axioms StrongKDesign.hsGap_of_slices
#print axioms StrongKDesign.ptSwap_kron_conj
-- Tools/SweepProduction.lean
#print axioms StrongKDesign.sum_Drel_sweep_le
#print axioms StrongKDesign.sum_Drel_sweep_le_vnEntropy
#print axioms StrongKDesign.Drel_sweep_last_le
#print axioms StrongKDesign.Drel_sweep_last_le_of_later
#print axioms StrongKDesign.sum_Drel_sweep_le_of_overlap
#print axioms StrongKDesign.sum_Drel_sweep_le_vnEntropy_of_overlap
-- Tools/SweepProductionJS.lean
#print axioms StrongKDesign.Drel_sweep_last_le_of_later_js
#print axioms StrongKDesign.sum_Drel_sweep_le_of_overlap_js
#print axioms StrongKDesign.sum_Drel_sweep_le_vnEntropy_of_overlap_js
#print axioms StrongKDesign.Drel_sweep_last_le_of_later_of_qjs_le
#print axioms StrongKDesign.sum_Drel_sweep_le_of_overlap_of_qjs_le
#print axioms StrongKDesign.Drel_sweep_last_le_of_later_js_log
#print axioms StrongKDesign.sum_Drel_sweep_le_of_overlap_js_log
#print axioms StrongKDesign.sum_Drel_sweep_le_vnEntropy_of_overlap_js_log
#print axioms StrongKDesign.sweepConstJSLog_pow
#print axioms StrongKDesign.latConjCE_univ_latConjCE
-- Tools/MixedPairing.lean
#print axioms StrongKDesign.posSemidef_pairSum_sub_pairKerCompl
#print axioms StrongKDesign.pairKerCompl_le_pairSum_div
#print axioms StrongKDesign.posSemidef_smul_pairKerCompl_sub_pairOp
#print axioms StrongKDesign.posSemidef_pairSum_sq_sub
#print axioms StrongKDesign.pairOp_mul_mixedPermOp_of_ne
-- Tools/SectorDefect.lean
#print axioms StrongKDesign.Drel_condExp_sector_le
#print axioms StrongKDesign.Drel_condExp_sector_le'
#print axioms StrongKDesign.SectorDefectData.Drel_le
#print axioms StrongKDesign.SectorDefectData.pull
-- Tools/SlotTwirl.lean
#print axioms StrongKDesign.isCondExp_indepCE
#print axioms StrongKDesign.indepCE_pairOp_kron_one
#print axioms StrongKDesign.posSemidef_smul_indepCE_sub
-- Tools/MixedDefect.lean
#print axioms StrongKDesign.exists_indepCE_compress
#print axioms StrongKDesign.sectorDefectData_mixedCE
#print axioms StrongKDesign.Drel_mixedCE_indepCE_le
#print axioms StrongKDesign.Drel_mixedCE_indepCE_le'

-- StrongKDesign/MiddleArbFree.lean (middle theorem for arbitrary g-sweeps, Notes/plans/ARB_BRIEF.md)
#print axioms StrongKDesign.vPath_exists
#print axioms StrongKDesign.sum_Drel_vEdge_le
#print axioms StrongKDesign.winBlk_arb
#print axioms StrongKDesign.winBound_small
#print axioms StrongKDesign.winBound_large
#print axioms StrongKDesign.Drel_latIndepCE_le_sum_blocksV
#print axioms StrongKDesign.cohLeR_arb
#print axioms StrongKDesign.qsecLe_arb
#print axioms StrongKDesign.entropyLe_mixed_arb
#print axioms StrongKDesign.middleGSweep_of_parts
#print axioms StrongKDesign.middleGSweep_explicit
#print axioms StrongKDesign.middleGSweep_pathGap

-- StrongKDesign general architectures given the path gap (statements in StrongKDesign/ArbGapStatement.lean)

-- StrongKDesign routed middle count NarbR (Lemma 3.1 routing; Notes/plans/NARB_LEMMA31_PLAN.md; statements in
-- MiddleArbRouteStatement.lean)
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
#print axioms StrongKDesign.middleGSweep_of_partsG
#print axioms StrongKDesign.entropyLe_mixed_arbG
#print axioms StrongKDesign.NarbR_le_Narb
#print axioms StrongKDesign.NarbR_pathGap_le_Narb
#print axioms StrongKDesign.middleGSweep_explicitR
#print axioms StrongKDesign.middleGSweep_pathGapR
#print axioms StrongKDesign.winBound_treeR

-- StrongKDesign pair-removal levels without `log n` (NarbP; statements in MiddleArbPinchStatement.lean,
-- ArbGapPinchStatement.lean)
#print axioms StrongKDesign.PairAsg.re_trace_mul_cylProj_le_of_caps
#print axioms StrongKDesign.cells_weight_le_of_Q
#print axioms StrongKDesign.winCell_route
#print axioms StrongKDesign.cohStep_of_winCoh
#print axioms StrongKDesign.cohStep_cells
#print axioms StrongKDesign.secLe_level_of_cohStep
#print axioms StrongKDesign.entropyLe_mixed_of_cohStep
#print axioms StrongKDesign.middleWinAt_of_levels
#print axioms StrongKDesign.NarbP_le_NarbR
#print axioms StrongKDesign.middleGSweep_explicitP
#print axioms StrongKDesign.middleGSweep_pathGapP
#print axioms StrongKDesign.middleGSweepGapP
#print axioms StrongKDesign.arbBlocksKGapP
#print axioms StrongKDesign.arbWindowsKGapP

-- StrongKDesign weak additive k-designs (error notion in WeakStatement.lean)
-- depth lower bound for weak k-designs, Ω(log n) for every error < 1 (statements in WeakLowerStatement.lean)
#print axioms StrongKDesign.WeakLower.dmass_add
#print axioms StrongKDesign.WeakLower.dmass_single_lower
#print axioms StrongKDesign.WeakLower.exists_packing
#print axioms StrongKDesign.weakDepthLower
#print axioms StrongKDesign.weakDepthLowerErr
#print axioms StrongKDesign.weakDepthLowerQubit
#print axioms StrongKDesign.weakDepthNecessary
#print axioms StrongKDesign.annChanW_eq_sum
#print axioms StrongKDesign.iidLawW_parProb
#print axioms StrongKDesign.Drel_haarCE_avgGateCEw_le
#print axioms StrongKDesign.Drel_haarCE_annChanW_le_exp
#print axioms StrongKDesign.parErrLe_iidLawW_of_static
#print axioms StrongKDesign.weakErrLe_iidLawW_of_static
#print axioms StrongKDesign.regionCE_regionCE_of_subset
#print axioms StrongKDesign.pfGamma_le
#print axioms StrongKDesign.Drel_haarCE_le_pfCpath_vEdgeSum
#print axioms StrongKDesign.Drel_haarCE_le_tree
#print axioms StrongKDesign.gateCE_edgeSwap
#print axioms StrongKDesign.exists_connected_cost_le
#print axioms StrongKDesign.treePackingE_of_cutBound

-- StrongKDesign/RandomLayer (all-to-all random circuits, Notes/plans/RANDOM_BRIEF.md)
#print axioms StrongKDesign.k2_of_goodL

-- StrongKDesign/Annealed (all-to-all random circuits, annealed route, Notes/plans/ANNEALED_BRIEF.md)

-- StrongKDesign/Witness (all-to-all random circuits, single logarithm in n; witness pinching)
#print axioms StrongKDesign.Drel_witness_le
#print axioms StrongKDesign.indepF_glue

-- StrongKDesign expanders and K_n in single-log depth (Notes/plans/EXPANDER_LOGDEPTH_PLAN.md)
#print axioms StrongKDesign.blockMiddle_tv
#print axioms StrongKDesign.blockMiddle_tv_inv
#print axioms StrongKDesign.localApprox_sweeps
#print axioms StrongKDesign.exists_completeSeed
#print axioms StrongKDesign.expanderKDesignLogGap
#print axioms StrongKDesign.completeKDesignLogGap

-- StrongKDesign expanders, one logarithm in n, arbitrary window schedules (cells; statements in
-- Architectures/Expander/ExpanderSingleLogStatement.lean)
#print axioms StrongKDesign.latIndepCE_latPair
#print axioms StrongKDesign.Drel_leaf_le
#print axioms StrongKDesign.sum_good_jq_le
#print axioms StrongKDesign.clusterExpGe_cellGraph
#print axioms StrongKDesign.re_trace_leafBadProj_le
#print axioms StrongKDesign.graphWin_expanderSweep
#print axioms StrongKDesign.staticM
#print axioms StrongKDesign.qsecLe_graphWin
#print axioms StrongKDesign.middleGraph_explicit
#print axioms StrongKDesign.middleGraphGapS
#print axioms StrongKDesign.expanderGraphKGapS
#print axioms StrongKDesign.expanderGraphKGapAll

-- StrongKDesign random edges of an expander, one logarithm in n (statement in
-- Architectures/Expander/RandomEdgeExpanderStatement.lean)
#print axioms StrongKDesign.sum_reW_mul
#print axioms StrongKDesign.reChat_cut_le
#print axioms StrongKDesign.iidLevelW
#print axioms StrongKDesign.sErrLe_iidLawW_of_blocks
#print axioms StrongKDesign.k2_iidLawW

-- StrongKDesign random edges of any connected graph (statements in RandomEdgeGraphStatement.lean)
#print axioms StrongKDesign.k2_iidLawW_deg

-- StrongKDesign random edges of any connected graph, single-log middle (statements in RandomEdgeSingleStatement.lean)
#print axioms StrongKDesign.SetChain.setChain_decay
#print axioms StrongKDesign.Drel_regionCE_le_connOn
#print axioms StrongKDesign.Drel_latIndepCE_le_connOn

-- StrongKDesign random edges of a c-edge-connected graph (statements in RandomEdgeCutStatement.lean)
#print axioms StrongKDesign.SetChain.setChain_decay_cut
#print axioms StrongKDesign.graphPacking_rcSigma
#print axioms StrongKDesign.secLeW_ordinary_cut

-- StrongKDesign matched reduction from k to 2 for random edges (statements in MatchedStatement.lean, MatchedConstStatement.lean,
-- MatchedExpanderStatement.lean, MatchedLogStatement.lean)
#print axioms StrongKDesign.iidLawW_reW_top
#print axioms StrongKDesign.randomEdgeMatchedLog
#print axioms StrongKDesign.randomEdgeMatchedLogConst
#print axioms StrongKDesign.randomEdgeMatchedDegAny
#print axioms StrongKDesign.randomEdgeMatchedDegAnyConst
#print axioms StrongKDesign.windowMatchedEx
#print axioms StrongKDesign.windowMatchedSparseEx
#print axioms StrongKDesign.windowTwoPart
#print axioms StrongKDesign.parErrLe_iidLawW_add_mul
#print axioms StrongKDesign.aFwdLe_of_sErrLe
#print axioms StrongKDesign.cut_lower_of_parErrLe
#print axioms StrongKDesign.graph_log_lower_of_parErrLe
#print axioms StrongKDesign.ConeLower.cone_lower_diam
#print axioms StrongKDesign.Coupon.couponLower

-- StrongKDesign matched reduction from k to 2 with a factor log log n, random edges of any connected graph (statement in
-- RandomEdge/LogLog/Statement.lean)
#print axioms StrongKDesign.manyCuts_lower
#print axioms StrongKDesign.classes_log_le
#print axioms StrongKDesign.decayData_mixed
#print axioms StrongKDesign.ScaleChain.exists_weightHyp
#print axioms StrongKDesign.ScaleChain.potential_step
#print axioms StrongKDesign.ScaleChain.change_of_scale
#print axioms StrongKDesign.ScaleChain.engine_decay
#print axioms StrongKDesign.matchedLogLog_middle
#print axioms StrongKDesign.randomEdgeMatchedLogLog

-- StrongKDesign matched reduction from k to 2 at 2-design error θ/n with a constant factor (statement in
-- RandomEdge/MatchedLog/ErrDivNStatement.lean)
#print axioms StrongKDesign.div_mul_log_le_of_inv
#print axioms StrongKDesign.matchedLog_of_le_inv
#print axioms StrongKDesign.randomEdgeMatchedErrDivN
#print axioms StrongKDesign.randomEdgeMatchedErrDivNConst


-- StrongKDesign path gap: positivity (StrongKDesign/Middle/PathGapPos.lean)
#print axioms StrongKDesign.regTwirlR_overlap
#print axioms StrongKDesign.regTwirlR_union_fixed
#print axioms StrongKDesign.PathGapAt.interval
#print axioms StrongKDesign.pathGapAt_of_parts
#print axioms StrongKDesign.exists_pathGapGe_pos
#print axioms StrongKDesign.pathGap_pos
-- the value of the path gap (StrongKDesign/Middle/PathGapValue.lean, from the library PathGap)
#print axioms StrongKDesign.pathGap_eq
#print axioms StrongKDesign.pathGapGe_value
#print axioms StrongKDesign.exists_pathGapGe

-- StrongKDesign gate counts for random edges of a graph (statements in Architectures/RandomEdges/DepthStatement.lean and
-- MatchedExpanderStatement.lean)
#print axioms StrongKDesign.forward_quarter
#print axioms StrongKDesign.randomEdgeExpansion
#print axioms StrongKDesign.randomEdgeExpansionConst
#print axioms StrongKDesign.randomEdgeExpansionDeg
#print axioms StrongKDesign.randomEdgeExpansionDegConst
#print axioms StrongKDesign.randomEdgeAllToAll
#print axioms StrongKDesign.randomEdgeAllToAllConst
#print axioms StrongKDesign.randomEdgeStar
#print axioms StrongKDesign.randomEdgeStarConst
#print axioms StrongKDesign.randomEdgeDiam
#print axioms StrongKDesign.randomEdgeDiamConst
#print axioms StrongKDesign.randomEdgeMatchedExpanderEx
#print axioms StrongKDesign.randomEdgeMatchedExpanderExConst
#print axioms StrongKDesign.randomEdgeMatchedAllToAllEx
#print axioms StrongKDesign.randomEdgeMatchedAllToAllExConst

-- StrongKDesign consecutive sweeps of any connected graph (statements in StrongKDesign/SweepStatement.lean and
-- Architectures/Sweeps/SweepRowsStatement.lean)
#print axioms StrongKDesign.qsecLe_sweep
#print axioms StrongKDesign.middleSweep
#print axioms StrongKDesign.middleSweepLog
#print axioms StrongKDesign.sweepDesignK
#print axioms StrongKDesign.sweepAnyGraphK
#print axioms StrongKDesign.sweepExpanderK
#print axioms StrongKDesign.sweepBrickworkK
-- StrongKDesign weak relative-error k-designs on every architecture (statements in StrongKDesign/RelDesignStatement.lean)
#print axioms StrongKDesign.relKDesign
#print axioms StrongKDesign.relKDesignAdaptive
#print axioms StrongKDesign.relKDesignWeak
-- The same for random edges (statements in StrongKDesign/RelDesignRandomStatement.lean)
#print axioms StrongKDesign.relRandomEdge
#print axioms StrongKDesign.relRandomEdgeAdaptive
-- The two-block lift (statement in StrongKDesign/Cascade/Statement.lean, proof in StrongKDesign/Cascade/Proof.lean)
#print axioms StrongKDesign.cascadeLift
#print axioms StrongKDesign.sErrLe_of_measure
-- Random edges: strong k-designs from parallel error in every sector (statements in RandomEdge/CascadeStatement.lean)
#print axioms StrongKDesign.randomEdgeStrongOfParallel
#print axioms StrongKDesign.randomEdgeStrongTime
-- Random-edge headlines through the cascade lift, no path-gap hypothesis (statements in
-- RandomEdge/MatchedLog/CascStatement.lean, Architectures/RandomEdges/DepthCascStatement.lean and
-- MatchedExpanderCascStatement.lean)
#print axioms StrongKDesign.randomEdgeMatchedLogConstCasc
#print axioms StrongKDesign.randomEdgeMatchedDegAnyConstCasc
#print axioms StrongKDesign.randomEdgeExpansionConstCasc
#print axioms StrongKDesign.randomEdgeExpansionDegConstCasc
#print axioms StrongKDesign.randomEdgeAllToAllConstCasc
#print axioms StrongKDesign.randomEdgeStarConstCasc
#print axioms StrongKDesign.randomEdgeDiamConstCasc
#print axioms StrongKDesign.randomEdgeMatchedExpanderExConstCasc
#print axioms StrongKDesign.randomEdgeMatchedAllToAllExConstCasc
-- Sweeps of a connected graph: strong k-designs in k log(2k) log(2nk/ε) sweeps (statements in
-- Architectures/Sweeps/HeadlineStatement.lean, RowsSharpStatement.lean and StrongKDesign/SweepSharp/HeadlineStatement.lean)
#print axioms StrongKDesign.periodicDesign
#print axioms StrongKDesign.periodicProfileDesign
#print axioms StrongKDesign.periodicDesignFixedK
#print axioms StrongKDesign.sweepSharpDesign
#print axioms StrongKDesign.sweepSharpDesignPoly
#print axioms StrongKDesign.rowDiam
#print axioms StrongKDesign.rowPathCycle
#print axioms StrongKDesign.rowTree
#print axioms StrongKDesign.rowDaryTree
#print axioms StrongKDesign.rowExpander
#print axioms StrongKDesign.rowGrid
#print axioms StrongKDesign.rowDiamFixedK
#print axioms StrongKDesign.rowPathCycleFixedK
#print axioms StrongKDesign.rowTreeFixedK
#print axioms StrongKDesign.rowDaryTreeFixedK
#print axioms StrongKDesign.rowExpanderFixedK
#print axioms StrongKDesign.rowGridFixedK
-- Middle theorems for sweeps and harmonic reassembly (statements in StrongKDesign/SweepSharp/)
#print axioms StrongKDesign.middleSweepSharp
#print axioms StrongKDesign.middleSweepSharp_ge
#print axioms StrongKDesign.middleSweepSeed
#print axioms StrongKDesign.harmonicReassembly
-- Two-copy counts for sweeps (statements in Architectures/Sweeps/ProfileStatement.lean, DiamStatement.lean,
-- DiamPathStatement.lean, ChosenStatement.lean, TreeSlowStatement.lean)
#print axioms StrongKDesign.profileK2
#print axioms StrongKDesign.profileSweepK
#print axioms StrongKDesign.profileWHalf
#print axioms StrongKDesign.profileWLog
#print axioms StrongKDesign.profileVoter
#print axioms StrongKDesign.diameterSweeps
#print axioms StrongKDesign.pathPowerK2
#print axioms StrongKDesign.chosenSchedule
#print axioms StrongDesign.TreeSlow.treeSlowSegment
#print axioms StrongDesign.TreeSlow.treeSlowDesign
-- A designed schedule, weak relative error, the order lower bound, and the seed of random matchings (statements in
-- StrongKDesign/Chosen/HeadlineStatement.lean, IntervalProj/Statement.lean, OrderLower/Statement.lean,
-- Matching/Statement.lean)
#print axioms StrongKDesign.Chosen.chosenDesign
#print axioms StrongKDesign.Chosen.chosenDesignGap
#print axioms StrongKDesign.Chosen.chosenRowTree
#print axioms StrongKDesign.Chosen.chosenRowExpander
#print axioms StrongKDesign.Chosen.chosenRowComplete
#print axioms StrongKDesign.Chosen.chosenRowTreeFixedK
#print axioms StrongKDesign.Chosen.chosenRowExpanderFixedK
#print axioms StrongKDesign.Chosen.chosenRowCompleteFixedK
#print axioms StrongKDesign.IntervalProj.weakRelSweep
#print axioms StrongKDesign.IntervalProj.weakRelSweepGap
#print axioms StrongKDesign.OrderLower.orderRankBound
#print axioms StrongKDesign.OrderLower.orderGateLower
#print axioms StrongKDesign.OrderLower.orderDepthLower
#print axioms StrongKDesign.matchingSeed
-- Strong k-designs from independent random matchings (statements in StrongKDesign/Matching/Statement.lean and
-- HeadlineStatement.lean)
#print axioms StrongKDesign.middleMatching
#print axioms StrongKDesign.matchingDesign
#print axioms StrongKDesign.matchingDesignGap
