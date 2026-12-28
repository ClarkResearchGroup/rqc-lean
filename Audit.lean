import ExactEntropy
import EntropyRates
import Noisy
import PcgLean
import BrickworkGap
import BrauerLevels.Levels.Sharp
import BrauerLevels.Config.Moment
import BrauerLevels.Config.Jcomb
import BrauerLevels.Config.Split
import BrauerLevels.Generic.Basis
import BrauerLevels.Generic.ClosedForm
import BrauerLevels.SmallQ.Count
import BrauerLevels.SmallQ.Generic
import NewEigenvalues
import PathGap
import StrongDesign
import ApproxDesign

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
#print axioms ExactEntropyStatement.theoremConc

-- EntropyRates/ConcThetaFreeProof.lean
#print axioms ExactEntropyStatement.theoremConc2

-- EntropyRates/Covariance/Master1.lean
#print axioms Covariance.hasDerivAt_E_master1
#print axioms Covariance.hasDerivAt_psi_labL
#print axioms Covariance.hasDerivAt_psi_labL_zero

-- EntropyRates/FirstOrderTerm/Main.lean
#print axioms Main.main_eps2
#print axioms Main.main_eps2_envelope
#print axioms Main.fluct_eps2

-- EntropyRates/Profiles/Main.lean
#print axioms Main.main_eps2_phi
#print axioms Main.main_eps2_all

-- EntropyRates/Proof.lean
#print axioms ExactEntropyStatement.theorem3
#print axioms ExactEntropyStatement.theorem3'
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
#print axioms Main.main_explicit
#print axioms Main.main_explicit_full
#print axioms Main.main_clean

-- ExactEntropy/MainCleanAll.lean
#print axioms Main.main_clean_all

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
#print axioms ExactEntropyStatement.poincareU'

-- ExactEntropy/Proof.lean
#print axioms ExactEntropyStatement.theorem1
#print axioms ExactEntropyStatement.theorem2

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
#print axioms ThetaFree.var_S_thetaFree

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
#print axioms Variance.var_S_moment

-- ExactEntropy/Variance/MomentsScalar.lean
#print axioms Variance.Em2_scalar_le
#print axioms Variance.m3_newton_scalar
#print axioms Variance.Em3_scalar_le
#print axioms Variance.Em3_scalar_le_simple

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
#print axioms ExactEntropyStatement.PoincareU'_iff
#print axioms ExactEntropyStatement.theoremVar1
#print axioms ExactEntropyStatement.theoremVar2

-- ExactEntropy/VarianceLogFreeProof.lean
#print axioms ExactEntropyStatement.theoremVar3_final

-- ExactEntropy/VarianceThetaFreeProof.lean
#print axioms ExactEntropyStatement.theoremVar2'_final

-- ExactEntropy/VarianceUnconditionalProof.lean
#print axioms ExactEntropyStatement.theoremVar1_final
#print axioms ExactEntropyStatement.theoremVar2_final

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
#print axioms NoisyStatement.Ex_trace_sq_of_P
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
#print axioms PCG.thm11
#print axioms PCG.thm11_of_cert
#print axioms PCG.thm11_q2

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
#print axioms BrauerLevels.evInjective
#print axioms BrauerLevels.evRange
#print axioms BrauerLevels.gramKron
#print axioms BrauerLevels.evTop
#print axioms BrauerLevels.evKernel
#print axioms BrauerLevels.strataSup
#print axioms BrauerLevels.strataActive
#print axioms BrauerLevels.strataKernel
#print axioms BrauerLevels.evBlockInjective
#print axioms BrauerLevels.evBlockRange
#print axioms BrauerLevels.evBlockStratum
#print axioms BrauerLevels.blockGramKron
#print axioms BrauerLevels.noGoMobius
#print axioms BrauerLevels.noGoMobiusKernel
#print axioms BrauerLevels.adaptedOfStrata
#print axioms BrauerLevels.siteDim
#print axioms BrauerLevels.siteDisjointLeft
#print axioms BrauerLevels.siteDisjointRight
#print axioms BrauerLevels.siteNoAdapted
#print axioms BrauerLevels.avoidCountLt
#print axioms BrauerLevels.siteNoAdaptedF3
#print axioms BrauerLevels.siteDimLtF3
#print axioms BrauerLevels.catalanIneq

-- BrauerLevels/SmallQ/Generic (Prop. strata (c), q ≥ t; statement in BrauerLevels/SmallQ/GenericStatement.lean)
#print axioms BrauerLevels.strataGeneric

-- NewEigenvalues (note Misc/NewEigenvalues/note/main.tex; statements in NewEigenvalues/*/Statement.lean)
#print axioms NewEigenvalues.betaMoment
#print axioms NewEigenvalues.ballRadialLaw
#print axioms NewEigenvalues.ballMoment
#print axioms NewEigenvalues.ballTotalMass
#print axioms NewEigenvalues.charFunRadial
#print axioms NewEigenvalues.charFunLimit
#print axioms NewEigenvalues.charFun3D
#print axioms NewEigenvalues.cosMoment
#print axioms NewEigenvalues.cosSqLaw
#print axioms NewEigenvalues.projSpec
#print axioms NewEigenvalues.corXiMean
#print axioms NewEigenvalues.corXiBounds
#print axioms NewEigenvalues.stiefelHaarExists
#print axioms NewEigenvalues.nuEigenvalues
#print axioms NewEigenvalues.kcPositive
#print axioms NewEigenvalues.hypHUnique
#print axioms NewEigenvalues.gapBounds
#print axioms NewEigenvalues.kcOneGe
#print axioms NewEigenvalues.theoremL
#print axioms NewEigenvalues.theoremLProduct
#print axioms NewEigenvalues.kcOneLe
#print axioms NewEigenvalues.theoremUa
#print axioms NewEigenvalues.xSigmaPoint
#print axioms NewEigenvalues.tauCBij
#print axioms NewEigenvalues.oneSubTauC
#print axioms NewEigenvalues.jacobiMass
#print axioms NewEigenvalues.jacobiMarginal
#print axioms NewEigenvalues.discMass
#print axioms NewEigenvalues.discMarginal
#print axioms NewEigenvalues.boxBound
#print axioms NewEigenvalues.gaussBound
#print axioms NewEigenvalues.gammaIdentity
#print axioms NewEigenvalues.gammaIdentityCenter
#print axioms NewEigenvalues.tanRatioGt
#print axioms NewEigenvalues.cornerMassGe
#print axioms NewEigenvalues.betaHalfLine
#print axioms NewEigenvalues.betaUnit
#print axioms NewEigenvalues.cornerMass
#print axioms NewEigenvalues.arcsineMoment
#print axioms NewEigenvalues.arcsineMomentReal
#print axioms NewEigenvalues.arcsineMass
#print axioms NewEigenvalues.arcsineMean
#print axioms NewEigenvalues.aSymbol
#print axioms NewEigenvalues.aSymbolImag
#print axioms NewEigenvalues.aSymbolZero
#print axioms NewEigenvalues.cothBound
#print axioms NewEigenvalues.aSymbolBound
#print axioms NewEigenvalues.aSymbolSup
#print axioms NewEigenvalues.fThetaEval
#print axioms NewEigenvalues.k1Invariants
#print axioms NewEigenvalues.k2Formula
#print axioms NewEigenvalues.vvNull
#print axioms NewEigenvalues.qOfEval
#print axioms NewEigenvalues.k4IJ
#print axioms NewEigenvalues.k4Product
#print axioms NewEigenvalues.k4Diag
#print axioms NewEigenvalues.nuOrder
#print axioms NewEigenvalues.weylMono
#print axioms NewEigenvalues.e1
#print axioms NewEigenvalues.e2
#print axioms NewEigenvalues.e3
#print axioms NewEigenvalues.e4RankOne
#print axioms NewEigenvalues.e4
#print axioms NewEigenvalues.e5
#print axioms NewEigenvalues.e5Det
#print axioms NewEigenvalues.e6Sy
#print axioms NewEigenvalues.e6Exp
#print axioms NewEigenvalues.realignLocal
#print axioms NewEigenvalues.xiLocalInvariant
#print axioms NewEigenvalues.xiAbsLe
#print axioms NewEigenvalues.xiFromTauSum
#print axioms NewEigenvalues.xiMomentsOfTau
#print axioms NewEigenvalues.xiHaarMoments
#print axioms NewEigenvalues.xiEigenForm
#print axioms NewEigenvalues.tauLawMoment
#print axioms NewEigenvalues.beta22Moment
#print axioms NewEigenvalues.symbolBExpect
#print axioms NewEigenvalues.symbolBCharpoly
#print axioms NewEigenvalues.symbolBSpectrum
#print axioms NewEigenvalues.symbolBValue
#print axioms NewEigenvalues.symbolB'Expect
#print axioms NewEigenvalues.symbolB'Charpoly
#print axioms NewEigenvalues.symbolB'Top
#print axioms NewEigenvalues.symbolB'Spectrum
#print axioms NewEigenvalues.lkClosedForm
#print axioms NewEigenvalues.lkGt
#print axioms NewEigenvalues.lkValues
#print axioms NewEigenvalues.upperTrivialIntegral
#print axioms NewEigenvalues.upperTrivial
#print axioms NewEigenvalues.minMaxRatio
#print axioms NewEigenvalues.uniqueness
#print axioms NewEigenvalues.domination
#print axioms NewEigenvalues.dominationPow
#print axioms NewEigenvalues.dominationRadius
#print axioms NewEigenvalues.dominationSpectral
#print axioms NewEigenvalues.absorptionSup
#print axioms NewEigenvalues.absorptionStep
#print axioms NewEigenvalues.hDerivRatio
#print axioms NewEigenvalues.quasiConvexH
#print axioms NewEigenvalues.assemblyPiece

-- StrongDesign (notes SecondMoment/StrongDesign/note/*.md; statements in Statement.lean, DepthStatement.lean, GridStatement.lean, UnifiedStatement.lean, RandomEdgeStatement.lean, RandomStrongStatement.lean, StrongStatement.lean, WallStatement.lean, BlockFreeStatement.lean, TheoremVStatement.lean, LightconeStatement.lean, GridDStatement.lean)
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
#print axioms StrongDesign.theorem4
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
#print axioms StrongDesign.propR1
#print axioms StrongDesign.propR4
#print axioms StrongDesign.completeK1
#print axioms StrongDesign.completeK1Tau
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
#print axioms StrongDesign.theoremV
#print axioms StrongDesign.theoremVAvg
#print axioms StrongDesign.corollaryE
#print axioms StrongDesign.hypercubeWall
#print axioms StrongDesign.matchingLayerMean
#print axioms StrongDesign.randomMatchings
#print axioms StrongDesign.strongDesignExpansion
#print axioms StrongDesign.strongDesignHypercube
#print axioms StrongDesign.lightconeLowerBound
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

-- PathGap: the theorems for `q ≥ 3`, without further hypotheses
#print axioms PathGap.threeSiteTheorem
#print axioms PathGap.gapTheorem
#print axioms PathGap.pathGapTheorem
#print axioms PathGap.brickworkTheorem
-- PathGap: components. `chainTheorem`, `brickworkChainTheorem` and `pathGapValue` have the three-site
-- bound as a hypothesis; `reductionTheorem` has the three-site bound at one order and `CasimirSectorBound` as hypotheses. Both are proved for `q ≥ 3`.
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
-- ApproxDesign: operational definitions of designs, equivalences and circuit theorems
#print axioms ApproxDesign.strongIffTV
#print axioms ApproxDesign.relativeIffMomentOrder
#print axioms ApproxDesign.relativeIffPosterior
#print axioms ApproxDesign.relativeSuccess
#print axioms ApproxDesign.relativeWindows
#print axioms ApproxDesign.relativeWindowsBound
#print axioms ApproxDesign.relativeBrickwork
#print axioms ApproxDesign.relativeBrickworkLower
#print axioms ApproxDesign.strongWindows
#print axioms ApproxDesign.strongWall
#print axioms ApproxDesign.strongGridBrickwork
#print axioms ApproxDesign.strongHypercube
#print axioms ApproxDesign.strongRandomEdges
#print axioms ApproxDesign.strongLightconeLower
#print axioms ApproxDesign.strongLogDepthLower
#print axioms ApproxDesign.strongGridBrickworkLower
#print axioms ApproxDesign.IsStrongDesign.of_le
#print axioms ApproxDesign.IsRelativeDesign.of_le
#print axioms ApproxDesign.isStrongDesign_circuitLaw_iff
#print axioms ApproxDesign.isRelativeDesign_circuitLaw_iff
#print axioms ApproxDesign.additiveOfStrong
#print axioms ApproxDesign.strongIffAdditive
#print axioms ApproxDesign.strongIffAdditiveCircuit
#print axioms ApproxDesign.additiveOfRelativeRoundTrip
#print axioms ApproxDesign.additiveOfRelativeCircuit
#print axioms ApproxDesign.additiveOfRelativeDepth
