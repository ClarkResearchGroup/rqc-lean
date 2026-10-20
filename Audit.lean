import ExactEntropy
import PcgLean

/-!
# Axiom audit

`lake build Audit` prints the axioms of every theorem that used to carry a `#print axioms` line
in its own file. Every report should read `[propext, Classical.choice, Quot.sound]`.
-/


-- ExactEntropy/Analysis/DClosedForm.lean
#print axioms DClosedForm.D_eq

-- ExactEntropy/Analysis/DiffUnderIntegral.lean
#print axioms HFDischarge.hfd_bound_deriv
#print axioms HFDischarge.hfd_bound_val

-- ExactEntropy/Brownian/Model.lean
#print axioms Brownian.Lambda_single_one
#print axioms Brownian.hasDerivAt_Lambda_single_zero
#print axioms Brownian.ED_brownian

-- ExactEntropy/CChannel/Basic.lean
#print axioms CChannel.emLabel_eq_shift
#print axioms CChannel.abs_p4_le

-- ExactEntropy/CChannel/CharFormula22.lean
#print axioms CChannel.charformula22
#print axioms CChannel.nμ_closed_forms
#print axioms CChannel.sum_abs_chi_n
#print axioms CChannel.sum_chi_n

-- ExactEntropy/CChannel/PivotAlgebra.lean
#print axioms CChannel.pivA_quad_norm_le
#print axioms CChannel.pivA_topLeft_quad_norm_le
#print axioms CChannel.pivA_colAbove_normSq_le
#print axioms CChannel.pivA_pivot_identity
#print axioms CChannel.pivA_R_bounds
#print axioms CChannel.pivA_schurPivot_mem
#print axioms CChannel.pivA_schurPivot_mem_y
#print axioms CChannel.pivA_cj_one_add
#print axioms CChannel.pivA_continuous_schurPivot
#print axioms CChannel.pivA_integrable_rpow
#print axioms CChannel.pivA_integrable_log

-- ExactEntropy/CChannel/PivotM1.lean
#print axioms CChannel.pm1F_bounds
#print axioms CChannel.m1P_rel
#print axioms CChannel.ρ₁P_term

-- ExactEntropy/CChannel/PivotRel.lean
#print axioms CChannel.pivot_tendsto
#print axioms CChannel.pivot_tendsto_shift
#print axioms CChannel.pivot_rel
#print axioms CChannel.pivot_rel_log
#print axioms CChannel.ρmP_le
#print axioms CChannel.κρP_le_half

-- ExactEntropy/CChannel/Zeta4Proof.lean
#print axioms CChannel.zeta4Facts

-- ExactEntropy/ChebSplit.lean
#print axioms ChebSplit.abs_integral_log_le'
#print axioms ChebSplit.abs_integral_DZ_le
#print axioms ChebSplit.fluct

-- ExactEntropy/CleanFromExplicit.lean
#print axioms CleanFromExplicit.cPivot_le
#print axioms CleanFromExplicit.clean_pivot

-- ExactEntropy/ConcProof.lean
#print axioms ExactEntropyStatement.theoremConc

-- ExactEntropy/ConcProof2.lean
#print axioms ExactEntropyStatement.theoremConc2

-- ExactEntropy/ConcProof3.lean
#print axioms ExactEntropyStatement.theoremConc3

-- ExactEntropy/DetFloor.lean
#print axioms DetFloor.log_one_add_ge
#print axioms DetFloor.neg_log_det_le
#print axioms DetFloor.det_floor

-- ExactEntropy/EntropyIdentity.lean
#print axioms EntropyIdentity.entropy_identity
#print axioms EntropyIdentity.decomp0
#print axioms EntropyIdentity.abs_mul_log_le
#print axioms EntropyIdentity.abs_D_le

-- ExactEntropy/EulerMaclaurin.lean
#print axioms EulerMaclaurin.EDEM_exact
#print axioms EulerMaclaurin.iteratedDeriv_four_g_bound
#print axioms EulerMaclaurin.phi_tail
#print axioms EulerMaclaurin.euler_maclaurin_eq
#print axioms EulerMaclaurin.euler_maclaurin_bound
#print axioms EulerMaclaurin.EDbound

-- ExactEntropy/Final/EntropyBounds.lean
#print axioms Final.S_nonneg
#print axioms Final.S_le_log
#print axioms Final.integral_S_nonneg
#print axioms Final.integral_S_le_log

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
#print axioms Core.geom_le_arith
#print axioms FluctGlue.Λ0_le
#print axioms FluctGlue.V_le_Vb
#print axioms CChannel.zeta_nonneg_of_close

-- ExactEntropy/FluctSimple.lean
#print axioms FluctSimple.Phifl_simple

-- ExactEntropy/HC/Assembly.lean
#print axioms HC.harishChandra

-- ExactEntropy/HC/BoxIntegral.lean
#print axioms HC.integral_box_det
#print axioms HC.det_telescope
#print axioms HC.integral_box_det_rpow

-- ExactEntropy/HC/Peel.lean
#print axioms HC.det_eq_mul_schurC
#print axioms HC.posDef_schurC
#print axioms HC.pivots_succ
#print axioms HC.schurC_inv
#print axioms HC.schurC_cj_embedU
#print axioms HC.continuous_embedU
#print axioms HC.psi_peel

-- ExactEntropy/HC/Secular.lean
#print axioms HC.sum_phiW_mul_prod
#print axioms HC.sum_phiW
#print axioms HC.phiW_pos
#print axioms HC.phi_injOn
#print axioms HC.hasFDerivAt_phi
#print axioms HC.abs_det_jacM
#print axioms HC.integral_box_vdmP
#print axioms HC.lintegral_simplexSet_eq_box
#print axioms HC.integral_simplexSet_eq_box
#print axioms HC.lintegral_rowNormSq_haar_box
#print axioms HC.charpoly_compression
#print axioms HC.charpoly_compression_eq_prod
#print axioms HC.eigenvalues_compression
#print axioms HC.exists_unitary_compression

-- ExactEntropy/HaarCubic.lean
#print axioms HaarCubic.E_diag
#print axioms HaarCubic.E_offdiag_sq
#print axioms HaarCubic.E_diag_sq
#print axioms HaarCubic.E_colAbove_normSq
#print axioms HaarCubic.E_bCb
#print axioms HaarCubic.E_diag_cube

-- ExactEntropy/HaarTwirl.lean
#print axioms HaarTwirl.integral_trace_conj
#print axioms HaarTwirl.integral_trace_conj_sq
#print axioms HaarTwirl.integral_trace_conj_AVAV
#print axioms HaarTwirl.var_Z

-- ExactEntropy/LogRatioBound.lean
#print axioms LogRatioBound.logratio_bound

-- ExactEntropy/Main.lean
#print axioms Main.main_explicit
#print axioms Main.main_explicit_full
#print axioms Main.main_clean

-- ExactEntropy/MeanAllTauProof.lean
#print axioms ExactEntropyStatement.theoremMeanAllTau

-- ExactEntropy/MeanChannel.lean
#print axioms MeanChannel.abs_exp_neg_sub_one_le
#print axioms MeanChannel.sum_exp_neg_le
#print axioms MeanChannel.mean_channel

-- ExactEntropy/MeanVsD/Process.lean
#print axioms MeanVsD.gap
#print axioms MeanVsD.comparison
#print axioms MeanVsD.mean_vs_D_gen
#print axioms MeanVsD.mean_vs_D

-- ExactEntropy/Noisy/BornTransfer.lean
#print axioms NoisyStatement.bornTransferProb
#print axioms NoisyStatement.bornTransferTV
#print axioms NoisyStatement.bornTransferExplicit
#print axioms NoisyStatement.bornTransferCrude

-- ExactEntropy/Noisy/Proof.lean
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

-- ExactEntropy/Noisy/ProofIneq.lean
#print axioms NoisyStatement.theoremPineq

-- ExactEntropy/Noisy/ProofN.lean
#print axioms NoisyStatement.theoremN1
#print axioms NoisyStatement.theoremN1explicit

-- ExactEntropy/Noisy/ProofN2.lean
#print axioms NoisyStatement.theoremN1start
#print axioms NoisyStatement.theoremN1startExplicit

-- ExactEntropy/Noisy/ProofNcor.lean
#print axioms NoisyStatement.corollaryN

-- ExactEntropy/Noisy/ProofNunif.lean
#print axioms NoisyStatement.theoremN2

-- ExactEntropy/Noisy/ProofNzero.lean
#print axioms NoisyStatement.chainNonzero
#print axioms NoisyStatement.theoremN2'
#print axioms NoisyStatement.corollaryN'

-- ExactEntropy/Noisy/ProofP.lean
#print axioms NoisyStatement.theoremP

-- ExactEntropy/Noisy/ProofUnit.lean
#print axioms NoisyStatement.Ex_trace_sq_of_P

-- ExactEntropy/NoisyA/Apriori.lean
#print axioms NoisyA.Apriori.hA_mt_le
#print axioms NoisyA.Apriori.oneStep_le
#print axioms NoisyA.Apriori.Emt_succ_le
#print axioms NoisyA.Apriori.chain_step
#print axioms NoisyA.Apriori.apriori_a_of
#print axioms NoisyA.Apriori.apriori_b_of
#print axioms NoisyA.Apriori.apriori
#print axioms NoisyA.Apriori.apriori_a'
#print axioms NoisyA.Apriori.apriori_b'

-- ExactEntropy/NoisyA/Bridge.lean
#print axioms NoisyA.hasDerivAt_Q
#print axioms NoisyA.abs_odeErr_le
#print axioms NoisyA.prod_gronwall_a_fin
#print axioms NoisyA.bridge_b
#print axioms NoisyA.bridge_a
#print axioms NoisyA.bridge_b_family
#print axioms NoisyA.bridge_a_family
#print axioms NoisyA.bridge_b_family_moment
#print axioms NoisyA.bridge_a_family_moment

-- ExactEntropy/NoisyA/ChainMarkov.lean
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

-- ExactEntropy/NoisyA/CoeffBound.lean
#print axioms NoisyA.coeff_bound

-- ExactEntropy/NoisyA/Fluct.lean
#print axioms NoisyA.Fluct.fluct_pathwise
#print axioms NoisyA.Fluct.fluct_sq
#print axioms NoisyA.Fluct.fluct_sq'

-- ExactEntropy/NoisyA/Frame.lean
#print axioms NoisyA.frame_mul_conjTranspose
#print axioms NoisyA.conjTranspose_frame_mul
#print axioms NoisyA.trace_gram_word
#print axioms NoisyA.trace_conj_pow_eq_gram
#print axioms NoisyA.monC_bounds
#print axioms NoisyA.sq_le_four
#print axioms NoisyA.frame_monitor_bounds

-- ExactEntropy/NoisyA/Gronwall.lean
#print axioms NoisyA.lemma10a
#print axioms NoisyA.lemma10b

-- ExactEntropy/NoisyA/HierODE.lean
#print axioms NoisyA.hierExists
#print axioms NoisyA.IsHier.unique
#print axioms NoisyA.IsHier.scale
#print axioms NoisyA.hier_family_eq
#print axioms NoisyA.IsHier.one_le
#print axioms NoisyA.IsHier.le_succ
#print axioms NoisyA.IsHier.le_stat
#print axioms NoisyA.IsHier.le_exp
#print axioms NoisyA.IsHier.le_four_exp

-- ExactEntropy/NoisyA/Hierarchy.lean
#print axioms NoisyA.eul_basic
#print axioms NoisyA.eul_le_stat
#print axioms NoisyA.eul_le_noiseless_exp

-- ExactEntropy/NoisyA/Lemma12.lean
#print axioms NoisyA.Lemma12.vNE_eq
#print axioms NoisyA.Lemma12.mt_eq_sum
#print axioms NoisyA.Lemma12.approx_det
#print axioms NoisyA.Lemma12.approx_det_moments
#print axioms NoisyA.Lemma12.prob_approx
#print axioms NoisyA.Lemma12.entropy_prob
#print axioms NoisyA.Lemma12.measure_Ioi_eq_zero_of_moments
#print axioms NoisyA.Lemma12.mt_one_of_pos

-- ExactEntropy/NoisyA/LogConvex.lean
#print axioms NoisyA.LogConvex.cheb_weighted
#print axioms NoisyA.LogConvex.mt_mono
#print axioms NoisyA.LogConvex.one_le_mt
#print axioms NoisyA.LogConvex.mt_mul_le
#print axioms NoisyA.LogConvex.prod_mt_le
#print axioms NoisyA.LogConvex.multiset_prod_mt_le
#print axioms NoisyA.LogConvex.mt_succ_le
#print axioms NoisyA.LogConvex.mt_le_pow

-- ExactEntropy/NoisyA/MuExists.lean
#print axioms NoisyA.MuEx.exists_measure_of_lists
#print axioms NoisyA.MuEx.aux_family
#print axioms NoisyA.MuEx.lists_of_theoremA
#print axioms NoisyA.muExists

-- ExactEntropy/NoisyA/Normalise.lean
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

-- ExactEntropy/NoisyA/OneStep.lean
#print axioms NoisyA.OneStep.mt_smul
#print axioms NoisyA.OneStep.trace_effStep_re
#print axioms NoisyA.OneStep.scalar_core
#print axioms NoisyA.OneStep.oneStep_rho
#print axioms NoisyA.OneStep.oneStep
#print axioms NoisyA.OneStep.lemma5

-- ExactEntropy/NoisyA/Pathwise.lean
#print axioms NoisyA.effStep_kraus_herm
#print axioms NoisyA.trace_pow_unitary_conj
#print axioms NoisyA.pathwise_step1
#print axioms NoisyA.pathwise_zeroth
#print axioms NoisyA.pathwise_first
#print axioms NoisyA.pathwise_monC
#print axioms NoisyA.pathwise_first_full
#print axioms NoisyA.noiseL_bounds

-- ExactEntropy/NoisyA/Peierls.lean
#print axioms NoisyA.peierls
#print axioms NoisyA.trace_pow_mono

-- ExactEntropy/NoisyA/PeierlsExt.lean
#print axioms NoisyA.noise_pow_le
#print axioms NoisyA.psd_minkowski
#print axioms NoisyA.psd_holder_pair
#print axioms NoisyA.psd_holder_le
#print axioms NoisyA.psd_minkowski_le
#print axioms NoisyA.noise_cross_le
#print axioms NoisyA.noise_add_le

-- ExactEntropy/NoisyA/PolyMat.lean
#print axioms NoisyA.add_smul_pow
#print axioms NoisyA.trace_coef_one
#print axioms NoisyA.trace_coef_two
#print axioms NoisyA.IsPolyMat.mul
#print axioms NoisyA.IsPolyMat.pow
#print axioms NoisyA.IsPolyMat.exists_trace_eq
#print axioms NoisyA.poly_tail_le
#print axioms NoisyA.trace_re_tail_le
#print axioms NoisyA.trace_tail_le
#print axioms NoisyA.trace_re_coeff_le
#print axioms NoisyA.IsPolyMat.trace_re_sub_le
#print axioms NoisyA.trace_re_add_smul_pow_tail_le

-- ExactEntropy/NoisyA/ProdMoments.lean
#print axioms NoisyA.ProdMoments.prodMoments
#print axioms NoisyA.ProdMoments.chain_rec

-- ExactEntropy/NoisyA/Product.lean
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

-- ExactEntropy/NoisyA/Proof.lean
#print axioms NoisyA.theoremA_b
#print axioms NoisyA.theoremA_a
#print axioms NoisyA.theoremA_entropy_b
#print axioms NoisyA.theoremA_entropy_a
#print axioms NoisyA.muExists

-- ExactEntropy/NoisyA/ProofA.lean
#print axioms NoisyA.ProofA.theoremA_b
#print axioms NoisyA.ProofA.theoremA_a

-- ExactEntropy/NoisyA/ProofEntropy.lean
#print axioms NoisyA.entropy_core
#print axioms NoisyA.entropy_b_of_moments
#print axioms NoisyA.entropy_a_of_moments

-- ExactEntropy/NoisyA/Prop11.lean
#print axioms NoisyA.Prop11.errScale_le
#print axioms NoisyA.Prop11.integral_sq_sub_eq
#print axioms NoisyA.Prop11.prop11_b
#print axioms NoisyA.Prop11.prop11_a

-- ExactEntropy/NoisyA/Rates.lean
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

-- ExactEntropy/NoisyA/Step2.lean
#print axioms NoisyA.Step2.integral_trace_word
#print axioms NoisyA.Step2.integral_trace_noise
#print axioms NoisyA.Step2.integral_c1_CB
#print axioms NoisyA.Step2.integral_c2
#print axioms NoisyA.Step2.integral_cN
#print axioms NoisyA.Step2.integral_step2
#print axioms NoisyA.Step2.integral_re_step2
#print axioms NoisyA.Step2.abs_integral_re_step2_sub_le
#print axioms NoisyA.Step2.abs_integral_re_step2_sub_le_NF
#print axioms NoisyA.Step2.mt_eq_mtr
#print axioms NoisyA.Step2.integral_step2_pathwise
#print axioms NoisyA.Step2.abs_integral_step2_pathwise_sub_le

-- ExactEntropy/NoisyA/Twirl2.lean
#print axioms NoisyA.integral_trace_XPYQ
#print axioms NoisyA.integral_trace_mul_trace
#print axioms NoisyA.integral_conj
#print axioms NoisyA.integral_conj_apply
#print axioms NoisyA.twirl2g_eq

-- ExactEntropy/Od/MeanAllTau.lean
#print axioms Od.mean_vs_D_gen_tilde
#print axioms Od.ED_all_tau
#print axioms Od.mean_all_tau

-- ExactEntropy/Od/MeanId.lean
#print axioms Od.mean_identity
#print axioms Od.mean_offset_le
#print axioms Od.mean_offset_le'

-- ExactEntropy/Od/Moments.lean
#print axioms Od.gam_scalar
#print axioms Od.EdG_le

-- ExactEntropy/Od/Normalised.lean
#print axioms Od.m2n_eq_mt
#print axioms Od.m3n_eq_mt
#print axioms Od.mhn_eq_normEig
#print axioms Od.m2n_walk
#print axioms Od.m2n_sq_le_m3n
#print axioms Od.mhn_le_one
#print axioms Od.WinReg_m2n
#print axioms Od.WinReg_m3n
#print axioms Od.WinReg_mhn
#print axioms Od.m2n_step
#print axioms Od.m3n_step
#print axioms Od.m2n_step_centred
#print axioms Od.m3n_step_centred
#print axioms Od.re_trace_GGMGM_nonneg
#print axioms Od.P1_frame
#print axioms Od.m3n_frame
#print axioms Od.re_trace_GMGM_nonneg
#print axioms Od.mhn_spectral
#print axioms Od.one_le_m2n
#print axioms Od.m3n_le

-- ExactEntropy/Od/Renyi.lean
#print axioms Od.renyi_lower
#print axioms Od.renyi_upper
#print axioms Od.dG_le_P

-- ExactEntropy/Od/ResolventHalf.lean
#print axioms Od.weight_integral
#print axioms Od.sqrt_sub_sqrt_eq_integral
#print axioms Od.whalf_mul_ge
#print axioms Od.lemmaR_half_delta
#print axioms Od.lemmaR_half

-- ExactEntropy/Od/Scalar.lean
#print axioms Od.nash_half
#print axioms Od.ode_step
#print axioms Od.inv_sqrt_taylor
#print axioms Od.kappa0_le
#print axioms Od.bracket_le
#print axioms Od.b1_le
#print axioms Od.w_half_ge

-- ExactEntropy/Od/StepM2.lean
#print axioms Od.int_t2_mul
#print axioms Od.int_t1_mul
#print axioms Od.m2n_path_le
#print axioms Od.P1_m2n_le
#print axioms Od.Em2n_le_prod
#print axioms Od.Em2n_le

-- ExactEntropy/Od/StepM3.lean
#print axioms Od.cubic_pathwise
#print axioms Od.m3n_path_le
#print axioms Od.P1_m3n_le
#print axioms Od.Em3n_le_prod
#print axioms Od.Em3n_le

-- ExactEntropy/Od/StepMh.lean
#print axioms Od.int_cp_prod
#print axioms Od.int_cp_PCQC
#print axioms Od.int_mhn_frame_le
#print axioms Od.P1_mhn_le
#print axioms Od.Emhn_le_abs
#print axioms Od.Emhn_le

-- ExactEntropy/Od/VarOd.lean
#print axioms Od.var_S_od

-- ExactEntropy/OneStep/Rel.lean
#print axioms OneStep.zeta_eq_zetaP
#print axioms OneStep.rel
#print axioms OneStep.rel_log
#print axioms OneStep.m1

-- ExactEntropy/PoincareProof/Coupling.lean
#print axioms PoincareProof.var_le_of_pathGrad

-- ExactEntropy/PoincareProof/Kernel.lean
#print axioms PoincareProof.int_ΓSm_sq_le
#print axioms PoincareProof.tendsto_varU_gSm

-- ExactEntropy/PoincareProof/Log.lean
#print axioms PoincareProof.exists_short_log
#print axioms PoincareProof.Bd_le

-- ExactEntropy/PoincareProof/Main.lean
#print axioms PoincareProof.poincareU
#print axioms PoincareProof.poincareU'

-- ExactEntropy/PoincareProof/Path.lean
#print axioms PoincareProof.hs_pathU_sub_le
#print axioms PoincareProof.hasDerivAt_pathU
#print axioms PoincareProof.continuous_pathUG
#print axioms PoincareProof.exp_conj_unitary_I
#print axioms PoincareProof.pathU_add

-- ExactEntropy/PoincareProof/Smooth.lean
#print axioms PoincareProof.pathGrad_gSm
#print axioms PoincareProof.var_le_of_upperGrad

-- ExactEntropy/PoincareProof/UGPath.lean
#print axioms PoincareProof.ug_path

-- ExactEntropy/Proof.lean
#print axioms ExactEntropyStatement.theorem1
#print axioms ExactEntropyStatement.theorem2
#print axioms ExactEntropyStatement.theorem3
#print axioms ExactEntropyStatement.theorem3'
#print axioms ExactEntropyStatement.theorem4

-- ExactEntropy/Rate3/Main.lean
#print axioms Main.main_eps2

-- ExactEntropy/Route2/Assembly.lean
#print axioms Route2.var_S_route2

-- ExactEntropy/Route2/Gradient.lean
#print axioms Route2.gradS_eq_eig
#print axioms Route2.trace_mul_gradS
#print axioms Route2.Nw_gradS
#print axioms Route2.frobSq_conj_eq_Nw
#print axioms Route2.continuousOn_gradS
#print axioms Route2.Pk_eq_integral
#print axioms Route2.continuousOn_gradPk
#print axioms Route2.trace_mul_gradPk
#print axioms Route2.Nw_gradPk_le
#print axioms Route2.jensen_N
#print axioms Route2.EU_swap

-- ExactEntropy/Route2/Increment.lean
#print axioms Route2.D_split
#print axioms Route2.S_diff_frame
#print axioms Route2.Drel_frame_le
#print axioms Route2.hs_Dinc_le
#print axioms Route2.D_hs_le
#print axioms Route2.trace_Y0_sq
#print axioms Route2.q_le_one

-- ExactEntropy/Route2/KleinM.lean
#print axioms Route2.klein_mlog
#print axioms Route2.Drel_nonneg
#print axioms Route2.Drel_le_sym
#print axioms Route2.Drel_le_log
#print axioms Route2.S_diff_eq
#print axioms Route2.S_diff_eq_unnorm

-- ExactEntropy/Route2/LogIntegral.lean
#print axioms Route2.integral_log_resolvent
#print axioms Route2.integral_sq_resolvent
#print axioms Route2.schur_weight_le
#print axioms Route2.sum_mul_log_eq_integral

-- ExactEntropy/Route2/MatLog.lean
#print axioms Route2.mlog_eq_eig
#print axioms Route2.re_trace_mul_mlog
#print axioms Route2.mlog_smul
#print axioms Route2.mlog_mono
#print axioms Route2.continuousOn_mlog_specIn
#print axioms Route2.Sm_eq_neg_trace_mlog
#print axioms Route2.sq_le_of_abs_le

-- ExactEntropy/Route2/RUpperGrad.lean
#print axioms Route2.RR_upperGrad
#print axioms Route2.continuous_RR
#print axioms Route2.continuous_GammaR
#print axioms Route2.RR_phase
#print axioms Route2.GammaR_nonneg
#print axioms Route2.hR_eq_step
#print axioms Route2.hs_pb
#print axioms Route2.klein_grad

-- ExactEntropy/Route2/ResolventPath.lean
#print axioms Route2.hasDerivAt_resolvent
#print axioms Route2.hasDerivAt_re_trace_resolvent
#print axioms Route2.re_trace_mlog_eq_integral
#print axioms Route2.resolvent_ftc
#print axioms Route2.integrable_phi
#print axioms Route2.log_diff_eq_iint
#print axioms Route2.log_diff_eq_iint_conj

-- ExactEntropy/Route2/Scalar.lean
#print axioms Route2.route2_scalar
#print axioms Route2.dGm_split_z23
#print axioms Route2.Gbar_ge_two
#print axioms Route2.Gbar_explicit
#print axioms Route2.split_real_23

-- ExactEntropy/Route2/Schur.lean
#print axioms Route2.push_through
#print axioms Route2.schur_bound
#print axioms Route2.logterm_hs_le

-- ExactEntropy/Route2/StepVar.lean
#print axioms Route2.cvar_step_le

-- ExactEntropy/Spectral/Alternant.lean
#print axioms Spherical.master_pointwise
#print axioms Spherical.vand_shift_mul
#print axioms Spherical.cm_succ_hasDerivAt

-- ExactEntropy/Spectral/Continuity.lean
#print axioms Spectral.eigenvalues_mem
#print axioms Spectral.specSum_pow
#print axioms Spectral.specSum_polynomial
#print axioms Spectral.specSum_id
#print axioms Spectral.specSum_log
#print axioms Spectral.continuousOn_specSum
#print axioms Spectral.continuous_specSum_comp
#print axioms Spectral.measurable_specSum_comp

-- ExactEntropy/Spectral/Psi.lean
#print axioms Spectral.psi_staircase
#print axioms Spectral.psi_conj
#print axioms Spectral.psi_pos
#print axioms Spectral.continuousOn_psi
#print axioms Spectral.continuousOn_psi_diag
#print axioms Spectral.psi_emLabel_one
#print axioms Spectral.HarishChandra.toPivotFacts
#print axioms Spectral.master
#print axioms Spectral.trace_sq_eq_psi
#print axioms Spectral.specSum_sq_eq_psi
#print axioms Spectral.specSum_sq_sq_eq_psi

-- ExactEntropy/Theorem1Lim.lean
#print axioms ExactEntropyStatement.theorem1Lim

-- ExactEntropy/VarZBound.lean
#print axioms VarZBound.varZ_bound

-- ExactEntropy/Variance/AffSq.lean
#print axioms Variance.affSq_nonneg
#print axioms Variance.affSq_congr
#print axioms Variance.diag_le_affSq
#print axioms Variance.affSq_le_of_ge
#print axioms Variance.affSq_step
#print axioms Variance.affSq_step_uv

-- ExactEntropy/Variance/EntropyLoewner.lean
#print axioms Variance.M1_le_two_log
#print axioms Variance.S_loewner
#print axioms Variance.S_loewner_log

-- ExactEntropy/Variance/Klein.lean
#print axioms Variance.klein_vec
#print axioms Variance.klein
#print axioms Variance.diag_conj_bounds

-- ExactEntropy/Variance/Klein2.lean
#print axioms Variance.Gm_nonneg
#print axioms Variance.Gm_spectral
#print axioms Variance.Gm_eq_specSum
#print axioms Variance.continuousOn_Gm
#print axioms Variance.continuous_Gm_X
#print axioms Variance.klein2
#print axioms Variance.klein2_symm

-- ExactEntropy/Variance/MomentsScalar.lean
#print axioms Variance.Em2_scalar_le
#print axioms Variance.m3_newton_scalar
#print axioms Variance.Em3_scalar_le
#print axioms Variance.Em3_scalar_le_simple

-- ExactEntropy/Variance/OneStep1.lean
#print axioms Variance.abs_re_quad_le
#print axioms Variance.quad_comm_bound
#print axioms Variance.step_loewner
#print axioms Variance.step_swap
#print axioms Variance.exists_factor_of_posDef
#print axioms Variance.g_lipschitz
#print axioms Variance.g_phase
#print axioms Variance.g_continuous

-- ExactEntropy/Variance/Poincare.lean
#print axioms Variance.PoincareU_lip

-- ExactEntropy/Variance/Pointwise.lean
#print axioms Variance.Pointwise.G_le_Gbar
#print axioms Variance.Pointwise.dG_pointwise

-- ExactEntropy/Variance/PropA.lean
#print axioms Variance.propA_S
#print axioms Variance.cvar_le
#print axioms Variance.tower_W
#print axioms Variance.var_telescope_W

-- ExactEntropy/Variance/Spectral.lean
#print axioms Variance.unitarily_similar_of_charpoly
#print axioms Variance.IsSpectral.swap
#print axioms Variance.IsSpectral.P1
#print axioms Variance.isSpectral_P1_step
#print axioms Variance.Sm_spectral
#print axioms Variance.Sm_eq_specSum
#print axioms Variance.S_eq_Sm

-- ExactEntropy/Variance/Telescope.lean
#print axioms Variance.tower
#print axioms Variance.var_succ
#print axioms Variance.var_telescope
#print axioms Variance.cvar_nonneg
#print axioms Variance.pvar_eq

-- ExactEntropy/Variance/Tier1.lean
#print axioms Variance.modulus_P1
#print axioms Variance.modulus_Pk
#print axioms Variance.wvar_telescope
#print axioms Variance.var_S_tier1

-- ExactEntropy/Variance/Tier2.lean
#print axioms Variance.var_S_tier2

-- ExactEntropy/Variance/UpperGrad.lean
#print axioms Variance.g_upperGrad
#print axioms Variance.continuous_Gamma_g
#print axioms Variance.continuous_g

-- ExactEntropy/VarianceFinal.lean
#print axioms ExactEntropyStatement.theoremVar1_final
#print axioms ExactEntropyStatement.theoremVar2_final

-- ExactEntropy/VarianceFinal2.lean
#print axioms ExactEntropyStatement.theoremVar2'_final

-- ExactEntropy/VarianceFinal3.lean
#print axioms ExactEntropyStatement.theoremVar3_final

-- ExactEntropy/VarianceProof.lean
#print axioms ExactEntropyStatement.PoincareU'_iff
#print axioms ExactEntropyStatement.theoremVar1
#print axioms ExactEntropyStatement.theoremVar2

-- ExactEntropy/Walk/GramSchmidt.lean
#print axioms Walk.mult
#print axioms Walk.pivots_upperTriangular_conj
#print axioms Walk.exists_QR
#print axioms Walk.haarU_map_mul_right
#print axioms Walk.X_quad_bounds
#print axioms Walk.det_X

-- ExactEntropy/Walk/Moments.lean
#print axioms Walk.X_mem_specIn
#print axioms Walk.integrable_Dhat
#print axioms Walk.E_psi
#print axioms Walk.E_trace_rpow
#print axioms Walk.EZ
#print axioms Walk.EZsq
#print axioms Walk.varZ
#print axioms Walk.zeta2_eq
#print axioms Walk.zeta11_eq
#print axioms Walk.Em2sq_exact
#print axioms Walk.hasDerivAt_psi_shift
#print axioms Walk.hasDerivAt_psi_first
#print axioms Walk.hasDerivAt_E_trace_rpow
#print axioms Walk.E_Dhat
#print axioms Walk.log_det_X

-- ExactEntropy/Walk/Process.lean
#print axioms Walk.X_posDef
#print axioms Walk.X_quad_bounds
#print axioms Walk.det_X
#print axioms Walk.continuous_X

-- PcgLean headline theorems (these had no `#print axioms` line of their own)
#print axioms PCG.thm11
#print axioms PCG.thm11_of_cert
#print axioms PCG.thm11_q2
