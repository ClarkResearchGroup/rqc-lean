import RqcLean

/-! `#print axioms` of the core results (every line must print `[propext, Classical.choice, Quot.sound]`). -/

#print axioms Rqc.abs_log_one_add_sub_le_sq
#print axioms Rqc.abs_log_one_add_le
#print axioms Rqc.log_one_add_ge_cubic
#print axioms Rqc.abs_exp_neg_sub_one_le
#print axioms Rqc.sum_exp_neg_le
#print axioms Rqc.sum_Icc_inv_le_one_add_log
#print axioms Rqc.sum_Ioc_inv_le_log
#print axioms Rqc.sum_Icc_inv_mono
#print axioms Rqc.sum_Icc_inv_add_le
#print axioms Rqc.sum_fin_inv_add
#print axioms Rqc.abs_mul_log_le
#print axioms Rqc.sum_div_mul_log_div
#print axioms Rqc.neg_Sent_le
#print axioms Rqc.rec_growth
#print axioms Rqc.rec_budget
#print axioms Rqc.LogConvex.cheb_weighted
#print axioms Rqc.LogConvex.momentMean_mono
#print axioms Rqc.LogConvex.one_le_momentMean
#print axioms Rqc.LogConvex.momentMean_mul_le
#print axioms Rqc.LogConvex.prod_momentMean_le
#print axioms Rqc.LogConvex.multiset_prod_momentMean_le
#print axioms Rqc.LogConvex.momentMean_succ_le
#print axioms Rqc.LogConvex.momentMean_le_pow
#print axioms Rqc.nonneg_of_deriv_nonneg
#print axioms Rqc.nonneg_Ici_of_hasDerivAt_nonneg
#print axioms Rqc.nonneg_Icc_of_hasDerivAt_nonneg
#print axioms Rqc.nonneg_Icc_of_hasDerivAt_nonpos
#print axioms Rqc.monotoneOn_Ioi_of_hasDerivAt_nonneg
#print axioms Rqc.monotoneOn_Icc_of_hasDerivAt_nonneg
#print axioms Rqc.monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg
#print axioms Rqc.nonneg_of_deriv2_nonneg
#print axioms Rqc.monotoneOn_Ici_of_hasDerivWithinAt_nonneg
#print axioms Rqc.concaveOn_Ici_of_hasDerivAt2_nonpos
#print axioms Rqc.convexOn_Ici_of_hasDerivAt2_nonneg
#print axioms Rqc.concaveOn_Icc_of_hasDerivAt2_nonpos
#print axioms Rqc.convexOn_Icc_of_hasDerivAt2_nonneg
#print axioms Rqc.hasDerivAt_integral_mul_of_bounded
#print axioms Rqc.hasDerivAt_integral_mul_rpow
#print axioms Rqc.hasDerivAt_integral_mul_specSum_rpow
#print axioms Rqc.eigenvalues_mem
#print axioms Rqc.specSum_pow
#print axioms Rqc.specSum_polynomial
#print axioms Rqc.specSum_id
#print axioms Rqc.specSum_log
#print axioms Rqc.continuousOn_specSum
#print axioms Rqc.continuous_specSum_comp

-- Haar: headline results, expected `[propext, Classical.choice, Quot.sound]`
#print axioms Rqc.haarU_map_mul_right
#print axioms Rqc.eq_smul_one_of_comm_unitary
#print axioms Rqc.eq_of_invariant
#print axioms Rqc.integral_trace_conj
#print axioms Rqc.integral_trace_XPYQ
#print axioms Rqc.integral_trace_mul_trace
#print axioms Rqc.integral_trace_cj_XPYQ
#print axioms Rqc.integral_trace_cj_mul_trace
#print axioms Rqc.integral_trace_mul_cj
#print axioms Rqc.integral_cj_comp₂
#print axioms Rqc.twirl2g_eq
#print axioms Rqc.twirl2_eq
#print axioms Rqc.integral_trace_conj_sq
#print axioms Rqc.integral_trace_conj_AVAV
#print axioms Rqc.integral_trace_conj_sq_real
#print axioms Rqc.integral_conjV_apply
#print axioms Rqc.integral_pi_cons
#print axioms Rqc.measurePreserving_splitPath
#print axioms Rqc.twirl2_operator
#print axioms Rqc.twirl2_traceless
#print axioms Rqc.Chain.integral_chain
#print axioms Rqc.Chain.tower
#print axioms Rqc.Chain.var_telescope
#print axioms Rqc.Chain.integral_chain_of_continuous

-- matrix analysis: headline results, expected `[propext, Classical.choice, Quot.sound]`
#print axioms Rqc.unitarily_similar_of_charpoly
#print axioms Rqc.IsSpectral.swap
#print axioms Rqc.exists_factor_of_posDef
#print axioms Rqc.frame_mul_conjTranspose
#print axioms Rqc.conjTranspose_frame_mul
#print axioms Rqc.trace_gram_word
#print axioms Rqc.trace_conj_pow_eq_gram
#print axioms Rqc.peierls
#print axioms Rqc.trace_pow_mono
#print axioms Rqc.psd_minkowski
#print axioms Rqc.psd_holder_pair
#print axioms Rqc.psd_holder_le
#print axioms Rqc.psd_minkowski_le
#print axioms Rqc.sq_le_of_abs_le
#print axioms Rqc.diag_conj_bounds
#print axioms Rqc.affSq_nonneg
#print axioms Rqc.affSq_congr
#print axioms Rqc.diag_le_affSq
#print axioms Rqc.affSq_le_of_ge
#print axioms Rqc.frobSq_comm_le_of_bounds
#print axioms Rqc.posDef_one_add
#print axioms Rqc.trace_conj_of_isometry
#print axioms Rqc.trace_sq_eq_sum
#print axioms Rqc.schurPivot_zero
#print axioms Rqc.mlog_eq_eig
#print axioms Rqc.re_trace_mul_mlog
#print axioms Rqc.mlog_smul
#print axioms Rqc.mlog_mono
#print axioms Rqc.continuousOn_mlog_specIn
#print axioms Rqc.integral_log_resolvent
#print axioms Rqc.integral_sq_resolvent
#print axioms Rqc.sum_mul_log_eq_integral
#print axioms Rqc.push_through
#print axioms Rqc.hasDerivAt_resolventAt
#print axioms Rqc.hasDerivAt_re_trace_resolvent
#print axioms Rqc.re_trace_mlog_eq_integral
#print axioms Rqc.resolvent_ftc
#print axioms Rqc.integrable_phi
#print axioms Rqc.log_diff_eq_iint
#print axioms Rqc.log_diff_eq_iint_conj
#print axioms Rqc.vnEntropy_eq_neg_trace_mlog
#print axioms Rqc.klein_mlog
#print axioms Rqc.Drel_nonneg
#print axioms Rqc.Drel_le_sym
#print axioms Rqc.Drel_le_log
#print axioms Rqc.vnEntropy_sub_eq
#print axioms Rqc.vnEntropy_sub_eq_unnorm
#print axioms Rqc.isSpectral_vnEntropy
#print axioms Rqc.klein_vec
#print axioms Rqc.overlap_doublyStochastic
#print axioms Rqc.klein
#print axioms Rqc.vnGradSq_nonneg
#print axioms Rqc.isSpectral_vnGradSq
#print axioms Rqc.vnGradSq_eq_specSum
#print axioms Rqc.continuousOn_vnGradSq
#print axioms Rqc.klein2
#print axioms Rqc.vnEntropy_loewner
#print axioms Rqc.vnEntropy_loewner_log
#print axioms Rqc.gradS_eq_eig
#print axioms Rqc.trace_mul_gradS
#print axioms Rqc.sandwichNormSq_gradS
#print axioms Rqc.frobSq_conj_eq_sandwichNormSq
#print axioms Rqc.continuousOn_gradS

-- spectral functions, Harish-Chandra, pivots: headline results, expected `[propext, Classical.choice, Quot.sound]`
#print axioms Rqc.Spherical.master_pointwise
#print axioms Rqc.Spherical.sum_mul_alternant_staircase
#print axioms Rqc.Spherical.sum_sq_mul_alternant_staircase
#print axioms Rqc.Spherical.vand_shift_mul
#print axioms Rqc.emLabel_eq_shift
#print axioms Rqc.PowerSums.abs_p4_le
#print axioms Rqc.PowerSums.κ_le_sq_div
#print axioms Rqc.PowerSums.κ_le_mul
#print axioms Rqc.PowerSums.κ_le_four_thirds
#print axioms Rqc.PowerSums.κ_le_two
#print axioms Rqc.CharFormula.charformula22
#print axioms Rqc.CharFormula.nμ_closed_forms
#print axioms Rqc.Spectral.psi_staircase
#print axioms Rqc.Spectral.psi_conj
#print axioms Rqc.Spectral.psi_pos
#print axioms Rqc.Spectral.continuousOn_psi
#print axioms Rqc.Spectral.continuousOn_psi_diag
#print axioms Rqc.Spectral.psi_emLabel_one
#print axioms Rqc.Spectral.alt_ratio_eq_psi
#print axioms Rqc.Spectral.master_simple
#print axioms Rqc.Spectral.master
#print axioms Rqc.Spectral.trace_sq_eq_psi
#print axioms Rqc.Spectral.specSum_sq_eq_psi
#print axioms Rqc.Spectral.specSum_sq_sq_eq_psi
#print axioms Rqc.Spectral.altRatio_diag
#print axioms Rqc.Spectral.altRatio_staircase
#print axioms Rqc.Spectral.pieri_simple
#print axioms Rqc.Spectral.pieri
#print axioms Rqc.Spectral.specSum_id_eq_altRatio
#print axioms Rqc.Spectral.trace_sq_eq_altRatio
#print axioms Rqc.Spectral.prod_rpow_shift_sub_erase
#print axioms Rqc.Spectral.hasDerivAt_psi_shift_gen
#print axioms Rqc.Spectral.psi_labM2_eq
#print axioms Rqc.Spectral.psi_labM2_zero_eq
#print axioms Rqc.Spectral.psi_labM11_eq
#print axioms Rqc.Spectral.psi_labM11_one_eq
#print axioms Rqc.HC.integral_box_det
#print axioms Rqc.HC.det_telescope
#print axioms Rqc.HC.integral_box_det_rpow
#print axioms Rqc.HC.sum_phiW_mul_prod
#print axioms Rqc.HC.sum_phiW
#print axioms Rqc.HC.phiW_pos
#print axioms Rqc.HC.secularPhi_injOn
#print axioms Rqc.HC.hasFDerivAt_secularPhi
#print axioms Rqc.HC.abs_det_jacM
#print axioms Rqc.HC.integral_box_vdmP
#print axioms Rqc.HC.lintegral_simplexSet_eq_box
#print axioms Rqc.HC.lintegral_rowNormSq_haar_box
#print axioms Rqc.HC.charpoly_compression
#print axioms Rqc.HC.charpoly_compression_eq_prod
#print axioms Rqc.HC.eigenvalues_compression
#print axioms Rqc.HC.exists_unitary_compression
#print axioms Rqc.HC.harishChandra
#print axioms Rqc.HC.det_eq_mul_schurC
#print axioms Rqc.HC.posDef_schurC
#print axioms Rqc.HC.pivots_succ
#print axioms Rqc.HC.schurC_inv
#print axioms Rqc.HC.schurC_cj_embedU
#print axioms Rqc.HC.continuous_embedU
#print axioms Rqc.HC.psi_peel
#print axioms Rqc.pivots_upperTriangular_conj
#print axioms Rqc.exists_QR

-- the coupling bound for path gradients on U(d), expected `[propext, Classical.choice, Quot.sound]`
#print axioms Rqc.Poincare.exists_short_log
#print axioms Rqc.Poincare.Bd_le
#print axioms Rqc.Poincare.hasDerivAt_pathU
#print axioms Rqc.Poincare.continuous_pathUG
#print axioms Rqc.Poincare.exp_conj_unitary_I
#print axioms Rqc.Poincare.pathU_add
#print axioms Rqc.Poincare.var_le_of_pathGrad

-- degree-3 twirl table, diagonal moment tables, Dirichlet moments: headline results, expected `[propext, Classical.choice, Quot.sound]`
#print axioms Rqc.Cubic.m3_eq
#print axioms Rqc.Cubic.E_diag
#print axioms Rqc.Cubic.E_offdiag_sq
#print axioms Rqc.Cubic.E_diag_sq
#print axioms Rqc.Cubic.E_colAbove_normSq
#print axioms Rqc.Cubic.E_bCb
#print axioms Rqc.Cubic.E_diag_cube
#print axioms Rqc.HC.dirichlet_moment
#print axioms Rqc.DiagMoments.Ct_zero_zero
#print axioms Rqc.DiagMoments.sphere_moment4
#print axioms Rqc.DiagMoments.m4diag_eq
#print axioms Rqc.DiagMoments.h4_bounds
#print axioms Rqc.DiagMoments.diag4
#print axioms Rqc.DiagMoments.diag4_expand
#print axioms Rqc.DiagMoments.diag4_scalar
#print axioms Rqc.DiagMoments.dm4_rel1
#print axioms Rqc.DiagMoments.dm4_rel2
#print axioms Rqc.DiagMoments.dm4_rel3
#print axioms Rqc.DiagMoments.k22_le_h4
#print axioms Rqc.DiagMoments.E_h3
#print axioms Rqc.DiagMoments.E_k3
#print axioms Rqc.DiagMoments.E_g3
#print axioms Rqc.DiagMoments.E_l3
#print axioms Rqc.DiagMoments.E_uw
#print axioms Rqc.DiagMoments.E_offdiag
#print axioms Rqc.DiagMoments.E_f3
#print axioms Rqc.DiagMoments.E_k111
#print axioms Rqc.DiagMoments.E_det3
#print axioms Rqc.DiagMoments.E_g3_swap
#print axioms Rqc.DiagMoments.E_diag_colAbove
#print axioms Rqc.DiagMoments.abs_deg3_le

-- walk chains, twirl corollaries, tails, integrability
#print axioms Rqc.Chain.markovOpPow_smul
#print axioms Rqc.Chain.markovOp_sq_le
#print axioms Rqc.cauchy_schwarz_nonneg
#print axioms Rqc.integrable_of_continuous
#print axioms Rqc.integral_cj_comp
#print axioms Rqc.integral_le_sq_sum_of_integral_sq_le
#print axioms Rqc.integral_re_trace_conj
#print axioms Rqc.integral_re_trace_conj_mul
#print axioms Rqc.integral_re_trace_conj_sq
#print axioms Rqc.tail_le_of_mean_var
#print axioms Rqc.psd_sub_of_eig_ge
#print axioms Rqc.psd_sub_of_eig_le
#print axioms Rqc.abs_re_quad_le
#print axioms Rqc.abs_re_trace_mul_le
#print axioms Rqc.eig_mul_conj_eq
#print axioms Rqc.isClosed_specIn
#print axioms Rqc.vnEntropyL_eq_gradS
#print axioms Rqc.klein_grad

-- Kraus maps, effect chains, KL
#print axioms Rqc.Chain.ae_chain_mem
#print axioms Rqc.Chain.ae_pi_snoc
#print axioms Rqc.Chain.chain_split
#print axioms Rqc.Continuous.krausAdj_conj
#print axioms Rqc.choiPurity_le_one
#print axioms Rqc.choiPurity_le_sq
#print axioms Rqc.continuous_krausAdj
#print axioms Rqc.isHermitian_krausAdj
#print axioms Rqc.klBern_nonneg
#print axioms Rqc.klBern_eq_klFun
#print axioms Rqc.sum_sq_pos_of_sum_eq_one
#print axioms Rqc.mul_log_div_eq
#print axioms Rqc.norm_trace_conjTranspose_mul_sq_le
#print axioms Rqc.posSemidef_krausAdj
#print axioms Rqc.posSemidef_krausAdj_conj
#print axioms Rqc.posSemidef_krausMap
#print axioms Rqc.re_trace_krausAdj_one
#print axioms Rqc.sub_le_mul_log_div
#print axioms Rqc.sum_mul_log_div_nonneg
#print axioms Rqc.sum_mul_log_le_log_sum_sq
#print axioms Rqc.sum_norm_trace_gram_sq_le
#print axioms Rqc.sum_trace_krausMap_one_sq
#print axioms Rqc.sum_trace_mul_trace_gram
#print axioms Rqc.trace_krausAdj
#print axioms Rqc.trace_krausAdj_mul_self
#print axioms Rqc.trace_krausMap_mul
#print axioms Rqc.trace_krausMap_one

-- the Haar-twirled step of one Kraus operator (Channel/HaarStep)
#print axioms Rqc.HaarStep.step_eq_krausAdj
#print axioms Rqc.HaarStep.Ex_trace
#print axioms Rqc.HaarStep.Ex_trace_sq
#print axioms Rqc.HaarStep.var_Z

-- unitary dilation of a Kraus family on a system with an ancilla (Channel/Dilation)
#print axioms Rqc.posSemidef_fromBlocks_diag
#print axioms Rqc.isoDilation_mem_unitary
#print axioms Rqc.conjTranspose_stackK_mul_stackK
#print axioms Rqc.trace_diagK_mul_stackK
#print axioms Rqc.posSemidef_diagK
#print axioms Rqc.dilU_mem_unitary
#print axioms Rqc.posSemidef_one_sub_dilEffect
#print axioms Rqc.trace_dilation

-- the adjoint of a matrix is spelled `ᴴ`: the unitary group in `ᴴ` form (Matrix/Adjoint)
#print axioms Rqc.mem_unitaryGroup_iff_mul_conjTranspose
#print axioms Rqc.mem_unitaryGroup_iff_conjTranspose_mul
#print axioms Rqc.mem_unitary_iff_conjTranspose
#print axioms Rqc.mul_conjTranspose_self_of_mem_unitaryGroup
#print axioms Rqc.conjTranspose_mul_self_of_mem_unitaryGroup
#print axioms Rqc.conjTranspose_mem_unitaryGroup
#print axioms Rqc.coe_star_unitaryGroup
#print axioms Rqc.coe_inv_unitaryGroup

-- reindexing a matrix along an equivalence (Matrix/Basic)
#print axioms Rqc.reindex_mul_equiv
#print axioms Rqc.reindex_conjTranspose_equiv
#print axioms Rqc.trace_reindex_equiv

-- the bicommutant theorem for unital star-closed subspaces of square matrices (Matrix/HilbertSchmidt/Bicommutant)
#print axioms Rqc.commutant_eq_centralizer
#print axioms Rqc.vecE
#print axioms Rqc.inner_vecE
#print axioms Rqc.exists_leftMul_projection
#print axioms Rqc.apply_eq_sum_colBlock
#print axioms Rqc.colBlock_mem_commutant
#print axioms Rqc.map_mul_of_mem_bicommutant
#print axioms Rqc.mem_of_mem_bicommutant

-- entrywise integrals over an arbitrary finite index type (Haar/MatrixIntegral)
#print axioms Rqc.trace_integral_entrywise
#print axioms Rqc.mul_integral_entrywise
#print axioms Rqc.integral_conj_invariant_of_integrable
#print axioms Rqc.integral_conj_invariant

-- general Weingarten calculus (Haar/Weingarten/Basic)
#print axioms Rqc.Weingarten.tpow_mul
#print axioms Rqc.Weingarten.tpow_one
#print axioms Rqc.Weingarten.conjTranspose_permOp
#print axioms Rqc.Weingarten.permOp_mul_tpow
#print axioms Rqc.Weingarten.InCommutant.conjTranspose
#print axioms Rqc.Weingarten.twirlK_inCommutant
#print axioms Rqc.Weingarten.twirlK_eq_self
#print axioms Rqc.Weingarten.trace_mul_twirlK
#print axioms Rqc.Weingarten.trace_conjTranspose_permOp_mul_single
#print axioms Rqc.Weingarten.twirlK_single_apply
#print axioms Rqc.Weingarten.trace_permOp_inv
#print axioms Rqc.Weingarten.gram_symm
#print axioms Rqc.Weingarten.gram_mul_left
#print axioms Rqc.Weingarten.Wg_symm
#print axioms Rqc.Weingarten.Wg_mul_left
#print axioms Rqc.Weingarten.Wg_apply_eq_Wg_one

-- general Weingarten calculus (Haar/Weingarten/Gram)
#print axioms Rqc.Weingarten.linearIndependent_permOp
#print axioms Rqc.Weingarten.gram_eq_conjTranspose_mul_self
#print axioms Rqc.Weingarten.posDef_gram
#print axioms Rqc.Weingarten.isUnit_det_gram
#print axioms Rqc.Weingarten.Wg_mul_gram_of_le
#print axioms Rqc.Weingarten.gram_mul_Wg_of_le
#print axioms Rqc.Weingarten.posDef_Wg
#print axioms Rqc.Weingarten.trace_permOp_eq_pow_numCycles
#print axioms Rqc.Weingarten.numCycles_eq_card_cycleType_add_card_fixed
#print axioms Rqc.Weingarten.numCycles_eq_card_parts_partition
#print axioms Rqc.card_quotient_sameCycle
#print axioms Rqc.card_parts_partition_eq_card_cycleType_add_card_fixed
#print axioms Rqc.card_fun_comp_perm_eq
#print axioms Rqc.card_parts_partition_permCongr
#print axioms Rqc.card_parts_partition_removeNone
#print axioms Rqc.Weingarten.numCycles_eq_card_cycleType_add_sub_card_support
#print axioms Rqc.Weingarten.gram_eq_pow_numCycles
#print axioms Rqc.Weingarten.sum_sign_smul_permOp_eq_zero
#print axioms Rqc.Weingarten.not_linearIndependent_permOp
#print axioms Rqc.Weingarten.linearIndependent_permOp_iff
#print axioms Rqc.Weingarten.gram_mulVec_sign_eq_zero
#print axioms Rqc.Weingarten.not_isUnit_gram
#print axioms Rqc.Weingarten.isUnit_gram_iff
#print axioms Rqc.Weingarten.gram_k1
#print axioms Rqc.Weingarten.Wg_k1
#print axioms Rqc.Weingarten.Wg_k1_apply
#print axioms Rqc.Weingarten.gram_k2_apply
#print axioms Rqc.Weingarten.Wg_k2_apply

-- comparison of `h + t` copies with `h` and `t` copies (Haar/Weingarten/SplitCopies)
#print axioms Rqc.Weingarten.card_mul_orbitForm_le
#print axioms Rqc.Weingarten.regionTwirl_cpLe_split
#print axioms Rqc.Weingarten.regionTwirl_cpLe_extend

-- general Weingarten calculus (Haar/Weingarten/Lie)
#print axioms Rqc.Weingarten.lieAct_add
#print axioms Rqc.Weingarten.lieAct_smul
#print axioms Rqc.Weingarten.lieAct_sum
#print axioms Rqc.Weingarten.hasDerivAt_tpow_apply
#print axioms Rqc.Weingarten.InCommutant.lieAct_comm_of_curve
#print axioms Rqc.Weingarten.mem_of_unitary_curves
#print axioms Rqc.Weingarten.InCommutant.lieAct_comm
#print axioms Rqc.Weingarten.lieAct_single_summand
#print axioms Rqc.Weingarten.lieAct_single_apply_row

-- Casimir operator of the adjoint action on `t` copies (Haar/Weingarten/{Casimir, CasimirWeights, CasimirBound})
#print axioms Rqc.Weingarten.genAct_eq_commutator
#print axioms Rqc.Weingarten.casimir_genAct
#print axioms Rqc.Weingarten.casimir_conj
#print axioms Rqc.Weingarten.casimir_weight_ge
#print axioms Rqc.Weingarten.casimir_ge_of_isTraceless

-- joint eigenvectors and quadratic forms from eigenvalue bounds (Matrix/Projections/Eigenspaces)
#print axioms Rqc.exists_joint_eigenvector_of_isSymmetric
#print axioms Rqc.exists_joint_eigenvector
#print axioms Rqc.hsRe_le_of_eigenvalue_le

-- general Weingarten calculus (Haar/Weingarten/Formula)
#print axioms Rqc.Weingarten.twirlK_eq_sum_Wg
#print axioms Rqc.Weingarten.integral_prod_mul_prod_star
#print axioms Rqc.Weingarten.integral_mul_star_k1
#print axioms Rqc.Weingarten.integral_prod_mul_prod_star_k2

-- general Weingarten calculus (Haar/Weingarten/Newton)
#print axioms Rqc.Weingarten.tensorProd_mul
#print axioms Rqc.Weingarten.tensorProd_one
#print axioms Rqc.Weingarten.slotOp_eq_tensorProd
#print axioms Rqc.Weingarten.slotOp_comm
#print axioms Rqc.Weingarten.slotOp_pow
#print axioms Rqc.Weingarten.lieAct_eq_sum_slotOp
#print axioms Rqc.Weingarten.slotOp_pairwise
#print axioms Rqc.Weingarten.noncommProd_slotOp
#print axioms Rqc.Weingarten.tpow_eq_prod_slotOp
#print axioms Rqc.Weingarten.esymm_fin_self
#print axioms Rqc.Weingarten.commute_tpow_of_commute_lieAct
#print axioms Rqc.Weingarten.InCommutant.tpow_comm

-- general Weingarten calculus (Haar/Weingarten/Polarization)
#print axioms Rqc.Weingarten.sum_superset_neg_one_pow
#print axioms Rqc.Weingarten.sum_subsets_containing_range
#print axioms Rqc.Weingarten.sum_surjective_eq_sum_perm
#print axioms Rqc.Weingarten.sum_perm_tensorProd_eq_polarization
#print axioms Rqc.Weingarten.permOp_mul_tensorProd_mul_permOp
#print axioms Rqc.Weingarten.single_eq_tensorProd
#print axioms Rqc.Weingarten.sum_perm_conj_tensorProd_mem_span
#print axioms Rqc.Weingarten.sum_perm_conj_mem_span
#print axioms Rqc.Weingarten.mem_span_tpow_of_commute_permOp

-- general Weingarten calculus (Haar/Weingarten/AllDegrees)
#print axioms Rqc.Weingarten.mul_mem_span_permOp
#print axioms Rqc.Weingarten.conjTranspose_mem_span_permOp
#print axioms Rqc.Weingarten.gram_mulVec_apply
#print axioms Rqc.Weingarten.sum_smul_permOp_eq_of_gram_mulVec_eq
#print axioms Rqc.Weingarten.mem_span_permOp
#print axioms Rqc.Weingarten.exists_eq_sum_permOp
#print axioms Rqc.Weingarten.inCommutant_iff_mem_span
#print axioms Rqc.Weingarten.exists_gram_mulVec_eq
#print axioms Rqc.Weingarten.exists_gram_mulVec_eq_indicator
#print axioms Rqc.Weingarten.twirlK_eq_sum_of_gram_mulVec_eq
#print axioms Rqc.Weingarten.integral_prod_mul_prod_star_of_gram_mulVec_eq

-- general Weingarten calculus (Haar/Weingarten/Degree2)
#print axioms Rqc.Weingarten.reindex_tpow_two
#print axioms Rqc.Weingarten.reindex_permOp_one
#print axioms Rqc.Weingarten.reindex_permOp_swap
#print axioms Rqc.Weingarten.reindex_tpow_two_conj
#print axioms Rqc.Weingarten.reindex_twirlK_two
#print axioms Rqc.Weingarten.twirl2_operator_of_weingarten

-- general Weingarten calculus (Haar/Weingarten/Degree3)
#print axioms Rqc.Weingarten.numCycles_fin_three
#print axioms Rqc.Weingarten.numCycles_fin_three_cases
#print axioms Rqc.Weingarten.numCycles_of_isSwap
#print axioms Rqc.Weingarten.numCycles_of_isThreeCycle
#print axioms Rqc.Weingarten.gram_k3_apply
#print axioms Rqc.Weingarten.wg3_one
#print axioms Rqc.Weingarten.wg3_of_isSwap
#print axioms Rqc.Weingarten.wg3_of_isThreeCycle
#print axioms Rqc.Weingarten.sum_pow_cycles_mul_wg3
#print axioms Rqc.Weingarten.Wg_k3_apply
#print axioms Rqc.Weingarten.sum_wg3
#print axioms Rqc.Weingarten.integral_prod_mul_prod_star_k3
#print axioms Rqc.Weingarten.twirlK_k3
#print axioms Rqc.Weingarten.integral_pow_three_mul_star_pow_three
#print axioms Rqc.Weingarten.integral_norm_pow_six
#print axioms Rqc.Weingarten.sum_wg3_inv_mul
#print axioms Rqc.Weingarten.sum_idx_three
#print axioms Rqc.Weingarten.univ_perm_fin_three
#print axioms Rqc.Weingarten.sum_perm_fin_three
#print axioms Rqc.Weingarten.card_stab_idx_three
#print axioms Rqc.Weingarten.sum_triple_weighted
#print axioms Rqc.Weingarten.trace_conjTranspose_permOp_mul_tpow_diagonal
#print axioms Rqc.Weingarten.integral_cj_diagonal_pow_three_eq_twirlK
#print axioms Rqc.Weingarten.twirlK_k3_const_apply
#print axioms Rqc.Weingarten.integral_cj_diagonal_pow_three
#print axioms Rqc.Weingarten.trace_conjTranspose_permOp_mul_tpow_diagonal_three
#print axioms Rqc.Weingarten.sum_threeCycle_mul_wg3
#print axioms Rqc.Weingarten.twirlK_k3_tpow_diagonal_apply

-- Haar measure on U(ι) for an arbitrary finite index type (Haar/Basic, Haar/Index) and the generic twirls (Haar/Commutant,
-- Haar/Twirl2Operator, Haar/Twirl2)
#print axioms Rqc.instCompactSpaceUGι
#print axioms Rqc.map_mul_right_of_haar_prob
#print axioms Rqc.inv_of_haar_prob
#print axioms Rqc.haarU_eq_haarι
#print axioms Rqc.instIsMulRightInvariantHaarι
#print axioms Rqc.instIsInvInvariantHaarι
#print axioms Rqc.continuous_reindexUG
#print axioms Rqc.map_reindexUG_haarι
#print axioms Rqc.reindexUG_measurePreserving
#print axioms Rqc.integral_reindexUG
#print axioms Rqc.reindex_cjι
#print axioms Rqc.integral_conj_invariantι
#print axioms Rqc.trace_cjι
#print axioms Rqc.cjι_cjι
#print axioms Rqc.continuous_cjι
#print axioms Rqc.eq_smul_one_of_comm_unitaryι
#print axioms Rqc.eq_of_invariantι
#print axioms Rqc.twirlι_conj_invariant
#print axioms Rqc.trace_twirlι
#print axioms Rqc.twirlι_eq
#print axioms Rqc.twirl_eq_twirlι
#print axioms Rqc.twirl2_operatorι
#print axioms Rqc.twirl2gι_eq
#print axioms Rqc.twirl2ι_eq
#print axioms Rqc.twirl2ι_traceless

-- partial traces on a bipartite index (Matrix/PartialTrace)
#print axioms Rqc.ptraceRight_add
#print axioms Rqc.ptraceRight_smul
#print axioms Rqc.ptraceRight_sum
#print axioms Rqc.ptraceLeft_add
#print axioms Rqc.ptraceLeft_smul
#print axioms Rqc.ptraceLeft_sum
#print axioms Rqc.trace_ptraceRight
#print axioms Rqc.trace_ptraceLeft
#print axioms Rqc.ptraceRight_conjTranspose
#print axioms Rqc.ptraceLeft_conjTranspose
#print axioms Rqc.ptraceRight_kronecker
#print axioms Rqc.ptraceLeft_kronecker
#print axioms Rqc.ptraceRight_kronecker_one_mul_mul
#print axioms Rqc.ptraceLeft_one_kronecker_mul_mul
#print axioms Rqc.trace_kronecker_one_mul
#print axioms Rqc.trace_one_kronecker_mul
#print axioms Rqc.kronecker_one_mul_mul_apply
#print axioms Rqc.ptraceLeft_kronecker_one_conj

-- local gates on an n-site register (Circuit/Local)
#print axioms Rqc.embedGate_mul
#print axioms Rqc.embedGate_one
#print axioms Rqc.conjTranspose_embedGate
#print axioms Rqc.embedGate_mem_unitary
#print axioms Rqc.embedUG
#print axioms Rqc.embedGate_mul_embedGate_of_disjoint
#print axioms Rqc.embedGate_comm_of_disjoint
#print axioms Rqc.trace_ptraceCompl
#print axioms Rqc.trace_ptraceSites
#print axioms Rqc.ptraceCompl_embedGate_mul_mul
#print axioms Rqc.trace_embedGate_mul
#print axioms Rqc.ptraceCompl_embedGate
#print axioms Rqc.ptraceSites_embedGate
#print axioms Rqc.ptraceSites_embedCompl
#print axioms Rqc.ptraceSites_embedGate_conj
#print axioms Rqc.integral_kronecker_one_conj
#print axioms Rqc.twirlSites_eq
#print axioms Rqc.ptraceSites_twirlSites

-- the Moore–Penrose pseudo-inverse (Matrix/Positive/PseudoInverse)
#print axioms Rqc.penrose_unique
#print axioms Rqc.penrose_conj_diagonal
#print axioms Rqc.penrose_exists_of_isHermitian
#print axioms Rqc.isPenroseInverse_inv
#print axioms Rqc.isPenroseInverse_iff_of_isUnit
#print axioms Rqc.sum_weyl_mul_star
#print axioms Rqc.trace_conjTranspose_weyl_mul
#print axioms Rqc.sum_pauliStr_mul_star
#print axioms Rqc.trace_conjTranspose_pauliStr_mul
#print axioms Rqc.sum_pauliStr_mul_mul_conjTranspose
#print axioms Rqc.eq_pauliStr_expansion
#print axioms Rqc.integral_conj_PXQ
#print axioms Rqc.integral_conj_basis
#print axioms Rqc.integral_cj_basis
#print axioms Rqc.entrywise_integral_lift_kron

-- Channel/Choi.lean (Choi matrix, complete positivity, CP order)
#print axioms Rqc.isCP_iff_posSemidef_choi
#print axioms Rqc.exists_krausL_of_posSemidef_choi
#print axioms Rqc.CPLe.amplify
#print axioms Rqc.CPLe.comp
#print axioms Rqc.CPLe.antisymm
-- Channel/Index.lean (index bound for group twirls)
#print axioms Rqc.cpLe_groupTwirl
#print axioms Rqc.posSemidef_smul_groupTwirl_sub
#print axioms Rqc.Drel_groupTwirl_le_log
#print axioms Rqc.cpLe_groupTwirl_mixedRep
#print axioms Rqc.cpLe_twirlι
-- Entropy/Tangent.lean (second-order expansion of the matrix logarithm, BKM tangent bound)
#print axioms Rqc.inv_sub_inv_eq_second
#print axioms Rqc.resolventAt_sub_resolventAt
#print axioms Rqc.posSemidef_resolvent_remainder
#print axioms Rqc.integrableOn_re_trace_res_sandwich
#print axioms Rqc.re_trace_mul_mlog_sub_eq
#print axioms Rqc.re_trace_mul_mlog_sub_le
#print axioms Rqc.bkm_nonneg
#print axioms Rqc.re_trace_mul_mlog_sub_le_bkmInner
#print axioms Rqc.Drel_sub_Drel_le
-- Entropy/Basic.lean (entropy concavity, mixtures, continuity, density device)
#print axioms Rqc.sum_negMulLog_le_doublyStochastic
#print axioms Rqc.sum_negMulLog_eig_le_diag_map
#print axioms Rqc.vnEntropy_le_map
#print axioms Rqc.vnEntropy_conj
#print axioms Rqc.vnEntropy_mix_ge
#print axioms Rqc.vnEntropy_le_unitary_mix
#print axioms Rqc.vnEntropy_sub_eq_Drel
#print axioms Rqc.Drel_mix_le
#print axioms Rqc.vnEntropy_mix_le
#print axioms Rqc.convexOn_Drel_right
#print axioms Rqc.Drel_mix_right_le
#print axioms Rqc.continuousOn_vnEntropy
#print axioms Rqc.continuousOn_vnEntropy_map
#print axioms Rqc.continuousOn_Drel_left
#print axioms Rqc.le_of_le_on_posDef
-- Matrix/Functions/NegativePart.lean (negative trace)
#print axioms Rqc.negTrace_le
#print axioms Rqc.negTrace_eq_sum
#print axioms Rqc.negTrace_eq_half
#print axioms Rqc.negTrace_neg_sub_negTrace
#print axioms Rqc.negTrace_eq_neg_re_trace_negSpecProj
#print axioms Rqc.neg_re_trace_mul_le_negTrace
#print axioms Rqc.negTrace_eq_zero_iff
#print axioms Rqc.negTrace_le_of_le
#print axioms Rqc.negTrace_add_le
#print axioms Rqc.negTrace_smul
#print axioms Rqc.convexOn_negTrace
#print axioms Rqc.negTrace_map_le
#print axioms Rqc.negTrace_map_le_of_tp
-- Entropy/Frenkel.lean (Frenkel's integral formula, DPI for positive trace-preserving maps, joint convexity)
#print axioms Rqc.negCount_conj
#print axioms Rqc.negCount_eq_card
#print axioms Rqc.negTrace_conjDiag
#print axioms Rqc.lintegral_frenkelWeight_ite
#print axioms Rqc.ofReal_negTrace_eq_lintegral
#print axioms Rqc.measurable_negCount_pencil
#print axioms Rqc.lintegral_negCount_conj_pencil
#print axioms Rqc.lintegral_negCount_frame
#print axioms Rqc.integral_frenkelLevel
#print axioms Rqc.frenkel_integral
#print axioms Rqc.Drel_eq_frenkel
#print axioms Rqc.Drel_eq_frenkel_of_trace_eq
#print axioms Rqc.Drel_map_le
#print axioms Rqc.Drel_convex_comb_le
-- factorization through a contraction (Matrix/Positive/Factorization)
#print axioms Rqc.exists_contraction_mul_eq
-- Matrix/Positive/Loewner.lean
#print axioms Rqc.exists_pos_posSemidef_sub_smul_one_of_posDef
-- Channel/CondExp.lean (conditional expectations, group twirls, relative-entropy chain identity)
#print axioms Rqc.IsCondExp.posDef
#print axioms Rqc.IsCondExp.Drel_chain
#print axioms Rqc.IsCondExp.Drel_eq_vnEntropy_sub
#print axioms Rqc.Drel_pythagoras
#print axioms Rqc.InRepCommutant.mlog
#print axioms Rqc.inRepCommutant_groupTwirl
#print axioms Rqc.trace_groupTwirl_mul
#print axioms Rqc.isCondExp_groupTwirl
#print axioms Rqc.posDef_groupTwirl
#print axioms Rqc.Drel_groupTwirl_chain
#print axioms Rqc.Drel_groupTwirl_eq_vnEntropy_sub
#print axioms Rqc.isCondExp_twirlι
#print axioms Rqc.isCondExp_twirlK
#print axioms Rqc.isCondExp_groupTwirl_mixedRep
#print axioms Rqc.Drel_twirlK_chain
#print axioms Rqc.Drel_twirlK_eq_vnEntropy_sub
-- Entropy/DPI.lean (DPI for unital maps and conditional expectations, joint convexity, chain rule)
#print axioms Rqc.posDef_map_of_posDef_map_one
#print axioms Rqc.Drel_map_le_of_unital
#print axioms Rqc.Drel_map_le_of_mem_stateSet
#print axioms Rqc.IsCondExp.Drel_le
#print axioms Rqc.IsCondExp.Drel_le_of_mem_stateSet
#print axioms Rqc.convexOn_Drel_pair
#print axioms Rqc.Drel_sum_smul_le
#print axioms Rqc.Drel_sum_smul_le_of_mem_stateSet
#print axioms Rqc.IsCondExp.mlog_mem
#print axioms Rqc.IsCondExp.Drel_chain'
#print axioms Rqc.IsCondExp.Drel_eq_vnEntropy_sub'
#print axioms Rqc.Drel_listProd_le
#print axioms Rqc.Drel_ofFn_prod_le
-- Entropy/Pinsker.lean (binary, classical and quantum Pinsker inequalities)
#print axioms Rqc.binary_pinsker
#print axioms Rqc.mlog_diagonal_ofReal
#print axioms Rqc.Drel_diagonal_ofReal
#print axioms Rqc.two_mul_sq_re_trace_sub_le_Drel
#print axioms Rqc.abs_re_trace_mul_sub_le_sqrt_Drel
#print axioms Rqc.tv_povm_le_sqrt_Drel
#print axioms Rqc.tv_povm_le_of_Drel_le
#print axioms Rqc.half_sum_abs_eigenvalues_le_sqrt_Drel
#print axioms Rqc.classical_pinsker
-- Entropy/Tangent.lean (BKM inner product API) and Entropy/Chi2.lean (chi-square vs relative entropy, BKM contraction)
#print axioms Rqc.posSemidef_inv_sub_inv
#print axioms Rqc.bkmInner_comm
#print axioms Rqc.bkm_add_smul
#print axioms Rqc.bkmInner_sq_le
#print axioms Rqc.sqrt_bkm_add_le
#print axioms Rqc.bkm_add_le
#print axioms Rqc.bkm_le_of_le
#print axioms Rqc.bkm_smul_left
#print axioms Rqc.bkm_le_mul_of_le
#print axioms Rqc.integral_mul_inv3_add
#print axioms Rqc.bkmInner_self_left
#print axioms Rqc.two_mul_integral_res3
#print axioms Rqc.mul_resolventAt_sub_eq
#print axioms Rqc.bkm_sub_le_Drel
#print axioms Rqc.Drel_le_bkm
#print axioms Rqc.bkm_div_le_Drel_le_bkm
#print axioms Rqc.bkm_map_le
#print axioms Rqc.bkm_map_le_of_commute
#print axioms Rqc.bkmInner_map_comm
-- Entropy/Factorization/BlockFactor.lean (block factorisation, replacement for Gao-Rouze Cor 5.5) and
-- Entropy/Factorization/GapFactor.lean
#print axioms Rqc.sub_pow_eq_pow_sub
#print axioms Rqc.IsCondExp.cfc_mem_fixed
#print axioms Rqc.IsCondExp.comp_eq_of_fixes
#print axioms Rqc.isBimodSA_avgMap
#print axioms Rqc.Drel_avgMap_pow_le
#print axioms Rqc.Drel_condExp_le_avg_of_pos
#print axioms Rqc.Drel_condExp_le_avg
#print axioms Rqc.four_mul_pow_blockK_le
#print axioms Rqc.Drel_condExp_le_avg_blockK
#print axioms Rqc.Drel_groupTwirl_le_avg_blockK
#print axioms Rqc.sq_hsRe_le
#print axioms Rqc.hsRe_avgMap_sub_le
#print axioms Rqc.Drel_condExp_le_of_gap
#print axioms Rqc.Drel_groupTwirl_le_of_gap
-- Entropy/Chi2.lean, Channel/CondExp.lean, Analysis/Sums.lean (helpers of the sweep bound), Channel/TwirlCommute.lean
#print axioms Rqc.bkm_sum_le
#print axioms Rqc.IsCondExp.re_trace_sub_map_sq_le
#print axioms Rqc.sum_sum_le_mul_sum_of_card_le
#print axioms Rqc.twirlDim_le_of_lift
#print axioms Rqc.posSemidef_smul_groupTwirl_sub_of_le
#print axioms Rqc.groupTwirl_comm_of_commute
#print axioms Rqc.groupTwirl_eq_of_range
-- Analysis/LogCosh, Matrix/Eigenvalues/KyFan, Entropy/JensenShannon/{SDivergence, Metric, Bounds, LogBound}.lean
-- (Sra, Ky Fan/Fiedler, Virosztek; tools for Eisert Lemma 4.2 by the Jensen-Shannon route)
#print axioms Rqc.sqrt_log_cosh_add_le
#print axioms Rqc.sqrt_sdivReal_triangle
#print axioms Rqc.sum_eigenvalues₀_add_le
#print axioms Rqc.prod_eigenvalues₀_add_le_det
#print axioms Rqc.sdiv_nonneg
#print axioms Rqc.sqrt_sdiv_triangle
#print axioms Rqc.qjs_eq_trace
#print axioms Rqc.qjs_eq_integral_sdiv
#print axioms Rqc.sqrt_qjs_triangle_of_sdiv
#print axioms Rqc.sqrt_qjs_triangle
#print axioms Rqc.qjs_map_le_of_unital
#print axioms Rqc.two_mul_qjs_le_Drel
#print axioms Rqc.Drel_le_mul_qjs
#print axioms Rqc.Drel_le_log_mul_Drel_mid
#print axioms Rqc.Drel_le_log_mul_qjs
#print axioms Rqc.sqrt_qjs_le_sum_Ico
#print axioms Rqc.qjs_cjι
#print axioms Rqc.sqrt_qjs_cjι_le_two
#print axioms Rqc.sqrt_qjs_route
-- Haar/Weingarten/{CycleSum, GluingForms, GluingRegion, Gluing}.lean (SHH Lemma 8 for qudits, upper CP half)
#print axioms Rqc.Weingarten.sum_pow_numCycles
#print axioms Rqc.Weingarten.glueGamma_le_exp
#print axioms Rqc.Weingarten.re_qform_approxChoi_le
#print axioms Rqc.Weingarten.re_qform_haarChoiW_le
#print axioms Rqc.Weingarten.regionTwirl_cpLe_approxMap
#print axioms Rqc.Weingarten.approxMap_cpLe_regionTwirl
#print axioms Rqc.Weingarten.approxMap_comp_cpLe
#print axioms Rqc.Weingarten.twBC_comp_twAB_cpLe
#print axioms Rqc.Weingarten.twBC_comp_twAB_cpLe_exp
#print axioms Rqc.Weingarten.approxMap_comp_cpGe
#print axioms Rqc.Weingarten.twBC_comp_twAB_cpLe_lower
#print axioms Rqc.Weingarten.glueConstLow_ge_exp
#print axioms Rqc.Weingarten.twBC_comp_twAB_cpLe_lower_exp
#print axioms Rqc.Weingarten.twBC_comp_twAB_cpLe_two_sided
#print axioms Rqc.Weingarten.twBC_comp_twAB_cpLe_two_sided_spec
-- Haar/Mixed/Commutant.lean (commutant of U^p (x) conj(U)^p' by partial transpose) and
-- Entropy/Factorization/AdditiveGluing.lean
#print axioms Rqc.Weingarten.inRepCommutant_mixedRep_iff
#print axioms Rqc.Weingarten.inRepCommutant_mixedRep_iff_mem_span
#print axioms Rqc.Weingarten.mixedPermOp_sumCongr
#print axioms Rqc.Weingarten.eq_sumCongr_or_crosses
#print axioms Rqc.Weingarten.pairOp_mul_mixedPermOp
#print axioms Rqc.Weingarten.mixedPermOp_mul_pairOp
#print axioms Rqc.Weingarten.exists_add_of_inRepCommutant_mixedRep
#print axioms Rqc.Weingarten.exists_compress_eq
#print axioms Rqc.Weingarten.kron_permOp_mul_mixedPermOp
#print axioms Rqc.Weingarten.pairKerProj_mul_self
#print axioms Rqc.Weingarten.pairKerProj_mul_pairOp
#print axioms Rqc.Weingarten.pairKerProj_inRepCommutant
#print axioms Rqc.Weingarten.commute_pairKerProj_of_inRepCommutant
#print axioms Rqc.Weingarten.exists_pairKerProj_compress
#print axioms Rqc.Drel_le_Drel_add_log_of_le
#print axioms Rqc.Drel_le_Drel_add_log_of_cpLe
#print axioms Rqc.Drel_le_sum_add_log_of_cpLe

-- Entropy/BkmPath.lean and Entropy/Factorization/QuasiFactor.lean (multiplicative quasi-factorization, GJLL Lemma 2.3)
#print axioms Rqc.Drel_eq_integral_bkm
#print axioms Rqc.one_sub_seven_mul_le_qfConst
#print axioms Rqc.IsCondExp.qfConst_mul_Drel_le
#print axioms Rqc.IsCondExp.qfConst_mul_Drel_le_add
#print axioms Rqc.IsCondExp.Drel_le_inv_qfConst_mul_add
#print axioms Rqc.exists_simplex_le_of_forall_exists
#print axioms Rqc.cpLe_ofFn_prod_of_chain
#print axioms Rqc.Drel_le_sum_add_sum_log_of_chain
-- Analysis/RelaxRec.lean (linear relaxation recursion)
#print axioms Rqc.relax_rec_le
#print axioms Rqc.relax_rec_le_of_log
#print axioms Rqc.relax_rec_le_target
-- Wave 4: Haar/Weingarten/GluingSpectator.lean (SHH gluing with a spectator)
#print axioms Rqc.isCP_reindexL
#print axioms Rqc.ampConj_comp
#print axioms Rqc.CPLe.ampConj
#print axioms Rqc.Weingarten.regionTwirl_specE
#print axioms Rqc.Weingarten.twBC_comp_twAB_cpLe_exp_spec
-- Haar/Weingarten/FirstCopyTwirl.lean (the twirl of one of t + 1 copies)
#print axioms Rqc.Weingarten.posSemidef_sq_smul_firstCopyTwirl_sub
-- Wave 4: Entropy/Sector/PositiveLift.lean, Channel/CondExp.lean (tools for Eisert Lemma 5.3)
#print axioms Rqc.Drel_le_log_of_posSemidef
#print axioms Rqc.mul_cfc_eq_cfc_mul
#print axioms Rqc.exists_posSemidef_lift
#print axioms Rqc.IsCondExp.comp_of_comm
-- Wave 4: Entropy/Pinching/Binary.lean (Eisert Lemma 6.2, (6.12)-(6.13)), Channel/PolarIsometry.lean (Lemma 6.1)
#print axioms Rqc.posSemidef_pinch_sub
#print axioms Rqc.mlog_mul_of_commute
#print axioms Rqc.Drel_pinch_le_binEntropy_of_le
#print axioms Rqc.Drel_pinch_le_binEntropy_of_le_of_le
#print axioms Rqc.Drel_pinch_le_binEntropy
#print axioms Rqc.isCondExp_pinch
#print axioms Rqc.Drel_le_add_pinch
#print axioms Rqc.Drel_le_add_binEntropy_of_pinch
#print axioms Rqc.conjTranspose_polarIso_mul_polarIso
#print axioms Rqc.rangeProj_mul_self
#print axioms Rqc.polarIso_mul_eq
#print axioms Rqc.Drel_conj_of_supp
#print axioms Rqc.polarIso_groupTwirl
-- Wave 4: Entropy/Pinching/BlockSum.lean (relative entropy of a block sum, Eisert (6.9))
#print axioms Rqc.cfc_add_of_proj
#print axioms Rqc.Drel_add_of_proj
#print axioms Rqc.mul_cfc_log_smul
#print axioms Rqc.IsCondExp.Drel_smul
#print axioms Rqc.IsCondExp.Drel_add_of_proj
-- Wave 5: Channel/PullTwirl.lean, Haar/Mixed/Twirl11.lean, and helpers in Entropy/Pinching/Binary.lean,
-- Haar/Mixed/Commutant.lean
#print axioms Rqc.pullMap_groupTwirl
#print axioms Rqc.pullMap_comp
#print axioms Rqc.Drel_submatrix_le
#print axioms Rqc.integral_trace_mixed11
#print axioms Rqc.integral_trace_mixed11_kron
#print axioms Rqc.integral_re_trace_splitEprOp
#print axioms Rqc.integral_re_trace_splitEprOp_le
#print axioms Rqc.binEntropy_le_two_sqrt
#print axioms Rqc.weight_le_of_supp
#print axioms Rqc.Weingarten.one_sub_pairKerProj_eq_mul
#print axioms Rqc.Weingarten.sumElim_eq_comp_swap_iff
-- Graph/TreeListing.lean (listing of a connected graph with short, low-congestion jump paths)
#print axioms Rqc.exists_listing_cube
-- Graph/TreeRounding.lean (a random spanning tree with few edges in any given set)
#print axioms Rqc.TreeRounding.exists_law_exp_le
-- Probability/Bernoulli.lean (Hoeffding for products of Bernoulli laws, moments determine the law, greedy packing)
#print axioms Rqc.bernoulli_mgf_le
#print axioms Rqc.sum_mul_eq_of_moments
#print axioms Rqc.bernW_upper_tail
#print axioms Rqc.bernW_lower_tail
#print axioms Rqc.sum_perm_pow_hitLabels_le
#print axioms Rqc.exists_large_indep
-- Entropy/Pinching/Family.lean (pinching by a family of commuting projections)
#print axioms Rqc.IsProjFamily.Drel_famPinch_le_sum
-- Entropy/Pinching/Coherence.lean (coherence by pinching over a family of commuting projections, without `log n`)
#print axioms Rqc.IsProjFamily.Drel_pinch_le_sum_add_binEntropy
#print axioms Rqc.IsProjFamily.weight_famPinch_le
#print axioms Rqc.Drel_le_log_two_add_pinch
-- Entropy/JensenShannon/Corner.lean, Entropy/Weighted/Klein.lean, Channel/CondExp.lean, Analysis/ExpLog.lean (quantum
-- Jensen-Shannon triangle on a corner, commuting conditional expectations, elementary exponential bounds)
#print axioms Rqc.sqrt_qjs_triangle_on
#print axioms Rqc.IsCondExp.qjs_proj_mul
#print axioms Rqc.IsCondExp.comm_of_range
#print axioms Rqc.IsCondExp.comm_of_mul_comm
#print axioms Rqc.exp_avg_le_of_avg_le
#print axioms Rqc.exp_neg_le_one_sub_half
-- Probability/IIDWord.lean, Probability/IIDTail.lean (i.i.d. words as finite sums: interleaving, stopping, tail bounds)
#print axioms Rqc.sum_ilv
#print axioms Rqc.wordEx_stopping
#print axioms Rqc.wordProb_firstIn
#print axioms Rqc.wordProb_letterCount_le
#print axioms Rqc.prod_hoeffding_lower
#print axioms Rqc.wordProb_wordVisits_le_leak
#print axioms Rqc.wordProb_not_wordVisits_le
#print axioms Rqc.sum_prod_skipBlock
-- Matrix/Functions/PowersStormer.lean, Entropy/Pinching/PatternFilter.lean, Entropy/Pinching/PatternOp.lean
-- (Powers-Stormer
-- inequality for effects, smoothed filters on patterns of commuting projections)
#print axioms Rqc.trace_sq_sub_le_of_effect
#print axioms Rqc.abs_bitDiff_bitSmooth_le
#print axioms Rqc.sum_filter_bitSmooth_le
#print axioms Rqc.sum_one_sub_filter_le
#print axioms Rqc.IsProjFamily.patOp_split
-- Haar/Weingarten/LieIndex.lean, Haar/Weingarten/LieOverlap.lean
-- (matrix Lie algebra on overlapping tensor factors)
#print axioms Rqc.Weingarten.lieActι_commutator
#print axioms Rqc.Weingarten.commute_tpowι_of_commute_lieActι_pow
#print axioms Rqc.Weingarten.lieActι_comm_of_unitary
#print axioms Rqc.Weingarten.mem_of_lie_overlap
-- Channel/Cascade/Equivariant.lean, Channel/Cascade/Register.lean (two-factor cascades: an equivariant state family is
-- made with one use of the representation; one register for the real and the ideal factor)
#print axioms Rqc.Cascade.Equivariant.exists_input
#print axioms Rqc.Cascade.exists_commonRegister
-- Channel/Cascade/FiniteLaw.lean, Channel/Cascade/Call.lean (a finite law with the same means of finitely many
-- continuous functions; one call to a factor adds at most 2√(2η) to the distance between the real and the ideal experiment)
#print axioms Rqc.Cascade.exists_finLaw_integral
#print axioms Rqc.Cascade.hdist_call₁_le
#print axioms Rqc.Cascade.hdist_call₂_le
-- Channel/Cascade/SecondOrder.lean (the error of a two-factor cascade is of second order)
#print axioms Rqc.Cascade.half_sum_abs_secondDiff_le
#print axioms Rqc.Cascade.pairCorr_call₁_le
#print axioms Rqc.Cascade.pairCorr_call₂_le
-- group twirls as projections, overlapping tensor factors, chains of projections
#print axioms Rqc.isHSProjection_groupTwirl
#print axioms Rqc.sum_neighbour_mul_le_cos
#print axioms Rqc.gap_of_sq_ge

-- Weingarten formula and invariant forms for any index type; traces of powers
#print axioms Rqc.Weingarten.groupTwirl_tpowRepι_eq_sum
#print axioms Rqc.Weingarten.eq_zero_of_sum_mul_permOpι
#print axioms Rqc.exists_apply_eq_sum_perm
#print axioms Rqc.exists_form_eq_mul_trace
#print axioms Rqc.invariant_form_scalar
#print axioms Rqc.invariant_functional_eq_zero
#print axioms Rqc.trace_pow_eq_of_intertwine
#print axioms Rqc.sum_finrank_mul_pow_le_trace
#print axioms Rqc.trace_hsOp_pow

-- two commuting families of projections; the even and odd layers of a chain; a chain in any order
#print axioms Rqc.norm_layer_sub_le
#print axioms Rqc.hsRe_even_odd_sub_le
#print axioms Rqc.norm_seqComp_sub_le
#print axioms Rqc.hsRe_path_seqComp_sub_le
#print axioms Rqc.hsGap_of_layer_norm

-- labels of qubit Pauli strings; three spin operators; the sum of two projections
#print axioms Rqc.PauliLabel.eq_combination_of_invariant
#print axioms Rqc.PauliLabel.antiAdj_sq
#print axioms Rqc.SpinTriple.spinTriangle_sq_ge
#print axioms Rqc.SpinTriple.norm_eigProjL_eq
#print axioms Rqc.starProjection_sum_smul
#print axioms Rqc.PauliLabel.exists_pathGroup_map_tuple
#print axioms Rqc.QuadCert.bilin_nonneg_of_check
#print axioms Rqc.Weingarten.le_casimir_of_weight

-- Entropy/Factorization/GapSlices.lean
#print axioms StrongKDesign.sum_trace_sliceMap
#print axioms StrongKDesign.hsGap_of_slices
#print axioms StrongKDesign.ptSwap_kron_conj
-- Haar/Mixed/Pairing.lean
#print axioms StrongKDesign.posSemidef_pairSum_sub_pairKerCompl
#print axioms StrongKDesign.pairKerCompl_le_pairSum_div
#print axioms StrongKDesign.posSemidef_smul_pairKerCompl_sub_pairOp
#print axioms StrongKDesign.posSemidef_pairSum_sq_sub
#print axioms StrongKDesign.pairOp_mul_mixedPermOp_of_ne
-- Entropy/Sector/CentralDefect.lean
#print axioms StrongKDesign.Drel_condExp_sector_le
#print axioms StrongKDesign.Drel_condExp_sector_le'
#print axioms StrongKDesign.SectorDefectData.Drel_le
#print axioms StrongKDesign.SectorDefectData.pull
-- Haar/Mixed/IndependentTwirl.lean
#print axioms StrongKDesign.isCondExp_indepCE
#print axioms StrongKDesign.indepCE_pairOp_kron_one
#print axioms StrongKDesign.posSemidef_smul_indepCE_sub
-- Haar/Mixed/SymmetrizedSlot.lean
#print axioms StrongKDesign.commute_pairSum_of_indepCE
-- Entropy/Sector/MixedTwirl.lean
#print axioms StrongKDesign.exists_indepCE_compress
#print axioms StrongKDesign.sectorDefectData_mixedCE
#print axioms StrongKDesign.Drel_mixedCE_indepCE_le
#print axioms StrongKDesign.Drel_mixedCE_indepCE_le'
-- Entropy/JensenShannon/{Skew, SkewHellinger, Hellinger}.lean, Entropy/Factorization/JensenShannon.lean
-- (Jensen-Shannon divergence against the relative entropy and the Hellinger distance; block factorisation)
#print axioms Rqc.qjs_skew_le
#print axioms Rqc.qjs_skew_le_hell_add_drelU
#print axioms Rqc.one_add_mul_qjs_skew_le
#print axioms Rqc.drelU_le_six_qjs_add_log_mul_hell
#print axioms Rqc.drelU_le_six_qjs_of_le_two
#print axioms Rqc.drelU_le_six_qjs_add_log_mul_hell_of_one_le
#print axioms StrongKDesign.Drel_lazy_pow_le
#print axioms StrongKDesign.Drel_le_sum_qjs
-- Entropy/TraceJensen.lean
#print axioms Rqc.re_trace_mul_mlog_map_le
-- Entropy/Weighted/{Divergence, Hellinger, Twirl, Bounds, HellingerDrel}.lean (weighted divergences: joint convexity,
-- contraction under twirls, twirl of the first argument, bounds by traces, Hellinger distance against relative entropy)
#print axioms Rqc.wdiv_nonneg
#print axioms Rqc.wdiv_sum_smul_le
#print axioms Rqc.wdiv_groupTwirl_le
#print axioms Rqc.whell_sum_smul_le
#print axioms Rqc.whell_groupTwirl_le
#print axioms Rqc.whell_triangle
#print axioms Rqc.whell_le_wdiv
#print axioms Rqc.wdiv_groupTwirl_left_le
#print axioms Rqc.whell_groupTwirl_left_le
#print axioms Rqc.re_trace_mul_drelDens_le
#print axioms StrongKDesign.hell_le_Drel_of_posSemidef
-- Entropy/Pinching/{PatternDamage, Reassembly}.lean
#print axioms StrongKDesign.hsNorm_regProd_mul_patOp_le
#print axioms Rqc.tv_reassemble
#print axioms StrongKDesign.blockPinch_eq_blockDiagonal'
-- Haar/Mixed/Twirl11Operator.lean
#print axioms StrongKDesign.mint_conj_submatrix_kron_one
#print axioms StrongKDesign.mixTwirl11_eq
-- Channel/CondExp.lean, Matrix/HilbertSchmidt/Norm.lean, Matrix/Functions/SquareRoot.lean, Matrix/BlockDiagonal.lean,
-- Matrix/Functions/OperatorJensen.lean, Matrix/Positive/Loewner.lean, Matrix/Projections/Atoms.lean
#print axioms StrongKDesign.hsN_pythagoras
#print axioms StrongKDesign.hsF_le_of_comp
#print axioms StrongKDesign.IntervalProj.norm_trace_sq_le
#print axioms StrongKDesign.hsN_sum_smul_le
#print axioms Rqc.msqrt_eq_cfc_sqrt
#print axioms StrongKDesign.msqrt_eq_of_sq
#print axioms StrongKDesign.blockDiagonal'_eq_sum_incl
#print axioms StrongKDesign.msqrt_blockDiagonal'
#print axioms Rqc.posSemidef_msqrt_sub_of_sq_le
#print axioms Rqc.posSemidef_msqrt_convex_sub
#print axioms Rqc.posSemidef_msqrt_map_sub
#print axioms StrongKDesign.posDef_sum_smul_one
#print axioms StrongKDesign.SweepColour.exists_reject_proj
#print axioms StrongKDesign.SweepColour.gentle_average
-- Channel/{EffectDistance, HSToTotalVariation, HSToRelativeError}.lean
#print axioms StrongKDesign.effClose_map
#print axioms StrongKDesign.sum_abs_povm_le_of_effClose
#print axioms StrongKDesign.abs_effect_le_of_povm
#print axioms StrongKDesign.tv_le_of_natural
#print axioms StrongKDesign.relSandwich_of_hsN
#print axioms StrongKDesign.relSandwich_of_contraction
-- Graph/{TreeBlockCover, EdgeBoundary, WalkResolvent}.lean
#print axioms StrongKDesign.Chosen.exists_blockCover
#print axioms StrongKDesign.Chosen.exists_edgeColouring
#print axioms StrongKDesign.SetChain.sum_nbr_sub_eq_bd
#print axioms StrongKDesign.SetChain.helm_res
#print axioms StrongKDesign.SetChain.sum_deg_mul_res
-- Matrix/NearJointEigenvector.lean, Matrix/Projections/{AlmostOrthogonal, DeleteGates}.lean, Haar/{DegreeFiltration,
-- NegativeMoment, GateRoot}.lean, Matrix/Projections/WeightedChain.lean, Haar/Weingarten/{LieAction, LieActionCopies,
-- SiteCasimir, GateAverage, CasimirRows, SiteRegions, TracelessTwirl, CasimirBound}.lean
#print axioms Rqc.exists_near_joint_eigenvector
#print axioms Rqc.norm_commutator_cfc_rpow_neg_le
#print axioms Rqc.exists_hsProj_threeBlock
#print axioms Rqc.hs_eigenvector_sum_blocks_le
#print axioms Rqc.abs_integral_sub_haar_le
#print axioms Rqc.lintegral_gateXi_rpow_neg_le
#print axioms Rqc.lintegral_add_mul_gateXi_rpow_neg_512
#print axioms Rqc.Weingarten.LieAction.norm_commutator_quadQ_le
#print axioms Rqc.Weingarten.casimir_ge_card_mul_of_isTraceless
#print axioms Rqc.exists_gate_root_const
#print axioms Rqc.WeightedChain.norm_sq_layers_le_rpow_dim
#print axioms Rqc.Weingarten.mul_norm_sq_le_re_inner_V
#print axioms Rqc.Weingarten.LieAction.conj_V_qubit
#print axioms Rqc.Weingarten.LieAction.exists_integral_conj_le
#print axioms Rqc.Poincare.integral_deriv_path_eq_zero
#print axioms Rqc.Weingarten.integral_site_ibp
#print axioms Rqc.Weingarten.siteMoments_of_three_le
#print axioms Rqc.Weingarten.sum_hsRe_sub_rowProj_le
#print axioms Rqc.Weingarten.exists_rowProj_threeBlock
#print axioms Rqc.Weingarten.hsRe_rowProj_sites_sub_le
#print axioms Rqc.Weingarten.IsTraceless.groupTwirl_haar_eq_zero
-- Haar/LowDegree.lean, Haar/Weingarten/{LowDegreeCasimir, ContractionForm}.lean
#print axioms Rqc.isHSProjection_lowDegree
#print axioms Rqc.hsN_groupTwirl_le_of_lowDegree_eq_zero
#print axioms Rqc.Weingarten.le_sum_regionPairProj_of_lowDegree
#print axioms Rqc.Weingarten.sum_regionPairProj_le_of_twirl_eq
#print axioms Rqc.Weingarten.hsRe_regionPairProj_eq

-- fourth roots, Cauchy–Schwarz for the trace; convolution of measures
#print axioms Rqc.exists_fourth_root
#print axioms Rqc.re_trace_mul_sq_le
#print axioms Rqc.sum_smul_mconv_sum_smul
#print axioms Rqc.map_prod_mul
#print axioms Rqc.map_inv_mconv

-- Haar/GateRoot.lean, Haar/Weingarten/{SiteMomentBound, GateAverage, DegreeEigenvalue, RowOverlap}.lean,
-- Matrix/HilbertSchmidt/OffDiagonal.lean, Matrix/Projections/{CommutingProducts, Resolvent, ShiftedPower}.lean
#print axioms Rqc.gate_root_const_site
#print axioms Rqc.Weingarten.lintegral_siteXi_rpow_neg_quarter_le
#print axioms Rqc.Weingarten.LieAction.integral_conj_le_site
#print axioms Rqc.Weingarten.lowDegree_eq_self_of_regionCas_eigenvalue
#print axioms Rqc.Weingarten.hsRe_rowOverlap_le
#print axioms Rqc.Weingarten.le_sum_hsRe_rowOverlap
#print axioms Rqc.GramTriple.sq_hsRe_le
#print axioms Rqc.exp_mul_le_hsRe_listComp
#print axioms Rqc.IsPosGenerator.exists_smoothing
#print axioms Rqc.conj_shiftRpow_le_of_le
#print axioms Rqc.norm_sq_mul_specLow_mul_le
