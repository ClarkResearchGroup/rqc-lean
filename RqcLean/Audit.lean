import RqcLean

/-! `#print axioms` of the core results (every line must print `[propext, Classical.choice, Quot.sound]`). -/

#print axioms Rqc.ChebSplit.fluct
#print axioms Rqc.ChebSplit.abs_integral_log_le'
#print axioms Rqc.ChebSplit.abs_integral_DZ_le
#print axioms Rqc.DetFloor.log_one_add_ge
#print axioms Rqc.DetFloor.neg_log_det_le
#print axioms Rqc.DetFloor.det_floor
#print axioms Rqc.LogRatioBound.logratio_bound
#print axioms Rqc.abs_exp_neg_sub_one_le
#print axioms Rqc.sum_exp_neg_le
#print axioms Rqc.abs_mul_log_le
#print axioms Rqc.tri_gronwall_linear_fin
#print axioms Rqc.tri_gronwall_linear_unif
#print axioms Rqc.LogConvex.cheb_weighted
#print axioms Rqc.LogConvex.mt_mono
#print axioms Rqc.LogConvex.one_le_mt
#print axioms Rqc.LogConvex.mt_mul_le
#print axioms Rqc.LogConvex.prod_mt_le
#print axioms Rqc.LogConvex.multiset_prod_mt_le
#print axioms Rqc.LogConvex.mt_succ_le
#print axioms Rqc.LogConvex.mt_le_pow
#print axioms Rqc.EulerMaclaurin.iteratedDeriv_four_g_bound
#print axioms Rqc.EulerMaclaurin.phi_tail
#print axioms Rqc.EulerMaclaurin.euler_maclaurin_eq
#print axioms Rqc.EulerMaclaurin.euler_maclaurin_bound
#print axioms Rqc.eigenvalues_mem
#print axioms Rqc.specSum_pow
#print axioms Rqc.specSum_polynomial
#print axioms Rqc.specSum_id
#print axioms Rqc.specSum_log
#print axioms Rqc.continuousOn_specSum
#print axioms Rqc.continuous_specSum_comp
#print axioms Rqc.measurable_specSum_comp

-- wave 2 (Haar): headline results, expected `[propext, Classical.choice, Quot.sound]`
#print axioms Rqc.haarU_map_mul_right
#print axioms Rqc.eq_of_invariant
#print axioms Rqc.integral_trace_conj
#print axioms Rqc.integral_trace_XPYQ
#print axioms Rqc.integral_trace_mul_trace
#print axioms Rqc.twirl2g_eq
#print axioms Rqc.twirl2_eq
#print axioms Rqc.integral_trace_conj_sq
#print axioms Rqc.integral_trace_conj_AVAV
#print axioms Rqc.integral_trace_conj_sq_real
#print axioms Rqc.integral_conjV
#print axioms Rqc.integral_conjV_apply
#print axioms Rqc.integral_pi_cons
#print axioms Rqc.measurePreserving_splitPath
#print axioms Rqc.twirl2_operator
#print axioms Rqc.twirl2g_eq_of_operator
#print axioms Rqc.twirl2_traceless
#print axioms Rqc.Chain.integral_chain
#print axioms Rqc.Chain.tower
#print axioms Rqc.Chain.var_telescope
#print axioms Rqc.Chain.variance_telescope
#print axioms Rqc.Chain.var_telescope_of_continuous
#print axioms Rqc.Chain.integral_chain_of_continuous
