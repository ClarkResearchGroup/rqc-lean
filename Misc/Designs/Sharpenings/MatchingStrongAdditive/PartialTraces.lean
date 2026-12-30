import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.OperatorFamily

/-!
# Inequalities for partial traces against a positive semidefinite matrix

## Main results

* `hsN_traceOut_mul_sq_le_left`, `hsN_traceOut_mul_sq_le_right`: Cauchy–Schwarz for partial traces;
* `hsN_traceOut_le_of_forall`: a bound for all vectors of the reference bounds the reduced operator.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## A factorization of the partial traces -/

/-- For `Y ⪰ 0` all partial traces of `(A ⊗ 1) Y` come from one matrix `K`. -/
theorem exists_traceOut_factor {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef) :
    ∃ K : Matrix ((ι × κ) × ι) κ ℂ, ∀ A : Matrix ι ι ℂ, (traceOut ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * Y))ᵀ =
      Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) * K := by
  obtain ⟨y, hy⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hY
  obtain ⟨K, hK⟩ : ∃ K : Matrix ((ι × κ) × ι) κ ℂ, ∀ p b, K p b = star (y p.1 (p.2, b)) :=
    ⟨Matrix.of fun p b => star (y p.1 (p.2, b)), fun _ _ => rfl⟩
  refine ⟨K, fun A => ?_⟩
  have hAK : ∀ (r : ι × κ) (x : ι) (a : κ),
      (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) * K) (r, x) a = ∑ x', A x x' * K (r, x') a := by
    intro r x a
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun x' _ => ?_
      simp [Matrix.kroneckerMap_apply]
    · intro b _ hb
      refine Finset.sum_eq_zero fun x' _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
    · exact fun h => absurd (Finset.mem_univ r) h
  have hYe : ∀ (x x' : ι) (a b : κ), Y (x', a) (x, b) = ∑ r, star (y r (x', a)) * y r (x, b) := fun x x' a b => by
    simp only [hy, Matrix.mul_apply, Matrix.conjTranspose_apply]
  ext b a
  rw [Matrix.transpose_apply, Ops.traceOut_kron_mul_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hYe, hAK, Finset.mul_sum]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x' _ => ?_
  simp only [hK, Matrix.conjTranspose_apply, star_star]
  ring

/-- The factorization for the operator `1`. -/
theorem traceOut_factor_one {Y : Matrix (ι × κ) (ι × κ) ℂ} {K : Matrix ((ι × κ) × ι) κ ℂ}
    (hK : ∀ A : Matrix ι ι ℂ, (traceOut ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * Y))ᵀ =
      Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) * K) : (traceOut Y)ᵀ = Kᴴ * K := by
  have h := hK 1
  simp only [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one] at h
  exact h

/-- The square of `1 ⊗ A`, against `K`. -/
theorem conj_kron_sq (A : Matrix ι ι ℂ) (K : Matrix ((ι × κ) × ι) κ ℂ) :
    (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) * K)ᴴ * (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) * K) =
      Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (Aᴴ * A)) * K := by
  have h : (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (Aᴴ * A) =
      ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A)ᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  rw [h, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ## Cauchy–Schwarz -/

/-- `L Lᴴ` and `Lᴴ L` have the same Hilbert–Schmidt norm. -/
theorem hsN_mul_conjTranspose_self {m k : Type*} [Fintype m] [Fintype k] (L : Matrix m k ℂ) :
    hsN (L * Lᴴ) = hsN (Lᴴ * L) := by
  have h : ((L * Lᴴ)ᴴ * (L * Lᴴ)).trace = ((Lᴴ * L)ᴴ * (Lᴴ * L)).trace := by
    calc ((L * Lᴴ)ᴴ * (L * Lᴴ)).trace = (L * (Lᴴ * (L * Lᴴ))).trace := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Lᴴ * (L * Lᴴ) * L).trace := trace_mul_comm _ _
      _ = ((Lᴴ * L)ᴴ * (Lᴴ * L)).trace := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  exact congrArg Complex.re h

/-- **Cauchy–Schwarz** for `Mᴴ K`. -/
theorem hsN_conjTranspose_mul_sq_le {m k : Type*} [Fintype m] [Fintype k] (M K : Matrix m k ℂ) :
    hsN (Mᴴ * K) ^ 2 ≤ hsN (Mᴴ * M) * hsN (Kᴴ * K) := by
  have e0 : ((Mᴴ * K)ᴴ * (Mᴴ * K)).trace = ((M * Mᴴ)ᴴ * (K * Kᴴ)).trace := by
    calc ((Mᴴ * K)ᴴ * (Mᴴ * K)).trace = (Kᴴ * (M * (Mᴴ * K))).trace := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (M * (Mᴴ * K) * Kᴴ).trace := trace_mul_comm _ _
      _ = ((M * Mᴴ)ᴴ * (K * Kᴴ)).trace := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  have e : hsN (Mᴴ * K) = ((M * Mᴴ)ᴴ * (K * Kᴴ)).trace.re := congrArg Complex.re e0
  have h : hsN (Mᴴ * K) ≤ hsNorm (M * Mᴴ) * hsNorm (K * Kᴴ) :=
    e.le.trans ((le_abs_self _).trans (abs_re_trace_le (M * Mᴴ) (K * Kᴴ)))
  calc hsN (Mᴴ * K) ^ 2 ≤ (hsNorm (M * Mᴴ) * hsNorm (K * Kᴴ)) ^ 2 := pow_le_pow_left₀ (hsN_nonneg _) h 2
    _ = hsN (Mᴴ * M) * hsN (Kᴴ * K) := by
        rw [mul_pow, hsNorm_sq, hsNorm_sq, hsN_mul_conjTranspose_self, hsN_mul_conjTranspose_self]

theorem hsN_traceOut_mul_sq_le_left (O : Matrix ι ι ℂ) {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef) :
    hsN (traceOut ((O ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ^ 2 ≤
      hsN (traceOut (((O * Oᴴ) ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) * hsN (traceOut Y) := by
  obtain ⟨K, hK⟩ := exists_traceOut_factor hY
  have h := hsN_conjTranspose_mul_sq_le (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ Oᴴ) * K) K
  have h1 : (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ Oᴴ) * K)ᴴ * K = Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O) * K := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
  rw [h1, conj_kron_sq, conjTranspose_conjTranspose, ← hK O, ← hK (O * Oᴴ), ← traceOut_factor_one hK,
    Ops.hsN_transpose, Ops.hsN_transpose, Ops.hsN_transpose] at h
  exact h

theorem hsN_traceOut_mul_sq_le_right (O : Matrix ι ι ℂ) {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef) :
    hsN (traceOut ((O ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ^ 2 ≤
      hsN (traceOut (((Oᴴ * O) ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) * hsN (traceOut Y) := by
  obtain ⟨K, hK⟩ := exists_traceOut_factor hY
  have h := hsN_conjTranspose_mul_sq_le K (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O) * K)
  rw [← Matrix.mul_assoc Kᴴ, conj_kron_sq, ← hK O, ← hK (Oᴴ * O), ← traceOut_factor_one hK,
    Ops.hsN_transpose, Ops.hsN_transpose, Ops.hsN_transpose] at h
  exact h.trans_eq (mul_comm _ _)

/-! ## A bound for all vectors of the reference -/

omit [DecidableEq ι] in
/-- The reduced operator of `(M ⊗ 1) Y`, as a quadratic form. -/
theorem trace_mul_quad (M : Matrix ι ι ℂ) (Y : Matrix (ι × κ) (ι × κ) ℂ) (v : κ → ℂ) :
    (M * Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace =
      ∑ a, ∑ b, star (v a) * traceOut ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y) a b * v b := by
  have h1 : (M * Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace =
      ∑ x, ∑ x', ∑ a, ∑ b, star (v a) * (M x x' * Y (x', a) (x, b)) * v b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : ∀ a b, star (v a) * traceOut ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y) a b * v b =
      ∑ x, ∑ x', star (v a) * (M x x' * Y (x', a) (x, b)) * v b := fun a b => by
    rw [Ops.traceOut_kron_mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
  have h3 : ∀ F : ι → ι → κ → κ → ℂ, ∑ x, ∑ x', ∑ a, ∑ b, F x x' a b = ∑ a, ∑ b, ∑ x, ∑ x', F x x' a b := by
    intro F
    calc ∑ x, ∑ x', ∑ a, ∑ b, F x x' a b = ∑ x, ∑ a, ∑ x', ∑ b, F x x' a b :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a, ∑ x, ∑ x', ∑ b, F x x' a b := Finset.sum_comm
      _ = ∑ a, ∑ x, ∑ b, ∑ x', F x x' a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ x, ∑ x', F x x' a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, h3]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (h2 a b).symm

/-- For `0 ≤ S ≤ c T` the Hilbert–Schmidt norm of `S` is at most `c` times that of `T`. -/
theorem hsN_le_of_posSemidef_sub {S T : Matrix κ κ ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : (c • T - S).PosSemidef) : hsN S ≤ c ^ 2 * hsN T := by
  have h1 := Rqc.re_trace_mul_nonneg hS h
  have h2 := Rqc.re_trace_mul_nonneg h hT
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h1
  rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h2
  have e1 : hsN S = (S * S).trace.re := by
    unfold hsN
    rw [hS.isHermitian.eq]
  have e2 : hsN T = (T * T).trace.re := by
    unfold hsN
    rw [hT.isHermitian.eq]
  have h3 : c * (S * T).trace.re ≤ c * (c * (T * T).trace.re) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2]) hc
  rw [e1, e2]
  calc (S * S).trace.re ≤ c * (S * T).trace.re := by linarith only [h1]
    _ ≤ c * (c * (T * T).trace.re) := h3
    _ = c ^ 2 * (T * T).trace.re := by ring

/-- A bound for all vectors of the reference bounds the reduced operator. -/
theorem hsN_traceOut_le_of_forall {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {Y : Matrix (ι × κ) (ι × κ) ℂ}
    (hY : Y.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : κ → ℂ, (M * Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace.re ≤
      c * (Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace.re) :
    hsN (traceOut ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ≤ c ^ 2 * hsN (traceOut Y) := by
  obtain ⟨K, hK⟩ := exists_traceOut_factor hY
  obtain ⟨m, hm⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hM
  obtain ⟨S, hS⟩ : ∃ S : Matrix κ κ ℂ, S = (traceOut ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y))ᵀ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix κ κ ℂ, T = (traceOut Y)ᵀ := ⟨_, rfl⟩
  have hSp : S.PosSemidef := by
    rw [hS, hK M, hm, ← conj_kron_sq]
    exact posSemidef_conjTranspose_mul_self _
  have hTp : T.PosSemidef := by
    rw [hT, traceOut_factor_one hK]
    exact posSemidef_conjTranspose_mul_self _
  have hq : ∀ (A : Matrix κ κ ℂ) (v : κ → ℂ),
      star v ⬝ᵥ (Aᵀ *ᵥ v) = ∑ a, ∑ b, star (star v a) * A a b * star v b := by
    intro A v
    simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum, Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hTq : ∀ v : κ → ℂ, (Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace =
      ∑ a, ∑ b, star (v a) * traceOut Y a b * v b := by
    intro v
    have h1 := trace_mul_quad 1 Y v
    rwa [Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul] at h1
  have hD : (c • T - S).IsHermitian := by
    show (c • T - S)ᴴ = c • T - S
    rw [conjTranspose_sub, conjTranspose_smul, star_trivial, hTp.isHermitian.eq, hSp.isHermitian.eq]
  have hsub : (c • T - S).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hD fun v => ?_
    refine Complex.nonneg_iff.2 ⟨?_, (hD.im_star_dotProduct_mulVec_self v).symm⟩
    have h1 := h (star v)
    rw [trace_mul_quad M Y (star v), hTq (star v), ← hq (traceOut ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) v,
      ← hq (traceOut Y) v, ← hS, ← hT] at h1
    rw [Matrix.sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, Complex.sub_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    linarith only [h1]
  have h1 := hsN_le_of_posSemidef_sub hSp hTp hc hsub
  rwa [hS, hT, Ops.hsN_transpose, Ops.hsN_transpose] at h1

end StrongKDesign.MatchAdd

end
