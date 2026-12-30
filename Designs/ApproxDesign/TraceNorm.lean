import Results.Definitions.AdditiveError

/-!
# The trace norm and measurements

For a Hermitian matrix `A` of trace zero, half the trace norm is the largest value of `tr(E A)` over effects `0 ≤ E ≤ 1`
(`exists_effect_eq_traceNorm`), and it bounds the total variation of the outcomes of every measurement
(`sum_abs_trace_le_traceNorm`).

Both follow from `traceNorm_eq_sum_abs_eigenvalues`: the trace norm of a Hermitian matrix is the sum of the absolute
values of its eigenvalues.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace ApproxDesign

variable {m : Type} [Fintype m] [DecidableEq m]

/-- A Hermitian matrix is diagonal in an orthonormal basis of eigenvectors, the columns of `V`. -/
theorem exists_eq_conj_diagonal_eigenvalues {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ V : Matrix m m ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ A = V * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ :=
  ⟨hA.eigenvectorUnitary, (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1,
    (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2, hA.spectral_theorem⟩

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
theorem traceNorm_eq_sum_abs_eigenvalues {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  obtain ⟨V, hV, -, hAV⟩ := exists_eq_conj_diagonal_eigenvalues hA
  have hsq : Aᴴ * A = V * diagonal (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    rw [hA.eq]
    conv_lhs => rw [hAV]
    rw [show ∀ D : Matrix m m ℂ, V * D * Vᴴ * (V * D * Vᴴ) = V * (D * (Vᴴ * V) * D) * Vᴴ from
      fun D => by simp only [Matrix.mul_assoc], hV, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [sq, Complex.ofReal_mul]
  have hroots := (isHermitian_conjTranspose_mul_self A).roots_charpoly_eq_eigenvalues
  have hchar : (Aᴴ * A).charpoly = (diagonal fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)).charpoly := by
    rw [hsq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hprod : (∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i ^ 2 : ℝ) : ℂ))).roots =
      Finset.univ.val.map fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    have h := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ))
    rwa [Multiset.map_map] at h
  rw [hchar, charpoly_diagonal, hprod] at hroots
  have h := congrArg (fun s => (s.map fun z : ℂ => √z.re).sum) hroots
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
    Real.sqrt_sq_eq_abs] at h
  exact h.symm

/-- Some effect attains half the trace norm. -/
theorem exists_effect_eq_traceNorm {A : Matrix m m ℂ} (hA : A.IsHermitian) (h0 : A.trace = 0) :
    ∃ E : Matrix m m ℂ, E.PosSemidef ∧ (1 - E).PosSemidef ∧ (E * A).trace.re = traceNorm A / 2 := by
  obtain ⟨V, hV, hV', hAV⟩ := exists_eq_conj_diagonal_eigenvalues hA
  have hpsd (d : m → ℝ) (hd : ∀ i, 0 ≤ d i) : (V * diagonal (fun i => (d i : ℂ)) * Vᴴ).PosSemidef :=
    (PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hd i)).mul_mul_conjTranspose_same V
  have htr (D : Matrix m m ℂ) : (V * D * Vᴴ).trace = D.trace := by
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  have htrA (D : Matrix m m ℂ) :
      (V * D * Vᴴ * A).trace = (D * diagonal fun i => (hA.eigenvalues i : ℂ)).trace := by
    conv_lhs => rw [hAV]
    rw [show ∀ D' : Matrix m m ℂ, V * D * Vᴴ * (V * D' * Vᴴ) = V * (D * (Vᴴ * V) * D') * Vᴴ from
      fun D' => by simp only [Matrix.mul_assoc], hV, Matrix.mul_one, htr]
  have hsum : ∑ i, hA.eigenvalues i = 0 := by
    have h := congrArg Complex.re h0
    rw [hAV, htr] at h
    simpa [Matrix.trace] using h
  refine ⟨V * diagonal (fun i => ((if 0 ≤ hA.eigenvalues i then 1 else 0 : ℝ) : ℂ)) * Vᴴ,
    hpsd _ fun i => by split_ifs <;> norm_num, ?_, ?_⟩
  · convert hpsd (fun i => 1 - if 0 ≤ hA.eigenvalues i then 1 else 0) fun i => by split_ifs <;> norm_num using 1
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV']
  · rw [htrA, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum, traceNorm_eq_sum_abs_eigenvalues hA,
      show ∑ i, |hA.eigenvalues i| = ∑ i, (|hA.eigenvalues i| + hA.eigenvalues i) by
        rw [Finset.sum_add_distrib, hsum, add_zero], Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring

/-- No measurement does better than the trace norm. -/
theorem sum_abs_trace_le_traceNorm {A : Matrix m m ℂ} (hA : A.IsHermitian) {Ω : Type} [Fintype Ω]
    {M : Ω → Matrix m m ℂ} (hM : ∀ o, (M o).PosSemidef) (hM1 : ∑ o, M o = 1) :
    ∑ o, |(M o * A).trace.re| ≤ traceNorm A := by
  obtain ⟨V, hV, -, hAV⟩ := exists_eq_conj_diagonal_eigenvalues hA
  -- `N o i` is the probability of the outcome `o` in the `i`-th eigenvector.
  set N : Ω → m → ℝ := fun o i => ((Vᴴ * M o * V) i i).re with hN
  have hN0 (o : Ω) (i : m) : 0 ≤ N o i :=
    (Complex.nonneg_iff.mp ((hM o).conjTranspose_mul_mul_same V).diag_nonneg).1
  have hN1 (i : m) : ∑ o, N o i = 1 := by
    simp only [hN]
    rw [← Complex.re_sum, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, hM1, Matrix.mul_one, hV,
      Matrix.one_apply_eq, Complex.one_re]
  have htr (o : Ω) : (M o * A).trace.re = ∑ i, N o i * hA.eigenvalues i := by
    conv_lhs => rw [hAV]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, mul_diagonal, Complex.re_mul_ofReal]
  calc ∑ o, |(M o * A).trace.re|
      ≤ ∑ o, ∑ i, N o i * |hA.eigenvalues i| := Finset.sum_le_sum fun o _ => by
        rw [htr]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hN0 o i)]
    _ = traceNorm A := by
        rw [Finset.sum_comm, traceNorm_eq_sum_abs_eigenvalues hA]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hN1, one_mul]

end ApproxDesign
