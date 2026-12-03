import RqcLean.Entropy.DPI

/-!
# Pinsker's inequality, classical and quantum

Any finite index type. Relative entropy is `Drel` (natural logarithm), states are `stateSet`, the reference
state `σ` is positive definite.

* **Binary Pinsker** `binary_pinsker`: `2 (p − q)² ≤ p log(p/q) + (1 − p) log((1 − p)/(1 − q))` for
  `p ∈ [0, 1]`, `q ∈ (0, 1)` (monotonicity of the difference in `q`). Mathlib has no Pinsker inequality.
* **Measurement channel** `povmMap M X = diagonal (o ↦ tr(M_o X))` of a POVM `M : Ω → Mat`: positive
  (`povmMap_posSemidef`), trace preserving (`povmMap_trace`), and keeps positive definiteness when no effect
  vanishes (`povmMap_posDef`). On Hermitian inputs it is the diagonal of the outcome probabilities
  (`povmMap_eq_diagonal_re`). The logarithm of a real diagonal matrix is the diagonal of the logarithms
  (`mlog_diagonal_ofReal`, via `cfc` and the star-algebra homomorphism `diagonalStarAlgHom`), so
  `Drel_diagonal_ofReal : D(diag p‖diag q) = Σᵢ pᵢ (log pᵢ − log qᵢ)`.
* **Quantum Pinsker, effect form** (data processing for the two-outcome measurement `{M, 1 − M}`, then binary
  Pinsker): for a state `ρ`, a positive definite state `σ` and an effect `0 ≤ M ≤ 1`,
  `two_mul_sq_re_trace_sub_le_Drel : 2 (tr Mρ − tr Mσ)² ≤ D(ρ‖σ)` and
  `abs_re_trace_mul_sub_le_sqrt_Drel : |tr Mρ − tr Mσ| ≤ √(D(ρ‖σ)/2)`.
* **POVM (total variation) form** `tv_povm_le_sqrt_Drel`:
  `½ Σ_o |tr M_o ρ − tr M_o σ| ≤ √(D(ρ‖σ)/2)` (the effect form for `Σ_{o : tr M_o ρ ≥ tr M_o σ} M_o`), and the
  form used to turn an entropy bound into a half-norm bound, `tv_povm_le_of_Drel_le`:
  `D(ρ‖σ) ≤ 2θ²`, `θ ≥ 0` give `½ Σ_o |tr M_o ρ − tr M_o σ| ≤ θ`.
* **Half trace norm** `half_sum_abs_eigenvalues_le_sqrt_Drel`: `½ ‖ρ − σ‖₁ = ½ Σᵢ |λᵢ(ρ − σ)| ≤ √(D(ρ‖σ)/2)`
  (the POVM form for the eigenprojectors of `ρ − σ`, `re_trace_eigProj_mul_self`).
* **Classical Pinsker** `classical_pinsker`: for probability vectors `p`, `q` with `q > 0`,
  `½ Σᵢ |pᵢ − qᵢ| ≤ √(Σᵢ pᵢ (log pᵢ − log qᵢ) / 2)` (the POVM form for diagonal states).
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

/-! ## Binary Pinsker -/

/-- Binary Pinsker for `p ≤ q`: the difference `F(x) = KL(p‖x) − 2 (p − x)²` is monotone on `[p, q]`, since
`F'(x) = (x − p)(1/(x(1 − x)) − 4) ≥ 0`, and `F(p) = 0`. -/
theorem binary_pinsker_of_le {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤
      p * (Real.log p - Real.log q) + (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := by
  have hc1 : ContinuousOn (fun x => p * (Real.log p - Real.log x)) (Set.Icc p q) := by
    rcases hp0.eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul]; exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_const.sub
        (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le h hx.1).ne'))
  have hc2 : ContinuousOn (fun x => (1 - p) * (Real.log (1 - p) - Real.log (1 - x))) (Set.Icc p q) :=
    continuousOn_const.mul (continuousOn_const.sub
      ((continuousOn_const.sub continuousOn_id).log fun x hx => (sub_pos.2 (lt_of_le_of_lt hx.2 hq1)).ne'))
  have hc3 : ContinuousOn (fun x : ℝ => 2 * (p - x) ^ 2) (Set.Icc p q) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)
  have hmono : MonotoneOn (fun x => p * (Real.log p - Real.log x) +
      (1 - p) * (Real.log (1 - p) - Real.log (1 - x)) - 2 * (p - x) ^ 2) (Set.Icc p q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q) ((hc1.add hc2).sub hc3)
      (f' := fun x => (x - p) / (x * (1 - x)) - 4 * (x - p)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_le_of_lt hp0 hx.1
      have hx1 : 0 < 1 - x := sub_pos.2 (lt_trans hx.2 hq1)
      have e1 := ((Real.hasDerivAt_log hx0.ne').const_sub (Real.log p)).const_mul p
      have e2 := ((((hasDerivAt_id x).const_sub 1).log hx1.ne').const_sub (Real.log (1 - p))).const_mul (1 - p)
      have e3 := (((hasDerivAt_id x).const_sub p).pow 2).const_mul 2
      refine ((e1.add e2).sub e3).hasDerivWithinAt.congr_deriv ?_
      simp only [id]
      field_simp
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_le_of_lt hp0 hx.1
      have hx1 : 0 < 1 - x := sub_pos.2 (lt_trans hx.2 hq1)
      have hxx : 0 < x * (1 - x) := mul_pos hx0 hx1
      have hxp : 0 ≤ x - p := sub_nonneg.2 hx.1.le
      have h4 : 4 * (x - p) ≤ (x - p) / (x * (1 - x)) := by
        rw [le_div_iff₀ hxx]
        nlinarith [mul_nonneg hxp (sq_nonneg (2 * x - 1))]
      linarith
  have h := hmono ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  simp only [sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h
  linarith

/-- **Binary Pinsker inequality**: `2 (p − q)² ≤ p log(p/q) + (1 − p) log((1 − p)/(1 − q))` for `0 ≤ p ≤ 1` and
`0 < q < 1` (with `0 log 0 = 0`). -/
theorem binary_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤
      p * (Real.log p - Real.log q) + (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := by
  rcases le_total p q with h | h
  · exact binary_pinsker_of_le hp0 h hq1
  · have h' := binary_pinsker_of_le (p := 1 - p) (q := 1 - q) (by linarith) (by linarith) (by linarith)
    simp only [sub_sub_cancel] at h'
    have e : (1 - p - (1 - q)) ^ 2 = (p - q) ^ 2 := by ring
    rw [e] at h'
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Logarithm of a real diagonal matrix -/

section Diagonal

/-- `diagonal` as a star-algebra homomorphism. -/
def diagonalStarAlgHom : (ι → ℂ) →⋆ₐ[ℂ] Mat :=
  { Matrix.diagonalAlgHom ℂ with
    map_star' := fun v => (diagonal_conjTranspose v).symm }

theorem diagonalStarAlgHom_apply (v : ι → ℂ) : diagonalStarAlgHom v = diagonal v := rfl

/-- The continuous functional calculus of a real diagonal matrix acts entrywise. -/
theorem cfc_diagonal_ofReal (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  have hsa : IsSelfAdjoint (fun i => (d i : ℂ)) := by
    ext i; simp
  have hfin' : (⋃ i, spectrum ℝ (d i : ℂ)).Finite := by
    refine Set.finite_iUnion fun i => ?_
    rw [show (d i : ℂ) = algebraMap ℝ ℂ (d i) from rfl, spectrum.scalar_eq]
    exact Set.finite_singleton _
  have hfin : (spectrum ℝ (fun i => (d i : ℂ))).Finite := by
    rw [Pi.spectrum_eq]; exact hfin'
  let _ : ContinuousFunctionalCalculus ℝ (ι → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have hcont : Continuous (diagonalStarAlgHom (ι := ι)) :=
    continuous_id.matrix_diagonal
  have h1 := StarAlgHomClass.map_cfc (S := ℂ) (diagonalStarAlgHom (ι := ι)) f (fun i => (d i : ℂ))
    (hfin.continuousOn _) hcont hsa (hsa.map _)
  rw [diagonalStarAlgHom_apply, diagonalStarAlgHom_apply] at h1
  rw [← h1, cfc_map_pi (S := ℝ) (A := fun _ : ι => ℂ) f (fun i => (d i : ℂ))
    (hfin'.continuousOn _) hsa (q := fun _ => IsSelfAdjoint)
    (fun i => (congrFun hsa i : IsSelfAdjoint (d i : ℂ)))]
  congr 1
  funext i
  rw [show (d i : ℂ) = algebraMap ℝ ℂ (d i) from rfl, cfc_algebraMap]
  rfl

/-- `log` of a real diagonal matrix (with `log 0 = 0`). -/
theorem mlog_diagonal_ofReal (d : ι → ℝ) :
    mlog (diagonal fun i => (d i : ℂ)) = diagonal fun i => (Real.log (d i) : ℂ) := by
  rw [mlog_eq_log]
  exact cfc_diagonal_ofReal _ _

/-- Relative entropy of real diagonal matrices: `D(diag p‖diag q) = Σᵢ pᵢ (log pᵢ − log qᵢ)`. -/
theorem Drel_diagonal_ofReal (p q : ι → ℝ) :
    Drel (diagonal fun i => (p i : ℂ)) (diagonal fun i => (q i : ℂ)) =
      ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  rw [Drel, mlog_diagonal_ofReal, mlog_diagonal_ofReal, diagonal_sub, diagonal_mul_diagonal,
    trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

end Diagonal

/-! ## Traces of products of Hermitian matrices -/

omit [DecidableEq ι] in
/-- `tr(AB)` is real for Hermitian `A, B`. -/
theorem ofReal_re_trace_mul {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  rw [← Complex.conj_eq_iff_re]
  have h := trace_conjTranspose (A * B)
  rw [conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm] at h
  exact h.symm

/-- `re tr(M X) > 0` for `M ⪰ 0`, `M ≠ 0` and `X ≻ 0`. -/
theorem re_trace_mul_pos_of_posDef {M X : Mat} (hM : M.PosSemidef) (hM0 : M ≠ 0) (hX : X.PosDef) :
    0 < (M * X).trace.re := by
  obtain ⟨r, hr, hXr⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hX
  have h1 := re_trace_mul_nonneg hM hXr
  have h2 : 0 < M.trace.re := by
    have hne : M.trace ≠ 0 := fun h => hM0 (hM.trace_eq_zero_iff.1 h)
    have hlt := lt_of_le_of_ne hM.trace_nonneg (Ne.symm hne)
    simpa using (Complex.lt_def.1 hlt).1
  have e : (M * X).trace.re = (M * (X - r • (1 : Mat))).trace.re + r * M.trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re,
      Complex.real_smul, Complex.re_ofReal_mul]
    ring
  rw [e]
  have := mul_pos hr h2
  linarith

/-! ## The measurement channel of a POVM -/

section Povm

variable {Ω : Type*} [DecidableEq Ω]

/-- The measurement channel `X ↦ diagonal (o ↦ tr(M_o X))` of a family `M : Ω → Mat`. -/
def povmMap (M : Ω → Mat) : Mat →ₗ[ℂ] Matrix Ω Ω ℂ where
  toFun X := diagonal fun o => (M o * X).trace
  map_add' X Y := by
    ext a b
    by_cases h : a = b
    · subst h; simp [Matrix.mul_add, trace_add]
    · simp [diagonal_apply_ne _ h]
  map_smul' c X := by
    ext a b
    by_cases h : a = b
    · subst h; simp [trace_smul]
    · simp [diagonal_apply_ne _ h]

theorem povmMap_apply (M : Ω → Mat) (X : Mat) : povmMap M X = diagonal fun o => (M o * X).trace := rfl

/-- On Hermitian inputs, the measurement channel outputs the diagonal of the (real) outcome weights. -/
theorem povmMap_eq_diagonal_re {M : Ω → Mat} (hM : ∀ o, (M o).IsHermitian) {X : Mat} (hX : X.IsHermitian) :
    povmMap M X = diagonal fun o => (((M o * X).trace.re : ℝ) : ℂ) := by
  rw [povmMap_apply]
  congr 1
  funext o
  exact (ofReal_re_trace_mul (hM o) hX).symm

theorem povmMap_posSemidef {M : Ω → Mat} (hM : ∀ o, (M o).PosSemidef) (X : Mat) (hX : X.PosSemidef) :
    (povmMap M X).PosSemidef := by
  rw [povmMap_eq_diagonal_re (fun o => (hM o).1) hX.1, posSemidef_diagonal_iff]
  intro o
  exact Complex.zero_le_real.2 (re_trace_mul_nonneg (hM o) hX)

theorem povmMap_trace [Fintype Ω] {M : Ω → Mat} (hsum : ∑ o, M o = 1) (X : Mat) : (povmMap M X).trace = X.trace := by
  rw [povmMap_apply, trace_diagonal, ← trace_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]

theorem povmMap_posDef {M : Ω → Mat} (hM : ∀ o, (M o).PosSemidef) (hM0 : ∀ o, M o ≠ 0) (X : Mat)
    (hX : X.PosDef) : (povmMap M X).PosDef := by
  rw [povmMap_eq_diagonal_re (fun o => (hM o).1) hX.1, posDef_diagonal_iff]
  intro o
  exact Complex.zero_lt_real.2 (re_trace_mul_pos_of_posDef (hM o) (hM0 o) hX)

end Povm

/-! ## Quantum Pinsker -/

/-- The two-outcome POVM `{M, 1 − M}` of an effect `M`. -/
def effPovm (M : Mat) : Bool → Mat := fun b => cond b M (1 - M)

/-- **Quantum Pinsker, effect form (squared)**: `2 (tr Mρ − tr Mσ)² ≤ D(ρ‖σ)` for a state `ρ`, a positive definite
state `σ` and an effect `0 ≤ M ≤ 1`. Data processing for the measurement `{M, 1 − M}` and binary Pinsker. -/
theorem two_mul_sq_re_trace_sub_le_Drel {ρ σ M : Mat} (hρ : ρ ∈ stateSet ι) (hσ : σ.PosDef)
    (hσ1 : σ.trace.re = 1) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    2 * ((M * ρ).trace.re - (M * σ).trace.re) ^ 2 ≤ Drel ρ σ := by
  have hD0 : 0 ≤ Drel ρ σ := Drel_nonneg hρ.1 hσ hρ.2 hσ1
  by_cases h0 : M = 0
  · subst h0; simpa using hD0
  by_cases h1 : 1 - M = 0
  · have hM' : M = 1 := (sub_eq_zero.1 h1).symm
    subst hM'
    simpa [hρ.2, hσ1] using hD0
  have hP : ∀ b, (effPovm M b).PosSemidef := by
    intro b; cases b
    · exact hM1
    · exact hM
  have hP0 : ∀ b, effPovm M b ≠ 0 := by
    intro b; cases b
    · exact h1
    · exact h0
  have hPsum : ∑ b, effPovm M b = 1 := by
    rw [Fintype.sum_bool]; simp [effPovm]
  have hdpi := Drel_map_le_of_mem_stateSet (povmMap (effPovm M)) (povmMap_posSemidef hP)
    (povmMap_trace hPsum) (povmMap_posDef hP hP0) hρ hσ
  rw [povmMap_eq_diagonal_re (fun b => (hP b).1) hρ.1.1, povmMap_eq_diagonal_re (fun b => (hP b).1) hσ.1,
    Drel_diagonal_ofReal, Fintype.sum_bool] at hdpi
  simp only [effPovm, Bool.cond_true, Bool.cond_false] at hdpi
  have hp' : ((1 - M) * ρ).trace.re = 1 - (M * ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ.2]
  have hq' : ((1 - M) * σ).trace.re = 1 - (M * σ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hσ1]
  rw [hp', hq'] at hdpi
  have hp0 := re_trace_mul_nonneg hM hρ.1
  have hp1 := re_trace_mul_nonneg hM1 hρ.1
  have hq0 := re_trace_mul_pos_of_posDef hM h0 hσ
  have hq1 := re_trace_mul_pos_of_posDef hM1 h1 hσ
  rw [hp'] at hp1
  rw [hq'] at hq1
  have hb := binary_pinsker hp0 (by linarith) hq0 (by linarith)
  linarith

/-- **Quantum Pinsker, effect form**: `|tr Mρ − tr Mσ| ≤ √(D(ρ‖σ)/2)` for a state `ρ`, a positive definite state
`σ` and an effect `0 ≤ M ≤ 1`. -/
theorem abs_re_trace_mul_sub_le_sqrt_Drel {ρ σ M : Mat} (hρ : ρ ∈ stateSet ι) (hσ : σ.PosDef)
    (hσ1 : σ.trace.re = 1) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * ρ).trace.re - (M * σ).trace.re| ≤ Real.sqrt (Drel ρ σ / 2) := by
  have h := two_mul_sq_re_trace_sub_le_Drel hρ hσ hσ1 hM hM1
  exact Real.abs_le_sqrt (by linarith)

/-- **Quantum Pinsker, POVM form**: the total-variation distance of the outcome distributions of any POVM
`M : Ω → Mat` on a state `ρ` and a positive definite state `σ` is at most `√(D(ρ‖σ)/2)`. -/
theorem tv_povm_le_sqrt_Drel {Ω : Type*} [Fintype Ω] (M : Ω → Mat) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) {ρ σ : Mat} (hρ : ρ ∈ stateSet ι) (hσ : σ.PosDef) (hσ1 : σ.trace.re = 1) :
    (1 / 2) * ∑ o, |(M o * ρ).trace.re - (M o * σ).trace.re| ≤ Real.sqrt (Drel ρ σ / 2) := by
  classical
  set d : Ω → ℝ := fun o => (M o * ρ).trace.re - (M o * σ).trace.re with hd
  set A := Finset.univ.filter fun o => 0 ≤ d o with hA
  set B := Finset.univ.filter fun o => ¬ 0 ≤ d o with hB
  have hAB : ∀ f : Ω → ℝ, ∑ o, f o = ∑ o ∈ A, f o + ∑ o ∈ B, f o := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ d o) f).symm
  have hABM : ∑ o, M o = ∑ o ∈ A, M o + ∑ o ∈ B, M o :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ d o) M).symm
  set E := ∑ o ∈ A, M o with hE
  have hEpsd : E.PosSemidef := posSemidef_sum A fun o _ => hM o
  have hE1 : 1 - E = ∑ o ∈ B, M o := by
    rw [← hsum, hABM, add_sub_cancel_left]
  have hE1psd : (1 - E).PosSemidef := by
    rw [hE1]; exact posSemidef_sum B fun o _ => hM o
  have hsum0 : ∑ o, d o = 0 := by
    simp only [hd, Finset.sum_sub_distrib, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum,
      Matrix.one_mul, hρ.2, hσ1, sub_self]
  have hdA : ∑ o ∈ A, d o = (E * ρ).trace.re - (E * σ).trace.re := by
    simp only [hd, Finset.sum_sub_distrib, hE, Finset.sum_mul, trace_sum, Complex.re_sum]
  have habs : ∑ o, |d o| = 2 * ∑ o ∈ A, d o := by
    have hBd : ∑ o ∈ B, d o = - ∑ o ∈ A, d o := by
      have := hAB d; rw [hsum0] at this; linarith
    rw [hAB, Finset.sum_congr rfl fun o ho => abs_of_nonneg (Finset.mem_filter.1 ho).2,
      Finset.sum_congr rfl fun o ho => abs_of_neg (lt_of_not_ge (Finset.mem_filter.1 ho).2),
      Finset.sum_neg_distrib, hBd]
    ring
  have h := abs_re_trace_mul_sub_le_sqrt_Drel hρ hσ hσ1 hEpsd hE1psd
  rw [habs, hdA]
  linarith [le_abs_self ((E * ρ).trace.re - (E * σ).trace.re)]

/-- **Pinsker in the form used for half-norm targets**: if `D(ρ‖σ) ≤ 2θ²` with `θ ≥ 0`, every POVM distinguishes
`ρ` from the positive definite state `σ` with total-variation distance at most `θ`. -/
theorem tv_povm_le_of_Drel_le {Ω : Type*} [Fintype Ω] (M : Ω → Mat) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) {ρ σ : Mat} (hρ : ρ ∈ stateSet ι) (hσ : σ.PosDef) (hσ1 : σ.trace.re = 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hD : Drel ρ σ ≤ 2 * θ ^ 2) :
    (1 / 2) * ∑ o, |(M o * ρ).trace.re - (M o * σ).trace.re| ≤ θ := by
  refine (tv_povm_le_sqrt_Drel M hM hsum hρ hσ hσ1).trans ?_
  calc Real.sqrt (Drel ρ σ / 2) ≤ Real.sqrt (θ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = θ := Real.sqrt_sq hθ

/-! ## Half trace norm -/

/-- `re tr(uᵢuᵢᴴ H) = λᵢ(H)` for the eigenprojectors of a Hermitian `H`. -/
theorem re_trace_eigProj_mul_self {H : Mat} (hH : H.IsHermitian) (j : ι) :
    (eigProj hH j * H).trace.re = hH.eigenvalues j := by
  have e : (eigProj hH j * H).trace = (eigProj hH j * ((hH.eigenvectorUnitary : Mat) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (hH.eigenvectorUnitary : Mat)ᴴ)).trace :=
    congrArg (fun Y => (eigProj hH j * Y).trace) (spec_eq hH)
  rw [e]
  simp only [eigProj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((hH.eigenvectorUnitary : Mat)ᴴ) (hH.eigenvectorUnitary : Mat), eig_unitary,
    Matrix.one_mul, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, eig_unitary, Matrix.mul_one,
    diagonal_mul_diagonal, trace_diagonal]
  simp [Pi.single_apply]

/-- **Quantum Pinsker, half-trace-norm form**: `½ ‖ρ − σ‖₁ = ½ Σᵢ |λᵢ(ρ − σ)| ≤ √(D(ρ‖σ)/2)` for a state `ρ` and a
positive definite state `σ` (the POVM form for the eigenprojectors of `ρ − σ`). -/
theorem half_sum_abs_eigenvalues_le_sqrt_Drel {ρ σ : Mat} (hρ : ρ ∈ stateSet ι) (hσ : σ.PosDef)
    (hσ1 : σ.trace.re = 1) (h : (ρ - σ).IsHermitian) :
    (1 / 2) * ∑ i, |h.eigenvalues i| ≤ Real.sqrt (Drel ρ σ / 2) := by
  have := tv_povm_le_sqrt_Drel (eigProj h) (posSemidef_eigProj h) (sum_eigProj h) hρ hσ hσ1
  refine le_of_eq_of_le ?_ this
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← re_trace_eigProj_mul_self h i, Matrix.mul_sub, trace_sub, Complex.sub_re]

/-! ## Classical Pinsker -/

/-- **Classical Pinsker inequality**: for probability vectors `p`, `q` on a finite set with `q > 0`,
`½ Σᵢ |pᵢ − qᵢ| ≤ √(KL(p‖q)/2)` with `KL(p‖q) = Σᵢ pᵢ (log pᵢ − log qᵢ)` (natural log, `0 log 0 = 0`). -/
theorem classical_pinsker (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq : ∀ i, 0 < q i)
    (hq1 : ∑ i, q i = 1) :
    (1 / 2) * ∑ i, |p i - q i| ≤ Real.sqrt ((∑ i, p i * (Real.log (p i) - Real.log (q i))) / 2) := by
  set M : ι → Mat := fun i => diagonal (Pi.single i (1 : ℂ)) with hMdef
  have hM : ∀ i, (M i).PosSemidef := by
    intro i
    refine posSemidef_diagonal_iff.2 fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hsum : ∑ i, M i = 1 := by
    have h := diagonal_eq_sum_single (ι := ι) (fun _ => 1)
    simp only [one_smul] at h
    rw [hMdef, ← h, diagonal_one]
  have hρ : (diagonal fun i => (p i : ℂ)) ∈ stateSet ι := by
    refine ⟨posSemidef_diagonal_iff.2 fun i => Complex.zero_le_real.2 (hp i), ?_⟩
    rw [trace_diagonal, Complex.re_sum]
    simpa using hp1
  have hσ : (diagonal fun i => (q i : ℂ)).PosDef :=
    posDef_diagonal_iff.2 fun i => Complex.zero_lt_real.2 (hq i)
  have hσ1 : (diagonal fun i => (q i : ℂ)).trace.re = 1 := by
    rw [trace_diagonal, Complex.re_sum]
    simpa using hq1
  have h := tv_povm_le_sqrt_Drel M hM hsum hρ hσ hσ1
  rw [Drel_diagonal_ofReal] at h
  have e : ∀ (r : ι → ℝ) (i : ι), (M i * diagonal fun j => (r j : ℂ)).trace.re = r i := by
    intro r i
    rw [hMdef, diagonal_mul_diagonal, trace_diagonal]
    simp [Pi.single_apply]
  simpa only [e] using h

end Rqc
