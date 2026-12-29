import Designs.ApproxDesign.MomentOrder
import Designs.Model.Compose
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Operational.Strong
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.TwoCopies.VoterReduction.MixedCov
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Results.Weak.AdditiveFromRelative
import RqcLean.Haar.MatrixIntegral
import RqcLean.Matrix.Functions.FourthRoot
import RqcLean.Probability.Convolution

/-!
# Additive error and relative error at twice the depth

Proofs of `AdditiveOfRelativeRoundTrip`, `AdditiveOfRelativeCircuit` and `AdditiveOfRelativeDepth`
(`Results/Weak/AdditiveFromRelative.lean`). The additive error is the diamond norm between the `t`-copy channels, which
covers parallel queries to `U`; `IsWeakDesign` also allows adaptive experiments and does not follow.

**General ensembles.** Let `Δ = Φ_ν - Φ_Haar` and let `Φ_rt` be the channel of the round trip. By invariance of the Haar
measure, `tr(Δ(Y)²) = tr(Y Φ_rt(Y)) - tr(Y Φ_Haar(Y))` (`trace_moment_sub_sq`), and for `Y ≥ 0` relative error `ε²` of
the round trip bounds this by `ε² tr(Y Φ_Haar(Y))`. For a state `X`, the matrix `σ = Φ_Haar(X)` commutes with all
`U^{⊗t} ⊗ 1`, and so does its fourth root `P`. Hence `Δ(X) = P Δ(Y) P` for `Y = P⁻¹ X P⁻¹`. Cauchy–Schwarz gives
`‖Δ(X)‖₁² ≤ tr(σ) tr(Δ(Y)²) ≤ ε² tr(Y Φ_Haar(Y)) = ε²`. In the proof `σ` is replaced by `σ + η` with `η → 0`, to make it
invertible.

**Circuits.** The law of a circuit is the convolution of the laws of its gates, and Haar gates are invariant under
inversion. So the round trip of a circuit is the circuit followed by independent gates on the same pairs in reverse
order (`roundTrip_circuitLaw`), and `T` random gates there and back are `2T` random gates (`roundTrip_randomEdgeLaw`).
More gates do not increase the relative error (`IsRelativeDesign.mconv_left`).

An earlier special form of the first argument is `weakErrLe_of_hsN` (`Misc/Designs/Sharpenings/Merge/Parallel.lean`): there
the ensemble is a fixed circuit, the hypothesis is a bound on the Hilbert–Schmidt norm of the output, and the conclusion is
`WeakErrLe`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar)

/-! ## The channel of `t` copies -/

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- `U^{⊗t} ⊗ 1`. -/
def copies (t : ℕ) (R : Type) [DecidableEq R] (U : UG ι) : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ :=
  tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)

theorem copies_mul (U V : UG ι) : copies t R (U * V) = copies t R U * copies t R V := by
  have h : tensorPow t ((U * V : UG ι) : Matrix ι ι ℂ) =
      tensorPow t (U : Matrix ι ι ℂ) * tensorPow t (V : Matrix ι ι ℂ) :=
    (piTensor_mul (fun _ : Fin t => (U : Matrix ι ι ℂ)) fun _ => (V : Matrix ι ι ℂ)).symm
  rw [copies, h, copies, copies, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype R] in
theorem copies_one : copies t R (1 : UG ι) = 1 := by
  have h : tensorPow t ((1 : UG ι) : Matrix ι ι ℂ) = 1 := piTensor_one
  rw [copies, h, one_kronecker_one]

omit [Fintype R] in
theorem copies_inv (U : UG ι) : copies t R U⁻¹ = (copies t R U)ᴴ := by
  have h : tensorPow t ((U⁻¹ : UG ι) : Matrix ι ι ℂ) = (tensorPow t (U : Matrix ι ι ℂ))ᴴ := by
    ext a b
    exact (star_prod Finset.univ fun k => (U : Matrix ι ι ℂ) (b k) (a k)).symm
  rw [copies, h, copies, conjTranspose_kronecker, conjTranspose_one]

theorem conjTranspose_copies_mul (U : UG ι) : (copies t R U)ᴴ * copies t R U = 1 := by
  rw [← copies_inv, ← copies_mul, inv_mul_cancel, copies_one]

/-- The output of the `t` copies for the black box `U`. -/
def copyOut (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (U : UG ι) :
    Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ :=
  copies t R U * X * (copies t R U)ᴴ

theorem continuous_copyOut (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) : Continuous (copyOut X) :=
  continuous_copies X

theorem copyOut_mul (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (U V : UG ι) :
    copyOut X (V * U) = copies t R V * copyOut X U * (copies t R V)ᴴ := by
  simp only [copyOut, copies_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- The trace against the averaged output is the average of the traces. -/
theorem trace_mul_moment (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    (M X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    (M * moment ν t X).trace = ∫ U, (M * copyOut X U).trace ∂ν := by
  have hF := continuous_copies X
  exact (congrArg trace (Rqc.mul_integral_entrywise M hF)).trans
    (Rqc.trace_integral_entrywise (continuous_const.matrix_mul hF))

/-- Copies of a unitary preserve the trace. -/
theorem trace_copyOut (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (U : UG ι) :
    (copyOut X U).trace = X.trace := by
  rw [copyOut, Matrix.trace_mul_cycle, conjTranspose_copies_mul, Matrix.one_mul]

/-- The averaged output has the trace of the input. -/
theorem trace_moment (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) : (moment ν t X).trace = X.trace := by
  simpa [trace_copyOut] using trace_mul_moment ν 1 X

theorem continuous_trace_mul_copyOut (M X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    Continuous fun U : UG ι => (M * copyOut X U).trace :=
  (continuous_const.matrix_mul (continuous_copyOut X)).matrix_trace

/-- A matrix that commutes with all `U^{⊗t} ⊗ 1` can be taken out of the channel. -/
theorem moment_conj (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    {P : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ} (hP : Pᴴ = P)
    (hc : ∀ U : UG ι, copies t R U * P = P * copies t R U)
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) : moment ν t (P * X * P) = P * moment ν t X * P := by
  refine ext_iff_trace_mul_left.mpr fun M => ?_
  have hc' (U : UG ι) : P * (copies t R U)ᴴ = (copies t R U)ᴴ * P := by
    simpa [conjTranspose_mul, hP] using congrArg conjTranspose (hc U)
  have h1 : (M * (P * moment ν t X * P)).trace = (P * M * P * moment ν t X).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_moment, trace_mul_moment]
  refine integral_congr_ae (.of_forall fun U => ?_)
  have h2 : copyOut (P * X * P) U = P * copyOut X U * P := by
    calc copies t R U * (P * X * P) * (copies t R U)ᴴ
        = (copies t R U * P) * X * (P * (copies t R U)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = P * (copies t R U * X * (copies t R U)ᴴ) * P := by rw [hc, hc']; simp only [Matrix.mul_assoc]
  simp only [h2]
  rw [← Matrix.mul_assoc M, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The Haar average commutes with all `U^{⊗t} ⊗ 1`. -/
theorem copies_mul_moment_haar (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (V : UG ι) :
    copies t R V * moment (haar ι) t X = moment (haar ι) t X * copies t R V := by
  have h : copies t R V * moment (haar ι) t X * (copies t R V)ᴴ = moment (haar ι) t X := by
    refine ext_iff_trace_mul_left.mpr fun M => ?_
    have h1 : (M * (copies t R V * moment (haar ι) t X * (copies t R V)ᴴ)).trace =
        ((copies t R V)ᴴ * M * copies t R V * moment (haar ι) t X).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_moment, trace_mul_moment]
    refine Eq.trans ?_ (integral_mul_left_eq_self (fun U : UG ι => (M * copyOut X U).trace) V)
    refine integral_congr_ae (.of_forall fun U => ?_)
    change ((copies t R V)ᴴ * M * copies t R V * copyOut X U).trace = (M * copyOut X (V * U)).trace
    rw [copyOut_mul, ← Matrix.mul_assoc M, trace_mul_comm (M * _)]
    simp only [Matrix.mul_assoc]
  calc copies t R V * moment (haar ι) t X
      = copies t R V * moment (haar ι) t X * ((copies t R V)ᴴ * copies t R V) := by
        rw [conjTranspose_copies_mul, Matrix.mul_one]
    _ = copies t R V * moment (haar ι) t X * (copies t R V)ᴴ * copies t R V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

theorem moment_posSemidef (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    {X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ} (hX : X.PosSemidef) : (moment ν t X).PosSemidef := by
  have hH := moment_isHermitian ν hX.1
  have h := (posSemidef_sub_smul_iff hH hH 1 0).2 fun z => by
    rw [moment_form, zero_mul, one_mul]
    exact integral_nonneg fun U =>
      (Complex.nonneg_iff.mp ((hX.mul_mul_conjTranspose_same _).dotProduct_mulVec_nonneg z)).1
  simpa using h

/-! ## The Hilbert–Schmidt norm and the round trip -/

/-- `tr(Φ_ν(X) Φ_ν'(X))` is an average over `V⁻¹ U` with `V` from `ν` and `U` from `ν'`. -/
theorem trace_moment_mul_moment (ν ν' : Measure (UG ι)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    (moment ν t X * moment ν' t X).trace = ∫ V, ∫ U, (X * copyOut X (V⁻¹ * U)).trace ∂ν' ∂ν := by
  rw [trace_mul_comm, trace_mul_moment]
  refine integral_congr_ae (.of_forall fun V => ?_)
  have h1 : (moment ν' t X * copyOut X V).trace = (copyOut X V * moment ν' t X).trace := trace_mul_comm _ _
  simp only [h1]
  rw [trace_mul_moment]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [copyOut_mul, copies_inv, conjTranspose_conjTranspose]
  rw [copyOut, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

instance instIsProbabilityMeasureRoundTrip (ν : Measure (UG ι)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (roundTrip ν) :=
  inferInstanceAs (IsProbabilityMeasure ((ν.prod ν).map fun p => p.1⁻¹ * p.2))

theorem trace_moment_sq (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    (moment ν t X * moment ν t X).trace = (X * moment (roundTrip ν) t X).trace := by
  have hm : Measurable fun p : UG ι × UG ι => p.1⁻¹ * p.2 := measurable_fst.inv.mul measurable_snd
  have hc := continuous_trace_mul_copyOut X X
  rw [trace_moment_mul_moment, trace_mul_moment, roundTrip,
    integral_map hm.aemeasurable hc.aestronglyMeasurable, integral_prod]
  exact (hc.comp (continuous_fst.inv.mul continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem trace_moment_mul_haar (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    (moment ν t X * moment (haar ι) t X).trace = (X * moment (haar ι) t X).trace := by
  rw [trace_moment_mul_moment, trace_mul_moment]
  simp [integral_mul_left_eq_self fun U : UG ι => (X * copyOut X U).trace]

/-- `tr((Φ_ν(X) - Φ_Haar(X))²) = tr(X Φ_rt(X)) - tr(X Φ_Haar(X))`, where `Φ_rt` is the channel of the round trip. -/
theorem trace_moment_sub_sq (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    ((moment ν t X - moment (haar ι) t X) * (moment ν t X - moment (haar ι) t X)).trace =
      (X * moment (roundTrip ν) t X).trace - (X * moment (haar ι) t X).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  rw [trace_mul_comm (moment (haar ι) t X) (moment ν t X), trace_moment_sq, trace_moment_mul_haar,
    trace_moment_mul_haar]
  ring

/-! ## The trace norm -/

/-- A Hermitian matrix is diagonal in an orthonormal basis of eigenvectors, the columns of `V`. -/
theorem exists_eq_conj_diagonal_eigenvalues {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ V : Matrix m m ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ A = V * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ :=
  ⟨hA.eigenvectorUnitary, (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1,
    (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2, hA.spectral_theorem⟩

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
theorem traceNorm_eq_sum_abs_eigenvalues {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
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

/-- Some Hermitian unitary attains the trace norm of a Hermitian matrix. -/
theorem exists_sign_eq_traceNorm {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ S : Matrix m m ℂ, Sᴴ = S ∧ S * S = 1 ∧ (S * A).trace.re = traceNorm A := by
  obtain ⟨V, hV, hV', hAV⟩ := exists_eq_conj_diagonal_eigenvalues hA
  set s : m → ℝ := fun i => if 0 ≤ hA.eigenvalues i then 1 else -1 with hs
  have hmul (D D' : Matrix m m ℂ) : V * D * Vᴴ * (V * D' * Vᴴ) = V * (D * D') * Vᴴ := by
    rw [show V * D * Vᴴ * (V * D' * Vᴴ) = V * (D * (Vᴴ * V) * D') * Vᴴ by simp only [Matrix.mul_assoc], hV,
      Matrix.mul_one]
  refine ⟨V * diagonal (fun i => (s i : ℂ)) * Vᴴ, ?_, ?_, ?_⟩
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    ext i
    simp
  · rw [hmul, diagonal_mul_diagonal]
    have h1 : ∀ i, (s i : ℂ) * (s i : ℂ) = 1 := fun i => by simp only [hs]; split_ifs <;> simp
    simp only [h1, diagonal_one, Matrix.mul_one, hV']
  · conv_lhs => rw [hAV]
    rw [hmul, Matrix.trace_mul_cycle, hV, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum,
      traceNorm_eq_sum_abs_eigenvalues hA]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [hs]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul]

/-- The trace norm of `P B P` is at most `(tr P⁴)^{1/2}` times the Hilbert–Schmidt norm of `B`. -/
theorem traceNorm_mul_mul_sq_le {m : Type} [Fintype m] [DecidableEq m] {P B : Matrix m m ℂ} (hP : Pᴴ = P)
    (hB : Bᴴ = B) : traceNorm (P * B * P) ^ 2 ≤ (P * P * (P * P)).trace.re * (B * B).trace.re := by
  have hA : (P * B * P).IsHermitian := by
    simp only [Matrix.IsHermitian, conjTranspose_mul, hP, hB, Matrix.mul_assoc]
  obtain ⟨S, hS, hSS, htr⟩ := exists_sign_eq_traceNorm hA
  have h1 : (S * (P * B * P)).trace = (P * S * P * B).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 := Rqc.re_trace_mul_sq_le (P * S * P) B
  have h3 := Rqc.re_trace_mul_sq_le (S * (P * P)) (S * (P * P))
  have e1 : (P * S * P * (P * S * P)ᴴ).trace = (S * (P * P) * (S * (P * P))).trace := by
    simp only [conjTranspose_mul, hP, hS, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : (S * (P * P) * (S * (P * P))ᴴ).trace = (P * P * (P * P)).trace := by
    simp only [conjTranspose_mul, hP, hS]
    rw [trace_mul_comm, show P * P * S * (S * (P * P)) = P * P * (S * S) * (P * P) by simp only [Matrix.mul_assoc], hSS,
      Matrix.mul_one]
  have e3 : (S * (P * P))ᴴ * (S * (P * P)) = P * P * (P * P) := by
    simp only [conjTranspose_mul, hP, hS]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hSS, Matrix.one_mul]
  have h4 : 0 ≤ (P * P * (P * P)).trace.re := by
    have := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P * P)).trace_nonneg).1
    rwa [conjTranspose_mul, hP] at this
  have h5 : 0 ≤ (B * B).trace.re := by
    have := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self B).trace_nonneg).1
    rwa [hB] at this
  rw [e2, e3, ← sq (P * P * (P * P)).trace.re] at h3
  have h6 := abs_le_of_sq_le_sq h3 h4
  rw [← htr, h1]
  rw [e1, hB] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h6) h5)

/-! ## The bound for general ensembles -/

/-- The bound on `Δ(X)` with `σ = Φ_Haar(X) + η` in place of `Φ_Haar(X)`. -/
theorem traceNorm_moment_sub_sq_le (ν : Measure (UG ι)) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (h : MomentOrder (roundTrip ν) t (1 - δ) (1 + δ)) {X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ}
    (hX : X.PosSemidef) (hX1 : X.trace = 1) {η : ℝ} (hη : 0 < η) :
    traceNorm (moment ν t X - moment (haar ι) t X) ^ 2 ≤ (1 + η * Fintype.card ((Fin t → ι) × R)) * δ := by
  have hσ : (moment (haar ι) t X + (η : ℂ) • (1 : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ)).PosDef :=
    (PosDef.one.smul (Complex.zero_lt_real.mpr hη)).posSemidef_add (moment_posSemidef (haar ι) hX)
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hP4, hcomm⟩ := Rqc.exists_fourth_root hσ
  have hTP (U : UG ι) : copies t R U * P = P * copies t R U := hcomm _ (by
    rw [Matrix.mul_add, Matrix.add_mul, copies_mul_moment_haar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul])
  have hTQ (U : UG ι) : copies t R U * Q = Q * copies t R U := by
    calc copies t R U * Q = (Q * P) * copies t R U * Q := by rw [hQP, Matrix.one_mul]
      _ = Q * (copies t R U * P) * Q := by rw [hTP]; simp only [Matrix.mul_assoc]
      _ = Q * copies t R U * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPQ, Matrix.mul_one]
  set Y := Q * X * Q with hYdef
  have hY : Y.PosSemidef := by simpa only [hQ] using hX.mul_mul_conjTranspose_same Q
  have hXY : X = P * Y * P := by
    calc X = (P * Q) * X * (Q * P) := by rw [hPQ, hQP, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [hYdef, Matrix.mul_assoc]
  set B := moment ν t Y - moment (haar ι) t Y with hBdef
  have hB : Bᴴ = B := (moment_isHermitian ν hY.1).sub (moment_isHermitian (haar ι) hY.1)
  have hΔ : moment ν t X - moment (haar ι) t X = P * B * P := by
    conv_lhs => rw [hXY]
    rw [moment_conj ν hP hTP, moment_conj (haar ι) hP hTP, hBdef, Matrix.mul_sub, Matrix.sub_mul]
  -- `tr σ = 1 + η D`
  have hσ1 : (P * P * (P * P)).trace.re = 1 + η * Fintype.card ((Fin t → ι) × R) := by
    have h1 : (moment (haar ι) t X).trace = 1 := (trace_moment (haar ι) X).trans hX1
    rw [hP4, trace_add, h1, trace_smul, trace_one, smul_eq_mul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.natCast_re]
  -- `tr(Y Φ_Haar(Y)) ≤ 1`
  have hYH : (Y * moment (haar ι) t Y).trace.re ≤ 1 := by
    have h1 : moment (haar ι) t Y = P * P - (η : ℂ) • (Q * Q) := by
      have h2 : moment (haar ι) t X = P * P * (P * P) - (η : ℂ) • 1 := by rw [hP4, add_sub_cancel_right]
      rw [hYdef, moment_conj (haar ι) hQ hTQ, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, show Q * (P * P * (P * P)) * Q = (Q * P) * (P * P) * (P * Q) by simp only [Matrix.mul_assoc],
        hQP, hPQ, Matrix.one_mul, Matrix.mul_one]
    have h3 : (Y * (P * P)).trace = 1 := by
      rw [hYdef, show Q * X * Q * (P * P) = Q * X * (Q * P) * P by simp only [Matrix.mul_assoc], hQP, Matrix.mul_one,
        Matrix.trace_mul_cycle, hPQ, Matrix.one_mul, hX1]
    have h4 : 0 ≤ (Y * (Q * Q)).trace.re := by
      have := posSemidef_conjTranspose_mul_self Q
      rw [hQ] at this
      exact StrongDesign.re_trace_mul_nonneg hY this
    rw [h1, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, h3, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.one_re]
    linarith [mul_nonneg hη.le h4]
  -- `tr(Δ(Y)²) ≤ δ`
  have hB2 : (B * B).trace.re ≤ δ := by
    have h1 := StrongDesign.re_trace_mul_nonneg hY (h R Y hY).2
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul] at h1
    rw [hBdef, trace_moment_sub_sq, Complex.sub_re]
    linarith [mul_le_mul_of_nonneg_left hYH hδ]
  have h1 := traceNorm_mul_mul_sq_le hP hB
  rw [hσ1] at h1
  rw [hΔ]
  exact h1.trans (mul_le_mul_of_nonneg_left hB2 (by positivity))

end General

/-- **Relative error `ε²` of the round trip gives additive error `ε`** for queries to `U`. -/
theorem additiveOfRelativeRoundTrip : AdditiveOfRelativeRoundTrip := by
  intro ι _ _ _ ν _ t ε hε h R _ _ X hX hX1
  have h' := (relativeIffMomentOrder ι (roundTrip ν) t (ε ^ 2)).1 h
  change traceNorm (moment ν t X - moment (haar ι) t X) ≤ ε
  have hmain := fun η (hη : 0 < η) => traceNorm_moment_sub_sq_le ν (sq_nonneg ε) h' hX hX1 (η := η) hη
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((Fintype.card ((Fin t → ι) × R) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hD] at hmain
  have hD0 : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq (le_of_forall_pos_le_add fun c hc => ?_) hε)
  have hK : 0 < D * ε ^ 2 + 1 := by positivity
  refine (hmain _ (div_pos hc hK)).trans ?_
  have h2 : c / (D * ε ^ 2 + 1) * (D * ε ^ 2) ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    linarith
  calc (1 + c / (D * ε ^ 2 + 1) * D) * ε ^ 2 = ε ^ 2 + c / (D * ε ^ 2 + 1) * (D * ε ^ 2) := by ring
    _ ≤ ε ^ 2 + c := by linarith

/-! ## More gates do not increase the relative error -/

/-- Multiplying `U` by an independent unitary, applied afterwards, preserves relative-error designs. -/
theorem IsRelativeDesign.mconv_left {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure (UG ι)} {t : ℕ}
    {ε : ℝ} (h : IsRelativeDesign μ t ε) (κ : Measure (UG ι)) [IsProbabilityMeasure κ] :
    IsRelativeDesign (κ ∗ₘ μ) t ε := by
  have := h.1
  have h' := (relativeIffMomentOrder ι μ t ε).1 h
  refine (relativeIffMomentOrder ι (κ ∗ₘ μ) t ε).2 ?_
  rw [momentOrder_iff] at h' ⊢
  intro R _ _ X hX z
  -- The unitary applied afterwards acts on the vector `z`.
  have hform (V U : UG ι) : copyForm X z ((V * U : UG ι) : Matrix ι ι ℂ) =
      copyForm X ((copies t R V)ᴴ *ᵥ z) (U : Matrix ι ι ℂ) := by
    change star z ⬝ᵥ copyOut X (V * U) *ᵥ z = star ((copies t R V)ᴴ *ᵥ z) ⬝ᵥ copyOut X U *ᵥ ((copies t R V)ᴴ *ᵥ z)
    rw [copyOut_mul, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hcont : Continuous fun U : UG ι => (copyForm X z (U : Matrix ι ι ℂ)).re :=
    Complex.continuous_re.comp
      (continuous_const.dotProduct ((continuous_copies X).matrix_mulVec continuous_const))
  have hint : Integrable (fun p : UG ι × UG ι => (copyForm X z ((p.1 * p.2 : UG ι) : Matrix ι ι ℂ)).re) (κ.prod μ) :=
    (hcont.comp continuous_mul).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconv : ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂(κ ∗ₘ μ) =
      ∫ V, ∫ U, (copyForm X z ((V * U : UG ι) : Matrix ι ι ℂ)).re ∂μ ∂κ := by
    rw [Measure.mconv, integral_map measurable_mul.aemeasurable hcont.aestronglyMeasurable, integral_prod _ hint]
  have hH (V : UG ι) : ∫ U : UG ι, (copyForm X ((copies t R V)ᴴ *ᵥ z) (U : Matrix ι ι ℂ)).re ∂haar ι =
      ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂haar ι := by
    simp only [← hform]
    exact integral_mul_left_eq_self (fun U : UG ι => (copyForm X z (U : Matrix ι ι ℂ)).re) V
  have hi : Integrable (fun V => ∫ U, (copyForm X z ((V * U : UG ι) : Matrix ι ι ℂ)).re ∂μ) κ := hint.integral_prod_left
  have hb (V : UG ι) := h' R X hX ((copies t R V)ᴴ *ᵥ z)
  simp only [hH] at hb
  simp only [← hform] at hb
  have hc (c : ℝ) : ∫ _V : UG ι, c ∂κ = c := by simp
  rw [hconv]
  constructor
  · refine (hc _).symm.le.trans ?_
    exact integral_mono (integrable_const _) hi fun V => (hb V).1
  · refine le_trans ?_ (hc _).le
    exact integral_mono hi (integrable_const _) fun V => (hb V).2

/-! ## The law of a circuit as a convolution -/

section Circuits

open StrongDesign (Reg Edge rev circuit_snoc circuit_cons embedGate conjTranspose_embedGate
  gateMeasure schedWeight schedWeight_rev schedWeight_nonneg revEquiv instIsInvInvariantHaar)

variable {n q : ℕ}

/-- A gate on the edge `e`, as an element of the unitary group of the register. -/
def gateUnitary (e : Edge n) (u : UG (Fin q × Fin q)) : UG (Reg n q) :=
  ⟨embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), StrongDesign.Mixed.embedGate_mem_unitary u.2⟩

theorem measurable_gateUnitary (e : Edge n) : Measurable (gateUnitary (q := q) e) :=
  ((StrongDesign.continuous_embedGate_ug e).subtype_mk _).measurable

/-- The law of a single Haar-random gate on the edge `e`. -/
def gateLaw (q : ℕ) (e : Edge n) : Measure (UG (Reg n q)) := (haar (Fin q × Fin q)).map (gateUnitary e)

instance instIsProbabilityMeasureGateLaw (e : Edge n) : IsProbabilityMeasure (gateLaw q e) :=
  inferInstanceAs (IsProbabilityMeasure ((haar (Fin q × Fin q)).map (gateUnitary e)))

/-- The law of a gate is invariant under inversion. -/
theorem map_inv_gateLaw (e : Edge n) : (gateLaw q e).map (·⁻¹) = gateLaw q e := by
  have h : (fun U : UG (Reg n q) => U⁻¹) ∘ gateUnitary e = gateUnitary e ∘ fun u => u⁻¹ :=
    funext fun u => Subtype.ext (conjTranspose_embedGate _)
  rw [gateLaw, Measure.map_map measurable_inv (measurable_gateUnitary e), h,
    ← Measure.map_map (measurable_gateUnitary e) measurable_inv]
  exact congrArg _ (Measure.map_inv_eq_self (haar (Fin q × Fin q)))

/-- The empty circuit. -/
theorem circuitLaw_zero (S : Fin 0 → Edge n) : circuitLaw q S = Measure.dirac 1 := by
  have h : circuitUnitary (q := q) S = fun _ => 1 := funext fun g => Subtype.ext (by
    simp [circuitUnitary, StrongDesign.circuit])
  rw [circuitLaw_eq_map, h, Measure.map_const, gateMeasure, measure_univ, one_smul]

/-- The last gate acts last. -/
theorem circuitLaw_succ {L : ℕ} (S : Fin (L + 1) → Edge n) :
    circuitLaw q S = gateLaw q (S (Fin.last L)) ∗ₘ circuitLaw q fun k => S k.castSucc := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) => haar (Fin q × Fin q)) (Fin.last L)).symm
  have h : circuitUnitary (q := q) S ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => UG (Fin q × Fin q)) (Fin.last L)).symm =
      fun p => gateUnitary (S (Fin.last L)) p.1 * circuitUnitary (fun k => S k.castSucc) p.2 := funext fun p => by
    refine Subtype.ext ?_
    have hp : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => UG (Fin q × Fin q)) (Fin.last L)).symm p =
        Fin.snoc p.2 p.1 := Fin.insertNth_last' p.1 p.2
    simp only [Function.comp_apply, hp]
    exact circuit_snoc S p.2 p.1
  rw [circuitLaw_eq_map, circuitLaw_eq_map, gateLaw, ← Rqc.map_prod_mul (measurable_gateUnitary _)
    (continuous_circuitUnitary _).measurable, ← h, gateMeasure, ← hmp.map_eq,
    Measure.map_map (continuous_circuitUnitary S).measurable (MeasurableEquiv.measurable _)]
  rfl

/-- The first gate acts first. -/
theorem circuitLaw_succ' {L : ℕ} (S : Fin (L + 1) → Edge n) :
    circuitLaw q S = (circuitLaw q fun k => S k.succ) ∗ₘ gateLaw q (S 0) := by
  induction L with
  | zero =>
    rw [circuitLaw_succ, circuitLaw_zero, circuitLaw_zero, Measure.mconv_dirac_one, Measure.dirac_one_mconv]
    rfl
  | succ L ih =>
    rw [circuitLaw_succ, ih, circuitLaw_succ fun k => S k.succ, Measure.mconv_assoc]
    rfl

/-- The law of two circuits one after the other. -/
theorem circuitLaw_append {L L' : ℕ} (S : Fin L → Edge n) (S' : Fin L' → Edge n) :
    circuitLaw q (Fin.append S S') = circuitLaw q S' ∗ₘ circuitLaw q S := by
  induction L' with
  | zero =>
    have h : Fin.append S S' = S := funext fun k => Fin.append_left S S' k
    rw [circuitLaw_zero, Measure.dirac_one_mconv]
    exact congrArg (circuitLaw (L := L) q) h
  | succ L' ih =>
    have h1 : Fin.append (m := L) (n := L' + 1) S S' (Fin.last (L + L')) = S' (Fin.last L') :=
      Fin.append_right S S' (Fin.last L')
    have h2 : (fun k : Fin (L + L') => Fin.append (m := L) (n := L' + 1) S S' k.castSucc) =
        Fin.append (m := L) (n := L') S fun k => S' k.castSucc := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · exact (Fin.append_left S S' i).trans (Fin.append_left S _ i).symm
      · exact (Fin.append_right S S' i.castSucc).trans (Fin.append_right S (fun k => S' k.castSucc) i).symm
    have h3 := circuitLaw_succ (q := q) (L := L + L') (Fin.append (m := L) (n := L' + 1) S S')
    rw [h1, h2, ih] at h3
    rw [circuitLaw_succ S', Measure.mconv_assoc]
    exact h3

/-- The inverse of a circuit has the law of the reversed circuit. -/
theorem map_inv_circuitLaw {L : ℕ} (S : Fin L → Edge n) : (circuitLaw q S).map (·⁻¹) = circuitLaw q (rev S) := by
  induction L with
  | zero => rw [circuitLaw_zero, circuitLaw_zero, Measure.map_dirac' measurable_inv, inv_one]
  | succ L ih =>
    rw [circuitLaw_succ, Rqc.map_inv_mconv, map_inv_gateLaw, ih, circuitLaw_succ' (rev S)]
    congr 2
    funext k
    simp [rev, Fin.rev_succ]

/-- The round trip is a convolution. -/
theorem roundTrip_eq_mconv {ι : Type} [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) [SFinite ν] :
    roundTrip ν = ν.map (·⁻¹) ∗ₘ ν := by
  have h := Measure.map_prod_map ν ν (measurable_inv (G := UG ι)) measurable_id
  rw [Measure.map_id] at h
  rw [Measure.mconv, h, Measure.map_map measurable_mul (measurable_inv.prodMap measurable_id)]
  rfl

/-- The round trip of a circuit is the circuit followed by independent gates on the same pairs in reverse order. -/
theorem roundTrip_circuitLaw {L : ℕ} (S : Fin L → Edge n) :
    roundTrip (circuitLaw q S) = circuitLaw q (Fin.append S (rev S)) := by
  rw [roundTrip_eq_mconv, map_inv_circuitLaw, circuitLaw_append]

/-! ## Gates on random pairs of sites -/

theorem schedWeight_append (w : Edge n → ℝ) {T T' : ℕ} (S : Fin T → Edge n) (S' : Fin T' → Edge n) :
    schedWeight w (Fin.append S S') = schedWeight w S * schedWeight w S' := by
  simp [schedWeight, Fin.prod_univ_add]

/-- `T + T'` random gates are `T` random gates followed by `T'` independent ones. -/
theorem randomEdgeLaw_add {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T T' : ℕ) :
    randomEdgeLaw q w (T + T') = randomEdgeLaw q w T' ∗ₘ randomEdgeLaw q w T := by
  have : SFinite (∑ S : Fin T → Edge n, ENNReal.ofReal (schedWeight w S) • circuitLaw q S) := by
    have := isProbabilityMeasure_randomEdgeLaw (q := q) hw hw1 T
    exact inferInstanceAs (SFinite (randomEdgeLaw q w T))
  rw [randomEdgeLaw, randomEdgeLaw, randomEdgeLaw, Rqc.sum_smul_mconv_sum_smul, Finset.sum_comm,
    ← (Fin.appendEquiv T T').sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
  change ENNReal.ofReal (schedWeight w (Fin.append S S')) • circuitLaw q (Fin.append S S') = _
  rw [schedWeight_append, circuitLaw_append, mul_comm, ENNReal.ofReal_mul (schedWeight_nonneg w hw S')]

/-- The inverse of random gates has the same law. -/
theorem map_inv_randomEdgeLaw (w : Edge n → ℝ) (T : ℕ) :
    (randomEdgeLaw q w T).map (·⁻¹) = randomEdgeLaw q w T := by
  rw [randomEdgeLaw, Rqc.map_sum_smul measurable_inv]
  refine Fintype.sum_equiv (revEquiv T) _ _ fun S => ?_
  change _ = ENNReal.ofReal (schedWeight w (rev S)) • circuitLaw q (rev S)
  rw [map_inv_circuitLaw, schedWeight_rev]

/-- The round trip of `T` random gates is `2T` random gates. -/
theorem roundTrip_randomEdgeLaw {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    roundTrip (randomEdgeLaw q w T) = randomEdgeLaw q w (T + T) := by
  have := isProbabilityMeasure_randomEdgeLaw (q := q) hw hw1 T
  rw [roundTrip_eq_mconv, map_inv_randomEdgeLaw, randomEdgeLaw_add hw hw1]

end Circuits

/-- **The bound for a circuit** with a fixed schedule. -/
theorem additiveOfRelativeCircuit : AdditiveOfRelativeCircuit := by
  intro n q L S t ε hq hε h
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [← roundTrip_circuitLaw] at h
  exact additiveOfRelativeRoundTrip _ (circuitLaw q S) t ε hε h

/-- **Additive error `ε` for queries to `U` takes at most half as many random gates as relative error `ε²`**, rounded
up. -/
theorem additiveOfRelativeDepth : AdditiveOfRelativeDepth := by
  intro n q w T T' t ε hq hw hw1 hε hT h
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hp := fun T => isProbabilityMeasure_randomEdgeLaw (q := q) hw hw1 T
  refine additiveOfRelativeRoundTrip _ (randomEdgeLaw q w T) t ε hε ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hT
  rw [roundTrip_randomEdgeLaw hw hw1, ← two_mul, hk, randomEdgeLaw_add hw hw1]
  exact h.mconv_left _

end ApproxDesign
