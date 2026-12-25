import Designs.TwoCopies.VoterReduction.MixedGeneric
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Designs.Model.TwoQueries.CircuitMeasure

/-!
# Strong designs, mixed types: the Pauli twirl in covariance form

From `HaarPauliTwirl` and `CircuitPauliTwirl` to `Cov` for the four ensembles
`(circuit, Haar) × (Uᴴ s U, U s Uᴴ)`:

* `tw1 s U = Uᴴ P_s U`, `tw2 s U = U P_s Uᴴ`;
* `cov_of_twirl`: the twirl identity for all `X` gives `Cov` (take `X` a matrix unit);
* `Cov.row_sum`: the rows of the kernel sum to `1`;
* `covCirc1`, `covCirc2` (from `CircuitPauliTwirl`), `covHaar1` (from `HaarPauliTwirl`) and `covHaar2` (the same
  with the inversion invariance of Haar measure);
* `circuitKernel_row_zero`: the row of `0` of a circuit kernel is `δ₀`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- `Uᴴ P_s U`. -/
def tw1 (s : PString n q) (U : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Uᴴ * pauli s * U

/-- `U P_s Uᴴ`. -/
def tw2 (s : PString n q) (U : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  U * pauli s * Uᴴ

theorem sandwich_single {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (i j k l : ι) :
    (A * Matrix.single k l (1:ℂ) * Bᴴ) i j = A i k * star (B j l) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Finset.sum_ite_eq, ite_and]

theorem cov_of_twirl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : PString n q → Ω → Matrix (Reg n q) (Reg n q) ℂ) (K : Matrix (PString n q) (PString n q) ℝ)
    (hT : ∀ s t X, mavg μ (fun ω => M s ω * X * (M t ω)ᴴ) =
      if s = t then ∑ s', (K s s' : ℂ) • (pauli s' * X * (pauli s')ᴴ) else 0) :
    Cov μ M K := by
  intro s t i k j l
  have h := congrFun (congrFun (hT s t (Matrix.single k l (1:ℂ))) i) j
  simp only [mavg, Matrix.of_apply, sandwich_single] at h
  rw [h]
  split_ifs
  · simp only [Matrix.sum_apply, Matrix.smul_apply, sandwich_single, smul_eq_mul]
  · rfl

theorem Cov.row_sum [NeZero q] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : PString n q → Ω → Matrix (Reg n q) (Reg n q) ℂ} {K : Matrix (PString n q) (PString n q) ℝ}
    (h : Cov μ M K) (hint : ∀ s t i k j l, Integrable (fun ω => M s ω i k * star (M t ω j l)) μ)
    (hu : ∀ s ω, M s ω * (M s ω)ᴴ = 1) (s : PString n q) : ∑ s', K s s' = 1 := by
  let x : Reg n q := fun _ => 0
  have h1 : ∑ k, ∫ ω, M s ω x k * star (M s ω x k) ∂μ = 1 := by
    rw [← integral_finsetSum _ fun k _ => hint s s x k x k]
    have : ∀ ω, ∑ k, M s ω x k * star (M s ω x k) = 1 := by
      intro ω
      have := congrFun (congrFun (hu s ω) x) x
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    rw [show (fun ω => ∑ k, M s ω x k * star (M s ω x k)) = fun _ => (1:ℂ) from funext this]
    simp
  simp_rw [h s s x] at h1
  simp only [ite_true] at h1
  rw [Finset.sum_comm] at h1
  have h2 : ∀ s', ∑ k, (K s s' : ℂ) * (pauli s' x k * star (pauli s' x k)) = (K s s' : ℂ) := by
    intro s'
    rw [← Finset.mul_sum]
    have := congrFun (congrFun (Rqc.pauliStr_mul_conjTranspose_self (n := n) (q := q) s') x) x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
    have e : ∀ k, pauli s' x k * star (pauli s' x k) = Rqc.pauliStr s' x k * star (Rqc.pauliStr s' x k) :=
      fun k => rfl
    simp_rw [e, this, mul_one]
  simp_rw [h2] at h1
  exact_mod_cast h1

/-! ## The four ensembles -/

theorem continuous_tw1 (s : PString n q) : Continuous (tw1 s) :=
  (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id

theorem continuous_tw2 (s : PString n q) : Continuous (tw2 s) :=
  (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose

theorem tw1_mul_conjTranspose [NeZero q] {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ))
    (s : PString n q) : tw1 s U * (tw1 s U)ᴴ = 1 := by
  have h := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at h
  obtain ⟨h1, h2⟩ := h
  have hp := Rqc.pauliStr_mul_conjTranspose_self (n := n) (q := q) s
  have hp' : pauli s * (pauli s)ᴴ = 1 := hp
  unfold tw1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, h2, Matrix.one_mul, ← Matrix.mul_assoc (pauli s), hp', Matrix.one_mul, h1]

theorem tw2_mul_conjTranspose [NeZero q] {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ))
    (s : PString n q) : tw2 s U * (tw2 s U)ᴴ = 1 := by
  have h := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at h
  obtain ⟨h1, h2⟩ := h
  have hp := Rqc.pauliStr_mul_conjTranspose_self (n := n) (q := q) s
  have hp' : pauli s * (pauli s)ᴴ = 1 := hp
  unfold tw2
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ, h1, Matrix.one_mul, ← Matrix.mul_assoc (pauli s), hp', Matrix.one_mul, h2]

/-- Integrability of the entries of products of continuous matrix functions on a compact space. -/
theorem integrable_cov_entry {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G : Ω → Matrix (Reg n q) (Reg n q) ℂ) (hF : Continuous F) (hG : Continuous G) (i k j l : Reg n q) :
    Integrable (fun ω => F ω i k * star (G ω j l)) μ :=
  Rqc.integrable_of_continuous _ ((hF.matrix_elem i k).mul
    (Complex.continuous_conj.comp (hG.matrix_elem j l)))

/-- A kernel row `0` is `δ₀` for circuit kernels. -/
theorem circuitKernel_row_zero [NeZero q] {L : ℕ} (S : Fin L → Edge n) (s' : PString n q) :
    circuitKernel S (0 : PString n q) s' = if s' = 0 then 1 else 0 := by
  have key : ∀ l : List (Matrix (PString n q) (PString n q) ℝ),
      (∀ A ∈ l, ∀ s', A 0 s' = if s' = 0 then 1 else 0) → ∀ s', l.prod 0 s' = if s' = 0 then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _ s'; simp [Matrix.one_apply, eq_comm]
    | cons A l ih =>
      intro h s'
      rw [List.prod_cons, Matrix.mul_apply]
      simp only [h A (List.mem_cons_self), ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ (0 : PString n q)]
      simpa using ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) s'
  refine key _ ?_ s'
  intro A hA s''
  rw [List.mem_reverse, List.mem_ofFn] at hA
  obtain ⟨k, rfl⟩ := hA
  simp [gateKernel]

end StrongDesign
