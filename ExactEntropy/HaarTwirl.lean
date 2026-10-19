import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# Haar measure on `U(d)` and the degree-one twirling identity

Infrastructure for the "probabilistic core" of `exact_entropy_critical.tex`:

* `U(d) := Matrix.unitaryGroup (Fin d) ℂ` is a compact topological group (Mathlib has the group,
  the topology and closedness; compactness is proved here as a closed subset of a product of
  closed discs).
* `haarU d` is its Haar probability measure (`Measure.haarMeasure ⊤`), left-invariant.
* The **degree-one twirl**: for every `X`,
      `∫ U, U * X * star U ∂haarU = (tr X / d) • 1`   (entrywise Bochner integrals),
  proved by left-invariance plus the elementary fact that a matrix commuting with every
  unitary (reflections and transpositions suffice) is scalar.
* Corollary: `∫ U, tr (A * (star U * X * U)) ∂haarU = tr A * tr X / d`, which is the martingale
  property `E[Z_t | X_{t-1}] = Z_{t-1}` of `Z = tr X / d` when `tr A = d`.

This is the first step towards the exact `Var Z` formula (degree-two twirl), which needs the
commutant of `U ⊗ U`.
-/

open MeasureTheory Matrix Set
open scoped Kronecker

noncomputable section

namespace HaarTwirl

variable (d : ℕ)

/-- the unitary group `U(d)` as a type -/
abbrev UG := Matrix.unitaryGroup (Fin d) ℂ

variable {d}

/-! ## Compactness -/

/-- entries of a unitary matrix are bounded by one -/
theorem entry_norm_le_one (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin d) : ‖U i j‖ ≤ 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  have hii : (U * star U) i i = 1 := by rw [h]; simp
  rw [Matrix.mul_apply] at hii
  -- (U * star U) i i = ∑ k, U i k * conj (U i k) = ∑ k, ‖U i k‖²
  have hsum : ∑ k, (‖U i k‖ ^ 2 : ℝ) = 1 := by
    have : ∑ k, U i k * (star U) k i = ∑ k, ((‖U i k‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this] at hii
    exact_mod_cast hii
  have hle : (‖U i j‖ ^ 2 : ℝ) ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k => (‖U i k‖ ^ 2 : ℝ)) (fun k _ => by positivity) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

instance : CompactSpace (UG d) := by
  refine isCompact_iff_compactSpace.mp ?_
  -- the unitary group is a closed subset of the compact set of matrices with all entries in the
  -- closed unit disc
  let K : Set (Matrix (Fin d) (Fin d) ℂ) := {U | ∀ i j, U i j ∈ Metric.closedBall (0:ℂ) 1}
  have hK : IsCompact K := by
    have hK' : K = Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ
        (fun _ : Fin d => Metric.closedBall (0:ℂ) 1)) := by
      ext U
      simp only [K, Set.mem_setOf_eq]
      constructor
      · intro h; exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => h i j
      · intro h i j; exact Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j
    rw [hK']
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin d) (Fin d) ℂ)) ?_
  intro U hU i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_le_one U hU i j

instance : Nonempty (UG d) := ⟨1⟩

/-! ## Haar probability measure -/

/-- Haar measure on `U(d)`, normalised to a probability measure. -/
def haarU : Measure (UG d) := Measure.haarMeasure ⊤

instance : Measure.IsHaarMeasure (haarU (d := d)) := by unfold haarU; infer_instance

instance : IsProbabilityMeasure (haarU (d := d)) :=
  IsProbabilityMeasure.mk Measure.haarMeasure_self

instance : Measure.IsMulLeftInvariant (haarU (d := d)) := by unfold haarU; infer_instance

/-! ## Continuity and integrability of matrix-entry functions on `U(d)` -/

/-- coercion `U(d) → Matrix` is continuous -/
theorem continuous_coe : Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) :=
  continuous_subtype_val

theorem integrable_entry {ι : Type*} (F : UG d → Matrix ι ι ℂ) (hF : Continuous F) (i j : ι) :
    Integrable (fun U => F U i j) (haarU (d := d)) :=
  (hF.matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## The twirl -/

/-- the degree-one twirl `∫ U X U† dU`, defined entrywise -/
def twirl (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU

theorem continuous_conj (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ) :=
  (continuous_coe.matrix_mul continuous_const).matrix_mul continuous_coe.matrix_conjTranspose

/-- invariance: `V (twirl X) V† = twirl X` for every unitary `V` -/
theorem twirl_conj_invariant (X : Matrix (Fin d) (Fin d) ℂ) (V : UG d) :
    (V : Matrix (Fin d) (Fin d) ℂ) * twirl X * star (V : Matrix (Fin d) (Fin d) ℂ) = twirl X := by
  ext i j
  -- left side: a finite double sum of constants times integrals; pull inside the integral
  have hint : ∀ a b, Integrable (fun U : UG d =>
      ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) a b) haarU :=
    fun a b => integrable_entry _ (continuous_conj X) a b
  calc ((V : Matrix (Fin d) (Fin d) ℂ) * twirl X * star (V : Matrix (Fin d) (Fin d) ℂ)) i j
      = ∑ b, (∑ a, (V : Matrix (Fin d) (Fin d) ℂ) i a *
          ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) a b ∂haarU)
          * star ((V : Matrix (Fin d) (Fin d) ℂ) j b) := by
        simp only [Matrix.mul_apply, twirl, Matrix.of_apply, Matrix.star_apply]
    _ = ∫ U : UG d, ∑ b, (∑ a, (V : Matrix (Fin d) (Fin d) ℂ) i a *
          ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) a b)
          * star ((V : Matrix (Fin d) (Fin d) ℂ) j b) ∂haarU := by
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const, integral_finset_sum]
          · refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
            rw [integral_const_mul]
          · intro a _; exact (hint a b).const_mul _
        · intro b _
          exact (integrable_finset_sum _ fun a _ => (hint a b).const_mul _).mul_const _
    _ = ∫ U : UG d, (((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ) * X *
          star ((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        have hmat : ((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ) * X *
            star ((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ)
            = (V : Matrix (Fin d) (Fin d) ℂ) * ((U : Matrix (Fin d) (Fin d) ℂ) * X *
              star (U : Matrix (Fin d) (Fin d) ℂ)) * star (V : Matrix (Fin d) (Fin d) ℂ) := by
          simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
        beta_reduce
        rw [hmat]
        simp only [Matrix.mul_apply, Matrix.star_apply]
    _ = twirl X i j := by
        rw [integral_mul_left_eq_self
          (fun U : UG d => ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) i j) V]
        rfl

/-- the trace of the twirl is the trace -/
theorem trace_twirl (X : Matrix (Fin d) (Fin d) ℂ) : (twirl X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, twirl, Matrix.of_apply]
  rw [← integral_finset_sum _ (fun i _ => integrable_entry _ (continuous_conj X) i i)]
  have : ∀ U : UG d, ∑ i, ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) i i
      = X.trace := by
    intro U
    have h := Matrix.trace_mul_cycle (U : Matrix (Fin d) (Fin d) ℂ) X (star (U : Matrix (Fin d) (Fin d) ℂ))
    simp only [Matrix.trace, Matrix.diag] at h ⊢
    rw [h]
    have hU : star (U : Matrix (Fin d) (Fin d) ℂ) * U = 1 := Unitary.coe_star_mul_self U
    rw [hU, Matrix.one_mul]
  simp only [this, integral_const, probReal_univ, one_smul, Matrix.trace, Matrix.diag]

/-! ## A matrix commuting with all unitaries is scalar -/

/-- the reflection `diag(1, …, −1, …, 1)` (sign flip at `k`) is unitary -/
def reflection (k : Fin d) : UG d :=
  ⟨Matrix.diagonal fun i => if i = k then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik]
    · simp [hij]⟩

/-- the transposition `(j k)` as a permutation matrix is unitary -/
def transpositionU (j k : Fin d) : UG d :=
  ⟨(Equiv.swap j k).permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

theorem eq_smul_one_of_comm_unitary (M : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ V : UG d, (V : Matrix (Fin d) (Fin d) ℂ) * M * star (V : Matrix (Fin d) (Fin d) ℂ) = M)
    (hd : 0 < d) :
    M = (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  -- off-diagonal entries vanish (reflections)
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    have hk := congrFun (congrFun (h (reflection j)) i) j
    simp only [reflection, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at hk
    simp only [star_trivial, hij, if_false, if_true, mul_one, neg_mul, one_mul] at hk
    -- hk : -(M i j) = M i j  (up to `star`)
    have : (M i j) * (-1) = M i j := by simpa using hk
    linear_combination (-1/2 : ℂ) * this
  -- diagonal entries agree (transpositions)
  have hdiag : ∀ i j, M i i = M j j := by
    intro i j
    have hk := congrFun (congrFun (h (transpositionU i j)) i) i
    simp only [transpositionU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, id, Equiv.swap_inv, Equiv.symm_swap, Equiv.swap_apply_left] at hk
    exact hk.symm
  -- assemble
  have htrace : M.trace = d * M ⟨0, hd⟩ ⟨0, hd⟩ := by
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_congr rfl fun i _ => hdiag i ⟨0, hd⟩]
    simp
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, htrace, hdiag i ⟨0, hd⟩]
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · rw [hoff i j hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-! ## The degree-one twirling identity -/

theorem twirl_eq (X : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    twirl X = (X.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← trace_twirl X]
  exact eq_smul_one_of_comm_unitary (twirl X) (twirl_conj_invariant X) hd

/-- `E_U tr(A U† X U) = tr A · tr X / d`: the martingale property of `Z = tr X / d`. -/
theorem integral_trace_conj (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = A.trace * X.trace / d := by
  -- tr(A U† X U) = tr((U A U†) X) = Σ_{i,j} (U A U†)_{ij} X_{ji}
  have hpt : ∀ U : UG d,
      (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) i j * X j i := by
    intro U
    rw [show A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
        = (A * star (U : Matrix (Fin d) (Fin d) ℂ) * X) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (U : Matrix (Fin d) (Fin d) ℂ) * (A * star (U : Matrix (Fin d) (Fin d) ℂ) * X)
        = ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) * X by
          simp only [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    (integrable_entry _ (continuous_conj A) i j).mul_const _)]
  simp_rw [integral_finset_sum _ (fun j _ => (integrable_entry _ (continuous_conj A) _ j).mul_const _),
    integral_mul_const]
  have htw : ∀ i j, ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU
      = (A.trace / d) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    intro i j
    have := congrFun (congrFun (twirl_eq A hd) i) j
    simpa [twirl] using this
  simp_rw [htw]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag]
  ring

/-! ## Degree two: the twirl of `X ⊗ X` -/

/-- `U X U†` -/
abbrev cj (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)

theorem cj_mul (U : UG d) (X Y : Matrix (Fin d) (Fin d) ℂ) : cj U X * cj U Y = cj U (X * Y) := by
  simp only [cj]
  calc (U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * Y * star (U : Matrix (Fin d) (Fin d) ℂ))
      = (U : Matrix (Fin d) (Fin d) ℂ) * X * (star (U : Matrix (Fin d) (Fin d) ℂ) * U) * Y *
          star (U : Matrix (Fin d) (Fin d) ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) * (X * Y) * star (U : Matrix (Fin d) (Fin d) ℂ) := by
        rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem trace_cj (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : (cj U X).trace = X.trace := by
  simp only [cj]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- the swap operator on `ℂ^d ⊗ ℂ^d` -/
def swapOp : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- the degree-two twirl `∫ (U X U†) ⊗ (U X U†) dU`, entrywise -/
def twirl2 (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∫ U : UG d, (cj U X ⊗ₖ cj U X) p q ∂haarU

theorem continuous_kron (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => cj U X ⊗ₖ cj U X := by
  refine continuous_matrix fun p q => ?_
  show Continuous fun U : UG d => cj U X p.1 q.1 * cj U X p.2 q.2
  exact ((continuous_conj X).matrix_elem _ _).mul ((continuous_conj X).matrix_elem _ _)

/-- A general invariance principle: if `F(V U) = R F(U) R†` then the entrywise integral of `F`
is fixed by conjugation with `R`. -/
theorem integral_conj_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : UG d → Matrix ι ι ℂ) (hF : Continuous F) (R : Matrix ι ι ℂ) (V : UG d)
    (hcov : ∀ U, R * F U * star R = F (V * U)) :
    R * (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) * star R
      = Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU := by
  ext p q
  have hint : ∀ a b, Integrable (fun U : UG d => F U a b) haarU :=
    fun a b => integrable_entry _ hF a b
  calc (R * (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) * star R) p q
      = ∑ b, (∑ a, R p a * ∫ U : UG d, F U a b ∂haarU) * star (R q b) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply]
    _ = ∫ U : UG d, ∑ b, (∑ a, R p a * F U a b) * star (R q b) ∂haarU := by
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const, integral_finset_sum]
          · refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
            rw [integral_const_mul]
          · intro a _; exact (hint a b).const_mul _
        · intro b _
          exact (integrable_finset_sum _ fun a _ => (hint a b).const_mul _).mul_const _
    _ = ∫ U : UG d, F (V * U) p q ∂haarU := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        beta_reduce
        rw [← hcov U]
        simp only [Matrix.mul_apply, Matrix.star_apply]
    _ = (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) p q := by
        rw [integral_mul_left_eq_self (fun U : UG d => F U p q) V]
        rfl

/-- invariance of the degree-two twirl under `V ⊗ V` -/
theorem twirl2_conj_invariant (X : Matrix (Fin d) (Fin d) ℂ) (V : UG d) :
    ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * twirl2 X *
      star ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) = twirl2 X := by
  unfold twirl2
  refine integral_conj_invariant (fun U => cj U X ⊗ₖ cj U X) (continuous_kron X) _ V fun U => ?_
  simp only [cj, Submonoid.coe_mul, star_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]

/-! ### Special unitaries -/

/-- the phase `diag(1, …, i, …, 1)` at position `k` -/
def phaseU (k : Fin d) : UG d :=
  ⟨Matrix.diagonal fun i => if i = k then Complex.I else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik, Complex.mul_conj, Complex.normSq_I]
    · simp [hij]⟩

/-- a permutation matrix is unitary -/
def permU (σ : Equiv.Perm (Fin d)) : UG d :=
  ⟨σ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- the rational rotation `[[3/5, 4/5], [-4/5, 3/5]]` in coordinates `i, j` -/
def rotM (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b =>
    if a = i then (if b = i then ((3/5 : ℝ) : ℂ) else if b = j then ((4/5 : ℝ) : ℂ) else 0)
    else if a = j then (if b = i then ((-4/5 : ℝ) : ℂ) else if b = j then ((3/5 : ℝ) : ℂ) else 0)
    else if a = b then 1 else 0

theorem rotM_row_i (i j : Fin d) (hij : i ≠ j) (b : Fin d) :
    rotM i j i b = (if b = i then ((3/5 : ℝ) : ℂ) else 0) + (if b = j then ((4/5 : ℝ) : ℂ) else 0) := by
  simp only [rotM, Matrix.of_apply, if_true]
  by_cases hbi : b = i
  · subst hbi; simp [hij]
  · by_cases hbj : b = j <;> simp [hbi, hbj, hij.symm]

theorem rotM_row_j (i j : Fin d) (hij : i ≠ j) (b : Fin d) :
    rotM i j j b = (if b = i then ((-4/5 : ℝ) : ℂ) else 0) + (if b = j then ((3/5 : ℝ) : ℂ) else 0) := by
  simp only [rotM, Matrix.of_apply, hij.symm, if_false, if_true]
  by_cases hbi : b = i
  · subst hbi; simp [hij, hij.symm]
  · by_cases hbj : b = j <;> simp [hbi, hbj, hij.symm]

theorem rotM_row_other (i j : Fin d) (a : Fin d) (hai : a ≠ i) (haj : a ≠ j) (b : Fin d) :
    rotM i j a b = if a = b then 1 else 0 := by
  simp [rotM, hai, haj]

theorem rotM_unitary (i j : Fin d) (hij : i ≠ j) : rotM i j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply]
  -- evaluate the sum over `k` using the three row descriptions
  by_cases hai : a = i
  · subst hai
    simp only [rotM_row_i _ _ hij, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hbi : b = a
    · subst hbi
      simp [rotM_row_i _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
    · by_cases hbj : b = j
      · subst hbj
        simp [rotM_row_j _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
      · simp [rotM_row_other _ _ b hbi hbj, Ne.symm hbi, Ne.symm hbj, hbi, hbj]
  · by_cases haj : a = j
    · subst haj
      simp only [rotM_row_j _ _ hij, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hbi : b = i
      · subst hbi
        simp [rotM_row_i _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
      · by_cases hbj : b = a
        · subst hbj
          simp [rotM_row_j _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
        · simp [rotM_row_other _ _ b hbi hbj, Ne.symm hbj, Ne.symm hbi, hbi, hbj]
    · simp only [rotM_row_other _ _ a hai haj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      by_cases hbi : b = i
      · subst hbi; simp [rotM_row_i _ _ hij, hai, haj, Ne.symm hai, Ne.symm haj]
      · by_cases hbj : b = j
        · subst hbj; simp [rotM_row_j _ _ hij, hai, haj, Ne.symm haj, Ne.symm hai]
        · simp [rotM_row_other _ _ b hbi hbj, Matrix.one_apply, eq_comm]

def rotU (i j : Fin d) (hij : i ≠ j) : UG d := ⟨rotM i j, rotM_unitary i j hij⟩

/-! ### The commutant of `U ⊗ U` -/

/-- entry formula for conjugation by a diagonal `D ⊗ D` -/
theorem conj_diag_apply (φ : Fin d → ℂ) (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (i j k l : Fin d) :
    ((Matrix.diagonal φ ⊗ₖ Matrix.diagonal φ) * T * star (Matrix.diagonal φ ⊗ₖ Matrix.diagonal φ))
      (i, j) (k, l) = φ i * φ j * T (i, j) (k, l) * (star (φ k) * star (φ l)) := by
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [Function.comp, star_mul', mul_comm, mul_left_comm, mul_assoc]

/-- `P_σ ⊗ P_σ` is the permutation matrix of `σ × σ` -/
theorem permMatrix_kronecker (σ : Equiv.Perm (Fin d)) :
    (σ.permMatrix ℂ) ⊗ₖ (σ.permMatrix ℂ) = Equiv.Perm.permMatrix ℂ (Equiv.prodCongr σ σ) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.kronecker_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.prodCongr_apply, Prod.map,
    Prod.mk.injEq]
  by_cases h1 : σ a = c <;> by_cases h2 : σ b = e <;> simp [h1, h2]

/-- entry formula for conjugation by a permutation `P_σ ⊗ P_σ` -/
theorem conj_perm_apply (σ : Equiv.Perm (Fin d)) (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : Fin d × Fin d) :
    ((σ.permMatrix ℂ ⊗ₖ σ.permMatrix ℂ) * T * star (σ.permMatrix ℂ ⊗ₖ σ.permMatrix ℂ)) p q
      = T (Equiv.prodCongr σ σ p) (Equiv.prodCongr σ σ q) := by
  rw [permMatrix_kronecker, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- the count of `m` among `(i, j)` -/
def cnt (m i j : Fin d) : ℕ := (if i = m then 1 else 0) + (if j = m then 1 else 0)

/-- if two pairs are not the same up to order, some index has different multiplicities -/
theorem exists_cnt_ne {i j k l : Fin d} (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) :
    ∃ m, cnt m i j ≠ cnt m k l := by
  by_contra hcon
  push_neg at hcon
  have hi := hcon i
  have hj := hcon j
  simp only [cnt] at hi hj
  simp only [ne_eq, Prod.mk.injEq, not_and] at h1 h2
  split_ifs at hi hj
  all_goals omega

/-- the phase factor `i^a (−i)^b` is `1` only if `a = b` (for `a, b ≤ 2`) -/
theorem phase_ne_one {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hab : a ≠ b) :
    Complex.I ^ a * (star Complex.I) ^ b ≠ 1 := by
  rw [Complex.star_def, Complex.conj_I]
  interval_cases a <;> interval_cases b <;> first
    | exact absurd rfl hab
    | norm_num [pow_succ, Complex.ext_iff]

/-- support lemma: an entry of a `U ⊗ U`-invariant matrix vanishes unless the column pair is the row
pair up to order -/
theorem support_of_invariant (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (h : ∀ V : UG d, ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * T *
      star ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) = T)
    {i j k l : Fin d} (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) : T (i, j) (k, l) = 0 := by
  obtain ⟨m, hm⟩ := exists_cnt_ne h1 h2
  have hV := congrFun (congrFun (h (phaseU m)) (i, j)) (k, l)
  simp only [phaseU] at hV
  rw [conj_diag_apply] at hV
  -- the phase factor is `I ^ cnt m i j * (star I) ^ cnt m k l`
  have hfac : (if i = m then Complex.I else 1) * (if j = m then Complex.I else 1) *
      T (i, j) (k, l) * (star (if k = m then Complex.I else 1) * star (if l = m then Complex.I else 1))
      = (Complex.I ^ cnt m i j * (star Complex.I) ^ cnt m k l) * T (i, j) (k, l) := by
    simp only [cnt]
    split_ifs <;> simp only [Complex.star_def, Complex.conj_I, map_one] <;> ring
  rw [hfac] at hV
  have hne : Complex.I ^ cnt m i j * (star Complex.I) ^ cnt m k l ≠ 1 :=
    phase_ne_one (by unfold cnt; split_ifs <;> omega) (by unfold cnt; split_ifs <;> omega) hm
  by_contra hT
  apply hne
  have := sub_eq_zero.mpr hV
  rw [← sub_one_mul] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hT

/-- a permutation sending a given pair of distinct indices to another -/
theorem exists_perm_pair {i j i' j' : Fin d} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∃ σ : Equiv.Perm (Fin d), σ i = i' ∧ σ j = j' := by
  refine ⟨Equiv.swap (Equiv.swap i i' j) j' * Equiv.swap i i', ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro h
      rw [Equiv.swap_apply_def] at h
      split_ifs at h <;> simp_all
    · exact hij'
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- the structure theorem: a matrix commuting with all `V ⊗ V` is `x·1 + y·SWAP` -/
theorem eq_of_invariant (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (h : ∀ V : UG d, ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * T *
      star ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) = T)
    (hd : 2 ≤ d) :
    ∃ x y : ℂ, T = x • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + y • swapOp := by
  -- permutation symmetry
  have hperm : ∀ (σ : Equiv.Perm (Fin d)) p q, T (Equiv.prodCongr σ σ p) (Equiv.prodCongr σ σ q) = T p q := by
    intro σ p q
    have := congrFun (congrFun (h (permU σ)) p) q
    simp only [permU] at this
    rwa [conj_perm_apply] at this
  set i₀ : Fin d := ⟨0, by omega⟩
  set j₀ : Fin d := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  set x := T (i₀, j₀) (i₀, j₀)
  set y := T (i₀, j₀) (j₀, i₀)
  set z := T (i₀, i₀) (i₀, i₀)
  have hx : ∀ i j, i ≠ j → T (i, j) (i, j) = x := by
    intro i j hij
    obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair hij₀ hij
    have := hperm σ (i₀, j₀) (i₀, j₀)
    simp only [Equiv.prodCongr_apply, Prod.map, hσi, hσj] at this
    exact this
  have hy : ∀ i j, i ≠ j → T (i, j) (j, i) = y := by
    intro i j hij
    obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair hij₀ hij
    have := hperm σ (i₀, j₀) (j₀, i₀)
    simp only [Equiv.prodCongr_apply, Prod.map, hσi, hσj] at this
    exact this
  have hz : ∀ i, T (i, i) (i, i) = z := by
    intro i
    obtain ⟨σ, hσi, _⟩ := exists_perm_pair hij₀ (show i ≠ (if i = i₀ then j₀ else i₀) by
      split_ifs with hi <;> simp [hi, hij₀, Ne.symm hij₀])
    have := hperm σ (i₀, i₀) (i₀, i₀)
    simp only [Equiv.prodCongr_apply, Prod.map, hσi] at this
    exact this
  -- the rotation gives `z = x + y`
  have hzxy : z = x + y := by
    have hV := congrFun (congrFun (h (rotU i₀ j₀ hij₀)) (i₀, i₀)) (i₀, i₀)
    simp only [rotU] at hV
    -- expand the entry of the conjugation
    have hexp : ((rotM i₀ j₀ ⊗ₖ rotM i₀ j₀) * T * star (rotM i₀ j₀ ⊗ₖ rotM i₀ j₀)) (i₀, i₀) (i₀, i₀)
        = ∑ c, ∑ e, (∑ a, ∑ b, rotM i₀ j₀ i₀ a * rotM i₀ j₀ i₀ b * T (a, b) (c, e)) *
            (star (rotM i₀ j₀ i₀ c) * star (rotM i₀ j₀ i₀ e)) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.star_apply,
        star_mul']
    rw [hexp] at hV
    have hstar : ∀ b, star (rotM i₀ j₀ i₀ b) = rotM i₀ j₀ i₀ b := by
      intro b; rw [rotM_row_i _ _ hij₀]; split_ifs <;> simp [Complex.star_def]
    simp only [hstar] at hV
    simp only [rotM_row_i _ _ hij₀, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero, zero_add] at hV
    push_cast at hV
    -- now hV is a linear relation among the 16 entries T (a,b) (c,e), a,b,c,e ∈ {i₀, j₀}
    have h0 : ∀ a b c e : Fin d, (c, e) ≠ (a, b) → (c, e) ≠ (b, a) → T (a, b) (c, e) = 0 :=
      fun a b c e h1 h2 => support_of_invariant T h h1 h2
    have hji₀ := hij₀.symm
    have e1 := h0 i₀ i₀ i₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e2 := h0 i₀ i₀ j₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e3 := h0 i₀ i₀ j₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e4 := h0 i₀ j₀ i₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e5 := h0 i₀ j₀ j₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e6 := h0 j₀ i₀ i₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e7 := h0 j₀ i₀ j₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e8 := h0 j₀ j₀ i₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e9 := h0 j₀ j₀ i₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e10 := h0 j₀ j₀ j₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have f1 := hx i₀ j₀ hij₀
    have f2 := hx j₀ i₀ hji₀
    have f3 := hy i₀ j₀ hij₀
    have f4 := hy j₀ i₀ hji₀
    have f5 := hz i₀
    have f6 := hz j₀
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, f1, f2, f3, f4, f5, f6] at hV
    linear_combination (-625/288 : ℂ) * hV
  refine ⟨x, y, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  have hsw : swapOp (i, j) (k, l) = if i = l ∧ j = k then 1 else 0 := rfl
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hsw, Matrix.one_apply, smul_eq_mul,
    smul_eq_mul]
  by_cases hA : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hA
    by_cases hij : i = j
    · subst hij; simp [hz, hzxy]
    · simp [hij, hx i j hij]
  · by_cases hB : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := hB
      have hij : i ≠ j := fun e => hA ⟨e, e.symm⟩
      simp [hij, hy i j hij, Ne.symm hij]
    · rw [support_of_invariant T h (fun e => hA ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩)
        (fun e => hB ⟨(Prod.mk.inj e).2.symm, (Prod.mk.inj e).1.symm⟩)]
      simp [hA, hB, Prod.mk.injEq]

/-! ### The degree-two twirling identity -/

theorem trace_twirl2 (X : Matrix (Fin d) (Fin d) ℂ) : (twirl2 X).trace = X.trace ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, twirl2, Matrix.of_apply]
  rw [← integral_finset_sum _ (fun p _ => integrable_entry _ (continuous_kron X) p p)]
  have : ∀ U : UG d, ∑ p : Fin d × Fin d, (cj U X ⊗ₖ cj U X) p p = X.trace ^ 2 := by
    intro U
    have h := Matrix.trace_kronecker (cj U X) (cj U X)
    simp only [Matrix.trace, Matrix.diag] at h
    rw [h]
    have hc : ∑ i, cj U X i i = X.trace := trace_cj U X
    rw [hc]; ring
  simp only [this, integral_const, probReal_univ, one_smul]
  rfl

theorem trace_twirl2_swap (X : Matrix (Fin d) (Fin d) ℂ) :
    (twirl2 X * swapOp).trace = (X * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, twirl2, Matrix.of_apply, swapOp]
  -- (T S) (i,j) (i,j) = Σ_q T (i,j) q * S q (i,j) = T (i,j) (j,i)
  have hS : ∀ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      (∫ U : UG d, (cj U X ⊗ₖ cj U X) p q ∂haarU) * (if q.1 = p.2 ∧ q.2 = p.1 then (1:ℂ) else 0)
      = ∫ U : UG d, (cj U X ⊗ₖ cj U X) p (p.2, p.1) ∂haarU := by
    intro p
    rw [Finset.sum_eq_single (p.2, p.1)]
    · simp
    · intro q _ hq
      have : ¬ (q.1 = p.2 ∧ q.2 = p.1) := by
        intro hq'; apply hq; ext <;> simp [hq'.1, hq'.2]
      simp [this]
    · simp
  simp only [hS]
  rw [← integral_finset_sum _ (fun p _ => integrable_entry _ (continuous_kron X) p (p.2, p.1))]
  have : ∀ U : UG d, ∑ p : Fin d × Fin d, (cj U X ⊗ₖ cj U X) p (p.2, p.1) = (X * X).trace := by
    intro U
    have h2 : (cj U X * cj U X).trace = (X * X).trace := by rw [cj_mul, trace_cj]
    rw [← h2]
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [this, integral_const, probReal_univ, one_smul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- **Degree-two twirling identity.** `∫ (UXU†) ⊗ (UXU†) dU = x·1 + y·SWAP` with
`x = (d (tr X)² − tr X²)/(d(d²−1))`, `y = (d tr X² − (tr X)²)/(d(d²−1))`. -/
theorem twirl2_eq (X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    twirl2 X = ((d * X.trace ^ 2 - (X * X).trace) / (d * (d ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
      + ((d * (X * X).trace - X.trace ^ 2) / (d * (d ^ 2 - 1))) • swapOp := by
  obtain ⟨x, y, hxy⟩ := eq_of_invariant (twirl2 X) (twirl2_conj_invariant X) hd
  have hd' : (d : ℂ) * (d ^ 2 - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h2 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
      intro h0
      have : ((d : ℝ) ^ 2 - 1 : ℝ) = 0 := by exact_mod_cast h0
      nlinarith
    exact mul_ne_zero h1 h2
  -- traces of `1` and `SWAP`
  have htr1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace = (d : ℂ) ^ 2 := by
    simp [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]; ring
  have htrS : (swapOp (d := d)).trace = (d : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
    have hab : ∀ a b : Fin d, (a = b ∧ b = a) ↔ a = b := fun a b => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
    simp only [hab, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hSS : swapOp (d := d) * swapOp = (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', and_comm]
  have hT1 := trace_twirl2 X
  have hTS := trace_twirl2_swap X
  rw [hxy] at hT1 hTS
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, htrS, smul_eq_mul, smul_eq_mul] at hT1
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hSS, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, htrS, htr1, smul_eq_mul, smul_eq_mul] at hTS
  -- solve the 2×2 linear system
  have hx : x = (d * X.trace ^ 2 - (X * X).trace) / (d * (d ^ 2 - 1)) := by
    rw [eq_div_iff hd']
    linear_combination (d : ℂ) * hT1 - hTS
  have hy : y = (d * (X * X).trace - X.trace ^ 2) / (d * (d ^ 2 - 1)) := by
    rw [eq_div_iff hd']
    linear_combination (d : ℂ) * hTS - hT1
  rw [hxy, hx, hy]

/-- `E_U [tr(A U† X U)]² = x_A (tr X)² + y_A tr(X²)` with the Weingarten coefficients of `A`. -/
theorem integral_trace_conj_sq (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2 ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * X.trace ^ 2
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * (X * X).trace := by
  -- tr(A U† X U)² = Σ_{(i,j),(k,l)} (UAU† ⊗ UAU†) (i,j) (k,l) * X j i * X l k
  have hpt : ∀ U : UG d,
      (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2
        = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (cj U A ⊗ₖ cj U A) p q * (X q.1 p.1 * X q.2 p.2) := by
    intro U
    have h1 : (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, cj U A i j * X j i := by
      rw [show A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
          = (A * star (U : Matrix (Fin d) (Fin d) ℂ) * X) * (U : Matrix (Fin d) (Fin d) ℂ) by
            simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm,
        show (U : Matrix (Fin d) (Fin d) ℂ) * (A * star (U : Matrix (Fin d) (Fin d) ℂ) * X)
          = ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) * X by
            simp only [Matrix.mul_assoc]]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cj]
    rw [h1, sq, Finset.sum_mul_sum]
    simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, Matrix.kronecker_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ fun q _ =>
    (integrable_entry _ (continuous_kron A) p q).mul_const _)]
  simp_rw [integral_finset_sum _ (fun q _ => (integrable_entry _ (continuous_kron A) _ q).mul_const _),
    integral_mul_const]
  have htw : ∀ p q : Fin d × Fin d, ∫ U : UG d, (cj U A ⊗ₖ cj U A) p q ∂haarU = twirl2 A p q :=
    fun p q => rfl
  simp_rw [htw, twirl2_eq A hd]
  -- the two structure sums
  have hone : ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) p q * (X q.1 p.1 * X q.2 p.2) = X.trace ^ 2 := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]
  have hswap : ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      swapOp p q * (X q.1 p.1 * X q.2 p.2) = (X * X).trace := by
    have hS : ∀ p : Fin d × Fin d, ∑ q : Fin d × Fin d, swapOp p q * (X q.1 p.1 * X q.2 p.2)
        = X p.2 p.1 * X p.1 p.2 := by
      intro p
      rw [Finset.sum_eq_single (p.2, p.1)]
      · simp [swapOp]
      · intro q _ hq
        have : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by
          intro hq'; apply hq; ext <;> simp [hq'.1, hq'.2]
        simp [swapOp, this]
      · simp
    simp only [hS, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [hone, hswap]

/-- `E_U tr(A V A V)`, `V = U† X U`: the other degree-two moment. -/
theorem integral_trace_conj_AVAV (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
        * A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * (X * X).trace
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * X.trace ^ 2 := by
  have hpt : ∀ U : UG d,
      (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
        * A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (cj U A ⊗ₖ cj U A) p q * (X q.1 p.2 * X q.2 p.1) := by
    intro U
    set P := cj U A with hP
    have h1 : (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
        * A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ((P * X) * (P * X)).trace := by
      rw [show A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
            * A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
          = (A * star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)
            * A * star (U : Matrix (Fin d) (Fin d) ℂ) * X) * (U : Matrix (Fin d) (Fin d) ℂ) by
            simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [hP, cj, Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul_sum, Matrix.kronecker_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ fun q _ =>
    (integrable_entry _ (continuous_kron A) p q).mul_const _)]
  simp_rw [integral_finset_sum _ (fun q _ => (integrable_entry _ (continuous_kron A) _ q).mul_const _),
    integral_mul_const]
  have htw : ∀ p q : Fin d × Fin d, ∫ U : UG d, (cj U A ⊗ₖ cj U A) p q ∂haarU = twirl2 A p q :=
    fun p q => rfl
  simp_rw [htw, twirl2_eq A hd]
  have hone : ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) p q * (X q.1 p.2 * X q.2 p.1) = (X * X).trace := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hswap : ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      swapOp p q * (X q.1 p.2 * X q.2 p.1) = X.trace ^ 2 := by
    have hS : ∀ p : Fin d × Fin d, ∑ q : Fin d × Fin d, swapOp p q * (X q.1 p.2 * X q.2 p.1)
        = X p.2 p.2 * X p.1 p.1 := by
      intro p
      rw [Finset.sum_eq_single (p.2, p.1)]
      · simp [swapOp]
      · intro q _ hq
        have : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by
          intro hq'; apply hq; ext <;> simp [hq'.1, hq'.2]
        simp [swapOp, this]
      · simp
    simp only [hS, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [hone, hswap]

/-! ## The process `X_t = B† U_t† X_{t-1} U_t B` and its trace moments

`Ex B t f X` is `E f(X_t)` for the chain started at `X_0 = X`, with `t` independent Haar
unitaries.  It is defined recursively, integrating out the *first* unitary; the moment
recursion below then follows from the one-step twirl identities by plain induction, with no
product-measure or independence machinery. -/

/-- one step `X ↦ B† (U† X U) B` -/
def step (B : Matrix (Fin d) (Fin d) ℂ) (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  star B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)) * B

/-- `E f(X_t)`, `X_0 = X` -/
noncomputable def Ex (B : Matrix (Fin d) (Fin d) ℂ) :
    ℕ → (Matrix (Fin d) (Fin d) ℂ → ℂ) → Matrix (Fin d) (Fin d) ℂ → ℂ
  | 0, f, X => f X
  | t + 1, f, X => ∫ U : UG d, Ex B t f (step B U X) ∂haarU

theorem Ex_zero (B : Matrix (Fin d) (Fin d) ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ex B 0 f X = f X := rfl

theorem Ex_succ (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ex B (t + 1) f X = ∫ U : UG d, Ex B t f (step B U X) ∂haarU := rfl

theorem Ex_const_mul (B : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) :
    ∀ (t : ℕ) (X), Ex B t (fun Y => c * f Y) X = c * Ex B t f X := by
  intro t
  induction t with
  | zero => intro X; rfl
  | succ t ih =>
    intro X
    rw [Ex_succ, Ex_succ]
    simp_rw [ih]
    exact integral_const_mul c _

/-- `tr (step B U X) = tr (A U† X U)`, `A = B B†` -/
theorem trace_step (B : Matrix (Fin d) (Fin d) ℂ) (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (step B U X).trace
      = (B * star B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace := by
  unfold step
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr (step B U X)² = tr (A V A V)`, `V = U† X U` -/
theorem trace_step_sq (B : Matrix (Fin d) (Fin d) ℂ) (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (step B U X * step B U X).trace
      = (B * star B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
          * (B * star B) * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace := by
  unfold step
  set V : Matrix (Fin d) (Fin d) ℂ := star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)
    with hV
  rw [show star B * V * B * (star B * V * B) = star B * (V * B * (star B * (V * B))) by
        simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show V * B * (star B * (V * B)) * star B = V * (B * star B * (V * (B * star B))) by
        simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem integrable_of_continuous (f : UG d → ℂ) (hf : Continuous f) : Integrable f (haarU (d := d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_V (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ) :=
  (continuous_coe.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_coe

/-- the two eigenvalues of the one-step moment map -/
noncomputable def zetaP (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := (A.trace ^ 2 + (A * A).trace) / (d * (d + 1))
noncomputable def zetaM (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := (A.trace ^ 2 - (A * A).trace) / (d * (d - 1))

/-- **Degree-one moment.** `E tr X_t = (tr A / d)^t tr X_0`. -/
theorem Ex_trace (B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∀ (t : ℕ) (X), Ex B t (fun Y => Y.trace) X = ((B * star B).trace / d) ^ t * X.trace := by
  intro t
  induction t with
  | zero => intro X; simp [Ex_zero]
  | succ t ih =>
    intro X
    rw [Ex_succ]
    simp_rw [ih, trace_step]
    rw [integral_const_mul, integral_trace_conj _ _ (by omega), pow_succ]
    ring

/-- **Degree-two moments.** With `s = (tr X)²`, `q = tr X²`, the pair `(E s_t, E q_t)` is
`½[(s+q) ζ₊^t ± (s−q) ζ₋^t]`. -/
theorem Ex_trace_sq (B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∀ (t : ℕ) (X),
      Ex B t (fun Y => Y.trace ^ 2) X
          = (zetaP (B * star B) ^ t + zetaM (B * star B) ^ t) / 2 * X.trace ^ 2
            + (zetaP (B * star B) ^ t - zetaM (B * star B) ^ t) / 2 * (X * X).trace
      ∧ Ex B t (fun Y => (Y * Y).trace) X
          = (zetaP (B * star B) ^ t - zetaM (B * star B) ^ t) / 2 * X.trace ^ 2
            + (zetaP (B * star B) ^ t + zetaM (B * star B) ^ t) / 2 * (X * X).trace := by
  set A := B * star B with hA
  -- the one-step coefficients and their relation to ζ±
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : (d : ℂ) + 1 ≠ 0 := by
    intro h; have : ((d : ℝ) + 1 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℂ) - 1 ≠ 0 := by
    intro h; have : ((d : ℝ) - 1 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd21 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℂ) ^ 2 - 1 = (d + 1) * (d - 1) := by ring
    rw [this]; exact mul_ne_zero hd1 hd2
  have hx : (d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1)) = (zetaP A + zetaM A) / 2 := by
    unfold zetaP zetaM; field_simp; ring
  have hy : (d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1)) = (zetaP A - zetaM A) / 2 := by
    unfold zetaP zetaM; field_simp; ring
  intro t
  induction t with
  | zero => intro X; constructor <;> simp [Ex_zero]
  | succ t ih =>
    intro X
    have ih1 : ∀ Y, Ex B t (fun Y => Y.trace ^ 2) Y = _ := fun Y => (ih Y).1
    have ih2 : ∀ Y, Ex B t (fun Y => (Y * Y).trace) Y = _ := fun Y => (ih Y).2
    have hint1 : Integrable (fun U : UG d =>
        (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2) haarU :=
      integrable_of_continuous _ ((continuous_const.matrix_mul (continuous_V X)).matrix_trace.pow 2)
    have hint2 : Integrable (fun U : UG d =>
        (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)) * A
          * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace) haarU :=
      integrable_of_continuous _
        (((continuous_const.matrix_mul (continuous_V X)).matrix_mul continuous_const).matrix_mul
          (continuous_V X)).matrix_trace
    have h1 := integral_trace_conj_sq A X hd
    have h2 := integral_trace_conj_AVAV A X hd
    rw [hx, hy] at h1 h2
    constructor
    · rw [Ex_succ]
      simp_rw [ih1, trace_step, trace_step_sq, ← hA]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
        h1, h2]
      simp only [pow_succ]; ring
    · rw [Ex_succ]
      simp_rw [ih2, trace_step, trace_step_sq, ← hA]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
        h1, h2]
      simp only [pow_succ]; ring

/-- **Var Z_t closed form.**  For `Z_t = tr X_t / d`, `X_0 = 1`, `tr A = d`, `tr A² = d + p₂`:
`Var Z_t = (d+1)/(2d) · (1 + p₂/(d(d+1)))^t + (d−1)/(2d) · (1 − p₂/(d(d−1)))^t − 1`. -/
theorem var_Z (B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (p2 : ℂ)
    (hA1 : (B * star B).trace = d) (hA2 : (B * star B * (B * star B)).trace = d + p2) (t : ℕ) :
    Ex B t (fun Y => (Y.trace / d) ^ 2) 1 - (Ex B t (fun Y => Y.trace / d) 1) ^ 2
      = (d + 1) / (2 * d) * (1 + p2 / (d * (d + 1))) ^ t
        + (d - 1) / (2 * d) * (1 - p2 / (d * (d - 1))) ^ t - 1 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : (d : ℂ) + 1 ≠ 0 := by
    intro h; have : ((d : ℝ) + 1 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℂ) - 1 ≠ 0 := by
    intro h; have : ((d : ℝ) - 1 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e1 : (fun Y : Matrix (Fin d) (Fin d) ℂ => (Y.trace / d) ^ 2)
      = fun Y => (1 / (d : ℂ) ^ 2) * Y.trace ^ 2 := by funext Y; ring
  have e2 : (fun Y : Matrix (Fin d) (Fin d) ℂ => Y.trace / d)
      = fun Y => (1 / (d : ℂ)) * Y.trace := by funext Y; ring
  rw [e1, e2, Ex_const_mul, Ex_const_mul, Ex_trace B hd, (Ex_trace_sq B hd t 1).1]
  have hzP : zetaP (B * star B) = 1 + p2 / (d * (d + 1)) := by
    unfold zetaP; rw [hA1, hA2]; field_simp; ring
  have hzM : zetaM (B * star B) = 1 - p2 / (d * (d - 1)) := by
    unfold zetaM; rw [hA1, hA2]; field_simp; ring
  rw [hzP, hzM, hA1, Matrix.trace_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
  field_simp
  ring

end HaarTwirl

#print axioms HaarTwirl.integral_trace_conj
#print axioms HaarTwirl.integral_trace_conj_sq
#print axioms HaarTwirl.integral_trace_conj_AVAV
#print axioms HaarTwirl.var_Z
