import RqcLean.Matrix.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic

/-!
# Kraus maps on `M_d(ℂ)`

For a finite family `K : ι → M_d(ℂ)` (no trace preservation is assumed) the completely positive map and
its adjoint are

* `krausMap K X = ∑ᵢ Kᵢ X Kᵢ†`   (Schrödinger picture, `Φ`),
* `krausAdj K X = ∑ᵢ Kᵢ† X Kᵢ`   (Heisenberg picture, `Φ*`).

`krausAdj K 1 = Φ*(1)` and `krausMap K 1 = Φ(1)` are the two "defect" operators of the family (the
Noisy project calls them `Lst K` and `Lfw K`).

## Results
* algebra: `krausMap_add/sub/neg/smul/zero`, `krausAdj_add/…`, `krausMap_one`, `krausAdj_one`,
  `krausAdj_option` (adjoining one more Kraus operator `B`);
* trace duality `trace_krausMap_mul : tr(Φ(X) Y) = tr(X Φ*(Y))`, and its corollaries
  `trace_krausAdj : tr Φ*(V) = tr(Φ(1) V)`, `trace_krausMap : tr Φ(V) = tr(Φ*(1) V)`,
  `trace_krausMap_one : tr Φ(1) = tr Φ*(1)`;
* `re_trace_krausAdj_one : re tr Φ*(1) = ∑ᵢ re tr Kᵢ†Kᵢ`;
* second moments of the trace: `trace_krausAdj_mul_self`, `sum_trace_krausMap_one_sq`,
  `sum_trace_mul_trace_gram`;
* preservation of Hermiticity (`isHermitian_krausMap/Adj`) and positivity (`posSemidef_krausMap/Adj`);
* continuity (`continuous_krausMap`, `continuous_krausAdj`, and the composed forms `Continuous.krausMap`,
  `Continuous.krausAdj`);
* the effect step `X ↦ Φ*(U† X U)`: `isHermitian_krausAdj_conj`, `posSemidef_krausAdj_conj`,
  `krausAdj_conj_zero`, `krausAdj_conj_smul`, `Continuous.krausAdj_conj` (jointly continuous in `(U, X)`);
* Choi purity: the Frobenius Cauchy–Schwarz inequality `norm_trace_conjTranspose_mul_sq_le`, the Gram sum
  bound `sum_norm_trace_gram_sq_le`, and `choiPurity K = d⁻² ∑ᵢⱼ ‖tr Kᵢ†Kⱼ‖²` with
  `choiPurity_nonneg`, `choiPurity_le_sq` (`p ≤ (tr Φ*(1)/d)²`), `choiPurity_le_one` (`tr Φ*(1) = d`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- the Kraus map `Φ(X) = ∑ᵢ Kᵢ X Kᵢ†` -/
def krausMap (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, K i * X * (K i)ᴴ

/-- the adjoint Kraus map `Φ*(X) = ∑ᵢ Kᵢ† X Kᵢ` -/
def krausAdj (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (K i)ᴴ * X * K i

variable (K : ι → Matrix (Fin d) (Fin d) ℂ)

/-! ## Algebra -/

@[simp] theorem krausMap_zero : krausMap K 0 = 0 := by simp [krausMap]

@[simp] theorem krausAdj_zero : krausAdj K 0 = 0 := by simp [krausAdj]

theorem krausMap_add (X Y : Matrix (Fin d) (Fin d) ℂ) :
    krausMap K (X + Y) = krausMap K X + krausMap K Y := by
  simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem krausAdj_add (X Y : Matrix (Fin d) (Fin d) ℂ) :
    krausAdj K (X + Y) = krausAdj K X + krausAdj K Y := by
  simp only [krausAdj, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem krausMap_neg (X : Matrix (Fin d) (Fin d) ℂ) : krausMap K (-X) = -krausMap K X := by
  simp [krausMap, Finset.sum_neg_distrib]

theorem krausAdj_neg (X : Matrix (Fin d) (Fin d) ℂ) : krausAdj K (-X) = -krausAdj K X := by
  simp [krausAdj, Finset.sum_neg_distrib]

theorem krausMap_sub (X Y : Matrix (Fin d) (Fin d) ℂ) :
    krausMap K (X - Y) = krausMap K X - krausMap K Y := by
  simp only [krausMap, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem krausAdj_sub (X Y : Matrix (Fin d) (Fin d) ℂ) :
    krausAdj K (X - Y) = krausAdj K X - krausAdj K Y := by
  simp only [krausAdj, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem krausMap_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] (c : R) (X : Matrix (Fin d) (Fin d) ℂ) :
    krausMap K (c • X) = c • krausMap K X := by
  simp only [krausMap, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem krausAdj_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] (c : R) (X : Matrix (Fin d) (Fin d) ℂ) :
    krausAdj K (c • X) = c • krausAdj K X := by
  simp only [krausAdj, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

/-- `Φ(1) = ∑ᵢ Kᵢ Kᵢ†` -/
theorem krausMap_one : krausMap K 1 = ∑ i, K i * (K i)ᴴ := by
  simp [krausMap]

/-- `Φ*(1) = ∑ᵢ Kᵢ† Kᵢ` -/
theorem krausAdj_one : krausAdj K 1 = ∑ i, (K i)ᴴ * K i := by
  simp [krausAdj]

/-- adjoining one more Kraus operator `B` (indexed by `none`) -/
theorem krausMap_option (B : Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    krausMap (fun o : Option ι => o.elim B K) X = B * X * Bᴴ + krausMap K X := by
  simp only [krausMap, Fintype.sum_option, Option.elim]

/-- adjoining one more Kraus operator `B` (indexed by `none`) -/
theorem krausAdj_option (B : Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    krausAdj (fun o : Option ι => o.elim B K) X = Bᴴ * X * B + krausAdj K X := by
  simp only [krausAdj, Fintype.sum_option, Option.elim]

/-! ## Adjoints, Hermiticity, positivity -/

theorem conjTranspose_krausMap (X : Matrix (Fin d) (Fin d) ℂ) :
    (krausMap K X)ᴴ = krausMap K Xᴴ := by
  simp only [krausMap, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem conjTranspose_krausAdj (X : Matrix (Fin d) (Fin d) ℂ) :
    (krausAdj K X)ᴴ = krausAdj K Xᴴ := by
  simp only [krausAdj, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem isHermitian_krausMap {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    (krausMap K X).IsHermitian := by
  unfold krausMap IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (isHermitian_mul_mul_conjTranspose (K i) hX).eq

theorem isHermitian_krausAdj {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    (krausAdj K X).IsHermitian := by
  unfold krausAdj IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (isHermitian_conjTranspose_mul_mul (K i) hX).eq

theorem posSemidef_krausMap {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) :
    (krausMap K X).PosSemidef :=
  posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same (K i)

theorem posSemidef_krausAdj {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) :
    (krausAdj K X).PosSemidef :=
  posSemidef_sum _ fun i _ => hX.conjTranspose_mul_mul_same (K i)

/-- `Φ(1) ⪰ 0` -/
theorem posSemidef_krausMap_one : (krausMap K 1).PosSemidef :=
  posSemidef_krausMap K Matrix.PosSemidef.one

/-- `Φ*(1) ⪰ 0` -/
theorem posSemidef_krausAdj_one : (krausAdj K 1).PosSemidef :=
  posSemidef_krausAdj K Matrix.PosSemidef.one

theorem isHermitian_krausMap_one : (krausMap K 1).IsHermitian :=
  (posSemidef_krausMap_one K).1

theorem isHermitian_krausAdj_one : (krausAdj K 1).IsHermitian :=
  (posSemidef_krausAdj_one K).1

/-! ## Trace duality -/

/-- `tr(Φ(X) Y) = tr(X Φ*(Y))` -/
theorem trace_krausMap_mul (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (krausMap K X * Y).trace = (X * krausAdj K Y).trace := by
  unfold krausMap krausAdj
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show K i * X * (K i)ᴴ * Y = K i * (X * (K i)ᴴ * Y) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr(Φ*(V)) = tr(Φ(1) V)` -/
theorem trace_krausAdj (V : Matrix (Fin d) (Fin d) ℂ) :
    (krausAdj K V).trace = (krausMap K 1 * V).trace := by
  rw [trace_krausMap_mul, Matrix.one_mul]

/-- `tr(Φ(V)) = tr(Φ*(1) V)` -/
theorem trace_krausMap (V : Matrix (Fin d) (Fin d) ℂ) :
    (krausMap K V).trace = (krausAdj K 1 * V).trace := by
  rw [Matrix.trace_mul_comm, ← trace_krausMap_mul K V 1, Matrix.mul_one]

/-- `re tr Φ*(1) = ∑ᵢ re tr Kᵢ†Kᵢ` -/
theorem re_trace_krausAdj_one : (krausAdj K 1).trace.re = ∑ i, ((K i)ᴴ * K i).trace.re := by
  rw [krausAdj_one, Matrix.trace_sum, Complex.re_sum]

/-- `tr Φ(1) = tr Φ*(1)` -/
theorem trace_krausMap_one : (krausMap K 1).trace = (krausAdj K 1).trace := by
  rw [trace_krausMap, Matrix.mul_one]

/-! ## Second moments of the trace -/

/-- `tr Φ*(V)² = ∑ᵢⱼ tr((Kⱼ Kᵢ†) V (Kᵢ Kⱼ†) V)` for an arbitrary matrix `V` -/
theorem trace_krausAdj_mul_self (V : Matrix (Fin d) (Fin d) ℂ) :
    (krausAdj K V * krausAdj K V).trace
      = ∑ i, ∑ j, ((K j * (K i)ᴴ) * V * (K i * (K j)ᴴ) * V).trace := by
  unfold krausAdj
  rw [Finset.sum_mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (K i)ᴴ * V * K i * ((K j)ᴴ * V * K j) = ((K i)ᴴ * V * K i * (K j)ᴴ * V) * K j by
      simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `∑ᵢⱼ tr((Kⱼ Kᵢ†)(Kᵢ Kⱼ†)) = tr (Φ*(1))²` -/
theorem sum_trace_krausMap_one_sq :
    ∑ i, ∑ j, ((K j * (K i)ᴴ) * (K i * (K j)ᴴ)).trace
      = (krausAdj K 1 * krausAdj K 1).trace := by
  rw [krausAdj_one, Finset.sum_mul_sum, Matrix.trace_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show K j * (K i)ᴴ * (K i * (K j)ᴴ) = (K j * ((K i)ᴴ * K i)) * (K j)ᴴ by
      simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `∑ᵢⱼ tr(Kⱼ Kᵢ†) tr(Kᵢ Kⱼ†) = ∑ᵢⱼ ‖tr(Kᵢ† Kⱼ)‖²` -/
theorem sum_trace_mul_trace_gram :
    ∑ i, ∑ j, (K j * (K i)ᴴ).trace * (K i * (K j)ᴴ).trace
      = ∑ i, ∑ j, ((‖((K i)ᴴ * K j).trace‖ ^ 2 : ℝ) : ℂ) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : (K j * (K i)ᴴ).trace = ((K i)ᴴ * K j).trace := Matrix.trace_mul_comm _ _
  have h2 : (K i * (K j)ᴴ).trace = (starRingEnd ℂ) ((K i)ᴴ * K j).trace := by
    rw [Matrix.trace_mul_comm, show (K j)ᴴ * K i = ((K i)ᴴ * K j)ᴴ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], Matrix.trace_conjTranspose]
    rfl
  rw [h1, h2, Complex.mul_conj']
  push_cast
  ring

/-! ## Continuity and measurability -/

theorem continuous_krausMap : Continuous (krausMap K : Matrix (Fin d) (Fin d) ℂ → _) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem continuous_krausAdj : Continuous (krausAdj K : Matrix (Fin d) (Fin d) ℂ → _) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem Continuous.krausMap {Y : Type*} [TopologicalSpace Y] {h : Y → Matrix (Fin d) (Fin d) ℂ}
    (hh : Continuous h) : Continuous fun y => krausMap K (h y) :=
  (continuous_krausMap K).comp hh

theorem Continuous.krausAdj {Y : Type*} [TopologicalSpace Y] {h : Y → Matrix (Fin d) (Fin d) ℂ}
    (hh : Continuous h) : Continuous fun y => krausAdj K (h y) :=
  (continuous_krausAdj K).comp hh

/-! ## The effect step `X ↦ Φ*(U† X U)` -/

theorem isHermitian_krausAdj_conj (u : Matrix (Fin d) (Fin d) ℂ) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) : (krausAdj K (uᴴ * X * u)).IsHermitian :=
  isHermitian_krausAdj K (isHermitian_conjTranspose_mul_mul u hX)

theorem posSemidef_krausAdj_conj (u : Matrix (Fin d) (Fin d) ℂ) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) : (krausAdj K (uᴴ * X * u)).PosSemidef :=
  posSemidef_krausAdj K (hX.conjTranspose_mul_mul_same u)

@[simp] theorem krausAdj_conj_zero (u : Matrix (Fin d) (Fin d) ℂ) : krausAdj K (uᴴ * 0 * u) = 0 := by
  simp

theorem krausAdj_conj_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] (u : Matrix (Fin d) (Fin d) ℂ) (c : R) (X : Matrix (Fin d) (Fin d) ℂ) :
    krausAdj K (uᴴ * (c • X) * u) = c • krausAdj K (uᴴ * X * u) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, krausAdj_smul]

/-- the effect step is jointly continuous in the conjugating matrix and the argument -/
theorem Continuous.krausAdj_conj {Y : Type*} [TopologicalSpace Y] {u X : Y → Matrix (Fin d) (Fin d) ℂ}
    (hu : Continuous u) (hX : Continuous X) :
    Continuous fun y => Rqc.krausAdj K ((u y)ᴴ * X y * u y) :=
  (continuous_krausAdj K).comp ((hu.matrix_conjTranspose.matrix_mul hX).matrix_mul hu)

/-! ## Choi purity -/

/-- Cauchy–Schwarz for the Frobenius inner product: `|tr(A† B)|² ≤ tr(A† A) tr(B† B)` -/
theorem norm_trace_conjTranspose_mul_sq_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  have hAB : (Aᴴ * B).trace = ∑ p : Fin d × Fin d, star (A p.2 p.1) * B p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  have hAA : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (Mᴴ * M).trace.re = ∑ p : Fin d × Fin d, ‖M p.2 p.1‖ ^ 2 := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hAB, hAA A, hAA B]
  have h1 : ‖∑ p : Fin d × Fin d, star (A p.2 p.1) * B p.2 p.1‖
      ≤ ∑ p : Fin d × Fin d, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => ‖A p.2 p.1‖)
    (fun p => ‖B p.2 p.1‖)
  calc _ ≤ (∑ p : Fin d × Fin d, ‖A p.2 p.1‖ * ‖B p.2 p.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- the Gram sum `∑ᵢⱼ |tr Kᵢ†Kⱼ|² ≤ (tr Φ*(1))²` -/
theorem sum_norm_trace_gram_sq_le :
    ∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2 ≤ (krausAdj K 1).trace.re ^ 2 := by
  have hs := re_trace_krausAdj_one K
  calc ∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2
      ≤ ∑ i, ∑ j, ((K i)ᴴ * K i).trace.re * ((K j)ᴴ * K j).trace.re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          norm_trace_conjTranspose_mul_sq_le _ _
    _ = (krausAdj K 1).trace.re ^ 2 := by rw [hs, sq, Finset.sum_mul_sum]

/-- Choi purity `d⁻² ∑ᵢⱼ |tr Kᵢ†Kⱼ|²` of a Kraus family -/
def choiPurity (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2) / (d : ℝ) ^ 2

theorem choiPurity_nonneg : 0 ≤ choiPurity K :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- `p ≤ (tr Φ*(1) / d)²` -/
theorem choiPurity_le_sq (hd : 0 < d) : choiPurity K ≤ ((krausAdj K 1).trace.re / d) ^ 2 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold choiPurity
  rw [div_pow]
  exact div_le_div_of_nonneg_right (sum_norm_trace_gram_sq_le K) (by positivity)

/-- `p ≤ 1` when `tr Φ*(1) = d` -/
theorem choiPurity_le_one (hd : 0 < d) (hL : (krausAdj K 1).trace.re = d) : choiPurity K ≤ 1 := by
  refine (choiPurity_le_sq K hd).trans ?_
  rw [hL, div_self (Nat.cast_pos.mpr hd).ne', one_pow]

end Rqc
