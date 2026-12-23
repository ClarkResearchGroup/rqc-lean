import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import RqcLean.Matrix.Adjoint

/-!
# Two-factor cascades: equivariant states, finite laws and purified vectors

The interface of the two-block lift. A group `G` acts through a unitary representation `τ : G →* U(Y)`. A *state
family* `φ : G → H → ℂ` is a vector that depends on a group element. The element is drawn from a law with finite
support and is kept in superposition in a register.

Sources: `two-factor-cascade-strong-designs.pdf` (22 Dec 2026), section 4; Anthropic note 000117, "Two weak make one
strong, against quantum queries" (github.com/anthropics/crypto-notes, MIT / CC0), section 4 and the Lean files
`TwoWeak/Adaptive/{Equivariance, Purification, Isometry}.lean`, from which the decomposition into lemmas and some
short arguments are adapted.

## Main definitions

* `vecNormSq v = ∑ i, ‖v i‖²`.
* `repExt τ W g = τ g ⊗ 1` on `Y × W`.
* `coeffs τ`: the span of the matrix entries of `τ`; `IsCoeff τ φ`: every entry of `φ` is in it.
* `Equivariant φ`: `⟨φ (h g), φ (h g')⟩ = ⟨φ g, φ g'⟩`. This is the same as "for each `h` there is a unitary `S` with
  `φ (h g) = S φ g`"; the form with inner products needs no extension of an isometry to a unitary
  (`Equivariant.of_isometry` is the direction that is used).
* `FinLaw G I`: weights `wt i ≥ 0` with sum `1` and points `pt i : G`; `μ.avg f = ∑ i, wt i • f (pt i)`.
* `TestBound τ μ ν η`: every unit vector on `Y × W` and every effect give averages under `μ` and `ν` that differ by at
  most `η`.
* `μ.amp φ`: the amplitude matrix `A i m = √(wt m) φ (pt m) i`, so that `A Aᴴ` is the averaged state.
* `μ.purify V φ`: the vector `∑ m, √(wt m) φ (pt m) ⊗ V|m⟩` on `H × K`, for `V : Matrix K I ℂ`.
* `overlap μ ν W φ = Re ⟨μ-purification, (1 ⊗ W) ν-purification⟩`, linear in `W`.

## Main results

* `vecNormSq_purify`: `‖μ.purify V φ‖² = μ.avg ‖φ g‖²` for an isometry `V`.
* `purify_comm`: the registers of two factors can be attached in either order.
* `Equivariant.vecNormSq_eq`: `‖φ g‖ = ‖φ 1‖`.
* `Equivariant.vecNormSq_purify_sub`: `‖μ.purify R φ − ν.purify K φ‖² = 2 ‖φ 1‖² − 2 overlap μ ν (Rᴴ K) φ` for
  isometries `R`, `K`.
* `Equivariant.sumElim`, `IsCoeff.sumElim`, `vecNormSq_sumElim`, `overlap_sumElim` and the lemmas `*_smul`: the class of
  equivariant families with coefficients in `τ` is closed under direct sums and scaling, and the norm and the overlap
  are additive and quadratic.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc.Cascade

variable {G Y W H H' K K' I J : Type}

/-! ## Vectors -/

section Vec

variable [Fintype H] [Fintype H']

/-- The squared Euclidean norm of a vector. -/
def vecNormSq (v : H → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem vecNormSq_nonneg (v : H → ℂ) : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem star_dotProduct_self (v : H → ℂ) : star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem vecNormSq_eq_re (v : H → ℂ) : vecNormSq v = (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self, Complex.ofReal_re]

/-- `√(vecNormSq v)` is the norm of `EuclideanSpace ℂ H`. -/
theorem sqrt_vecNormSq (v : H → ℂ) : √(vecNormSq v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ H)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

/-- The triangle inequality for `√(vecNormSq ·)`. -/
theorem sqrt_vecNormSq_sub_le (u v w : H → ℂ) :
    √(vecNormSq (u - w)) ≤ √(vecNormSq (u - v)) + √(vecNormSq (v - w)) := by
  simp only [sqrt_vecNormSq, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem vecNormSq_sub_comm (u v : H → ℂ) : vecNormSq (u - v) = vecNormSq (v - u) := by
  simp only [vecNormSq, Pi.sub_apply, norm_sub_rev]

theorem vecNormSq_smul (c : ℂ) (v : H → ℂ) : vecNormSq (c • v) = ‖c‖ ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem vecNormSq_sumElim (v : H → ℂ) (v' : H' → ℂ) :
    vecNormSq (Sum.elim v v') = vecNormSq v + vecNormSq v' := by
  simp only [vecNormSq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- `‖u − v‖² = ‖u‖² + ‖v‖² − 2 Re ⟨u, v⟩`. -/
theorem vecNormSq_sub (u v : H → ℂ) :
    vecNormSq (u - v) = vecNormSq u + vecNormSq v - 2 * (star u ⬝ᵥ v).re := by
  have e : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
    rw [star_dotProduct v u, Complex.star_def, Complex.conj_re]
  simp only [vecNormSq_eq_re, star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
  linarith

/-- An isometry preserves inner products. -/
theorem star_mulVec_dotProduct_mulVec [DecidableEq H] {V : Matrix H' H ℂ} (hV : Vᴴ * V = 1) (u v : H → ℂ) :
    star (V *ᵥ u) ⬝ᵥ (V *ᵥ v) = star u ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec]

theorem vecNormSq_mulVec [DecidableEq H] {V : Matrix H' H ℂ} (hV : Vᴴ * V = 1) (v : H → ℂ) :
    vecNormSq (V *ᵥ v) = vecNormSq v := by
  rw [vecNormSq_eq_re, vecNormSq_eq_re, star_mulVec_dotProduct_mulVec hV]

end Vec

/-! ## The representation beside a workspace -/

section Rep

variable [Group G] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] (τ : G →* unitaryGroup Y ℂ)

/-- `τ g ⊗ 1` on `Y × W`. -/
def repExt (W : Type) [DecidableEq W] (g : G) : Matrix (Y × W) (Y × W) ℂ :=
  (τ g : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix W W ℂ)

omit [Fintype W] in
theorem repExt_one : repExt τ W 1 = 1 := by
  rw [repExt, map_one, OneMemClass.coe_one, one_kronecker_one]

theorem repExt_mul (g h : G) : repExt τ W (g * h) = repExt τ W g * repExt τ W h := by
  rw [repExt, repExt, repExt, ← mul_kronecker_mul, Matrix.mul_one, map_mul]; rfl

omit [Fintype W] in
theorem conjTranspose_repExt (g : G) : (repExt τ W g)ᴴ = repExt τ W g⁻¹ := by
  rw [repExt, repExt, conjTranspose_kronecker, conjTranspose_one, map_inv, coe_inv_unitaryGroup]

theorem conjTranspose_repExt_mul_self (g : G) : (repExt τ W g)ᴴ * repExt τ W g = 1 := by
  rw [conjTranspose_repExt, ← repExt_mul, inv_mul_cancel, repExt_one]

/-- The span of the matrix entries `g ↦ τ g a b`. -/
def coeffs : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun p : Y × Y => fun g => (τ g : Matrix Y Y ℂ) p.1 p.2)

theorem entry_mem_coeffs (a b : Y) : (fun g => (τ g : Matrix Y Y ℂ) a b) ∈ coeffs τ :=
  Submodule.subset_span ⟨(a, b), rfl⟩

theorem mem_coeffs_iff {f : G → ℂ} :
    f ∈ coeffs τ ↔ ∃ c : Y × Y → ℂ, ∀ g, f g = ∑ p, c p * (τ g : Matrix Y Y ℂ) p.1 p.2 := by
  rw [coeffs, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ⟨fun h g => ?_, fun h => funext fun g => ?_⟩
  · rw [← h, Finset.sum_apply]; rfl
  · rw [h, Finset.sum_apply]; rfl

/-- Every entry of `φ` is a linear combination of matrix entries of `τ`. -/
def IsCoeff (φ : G → H → ℂ) : Prop := ∀ i, (fun g => φ g i) ∈ coeffs τ

variable {τ}

theorem IsCoeff.smul {φ : G → H → ℂ} (h : IsCoeff τ φ) (c : ℂ) : IsCoeff τ fun g => c • φ g :=
  fun i => (coeffs τ).smul_mem c (h i)

theorem IsCoeff.sumElim {φ : G → H → ℂ} {φ' : G → H' → ℂ} (h : IsCoeff τ φ) (h' : IsCoeff τ φ') :
    IsCoeff τ fun g => Sum.elim (φ g) (φ' g) :=
  Sum.rec h h'

end Rep

/-! ## Equivariant state families -/

section Equivariant

variable [Group G] [Fintype H] [Fintype H']

/-- Left multiplication by a group element preserves the inner products of the family. -/
def Equivariant (φ : G → H → ℂ) : Prop :=
  ∀ h g g', star (φ (h * g)) ⬝ᵥ φ (h * g') = star (φ g) ⬝ᵥ φ g'

/-- If left multiplication acts on the family by isometries of `H`, then the family is equivariant. -/
theorem Equivariant.of_isometry [DecidableEq H] {φ : G → H → ℂ}
    (h : ∀ h, ∃ S : Matrix H H ℂ, Sᴴ * S = 1 ∧ ∀ g, φ (h * g) = S *ᵥ φ g) : Equivariant φ := by
  intro a g g'
  obtain ⟨S, hS, hφ⟩ := h a
  rw [hφ, hφ, star_mulVec_dotProduct_mulVec hS]

theorem equivariant_const (v : H → ℂ) : Equivariant fun _ : G => v := fun _ _ _ => rfl

theorem Equivariant.vecNormSq_eq {φ : G → H → ℂ} (h : Equivariant φ) (g : G) : vecNormSq (φ g) = vecNormSq (φ 1) := by
  rw [vecNormSq_eq_re, vecNormSq_eq_re, ← h g 1 1, mul_one]

theorem Equivariant.smul {φ : G → H → ℂ} (h : Equivariant φ) (c : ℂ) : Equivariant fun g => c • φ g := by
  intro a g g'
  simp only [star_smul, smul_dotProduct, dotProduct_smul, h a g g']

theorem Equivariant.sumElim {φ : G → H → ℂ} {φ' : G → H' → ℂ} (h : Equivariant φ) (h' : Equivariant φ') :
    Equivariant fun g => Sum.elim (φ g) (φ' g) := by
  intro a g g'
  have e := h a g g'
  have e' := h' a g g'
  simp only [dotProduct, Pi.star_apply] at e e'
  simp only [dotProduct, Pi.star_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, e, e']

end Equivariant

/-! ## Laws with finite support -/

/-- A probability law on `G` with finitely many points, indexed by `I`. Points may repeat and weights may vanish. -/
structure FinLaw (G I : Type) [Fintype I] where
  /-- The weights. -/
  wt : I → ℝ
  /-- The points. -/
  pt : I → G
  wt_nonneg : ∀ i, 0 ≤ wt i
  sum_wt : ∑ i, wt i = 1

namespace FinLaw

variable [Fintype I] (μ : FinLaw G I)

/-- The average of a function with values in a real vector space. -/
def avg {E : Type} [AddCommMonoid E] [Module ℝ E] (f : G → E) : E := ∑ i, μ.wt i • f (μ.pt i)

theorem avg_const {E : Type} [AddCommMonoid E] [Module ℝ E] (c : E) : (μ.avg fun _ => c) = c := by
  rw [avg, ← Finset.sum_smul, μ.sum_wt, one_smul]

theorem avg_re (f : G → ℂ) : (μ.avg f).re = μ.avg fun g => (f g).re := by
  simp only [avg, Complex.re_sum, Complex.smul_re]

theorem sqrt_mul_sqrt (i : I) : (√(μ.wt i) : ℂ) * √(μ.wt i) = μ.wt i := by
  exact_mod_cast Real.mul_self_sqrt (μ.wt_nonneg i)

/-! ### Amplitude matrices -/

/-- The amplitude matrix `A i m = √(wt m) φ (pt m) i`. -/
def amp (φ : G → H → ℂ) : Matrix H I ℂ := of fun i m => (√(μ.wt m) : ℂ) * φ (μ.pt m) i

theorem amp_apply (φ : G → H → ℂ) (i : H) (m : I) : μ.amp φ i m = (√(μ.wt m) : ℂ) * φ (μ.pt m) i := rfl

theorem amp_sub (φ ψ : G → H → ℂ) : μ.amp (fun g => φ g - ψ g) = μ.amp φ - μ.amp ψ := by
  ext i m; simp only [amp_apply, Matrix.sub_apply, Pi.sub_apply, mul_sub]

theorem amp_smul (c : ℂ) (φ : G → H → ℂ) : μ.amp (fun g => c • φ g) = c • μ.amp φ := by
  ext i m; simp only [amp_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem amp_mulVec [Fintype H] (M : Matrix H' H ℂ) (φ : G → H → ℂ) : μ.amp (fun g => M *ᵥ φ g) = M * μ.amp φ := by
  ext i m
  simp only [amp_apply, mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `A Aᴴ` is the averaged state `∑ m, wt m |φ (pt m)⟩⟨φ (pt m)|`. -/
theorem amp_mul_conjTranspose_apply (φ : G → H → ℂ) (i j : H) :
    (μ.amp φ * (μ.amp φ)ᴴ) i j = μ.avg fun g => φ g i * star (φ g j) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, amp_apply, avg, star_mul', Complex.real_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← μ.sqrt_mul_sqrt m, Complex.star_def, Complex.conj_ofReal]
  ring

/-- The expectation of `M` in the averaged state is the average of the expectations. -/
theorem trace_mul_amp_mul_conjTranspose [Fintype H] (M : Matrix H H ℂ) (φ : G → H → ℂ) :
    (M * (μ.amp φ * (μ.amp φ)ᴴ)).trace = μ.avg fun g => star (φ g) ⬝ᵥ (M *ᵥ φ g) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := M), amp_mul_conjTranspose_apply, avg, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum, Finset.smul_sum, Complex.real_smul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem trace_amp_mul_conjTranspose [Fintype H] (φ : G → H → ℂ) :
    (μ.amp φ * (μ.amp φ)ᴴ).trace.re = μ.avg fun g => vecNormSq (φ g) := by
  classical
  have h := μ.trace_mul_amp_mul_conjTranspose 1 φ
  rw [Matrix.one_mul] at h
  simp only [h, avg_re, one_mulVec, ← vecNormSq_eq_re]

/-! ### Purified vectors -/

/-- The vector `∑ m, √(wt m) φ (pt m) ⊗ V|m⟩`: the state `φ g` beside a register that holds `g` through `V`. -/
def purify (V : Matrix K I ℂ) (φ : G → H → ℂ) : H × K → ℂ :=
  fun p => ∑ m, V p.2 m * ((√(μ.wt m) : ℂ) * φ (μ.pt m) p.1)

theorem purify_apply (V : Matrix K I ℂ) (φ : G → H → ℂ) (p : H × K) :
    μ.purify V φ p = ∑ m, V p.2 m * ((√(μ.wt m) : ℂ) * φ (μ.pt m) p.1) := rfl

theorem purify_eq_amp (V : Matrix K I ℂ) (φ : G → H → ℂ) (p : H × K) :
    μ.purify V φ p = (μ.amp φ * Vᵀ) p.1 p.2 := by
  simp only [purify_apply, Matrix.mul_apply, amp_apply, transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem purify_sub (V : Matrix K I ℂ) (φ ψ : G → H → ℂ) :
    μ.purify V (fun g => φ g - ψ g) = μ.purify V φ - μ.purify V ψ := by
  funext p; simp only [purify_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem purify_smul (V : Matrix K I ℂ) (c : ℂ) (φ : G → H → ℂ) :
    μ.purify V (fun g => c • φ g) = c • μ.purify V φ := by
  funext p
  simp only [purify_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A fixed matrix on `H` acts on the purified vector as `M ⊗ 1`. -/
theorem purify_mulVec [Fintype H] [Fintype K] [DecidableEq K] (V : Matrix K I ℂ) (M : Matrix H' H ℂ)
    (φ : G → H → ℂ) : μ.purify V (fun g => M *ᵥ φ g) = (M ⊗ₖ (1 : Matrix K K ℂ)) *ᵥ μ.purify V φ := by
  funext p
  simp only [purify_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The registers of two independent factors can be attached in either order. -/
theorem purify_comm [Fintype J] (ν : FinLaw G J) (V : Matrix K I ℂ) (V' : Matrix K' J ℂ) (u : G → G → H → ℂ)
    (i : H) (k : K) (k' : K') :
    μ.purify V (fun g => ν.purify V' (u g)) ((i, k'), k) =
      ν.purify V' (fun g' => μ.purify V fun g => u g g') ((i, k), k') := by
  simp only [purify_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The inner product of two purified vectors, seen through `Vᴴ V'` on the registers. -/
theorem star_purify_dotProduct_purify [Fintype H] [Fintype K] [Fintype J] (ν : FinLaw G J) (V : Matrix K I ℂ)
    (V' : Matrix K J ℂ) (φ ψ : G → H → ℂ) :
    star (μ.purify V φ) ⬝ᵥ ν.purify V' ψ = ∑ m, ∑ j, (Vᴴ * V') m j * ((μ.amp φ)ᴴ * ν.amp ψ) m j := by
  have key (i : H) (k : K) : star (μ.purify V φ (i, k)) * ν.purify V' ψ (i, k) =
      ∑ m, ∑ j, star (V k m) * V' k j * (star (μ.amp φ i m) * ν.amp ψ i j) := by
    rw [purify_apply, purify_apply, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', amp_apply, amp_apply]
    ring
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, key, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul_sum]
  calc _ = ∑ i, ∑ m, ∑ k, ∑ j, star (V k m) * V' k j * (star (μ.amp φ i m) * ν.amp ψ i j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ m, ∑ j, ∑ k, star (V k m) * V' k j * (star (μ.amp φ i m) * ν.amp ψ i j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ j, ∑ k, star (V k m) * V' k j * (star (μ.amp φ i m) * ν.amp ψ i j) := Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ i, ∑ k, star (V k m) * V' k j * (star (μ.amp φ i m) * ν.amp ψ i j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- For an isometry `V` the inner product of two purified vectors is the average inner product. -/
theorem star_purify_dotProduct_purify_self [Fintype H] [Fintype K] [DecidableEq I] {V : Matrix K I ℂ} (hV : Vᴴ * V = 1)
    (φ ψ : G → H → ℂ) :
    star (μ.purify V φ) ⬝ᵥ μ.purify V ψ = μ.avg fun g => star (φ g) ⬝ᵥ ψ g := by
  rw [star_purify_dotProduct_purify, hV]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, avg,
    Matrix.mul_apply, conjTranspose_apply, amp_apply, dotProduct, Pi.star_apply, Finset.smul_sum, Complex.real_smul,
    star_mul']
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← μ.sqrt_mul_sqrt m, Complex.star_def, Complex.conj_ofReal]
  ring

/-- `‖μ.purify V φ‖²` is the average of `‖φ g‖²`, for an isometry `V`. -/
theorem vecNormSq_purify [Fintype H] [Fintype K] [DecidableEq I] {V : Matrix K I ℂ} (hV : Vᴴ * V = 1)
    (φ : G → H → ℂ) : vecNormSq (μ.purify V φ) = μ.avg fun g => vecNormSq (φ g) := by
  rw [vecNormSq_eq_re, star_purify_dotProduct_purify_self μ hV, avg_re]
  simp only [← vecNormSq_eq_re]

end FinLaw

theorem Equivariant.vecNormSq_purify [Group G] [Fintype H] [Fintype K] [Fintype I] [DecidableEq I] {φ : G → H → ℂ}
    (h : Equivariant φ) (μ : FinLaw G I) {V : Matrix K I ℂ} (hV : Vᴴ * V = 1) :
    vecNormSq (μ.purify V φ) = vecNormSq (φ 1) := by
  simp only [μ.vecNormSq_purify hV, h.vecNormSq_eq, μ.avg_const]

/-! ## The overlap of two purifications -/

section Overlap

variable [Fintype H] [Fintype H'] [Fintype I] [Fintype J] (μ : FinLaw G I) (ν : FinLaw G J)

/-- `Re ⟨μ-purification of φ, (1 ⊗ W) ν-purification of φ⟩`. -/
def overlap (W : Matrix I J ℂ) (φ : G → H → ℂ) : ℝ :=
  (∑ m, ∑ j, W m j * ((μ.amp φ)ᴴ * ν.amp φ) m j).re

/-- `overlap` is affine (indeed linear) in `W`. -/
theorem overlap_mix (a b : ℝ) (W W' : Matrix I J ℂ) (φ : G → H → ℂ) :
    overlap μ ν (a • W + b • W') φ = a * overlap μ ν W φ + b * overlap μ ν W' φ := by
  simp only [overlap, Complex.re_sum, Matrix.add_apply, Matrix.smul_apply, add_mul, smul_mul_assoc, Complex.add_re,
    Complex.smul_re, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem overlap_smul (W : Matrix I J ℂ) (c : ℂ) (φ : G → H → ℂ) :
    overlap μ ν W (fun g => c • φ g) = ‖c‖ ^ 2 * overlap μ ν W φ := by
  have e : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [overlap, overlap, ← Complex.re_ofReal_mul]
  congr 1
  simp only [FinLaw.amp_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by
    linear_combination W m j * ((μ.amp φ)ᴴ * ν.amp φ) m j * e

theorem overlap_sumElim (W : Matrix I J ℂ) (φ : G → H → ℂ) (φ' : G → H' → ℂ) :
    overlap μ ν W (fun g => Sum.elim (φ g) (φ' g)) = overlap μ ν W φ + overlap μ ν W φ' := by
  simp only [overlap, ← Complex.add_re, ← Finset.sum_add_distrib, ← mul_add, Matrix.mul_apply, conjTranspose_apply,
    FinLaw.amp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem continuous_overlap (φ : G → H → ℂ) : Continuous fun W : Matrix I J ℂ => overlap μ ν W φ := by
  unfold overlap; fun_prop

/-- The distance of two purifications of an equivariant family, in terms of their overlap. -/
theorem Equivariant.vecNormSq_purify_sub [Group G] [Fintype K] [DecidableEq I] [DecidableEq J] {φ : G → H → ℂ}
    (h : Equivariant φ) {V : Matrix K I ℂ} {V' : Matrix K J ℂ} (hV : Vᴴ * V = 1) (hV' : V'ᴴ * V' = 1) :
    vecNormSq (μ.purify V φ - ν.purify V' φ) = 2 * vecNormSq (φ 1) - 2 * overlap μ ν (Vᴴ * V') φ := by
  rw [vecNormSq_sub, h.vecNormSq_purify μ hV, h.vecNormSq_purify ν hV', μ.star_purify_dotProduct_purify ν, overlap]
  ring

end Overlap

/-! ## The test bound -/

/-- Every test of `τ` with a workspace, a unit input vector and an effect has averages under `μ` and `ν` that differ by
at most `η`. -/
def TestBound [Group G] [Fintype Y] [DecidableEq Y] [Fintype I] [Fintype J] (τ : G →* unitaryGroup Y ℂ)
    (μ : FinLaw G I) (ν : FinLaw G J) (η : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (ψ : Y × W → ℂ), vecNormSq ψ = 1 →
    ∀ M : Matrix (Y × W) (Y × W) ℂ, M.PosSemidef → (1 - M).PosSemidef →
      |(μ.avg fun g => (star (repExt τ W g *ᵥ ψ) ⬝ᵥ (M *ᵥ (repExt τ W g *ᵥ ψ))).re) -
        ν.avg fun g => (star (repExt τ W g *ᵥ ψ) ⬝ᵥ (M *ᵥ (repExt τ W g *ᵥ ψ))).re| ≤ η

end Rqc.Cascade
