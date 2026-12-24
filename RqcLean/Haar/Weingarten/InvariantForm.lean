import RqcLean.Haar.Index
import RqcLean.Haar.Twirl2Operator
import RqcLean.Haar.Weingarten.AllDegrees
import RqcLean.Matrix.PartialTrace

/-!
# Sesquilinear forms and functionals on `End (ℂ^ι ⊗ ℂ^ι)` invariant under `Z ↦ (U ⊗ U) Z (U ⊗ U)ᴴ`

Let `F = swapOp` be the swap of `ℂ^ι ⊗ ℂ^ι`. For `ε = ± 1` the matrices `Z` with `F Z = Z F = ε Z` and vanishing partial
trace (`IsTracelessSym ε Z`) form an irreducible representation of `U(ι)`, or `0`. The consequences of Schur's lemma for
an invariant sesquilinear form and an invariant functional are proved here from the first fundamental theorem
(`exists_eq_sum_permOp`), in degrees four and two, without representation theory.

## Main results

* `exists_apply_eq_sum_perm`: the first fundamental theorem for an arbitrary finite index type, entrywise;
* `exists_form_eq_mul_trace`: an invariant sesquilinear form `h` satisfies `h Z Z' = w ε ε' * tr (Zᴴ Z')` for `Z`, `Z'`
  of symmetry type `ε`, `ε'`;
* `invariant_form_scalar`: `h` is a scalar multiple of the trace form on the symmetric type, a scalar multiple of it on
  the antisymmetric type, and zero between the two;
* `invariant_functional_eq_zero`: an invariant linear functional vanishes on `Z` with `tr Z = tr (F Z) = 0`.
-/

open Matrix Kronecker

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The first fundamental theorem for any index type -/

/-- **First fundamental theorem**, entrywise and for any finite index type: a matrix that commutes with all `U^{⊗k}` is
a combination of the permutation operators. -/
theorem exists_apply_eq_sum_perm {k : ℕ} (R : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (hR : ∀ U : UGι ι, tpowι k (U : Matrix ι ι ℂ) * R = R * tpowι k (U : Matrix ι ι ℂ)) :
    ∃ c : Equiv.Perm (Fin k) → ℂ, ∀ i j, R i j = ∑ σ, c σ * if j = i ∘ σ then 1 else 0 := by
  let e := Fintype.equivFin ι
  let f : (Fin k → Fin (Fintype.card ι)) ≃ (Fin k → ι) := (Equiv.refl _).arrowCongr e.symm
  have hf : ∀ i, f i = e.symm ∘ i := fun i => rfl
  have hcomm : Weingarten.InCommutant (Fintype.card ι) k (R.submatrix f f) := by
    intro U
    have h := congrArg (fun M => M.submatrix f f) (hR (reindexUG e.symm U))
    have ht : (tpowι k ((reindexUG e.symm U : UGι ι) : Matrix ι ι ℂ)).submatrix f f
        = Weingarten.tpow k (U : Matrix _ _ ℂ) := by
      ext i j
      simp [tpowι_apply, Weingarten.tpow_apply, coe_reindexUG, hf]
    simp only [← Matrix.submatrix_mul_equiv _ _ f f f, ht] at h
    exact h
  obtain ⟨c, hc⟩ := Weingarten.exists_eq_sum_permOp hcomm
  refine ⟨c, fun i j => ?_⟩
  have h := congrFun (congrFun hc (f.symm i)) (f.symm j)
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_apply, Weingarten.permOp_apply, smul_eq_mul]
  congr 1
  have : f.symm i ∘ σ = f.symm (i ∘ σ) := rfl
  simp only [this, f.symm.injective.eq_iff]

/-! ## Symmetry types -/

/-- `F Z = Z F = ε Z` for the swap `F`, and the partial trace of `Z` vanishes. -/
def IsTracelessSym (ε : ℂ) (Z : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
  swapOp * Z = ε • Z ∧ Z * swapOp = ε • Z ∧ ptraceRight Z = 0

namespace IsTracelessSym

variable {ε ε' : ℂ} {Z Z' : Matrix (ι × ι) (ι × ι) ℂ}

theorem row (h : IsTracelessSym ε Z) (a b : ι) (y : ι × ι) : Z (b, a) y = ε * Z (a, b) y := by
  have := congrFun (congrFun h.1 (a, b)) y
  rwa [twirl2op_swapOp_mul_apply] at this

theorem col (h : IsTracelessSym ε Z) (x : ι × ι) (a b : ι) : Z x (b, a) = ε * Z x (a, b) := by
  have := congrFun (congrFun h.2.1 x) (a, b)
  rwa [twirl2op_mul_swapOp_apply] at this

/-- all four partial traces vanish -/
theorem trace_right_right (h : IsTracelessSym ε Z) (a b : ι) : ∑ k, Z (a, k) (b, k) = 0 :=
  congrFun (congrFun h.2.2 a) b

theorem trace_left_right (h : IsTracelessSym ε Z) (a b : ι) : ∑ k, Z (k, a) (b, k) = 0 := by
  simp only [h.row a _, ← Finset.mul_sum, h.trace_right_right, mul_zero]

theorem trace_right_left (h : IsTracelessSym ε Z) (a b : ι) : ∑ k, Z (a, k) (k, b) = 0 := by
  simp only [h.col _ b _, ← Finset.mul_sum, h.trace_right_right, mul_zero]

theorem trace_left_left (h : IsTracelessSym ε Z) (a b : ι) : ∑ k, Z (k, a) (k, b) = 0 := by
  simp only [h.row a _, ← Finset.mul_sum, h.trace_right_left, mul_zero]

/-- the symmetric and the antisymmetric type are orthogonal -/
theorem trace_eq_zero (h : IsTracelessSym ε Z) (h' : IsTracelessSym ε' Z') (hε : star ε * ε' ≠ 1) :
    (Zᴴ * Z').trace = 0 := by
  have key : (Zᴴ * Z').trace = star ε * ε' * (Zᴴ * Z').trace := by
    calc (Zᴴ * Z').trace = ∑ y, ∑ x : ι × ι, star (Z x y) * Z' x y := by
          simp [Matrix.trace, Matrix.mul_apply]
      _ = ∑ y, ∑ x : ι × ι, star (Z x.swap y) * Z' x.swap y :=
          Finset.sum_congr rfl fun y _ =>
            ((Equiv.prodComm ι ι).sum_comp fun x => star (Z x y) * Z' x y).symm
      _ = ∑ y, ∑ x : ι × ι, star ε * ε' * (star (Z x y) * Z' x y) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [Prod.swap, h.row x.1 x.2 y, h'.row x.1 x.2 y, star_mul']
          ring
      _ = _ := by simp [Matrix.trace, Matrix.mul_apply, Finset.mul_sum]
  by_contra hne
  exact hε (mul_right_cancel₀ hne (by rw [one_mul]; exact key.symm))

end IsTracelessSym

/-! ## Contractions -/

namespace InvariantForm

omit [DecidableEq ι] in
/-- a sum over `Fin 4 → ι` vanishes when the sum over one coordinate does -/
theorem sum_eq_zero_of_coord (f : (Fin 4 → ι) → ℂ) (l : Fin 4)
    (h : ∀ i, ∑ a, f (Function.update i l a) = 0) : ∑ i, f i = 0 := by
  rw [← (Equiv.funSplitAt l ι).symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hne : Nonempty ι
  · obtain ⟨a₀⟩ := hne
    rw [← h ((Equiv.funSplitAt l ι).symm (a₀, g))]
    refine Finset.sum_congr rfl fun a _ => congrArg f ?_
    ext m
    by_cases hm : m = l
    · subst hm; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, hm]
  · exact Finset.sum_eq_zero fun a _ => (hne ⟨a⟩).elim

/-- the pairs of indices, as one index in `Fin 4 → ι` -/
def quad : (ι × ι) × (ι × ι) ≃ (Fin 4 → ι) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun i := ((i 0, i 1), (i 2, i 3))
  left_inv _ := rfl
  right_inv i := by ext m; fin_cases m <;> rfl

omit [DecidableEq ι] in
/-- sums over four indices as sums over two pairs -/
theorem sum_quad (f : (Fin 4 → ι) → ℂ) : ∑ i, f i = ∑ p : ι × ι, ∑ q : ι × ι, f (quad (p, q)) := by
  rw [← quad.sum_comp, Fintype.sum_prod_type]

/-- the contraction of `conj Z ⊗ Z'` along a permutation -/
def contr (σ : Equiv.Perm (Fin 4)) (Z Z' : Matrix (ι × ι) (ι × ι) ℂ) : ℂ :=
  ∑ i : Fin 4 → ι, star (Z (i 2, i 3) (i (σ 2), i (σ 3))) * Z' (i (σ 0), i (σ 1)) (i 0, i 1)

/-- the value of `contr σ` on given symmetry types, relative to the trace form -/
def contrWeight (σ : Equiv.Perm (Fin 4)) (ε ε' : ℂ) : ℂ :=
  if σ 0 = 0 ∨ σ 0 = 1 ∨ σ 1 = 0 ∨ σ 1 = 1 then 0
  else (if σ 0 = 3 then ε' else 1) * (if σ 2 = 1 then star ε else 1)

omit [DecidableEq ι] in
/-- the contraction that pairs all indices of `Z` with those of `Z'` is the trace form -/
theorem contr_id (Z Z' : Matrix (ι × ι) (ι × ι) ℂ) :
    ∑ i : Fin 4 → ι, star (Z (i 2, i 3) (i 0, i 1)) * Z' (i 2, i 3) (i 0, i 1) = (Zᴴ * Z').trace := by
  rw [sum_quad]
  simp only [quad, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rfl

/-- contractions of matrices of given symmetry types: zero if a partial trace of `Z'` occurs, else `±` the trace form -/
theorem contr_eq (σ : Equiv.Perm (Fin 4)) {ε ε' : ℂ} {Z Z' : Matrix (ι × ι) (ι × ι) ℂ}
    (hZ : IsTracelessSym ε Z) (hZ' : IsTracelessSym ε' Z') :
    contr σ Z Z' = contrWeight σ ε ε' * (Zᴴ * Z').trace := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  unfold contr contrWeight
  split_ifs with h h1 h2 h2
  · rw [zero_mul]
    rcases h with h | h | h | h
    · refine sum_eq_zero_of_coord _ 0 fun i => ?_
      rw [h] at h01 h02 h03
      simp only [h, Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
        Function.update_of_ne h03.symm, Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
        Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide), ← Finset.mul_sum, hZ'.trace_left_left, mul_zero]
    · refine sum_eq_zero_of_coord _ 1 fun i => ?_
      rw [h] at h01 h02 h03
      simp only [h, Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
        Function.update_of_ne h03.symm, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide),
        Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide), ← Finset.mul_sum, hZ'.trace_left_right, mul_zero]
    · refine sum_eq_zero_of_coord _ 0 fun i => ?_
      rw [h] at h01 h12 h13
      simp only [h, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h12.symm,
        Function.update_of_ne h13.symm, Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
        Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide), ← Finset.mul_sum, hZ'.trace_right_left, mul_zero]
    · refine sum_eq_zero_of_coord _ 1 fun i => ?_
      rw [h] at h01 h12 h13
      simp only [h, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h12.symm,
        Function.update_of_ne h13.symm, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide),
        Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide), ← Finset.mul_sum, hZ'.trace_right_right, mul_zero]
  all_goals
    rw [← contr_id, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
  · have e1 : σ 1 = 2 := by omega
    have e3 : σ 3 = 0 := by omega
    rw [h1, e1, h2, e3, hZ.col _ (i 0) (i 1), hZ'.row (i 2) (i 3), star_mul']
    ring
  · have e1 : σ 1 = 2 := by omega
    have e2 : σ 2 = 0 := by omega
    have e3 : σ 3 = 1 := by omega
    rw [h1, e1, e2, e3, hZ'.row (i 2) (i 3)]
    ring
  · have e0 : σ 0 = 2 := by omega
    have e1 : σ 1 = 3 := by omega
    have e3 : σ 3 = 0 := by omega
    rw [e0, e1, h2, e3, hZ.col _ (i 0) (i 1), star_mul']
    ring
  · have e0 : σ 0 = 2 := by omega
    have e1 : σ 1 = 3 := by omega
    have e2 : σ 2 = 0 := by omega
    have e3 : σ 3 = 1 := by omega
    rw [e0, e1, e2, e3]
    ring

/-! ## Invariant sesquilinear forms -/

variable (h : Matrix (ι × ι) (ι × ι) ℂ →ₗ⋆[ℂ] Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℂ] ℂ)

/-- the matrix of a sesquilinear form, with the indices arranged for the commutant -/
def formMat : Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ :=
  Matrix.of fun i j => h (Matrix.single (i 2, i 3) (j 2, j 3) 1) (Matrix.single (j 0, j 1) (i 0, i 1) 1)

/-- a sesquilinear form in terms of its matrix -/
theorem form_expand (Z Z' : Matrix (ι × ι) (ι × ι) ℂ) :
    h Z Z' = ∑ i, ∑ j, star (Z (i 2, i 3) (j 2, j 3)) * Z' (j 0, j 1) (i 0, i 1) * formMat h i j := by
  have hs : ∀ M : Matrix (ι × ι) (ι × ι) ℂ, M = ∑ x, ∑ y, M x y • Matrix.single x y 1 := fun M => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  have e1 : ∀ A, h Z A = ∑ x, ∑ y, star (Z x y) * h (Matrix.single x y 1) A := fun A => by
    conv_lhs => rw [hs Z]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply]
  have e2 : ∀ A, h A Z' = ∑ u, ∑ w, Z' u w * h A (Matrix.single u w 1) := fun A => by
    conv_lhs => rw [hs Z']
    simp only [map_sum, map_smul, smul_eq_mul]
  have e3 : ∀ g : ι × ι → ι × ι → ι × ι → ι × ι → ℂ,
      ∑ x, ∑ y, ∑ u, ∑ w, g x y u w = ∑ w, ∑ x, ∑ u, ∑ y, g x y u w := fun g => by
    calc ∑ x, ∑ y, ∑ u, ∑ w, g x y u w = ∑ x, ∑ y, ∑ w, ∑ u, g x y u w :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x, ∑ w, ∑ y, ∑ u, g x y u w := Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ w, ∑ x, ∑ y, ∑ u, g x y u w := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp only [e1, e2, Finset.mul_sum]
  rw [e3, sum_quad]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
  rw [sum_quad]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

/-- the matrix of an invariant form commutes with `U^{⊗4}` -/
theorem formMat_comm
    (hinv : ∀ U ∈ Matrix.unitaryGroup ι ℂ, ∀ Z Z', h ((U ⊗ₖ U) * Z * (U ⊗ₖ U)ᴴ) ((U ⊗ₖ U) * Z' * (U ⊗ₖ U)ᴴ) = h Z Z')
    (U : UGι ι) : tpowι 4 (U : Matrix ι ι ℂ) * formMat h = formMat h * tpowι 4 (U : Matrix ι ι ℂ) := by
  have hconj : ∀ x y p q : ι × ι, (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ)) * Matrix.single x y 1
      * ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ))ᴴ : Matrix (ι × ι) (ι × ι) ℂ) p q
      = (U : Matrix ι ι ℂ) p.1 x.1 * (U : Matrix ι ι ℂ) p.2 x.2
        * star ((U : Matrix ι ι ℂ) q.1 y.1 * (U : Matrix ι ι ℂ) q.2 y.2) := by
    intro x y p q
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [Matrix.mul_single_apply_same, Matrix.kroneckerMap_apply]
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
    · simp
  have key : formMat h = (tpowι 4 (U : Matrix ι ι ℂ))ᴴ * formMat h * tpowι 4 (U : Matrix ι ι ℂ) := by
    ext i j
    have h1 : formMat h i j
        = h (Matrix.single (i 2, i 3) (j 2, j 3) 1) (Matrix.single (j 0, j 1) (i 0, i 1) 1) := rfl
    rw [h1, ← hinv U U.2, form_expand]
    simp only [hconj]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
    simp only [Matrix.conjTranspose_apply, tpowι_apply, Fin.prod_univ_four, star_mul', star_star]
    ring
  have hu := tpowι_mem_unitaryGroup 4 U
  conv_lhs => rw [key]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup hu, Matrix.one_mul]

end InvariantForm

open InvariantForm in
/-- An invariant sesquilinear form is a multiple of the trace form on matrices of given symmetry types. -/
theorem exists_form_eq_mul_trace (h : Matrix (ι × ι) (ι × ι) ℂ →ₗ⋆[ℂ] Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℂ] ℂ)
    (hinv : ∀ U ∈ Matrix.unitaryGroup ι ℂ, ∀ Z Z',
      h ((U ⊗ₖ U) * Z * (U ⊗ₖ U)ᴴ) ((U ⊗ₖ U) * Z' * (U ⊗ₖ U)ᴴ) = h Z Z') :
    ∃ w : ℂ → ℂ → ℂ, ∀ ε ε' Z Z', IsTracelessSym ε Z → IsTracelessSym ε' Z' →
      h Z Z' = w ε ε' * (Zᴴ * Z').trace := by
  obtain ⟨c, hc⟩ := exists_apply_eq_sum_perm (formMat h) (formMat_comm h hinv)
  refine ⟨fun ε ε' => ∑ σ, c σ * contrWeight σ ε ε', fun ε ε' Z Z' hZ hZ' => ?_⟩
  rw [form_expand, Finset.sum_mul]
  simp only [mul_assoc, ← contr_eq _ hZ hZ', hc, Finset.mul_sum, contr]
  rw [Finset.sum_comm (γ := Equiv.Perm (Fin 4))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (i ∘ σ) (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Function.comp_apply, ite_true]
  ring

/-- **Schur's lemma for the two traceless types.** An invariant sesquilinear form is a scalar `a` times the trace
form on the matrices with `F Z = Z F = Z` and vanishing partial trace, a scalar `b` times it on those with
`F Z = Z F = -Z` and vanishing partial trace, and zero between the two. -/
theorem invariant_form_scalar (h : Matrix (ι × ι) (ι × ι) ℂ →ₗ⋆[ℂ] Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℂ] ℂ)
    (hinv : ∀ U ∈ Matrix.unitaryGroup ι ℂ, ∀ Z Z',
      h ((U ⊗ₖ U) * Z * (U ⊗ₖ U)ᴴ) ((U ⊗ₖ U) * Z' * (U ⊗ₖ U)ᴴ) = h Z Z') :
    ∃ a b : ℂ,
      (∀ Z Z', IsTracelessSym 1 Z → IsTracelessSym 1 Z' → h Z Z' = a * (Zᴴ * Z').trace) ∧
      (∀ Z Z', IsTracelessSym (-1) Z → IsTracelessSym (-1) Z' → h Z Z' = b * (Zᴴ * Z').trace) ∧
      (∀ Z Z', IsTracelessSym 1 Z → IsTracelessSym (-1) Z' → h Z Z' = 0 ∧ h Z' Z = 0) := by
  obtain ⟨w, hw⟩ := exists_form_eq_mul_trace h hinv
  refine ⟨w 1 1, w (-1) (-1), hw 1 1, hw (-1) (-1), fun Z Z' hZ hZ' => ⟨?_, ?_⟩⟩
  · rw [hw _ _ _ _ hZ hZ', hZ.trace_eq_zero hZ' (by norm_num), mul_zero]
  · rw [hw _ _ _ _ hZ' hZ, hZ'.trace_eq_zero hZ (by norm_num), mul_zero]

/-! ## Invariant functionals -/

/-- An invariant linear functional vanishes on the matrices `Z` with `tr Z = tr (F Z) = 0`. -/
theorem invariant_functional_eq_zero (hd : 2 ≤ Fintype.card ι) (l : Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℂ] ℂ)
    (hinv : ∀ U ∈ Matrix.unitaryGroup ι ℂ, ∀ Z, l ((U ⊗ₖ U) * Z * (U ⊗ₖ U)ᴴ) = l Z)
    {Z : Matrix (ι × ι) (ι × ι) ℂ} (h1 : Z.trace = 0) (hF : (swapOp * Z).trace = 0) : l Z = 0 := by
  let T : Matrix (ι × ι) (ι × ι) ℂ := Matrix.of fun p q => l (Matrix.single q p 1)
  have hT : ∀ M, l M = (T * M).trace := fun M => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, T, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_one (M q p), ← smul_eq_mul, ← Matrix.smul_single, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hTinv : ∀ V : UGι ι, ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ)) * T
      * ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ))ᴴ = T := by
    intro V
    refine Matrix.ext_iff_trace_mul_right.mpr fun M => ?_
    have hV := hinv _ (conjTranspose_mem_unitaryGroup V.2) M
    rw [hT, hT, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose] at hV
    rw [← hV, Matrix.conjTranspose_kronecker, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  obtain ⟨x, y, hxy⟩ := eq_of_invariantι T hTinv hd
  rw [hT, hxy, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.one_mul, h1, hF, smul_zero, smul_zero, add_zero]

end Rqc

end
