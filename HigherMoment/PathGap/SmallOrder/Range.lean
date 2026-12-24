import PathGap.Twirl
import PathGap.SmallOrder.Defs
import RqcLean.Haar.Weingarten.FormulaIndex

/-!
# The transfer matrix of two overlapping edge twirls

On three sites the operators on `t` copies are spanned by the products `tri A B C` of an operator on each site. For
`t ≤ q²` the Weingarten formula on two sites gives the two edge twirls on such products, and the map `transfer` of
`SmallOrder/Defs.lean` is the matrix of `E₁ E₀` on the range of `xi`, the span of `|α⟩ ⊗ |β⟩ ⊗ |β⟩`.

## Main results

* `edgeTwirl_zero_tri`, `edgeTwirl_one_tri`: the two edge twirls on `tri A B C`;
* **`edgeTwirl_edgeTwirl_xi`**: `E₁ E₀ (xi X) = xi (transferC q t X)`;
* `edgeTwirl_one_xi`: `E₁` fixes the range of `xi`;
* **`edgeTwirl_edgeTwirl_mem_range`**: `E₁ E₀` maps every operator into the range of `xi`;
* `sum_mul_permOp_of_xi_eq_zero`, `transferC_eq_zero_of_xi_eq_zero`: the kernel of `xi`, on which the transfer map
  vanishes.
-/

open Matrix MeasureTheory Equiv Rqc Rqc.Weingarten
open scoped Kronecker

noncomputable section

namespace PathGap

variable {q t : ℕ}

/-! ## Products over the three sites -/

/-- Operators on `t` copies of one site. -/
abbrev SiteOp (q t : ℕ) := Matrix (Idx q t) (Idx q t) ℂ

/-- The product `A ⊗ B ⊗ C` of operators on `t` copies of the sites `0, 1, 2`. -/
def tri (A B C : SiteOp q t) : Op 3 q t :=
  Matrix.of fun x y => A (fun c => x c 0) (fun c => y c 0) * B (fun c => x c 1) (fun c => y c 1) *
    C (fun c => x c 2) (fun c => y c 2)

/-- The product `A ⊗ B` of operators on `t` copies of the two sites of an edge. -/
def duo (A B : SiteOp q t) : Matrix (Fin t → Fin q × Fin q) (Fin t → Fin q × Fin q) ℂ :=
  Matrix.of fun x y => A (fun c => (x c).1) (fun c => (y c).1) * B (fun c => (x c).2) (fun c => (y c).2)

theorem permOpι_eq_duo (σ : Perm (Fin t)) : permOpι (Fin q × Fin q) σ = duo (permOp q σ) (permOp q σ) := by
  ext x y
  simp only [permOpι_apply, duo, Matrix.of_apply, permOp_apply, ← ite_and, mul_ite, mul_one, mul_zero]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff, Function.comp_apply, Prod.ext_iff, forall_and]
  exact and_comm

theorem trace_duo (A B A' B' : SiteOp q t) :
    ((duo A B)ᴴ * duo A' B').trace = (Aᴴ * A').trace * (Bᴴ * B').trace := by
  let E : (Fin t → Fin q × Fin q) ≃ Idx q t × Idx q t := Equiv.arrowProdEquivProdArrow _ _ _
  have h : ∀ A B : SiteOp q t, duo A B = (A ⊗ₖ B).submatrix E E := fun _ _ => rfl
  rw [h, h, conjTranspose_submatrix, submatrix_mul_equiv]
  refine (trace_reindex_equiv E.symm ((A ⊗ₖ B)ᴴ * (A' ⊗ₖ B'))).trans ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker]

/-- The site off the edge `(i, i + 1)` of three sites. -/
def offSite (i : Fin (3 - 1)) : Fin 3 := if i.1 = 0 then 2 else 0

private theorem offSite_spec : ∀ (i : Fin (3 - 1)) (k : Fin 3), (k ≠ siteL i ∧ k ≠ siteR i) ↔ k = offSite i := by
  decide

/-- `t` copies of three sites as `t` copies of an edge and `t` copies of the third site. -/
def splitOff (i : Fin (3 - 1)) : (Fin t → Reg 3 q) ≃ (Fin t → Fin q × Fin q) × Idx q t where
  toFun x := (fun c => (x c (siteL i), x c (siteR i)), fun c => x c (offSite i))
  invFun p c k := if k = siteL i then (p.1 c).1 else if k = siteR i then (p.1 c).2 else p.2 c
  left_inv x := by
    funext c k
    dsimp only
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rw [(offSite_spec i k).1 ⟨h1, h2⟩]
  right_inv p := by
    have h := (offSite_spec i (offSite i)).2 rfl
    refine Prod.ext (funext fun c => Prod.ext ?_ ?_) (funext fun c => ?_) <;>
      simp [(siteL_ne_siteR i).symm, h.1, h.2]

/-- An operator on `t` copies of an edge times a fixed operator `C` on the third site. -/
def edgeOp (i : Fin (3 - 1)) (C : SiteOp q t) :
    Matrix (Fin t → Fin q × Fin q) (Fin t → Fin q × Fin q) ℂ →ₗ[ℂ] Op 3 q t where
  toFun Z := (Z ⊗ₖ C).submatrix (splitOff i) (splitOff i)
  map_add' Z Z' := by rw [add_kronecker]; rfl
  map_smul' c Z := by rw [smul_kronecker]; rfl

theorem edgeOp_apply (i : Fin (3 - 1)) (C : SiteOp q t) (Z : Matrix (Fin t → Fin q × Fin q) _ ℂ) :
    edgeOp i C Z = (Z ⊗ₖ C).submatrix (splitOff i) (splitOff i) := rfl

theorem edgeOp_one_duo (A B C : SiteOp q t) : edgeOp (1 : Fin (3 - 1)) A (duo B C) = tri A B C := by
  ext x y
  change B _ _ * C _ _ * A _ _ = A _ _ * B _ _ * C _ _
  rw [mul_assoc (A _ _), mul_comm (A _ _)]
  rfl

theorem tpowι_gateAt (i : Fin (3 - 1)) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    tpowι t (gateAt (n := 3) i u) =
      (tpowι t u ⊗ₖ (1 : SiteOp q t)).submatrix (splitOff i) (splitOff i) := by
  ext x y
  have h : ∀ c, (∀ k, k ≠ siteL i → k ≠ siteR i → x c k = y c k) ↔ x c (offSite i) = y c (offSite i) := fun c =>
    ⟨fun h => h _ ((offSite_spec i _).2 rfl).1 ((offSite_spec i _).2 rfl).2,
      fun h k h1 h2 => by rw [(offSite_spec i k).1 ⟨h1, h2⟩]; exact h⟩
  have h1 : (1 : SiteOp q t) (fun c => x c (offSite i)) (fun c => y c (offSite i)) =
      ∏ c, if x c (offSite i) = y c (offSite i) then 1 else 0 := by
    rw [← tpowι_one (ι := Fin q) t]
    simp only [tpowι_apply, Matrix.one_apply]
  change ∏ c, gateAt i u (x c) (y c) = (∏ c, u (x c (siteL i), x c (siteR i)) (y c (siteL i), y c (siteR i))) *
    (1 : SiteOp q t) (fun c => x c (offSite i)) (fun c => y c (offSite i))
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [gateAt, Matrix.of_apply, h, mul_ite, mul_one, mul_zero]

/-- The edge twirl acts on the edge factor. -/
theorem edgeTwirl_edgeOp (i : Fin (3 - 1)) (C : SiteOp q t) (Z : Matrix (Fin t → Fin q × Fin q) _ ℂ) :
    edgeTwirl q t i (edgeOp i C Z) =
      edgeOp i C (groupTwirl (haarι (Fin q × Fin q)) (tpowRepι t (Fin q × Fin q)) Z) := by
  refine (map_groupTwirl (haarι (Fin q × Fin q)) (σ := (tpowRepι t (Reg 3 q)).comp (gateRep i)) (edgeOp i C)
    (fun u X => ?_) Z).symm
  change edgeOp i C (tpowι t _ * X * (tpowι t _)ᴴ) = tpowι t (gateAt i _) * edgeOp i C X * (tpowι t (gateAt i _))ᴴ
  rw [tpowι_gateAt, edgeOp_apply, edgeOp_apply, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]

/-- The twirl on the edge factor, by the Weingarten formula. -/
theorem edgeTwirl_edgeOp_duo (ht : t ≤ q ^ 2) (i : Fin (3 - 1)) (A B C : SiteOp q t) :
    edgeTwirl q t i (edgeOp i C (duo A B)) = ∑ π, (∑ σ, Wg (q ^ 2) t π σ *
      (((permOp q σ)ᴴ * A).trace * ((permOp q σ)ᴴ * B).trace)) • edgeOp i C (duo (permOp q π) (permOp q π)) := by
  have e : Fin q × Fin q ≃ Fin (q ^ 2) := finProdFinEquiv.trans (finCongr (sq q).symm)
  rw [edgeTwirl_edgeOp, groupTwirl_tpowRepι_eq_sum e ht, map_sum]
  simp only [map_smul, permOpι_eq_duo, trace_duo]

/-- The twirl on the edge `(0, 1)` of a product operator. -/
theorem edgeTwirl_zero_tri (ht : t ≤ q ^ 2) (A B C : SiteOp q t) :
    edgeTwirl q t (n := 3) 0 (tri A B C) = ∑ π, (∑ σ, Wg (q ^ 2) t π σ *
      (((permOp q σ)ᴴ * A).trace * ((permOp q σ)ᴴ * B).trace)) • tri (permOp q π) (permOp q π) C :=
  edgeTwirl_edgeOp_duo ht 0 A B C

/-- The twirl on the edge `(1, 2)` of a product operator. -/
theorem edgeTwirl_one_tri (ht : t ≤ q ^ 2) (A B C : SiteOp q t) :
    edgeTwirl q t (n := 3) 1 (tri A B C) = ∑ π, (∑ σ, Wg (q ^ 2) t π σ *
      (((permOp q σ)ᴴ * B).trace * ((permOp q σ)ᴴ * C).trace)) • tri A (permOp q π) (permOp q π) := by
  simp only [← edgeOp_one_duo]
  exact edgeTwirl_edgeOp_duo ht 1 B C A

/-! ## The transfer map -/

/-- Matrices indexed by the permutations of `t` copies. -/
abbrev PermMat (t : ℕ) := Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ

/-- `X ↦ ∑ X α β |α⟩ ⊗ |β⟩ ⊗ |β⟩`. -/
def xi (q t : ℕ) : PermMat t →ₗ[ℂ] Op 3 q t where
  toFun X := ∑ α, ∑ β, X α β • tri (permOp q α) (permOp q β) (permOp q β)
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp only [Matrix.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem xi_apply (X : PermMat t) :
    xi q t X = ∑ α, ∑ β, X α β • tri (permOp q α) (permOp q β) (permOp q β) := rfl

theorem xi_single (α β : Perm (Fin t)) :
    xi q t (Matrix.single α β 1) = tri (permOp q α) (permOp q β) (permOp q β) := by
  rw [xi_apply, Finset.sum_eq_single α, Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · simp

/-- The transfer map over `ℂ`, with the matrices `gram q t` and `Wg (q²) t` of the Weingarten calculus. -/
def transferC (q t : ℕ) : PermMat t →ₗ[ℂ] PermMat t where
  toFun X := (((Wg (q ^ 2) t * ((gram q t * X) ⊙ gram q t)) * gram q t) ⊙ gram q t) * Wg (q ^ 2) t
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_hadamard]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_hadamard, RingHom.id_apply]

theorem transferC_apply (X : PermMat t) : transferC q t X =
    (((Wg (q ^ 2) t * ((gram q t * X) ⊙ gram q t)) * gram q t) ⊙ gram q t) * Wg (q ^ 2) t := rfl

/-- The first edge twirl on the range of `xi`. -/
theorem edgeTwirl_zero_xi (ht : t ≤ q ^ 2) (X : PermMat t) :
    edgeTwirl q t (n := 3) 0 (xi q t X) = ∑ π, ∑ β, (Wg (q ^ 2) t * ((gram q t * X) ⊙ gram q t)) π β •
      tri (permOp q π) (permOp q π) (permOp q β) := by
  rw [xi_apply, ← edgeTwirlL_apply]
  simp only [map_sum, map_smul]
  simp only [edgeTwirlL_apply, edgeTwirl_zero_tri ht, ← gram_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Perm (Fin t)))) (t := Finset.univ)
    (f := fun π β => (Wg (q ^ 2) t * ((gram q t * X) ⊙ gram q t)) π β •
      tri (permOp q π) (permOp q π) (permOp q β))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.hadamard_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The transfer map is the matrix of `E₁ E₀` on the span of the vectors `|α⟩ ⊗ |β⟩ ⊗ |β⟩`.** -/
theorem edgeTwirl_edgeTwirl_xi (ht : t ≤ q ^ 2) (X : PermMat t) :
    edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 (xi q t X)) = xi q t (transferC q t X) := by
  rw [edgeTwirl_zero_xi ht, transferC_apply, xi_apply]
  generalize Wg (q ^ 2) t * ((gram q t * X) ⊙ gram q t) = Y
  rw [← edgeTwirlL_apply]
  simp only [map_sum, map_smul]
  simp only [edgeTwirlL_apply, edgeTwirl_one_tri ht, ← gram_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.hadamard_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [Wg_symm β σ, gram_symm σ π, gram_symm σ ρ]
  ring

/-! ## The range of `xi` -/

theorem tri_single (x y : Fin t → Reg 3 q) :
    tri (Matrix.single (fun c => x c 0) (fun c => y c 0) 1) (Matrix.single (fun c => x c 1) (fun c => y c 1) 1)
      (Matrix.single (fun c => x c 2) (fun c => y c 2) 1) = Matrix.single x y (1 : ℂ) := by
  ext a b
  have h : ∀ u v : Fin t → Reg 3 q, u = v ↔ ((fun c => u c 0) = fun c => v c 0) ∧ ((fun c => u c 1) = fun c => v c 1) ∧
      ((fun c => u c 2) = fun c => v c 2) := fun u v => by
    simp only [funext_iff, Fin.forall_fin_succ, ← forall_and]
    simp
  simp only [tri, Matrix.of_apply, Matrix.single_apply, h x a, h y b, ← ite_and, mul_ite, mul_one, mul_zero]
  exact if_congr (by tauto) rfl rfl

/-- **`E₁ E₀` maps every operator into the range of `xi`.** -/
theorem edgeTwirl_edgeTwirl_mem_range (ht : t ≤ q ^ 2) (X : Op 3 q t) :
    edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X) ∈ LinearMap.range (xi q t) := by
  have hX : X = ∑ x, ∑ y, X x y • Matrix.single x y (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  rw [hX, ← edgeTwirlL_apply, ← edgeTwirlL_apply]
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
  rw [← tri_single, edgeTwirlL_apply (i := 0), edgeTwirl_zero_tri ht]
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ ?_
  rw [edgeTwirlL_apply, edgeTwirl_one_tri ht]
  exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ⟨_, xi_single π σ⟩

/-! ## The kernel of `xi` -/

/-- If `xi X = 0`, then every column of `X` is a linear relation between the permutation operators on one site. -/
theorem sum_mul_permOp_of_xi_eq_zero (ht : t ≤ q ^ 2) {X : PermMat t} (h : xi q t X = 0) (β : Perm (Fin t))
    (a b : Idx q t) : ∑ α, X α β * permOp q α a b = 0 := by
  have e : Fin q × Fin q ≃ Fin (q ^ 2) := finProdFinEquiv.trans (finCongr (sq q).symm)
  refine eq_zero_of_sum_mul_permOpι e ht (c := fun β => ∑ α, X α β * permOp q α a b) (fun x y => ?_) β
  have h' := congrFun (congrFun h fun c => ![a c, (x c).1, (x c).2]) fun c => ![b c, (y c).1, (y c).2]
  rw [xi_apply, Finset.sum_comm] at h'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [permOpι_eq_duo, mul_assoc]
  change _ = X α σ * (permOp q α a b * _ * _)
  rw [mul_assoc (permOp q α a b)]
  rfl

/-- The transfer map vanishes on the kernel of `xi`. -/
theorem transferC_eq_zero_of_xi_eq_zero (ht : t ≤ q ^ 2) {X : PermMat t} (h : xi q t X = 0) :
    transferC q t X = 0 := by
  have hG : gram q t * X = 0 := by
    ext σ β
    have h0 : ∑ α, X α β • permOp q α = 0 := by
      ext a b
      simpa [Matrix.sum_apply] using sum_mul_permOp_of_xi_eq_zero ht h β a b
    simp only [Matrix.mul_apply, gram_apply, Matrix.zero_apply]
    calc ∑ α, ((permOp q σ)ᴴ * permOp q α).trace * X α β = ((permOp q σ)ᴴ * ∑ α, X α β • permOp q α).trace := by
          simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, mul_comm]
      _ = 0 := by rw [h0, Matrix.mul_zero, trace_zero]
  rw [transferC_apply, hG]
  simp

/-- The second edge twirl fixes the range of `xi`. -/
theorem edgeTwirl_one_xi (ht : t ≤ q ^ 2) (X : PermMat t) : edgeTwirl q t (n := 3) 1 (xi q t X) = xi q t X := by
  have hd : ∀ A : SiteOp q t, ∀ β : Perm (Fin t),
      edgeTwirl q t (n := 3) 1 (tri A (permOp q β) (permOp q β)) = tri A (permOp q β) (permOp q β) := fun A β => by
    have h : ∀ σ : Perm (Fin t), gram q t σ β * gram q t σ β = gram (q ^ 2) t σ β := fun σ => by
      rw [gram_eq_pow_numCycles, gram_eq_pow_numCycles, ← mul_pow]
      push_cast
      rw [sq]
    simp only [edgeTwirl_one_tri ht, ← gram_apply, h, ← Matrix.mul_apply, Wg_mul_gram_of_le ht, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [xi_apply, ← edgeTwirlL_apply]
  simp only [map_sum, map_smul]
  simp only [edgeTwirlL_apply, hd]

end PathGap

end
