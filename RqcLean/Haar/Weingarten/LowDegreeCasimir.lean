import RqcLean.Haar.LowDegree
import RqcLean.Haar.Weingarten.CasimirRows
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The Casimir operator on the part of low degree, and the sum of all contractions

The unitary group of a tensor factor `κ` of `ι ≃ κ × σ` acts on operators on `t` copies of `ℂ^ι` by
`X ↦ (u ⊗ 1)^{⊗t} X ((u ⊗ 1)^{⊗t})ᴴ` (`embTpowRep t e`). Let `N = |κ|`. On `s` copies the Casimir operator of this
action is at most `2 s N + 2 s (s - 1)`. This file shows that the same bound holds on `t` copies for operators of degree
at most `s`, and derives bounds for the sum over `r` and `r'` of all contractions of a row copy `r` with a column copy
`r'`.

## Main results

* `coeffMat_avgR`, `coeffMat_coefL_conj`: `X ↦ coeffMat p (coefL π A X)` intertwines the action on a representation with
  the action on `s` copies;
* `lieCommL_of_intertwine`, `regionCas_of_intertwine`: a linear map that intertwines two actions of the unitary group
  intertwines the infinitesimal actions and the Casimir operators;
* **`hsRe_regionCas_le_of_lowDegree`**: `⟨X, regionCas e X⟩ ≤ (2 s N + 2 s (s - 1)) ⟨X, X⟩` if `X` has degree at most
  `s`;
* **`le_sum_regionPairProj_of_lowDegree`**: `∑_{r, r'} ⟨X, Ω_{r r'} X⟩ ≥ (t - s - 1/2) ⟨X, X⟩` if `X` has degree at most
  `s`, for `s ≤ t` and `4 t² ≤ N`;
* **`sum_regionPairProj_le_of_twirl_eq`**: `∑_{r, r'} ⟨X, Ω_{r r'} X⟩ ≤ (t + 1/2) ⟨X, X⟩` if `X` is invariant, for
  `2 t² ≤ N`.

## Proof idea

An eigenvector `X ≠ 0` of the Casimir operator of degree at most `s` has a coefficient function `u ≠ 0` in the span of
the products of entries of `s` copies. So some coefficient operator of `u` on `s` copies is not zero, and it is an
eigenvector of the Casimir operator on `s` copies with the same eigenvalue. The other two bounds follow from the formula
for the Casimir operator in terms of contractions and exchanges of copies (`hsRe_regionCas_eq`).
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Rqc

open HaarFun

/-! ## Coefficient operators -/

section Coefficients

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}

/-- Coefficient operators turn `avgR ν` into the average over `ν` on `s` copies. -/
theorem coeffMat_avgR (ν : Measure (UGι κ)) [IsProbabilityMeasure ν] (p : (Fin s → κ) × (Fin s → κ)) (u : HaarFun κ) :
    coeffMat p (avgR ν u) = groupTwirl ν (tpowRepι s κ) (coeffMat p u) := by
  ext K L
  change ⟪entryF p (K, L), avgR ν u⟫_ℂ = _
  rw [inner_entryF_avgR]
  exact (groupTwirl_tpowRepι_apply ν (coeffMat p u) (K, L)).symm

/-- The average over a point mass is a conjugation. -/
theorem groupTwirl_dirac {n : Type*} [Fintype n] [DecidableEq n] (π : UGι κ →ₜ* Matrix.unitaryGroup n ℂ) (V : UGι κ)
    (X : Matrix n n ℂ) :
    groupTwirl (Measure.dirac V) π X = (π V : Matrix n n ℂ) * X * (π V : Matrix n n ℂ)ᴴ := by
  ext i j
  exact integral_dirac (fun U => ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) i j) V

/-- `X ↦ coeffMat p (coefL π A X)`, as a linear map. -/
def coeffCoefL {n : Type*} [Fintype n] [DecidableEq n] (π : UGι κ →ₜ* Matrix.unitaryGroup n ℂ)
    (p : (Fin s → κ) × (Fin s → κ)) (A : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (Fin s → κ) (Fin s → κ) ℂ where
  toFun X := coeffMat p (coefL π A X)
  map_add' X Y := by
    ext K L
    simp only [coeffMat, Matrix.of_apply, Matrix.add_apply, map_add, inner_add_right]
  map_smul' c X := by
    ext K L
    simp only [coeffMat, Matrix.of_apply, Matrix.smul_apply, map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]

/-- `coeffCoefL` intertwines the representation `π` with the action on `s` copies. -/
theorem coeffMat_coefL_conj {n : Type*} [Fintype n] [DecidableEq n] (π : UGι κ →ₜ* Matrix.unitaryGroup n ℂ)
    (p : (Fin s → κ) × (Fin s → κ)) (A : Matrix n n ℂ) (V : UGι κ) (X : Matrix n n ℂ) :
    coeffCoefL π p A ((π V : Matrix n n ℂ) * X * (π V : Matrix n n ℂ)ᴴ) =
      tpowι s (V : Matrix κ κ ℂ) * coeffCoefL π p A X * (tpowι s (V : Matrix κ κ ℂ))ᴴ := by
  change coeffMat p (coefL π A _) = _ * coeffMat p (coefL π A X) * _
  rw [← groupTwirl_dirac, ← avgR_coefL, coeffMat_avgR, groupTwirl_dirac, coe_tpowRepι]

/-- A nonzero matrix of degree at most `s` has a nonzero coefficient operator on `s` copies. -/
theorem exists_coeffCoefL_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (π : UGι κ →ₜ* Matrix.unitaryGroup n ℂ)
    {X : Matrix n n ℂ} (hX : X ≠ 0) (hs : lowDegree s π X = X) :
    ∃ (p : (Fin s → κ) × (Fin s → κ)) (A : Matrix n n ℂ), coeffCoefL π p A X ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hX (eq_of_trace_conjTranspose_mul fun A => ?_)
  have h1 : coefL π A X ∈ (degreeHaar κ s)ᗮ := mem_orthogonal_degreeHaar.2 fun p q =>
    congrFun (congrFun (hall p A) q.1) q.2
  have h2 : coefL π A X = 0 :=
    inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h1 _ ((lowDegree_eq_self_iff π).1 hs A))
  rw [← coefL_apply_one π, h2, Matrix.mul_zero, Matrix.trace_zero]
  rfl

end Coefficients

namespace Weingarten

/-! ## Intertwining maps and the infinitesimal action -/

section Intertwine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- `1 + (exp(iθ) - 1) p`. It is unitary if `p` is a Hermitian projection. -/
def phaseMat (p : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ := 1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) • p

omit [Fintype ι] in
/-- The infinitesimal action of the zero matrix. -/
theorem lieActι_zero (r : ℕ) : lieActι r (0 : Matrix ι ι ℂ) = 0 := by
  ext i j
  simp only [lieActι_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

/-- The derivative of the conjugation by `(1 + (exp(iθ) - 1) p)^{⊗t}` at `θ = 0`, for Hermitian `p`. -/
theorem hasDerivAt_conj_tpowι {p : Matrix ι ι ℂ} (hp : pᴴ = p) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ)
    (i j : Fin t → ι) :
    HasDerivAt (fun θ : ℝ => (tpowι t (phaseMat p θ) * X * (tpowι t (phaseMat p θ))ᴴ) i j)
      (Complex.I * lieCommL t p X i j) 0 := by
  let γ : ℝ → Matrix ι ι ℂ := phaseMat p
  have hexp : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hγ : ∀ i j, HasDerivAt (fun θ => γ θ i j) ((Complex.I • p) i j) 0 := fun i j =>
    ((hexp.sub_const 1).mul_const (p i j)).const_add ((1 : Matrix ι ι ℂ) i j)
  have h0 : γ 0 = 1 := by simp [γ, phaseMat]
  have hT : ∀ i j : Fin t → ι, HasDerivAt (fun θ => tpowι t (γ θ) i j) (lieActι t (Complex.I • p) i j) 0 := by
    intro i j
    have h1 := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ))
      (f := fun m θ => γ θ (i m) (j m)) (f' := fun m => (Complex.I • p) (i m) (j m)) fun m _ => hγ (i m) (j m)
    have hG : lieActι t (Complex.I • p) i j =
        ∑ m, (∏ m' ∈ Finset.univ.erase m, γ 0 (i m') (j m')) • (Complex.I • p) (i m) (j m) := by
      rw [h0]
      rfl
    rw [hG]
    exact h1
  have h1 : HasDerivAt (fun θ => ∑ l, (∑ m, tpowι t (γ θ) i m * X m l) * star (tpowι t (γ θ) j l))
      (∑ l, ((∑ m, lieActι t (Complex.I • p) i m * X m l) * star (tpowι t (γ 0) j l) +
        (∑ m, tpowι t (γ 0) i m * X m l) * star (lieActι t (Complex.I • p) j l))) 0 :=
    HasDerivAt.fun_sum fun l _ =>
      (HasDerivAt.fun_sum fun m _ => (hT i m).mul_const (X m l)).fun_mul (hT j l).star
  have h2 : (∑ l, ((∑ m, lieActι t (Complex.I • p) i m * X m l) * star (tpowι t (γ 0) j l) +
      (∑ m, tpowι t (γ 0) i m * X m l) * star (lieActι t (Complex.I • p) j l))) =
        Complex.I * lieCommL t p X i j := by
    have h3 : (∑ l, ((∑ m, lieActι t (Complex.I • p) i m * X m l) * star (tpowι t (γ 0) j l) +
        (∑ m, tpowι t (γ 0) i m * X m l) * star (lieActι t (Complex.I • p) j l))) =
          (lieActι t (Complex.I • p) * X * (tpowι t (γ 0))ᴴ +
            tpowι t (γ 0) * X * (lieActι t (Complex.I • p))ᴴ) i j := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib]
    rw [h3, h0, tpowι_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, conjTranspose_lieActι,
      Matrix.conjTranspose_smul, hp, lieActι_smul, lieActι_smul, lieCommL_apply, Complex.star_def, Complex.conj_I]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← h2]
  refine h1.congr_of_eventuallyEq (.of_forall fun θ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, γ]

variable {κ σ ι' σ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] [Fintype ι'] [DecidableEq ι']
  [Fintype σ'] [DecidableEq σ'] {s : ℕ}

omit [Fintype σ] [Fintype σ'] in
/-- **A linear map that intertwines two actions of the unitary group intertwines the infinitesimal actions.** -/
theorem lieCommL_of_intertwine (e : ι ≃ κ × σ) (e' : ι' ≃ κ × σ')
    (T : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin s → ι') (Fin s → ι') ℂ)
    (h : ∀ (u : UGι κ) X, T (tpowι t (embFst e (u : Matrix κ κ ℂ)) * X * (tpowι t (embFst e (u : Matrix κ κ ℂ)))ᴴ) =
      tpowι s (embFst e' (u : Matrix κ κ ℂ)) * T X * (tpowι s (embFst e' (u : Matrix κ κ ℂ)))ᴴ)
    (M : Matrix κ κ ℂ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    T (lieCommL t (embFst e M) X) = lieCommL s (embFst e' M) (T X) := by
  let L : Submodule ℂ (Matrix κ κ ℂ) :=
    { carrier := {M | T (lieCommL t (embFst e M) X) = lieCommL s (embFst e' M) (T X)}
      add_mem' := fun {M N} hM hN => by
        simp only [Set.mem_ofPred_eq, lieCommL_apply] at hM hN ⊢
        rw [map_add, map_add, lieActι_add, lieActι_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_add, add_sub_add_comm, add_sub_add_comm, map_add, hM, hN]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, lieCommL_apply, map_zero, lieActι_zero, Matrix.zero_mul,
          Matrix.mul_zero, sub_self]
      smul_mem' := fun c M hM => by
        simp only [Set.mem_ofPred_eq, lieCommL_apply] at hM ⊢
        rw [map_smul, map_smul, lieActι_smul, lieActι_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, ← smul_sub, ← smul_sub, map_smul, hM] }
  refine mem_of_projections L (fun p hp hpp => ?_) M
  change T (lieCommL t (embFst e p) X) = lieCommL s (embFst e' p) (T X)
  have hTe : ∀ Y i j, T Y i j = ∑ a, ∑ b, Y a b * T (Matrix.single a b 1) i j := fun Y i j => by
    have hY : Y = ∑ a, ∑ b, Y a b • Matrix.single a b (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
      simp [Matrix.smul_single]
    conv_lhs => rw [hY]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hp1 : (embFst e p)ᴴ = embFst e p := by rw [← embFst_conjTranspose, hp]
  have hp2 : (embFst e' p)ᴴ = embFst e' p := by rw [← embFst_conjTranspose, hp]
  ext i j
  have h1 : HasDerivAt (fun θ : ℝ => T (tpowι t (phaseMat (embFst e p) θ) * X *
      (tpowι t (phaseMat (embFst e p) θ))ᴴ) i j)
      (Complex.I * T (lieCommL t (embFst e p) X) i j) 0 := by
    have h2 : Complex.I * T (lieCommL t (embFst e p) X) i j =
        ∑ a, ∑ b, (Complex.I * lieCommL t (embFst e p) X a b) * T (Matrix.single a b 1) i j := by
      rw [hTe (lieCommL t (embFst e p) X), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
    rw [h2]
    refine (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hasDerivAt_conj_tpowι hp1 X a b).mul_const (T (Matrix.single a b 1) i j)).congr_of_eventuallyEq
        (.of_forall fun θ => ?_)
    exact hTe _ i j
  have h3 := hasDerivAt_conj_tpowι hp2 (T X) i j
  have h4 : (fun θ : ℝ => T (tpowι t (phaseMat (embFst e p) θ) * X *
      (tpowι t (phaseMat (embFst e p) θ))ᴴ) i j) = fun θ : ℝ =>
      (tpowι s (phaseMat (embFst e' p) θ) * T X * (tpowι s (phaseMat (embFst e' p) θ))ᴴ) i j := by
    funext θ
    have h5 := h ⟨_, one_add_smul_mem_unitaryGroup hp hpp (Complex.norm_exp_ofReal_mul_I θ)⟩ X
    simp only [map_add, map_smul, embFst_one] at h5
    simp only [phaseMat]
    exact congrFun (congrFun h5 i) j
  rw [h4] at h1
  exact mul_left_cancel₀ Complex.I_ne_zero (h1.unique h3)

omit [Fintype σ] [Fintype σ'] in
/-- **A linear map that intertwines two actions of the unitary group intertwines the Casimir operators.** -/
theorem regionCas_of_intertwine (e : ι ≃ κ × σ) (e' : ι' ≃ κ × σ')
    (T : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin s → ι') (Fin s → ι') ℂ)
    (h : ∀ (u : UGι κ) X, T (tpowι t (embFst e (u : Matrix κ κ ℂ)) * X * (tpowι t (embFst e (u : Matrix κ κ ℂ)))ᴴ) =
      tpowι s (embFst e' (u : Matrix κ κ ℂ)) * T X * (tpowι s (embFst e' (u : Matrix κ κ ℂ)))ᴴ)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : T (regionCas e X) = regionCas e' (T X) := by
  simp only [regionCas_apply, map_sum, lieCommL_of_intertwine e e' T h]

end Intertwine

/-! ## The Casimir operator on operators of low degree -/

section LowDegree

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {s t : ℕ}

/-- The Casimir operator of the region commutes with the projection to degree `s`. -/
theorem regionCas_lowDegree_comm (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas e (lowDegree s (embTpowRep t e) X) = lowDegree s (embTpowRep t e) (regionCas e X) :=
  map_lowDegree (π := embTpowRep t e) (σ := embTpowRep t e) (regionCas e)
    (fun u X => by
      rw [coe_embTpowRep]
      exact regionCas_conj e (embFstU e u).2 u.2
        (fun M => by rw [coe_embFstU, ← embFst_conjTranspose, ← embFst_mul, ← embFst_mul]) X) X

/-- An eigenvalue of the Casimir operator on operators of degree at most `s` satisfies the bound for `s` copies. -/
theorem regionCas_eigenvalue_le_of_lowDegree (e : ι ≃ κ × σ) {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : X ≠ 0)
    (hs : lowDegree s (embTpowRep t e) X = X) {c : ℝ} (hc : regionCas e X = (c : ℂ) • X) :
    c ≤ 2 * s * Fintype.card κ + 2 * s * ((s : ℝ) - 1) := by
  obtain ⟨p, A, hY⟩ := exists_coeffCoefL_ne_zero (embTpowRep t e) hX hs
  let e' : κ ≃ κ × Unit := (Equiv.prodPUnit κ).symm
  have he' : ∀ M : Matrix κ κ ℂ, embFst e' M = M := fun M => by
    ext a b
    simp [embFst_apply, e']
  have h1 : regionCas e' (coeffCoefL (embTpowRep t e) p A X) = (c : ℂ) • coeffCoefL (embTpowRep t e) p A X := by
    rw [← regionCas_of_intertwine e e' (coeffCoefL (embTpowRep t e) p A) (fun u X => ?_), hc, map_smul]
    rw [he', ← coe_embTpowRep]
    exact coeffMat_coefL_conj (embTpowRep t e) p A u X
  have h2 := hsRe_regionCas_le e' (coeffCoefL (embTpowRep t e) p A X)
  rw [h1, hsRe_smul_right] at h2
  have h3 : 0 < hsRe (coeffCoefL (embTpowRep t e) p A X) (coeffCoefL (embTpowRep t e) p A X) :=
    hsRe_self_pos hY
  exact le_of_mul_le_mul_right h2 h3

/-- **The Casimir operator on operators of degree at most `s`** is at most `2 s N + 2 s (s - 1)`, for any number of
copies. -/
theorem hsRe_regionCas_le_of_lowDegree (e : ι ≃ κ × σ) {X : Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (hs : lowDegree s (embTpowRep t e) X = X) :
    hsRe X (regionCas e X) ≤ (2 * s * Fintype.card κ + 2 * s * ((s : ℝ) - 1)) * hsRe X X := by
  let S : Submodule ℂ (EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) :=
    LinearMap.ker (hsOp (lowDegree s (embTpowRep t e)) - LinearMap.id)
  have hS : ∀ Y, vecE Y ∈ S ↔ lowDegree s (embTpowRep t e) Y = Y := fun Y => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hsOp_vecE, LinearMap.id_apply, sub_eq_zero]
    exact vecE.injective.eq_iff
  have hsym : (-hsOp (regionCas (t := t) e)).IsSymmetric := fun x y => by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    obtain ⟨Y, rfl⟩ := vecE.surjective y
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hsOp_vecE, hsOp_vecE, inner_vecE,
      inner_vecE, trace_regionCas]
  have h := le_re_inner_of_le_eigenvalue hsym (S := S) (fun x hx => ?_)
    (b := -(2 * s * Fintype.card κ + 2 * s * ((s : ℝ) - 1))) (fun c x hx hx0 hc => ?_) ((hS X).2 hs)
  · rw [LinearMap.neg_apply, inner_neg_right, hsOp_vecE, Complex.neg_re, re_inner_vecE,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (vecE X)] at h
    change _ * (⟪vecE X, vecE X⟫_ℂ).re ≤ _ at h
    rw [re_inner_vecE] at h
    linarith only [h]
  · obtain ⟨Y, rfl⟩ := vecE.surjective x
    rw [LinearMap.neg_apply, hsOp_vecE]
    refine Submodule.neg_mem _ ((hS _).2 ?_)
    rw [← regionCas_lowDegree_comm, (hS Y).1 hx]
  · obtain ⟨Y, rfl⟩ := vecE.surjective x
    have h1 : regionCas e Y = ((-c : ℝ) : ℂ) • Y := by
      rw [LinearMap.neg_apply, hsOp_vecE] at hc
      refine vecE.injective ?_
      rw [map_smul, Complex.ofReal_neg, neg_smul, ← hc, neg_neg]
    have h2 := regionCas_eigenvalue_le_of_lowDegree e (fun h0 => hx0 (by rw [h0, map_zero])) ((hS Y).1 hx) h1
    linarith only [h2]

/-! ## The sum of all contractions -/

/-- **The sum of all contractions on operators of degree at most `s`** is at least `t - s - 1/2`, if `4 t² ≤ N`. -/
theorem le_sum_regionPairProj_of_lowDegree (e : ι ≃ κ × σ) (hst : s ≤ t) (hN : 4 * t ^ 2 ≤ Fintype.card κ)
    {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hs : lowDegree s (embTpowRep t e) X = X) :
    ((t : ℝ) - s - 1 / 2) * hsRe X X ≤ ∑ r : Fin t, ∑ r' : Fin t, hsRe X (regionPairProj e r r' X) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain rfl : s = 0 := Nat.le_zero.1 hst
    have h0 := hsRe_self_nonneg X
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    linarith only [h0]
  have h1 := (abs_le.1 (abs_sum_hsRe_regionSwap_le e X)).1
  have h2 := hsRe_regionCas_le_of_lowDegree e hs
  rw [hsRe_regionCas_eq] at h2
  have h0 := hsRe_self_nonneg X
  have hN' : 4 * (t : ℝ) ^ 2 ≤ Fintype.card κ := by exact_mod_cast hN
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  set N : ℝ := (Fintype.card κ : ℝ)
  set P := ∑ r : Fin t, ∑ r' : Fin t, hsRe X (regionPairProj e r r' X)
  set h := hsRe X X
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN'
  have h3 : 2 * (t : ℝ) * (t - 1) + 2 * s * (s - 1) ≤ N := by
    have h4 : (s : ℝ) * s ≤ t * t := mul_self_le_mul_self hs0 hst'
    linarith only [h4, hN', ht', hs0]
  have h5 := mul_le_mul_of_nonneg_right h3 h0
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hNpos)
  linarith only [h1, h2, h5]

/-- **The sum of all contractions on invariant operators** is at most `t + 1/2`, if `2 t² ≤ N`. -/
theorem sum_regionPairProj_le_of_twirl_eq (e : ι ≃ κ × σ) (ht : 0 < t) (hN : 2 * t ^ 2 ≤ Fintype.card κ)
    {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : regionCopiesTwirl e X = X) :
    ∑ r : Fin t, ∑ r' : Fin t, hsRe X (regionPairProj e r r' X) ≤ ((t : ℝ) + 1 / 2) * hsRe X X := by
  have h1 := (abs_le.1 (abs_sum_hsRe_regionSwap_le e X)).2
  have h2 := hsRe_regionCas_eq e X
  have h3 : hsRe X (0 : Matrix (Fin t → ι) (Fin t → ι) ℂ) = 0 := by simp [hsRe]
  rw [regionCas_of_twirl_eq hX, h3] at h2
  have h0 := hsRe_self_nonneg X
  have hN' : 2 * (t : ℝ) ^ 2 ≤ Fintype.card κ := by exact_mod_cast hN
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set N : ℝ := (Fintype.card κ : ℝ)
  set P := ∑ r : Fin t, ∑ r' : Fin t, hsRe X (regionPairProj e r r' X)
  set h := hsRe X X
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN'
  have h4 : 2 * (t : ℝ) * (t - 1) ≤ N := by linarith only [hN', ht']
  have h5 := mul_le_mul_of_nonneg_right h4 h0
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hNpos)
  linarith only [h1, h2, h5]

end LowDegree

end Weingarten

end Rqc

end
