import RqcLean.Haar.DegreeFiltration
import RqcLean.Haar.Weingarten.CasimirBound
import RqcLean.Haar.Weingarten.LieAction
import RqcLean.Matrix.Projections.DeleteGates
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The action of the unitary group on operators on `t` copies, as a `LieAction`

Operators on `(ℂ^ι)^{⊗t}` with the Hilbert–Schmidt inner product are the vectors `vecE X` of
`EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))`. On this space a unitary `g` acts by `X ↦ g^{⊗t} X (g^{⊗t})ᴴ`, and a
matrix `M` acts by the commutator with `lieActι t M = Σ_m 1 ⊗ ⋯ ⊗ M ⊗ ⋯ ⊗ 1`. This file proves that the two form a
`LieAction` (`copiesAction ι t`), and translates the operators defined for a general `LieAction` into operations on
matrices.

## Main definitions

* `lieCommL t M`: the linear map `X ↦ lieActι t M * X - X * lieActι t M`;
* `mulConjL W`: the linear map `X ↦ W X Wᴴ`;
* `copiesAction ι t : LieAction ι (EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)))`;
* `embTpowRep t e`: the representation `u ↦ (u ⊗ 1)^{⊗t}` of the unitary group of a tensor factor;
* `tracelessE ι t`: the subspace of the vectors `vecE X` with `X` traceless.

## Main results

* `copiesAction_rho_vecE`, `copiesAction_R_vecE`, `copiesAction_cas_vecE`, `copiesAction_casOn_vecE`,
  `copiesAction_V_vecE`: the operators of the `LieAction`, applied to `vecE X`; the Casimir operator is `casimir`;
* **`copiesAction_integral_R`**, `copiesAction_integral_R_apply`: the average of `R (u ⊗ 1)` over a probability measure
  on the unitary group of a tensor factor, for example the Haar measure, is the twirl `groupTwirl` over
  `embTpowRep t e`;
* **`mul_norm_sq_le_re_inner_V`**: `V ≥ t` on traceless operators on `t` copies, where `V` is the Casimir operator of
  the whole index type divided by its dimension;
* `isTraceless_lieCommL`: the infinitesimal action preserves tracelessness;
* `le_of_V_eigenvector`: a nonzero traceless eigenvector of `V` has eigenvalue at least `t`.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Rqc

/-! ## Two facts on operators -/

/-- The adjoint of `hsCLM E` is `hsCLM E'` if `E'` is adjoint to `E` for the pairing `tr(Xᴴ Y)`. -/
theorem star_hsCLM {m : Type*} [Fintype m] {E E' : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ}
    (h : ∀ X Y, ((E X)ᴴ * Y).trace = (Xᴴ * E' Y).trace) : star (hsCLM E) = hsCLM E' := by
  have h1 : hsCLM E = ContinuousLinearMap.adjoint (hsCLM E') := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    obtain ⟨X, rfl⟩ := vecE.surjective x
    obtain ⟨Y, rfl⟩ := vecE.surjective y
    rw [hsCLM_vecE, hsCLM_vecE, inner_vecE, inner_vecE, h]
  rw [h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- On an invariant subspace, the quadratic form of a symmetric operator is bounded below by any lower bound of the
eigenvalues that have an eigenvector in the subspace. -/
theorem le_re_inner_of_le_eigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {S : Submodule ℂ E} (hS : ∀ x ∈ S, T x ∈ S) {b : ℝ}
    (h : ∀ (L : ℝ) (x : E), x ∈ S → x ≠ 0 → T x = (L : ℂ) • x → b ≤ L) {x : E} (hx : x ∈ S) :
    b * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
  have h0 : (-(T.restrict hS)).IsSymmetric := fun y z => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT.restrict_invariant hS y z]
  have h1 := re_inner_le_of_eigenvalue_le h0 (C := -b) (fun lam u hu hlam => by
    have h2 : -(T u) = (lam : ℂ) • (u : E) := congrArg Subtype.val hlam
    have h3 : T u = ((-lam : ℝ) : ℂ) • (u : E) := by rw [Complex.ofReal_neg, neg_smul, ← h2, neg_neg]
    linarith only [h _ _ u.2 (fun h4 => hu (Subtype.ext h4)) h3]) ⟨x, hx⟩
  have h2 : (⟪x, -(T x)⟫_ℂ).re ≤ -b * ‖x‖ ^ 2 := h1
  rw [inner_neg_right, Complex.neg_re] at h2
  linarith only [h2]

namespace Weingarten

/-! ## Commutators and conjugations as linear maps -/

section Maps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `X ↦ [M, X]`, where `M` acts infinitesimally on `t` copies. -/
def lieCommL (t : ℕ) (M : Matrix ι ι ℂ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  LinearMap.mulLeft ℂ (lieActι t M) - LinearMap.mulRight ℂ (lieActι t M)

theorem lieCommL_apply (t : ℕ) (M : Matrix ι ι ℂ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    lieCommL t M X = lieActι t M * X - X * lieActι t M := rfl

theorem lieCommL_single (t : ℕ) (a b : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    lieCommL t (Matrix.single a b 1) X = genAct a b X := (genAct_eq_commutator a b X).symm

/-- For the Hilbert–Schmidt inner product the adjoint of `lieCommL t M` is `lieCommL t Mᴴ`. -/
theorem trace_lieCommL (t : ℕ) (M : Matrix ι ι ℂ) (X Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ((lieCommL t M X)ᴴ * Y).trace = (Xᴴ * lieCommL t Mᴴ Y).trace := by
  simp only [lieCommL_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, conjTranspose_lieActι,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- `X ↦ W X Wᴴ`. -/
def mulConjL (W : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := W * X * Wᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [DecidableEq ι] in
theorem mulConjL_apply (W X : Matrix ι ι ℂ) : mulConjL W X = W * X * Wᴴ := rfl

omit [DecidableEq ι] in
theorem hsCLM_mulConjL_mul (V W : Matrix ι ι ℂ) :
    hsCLM (mulConjL (V * W)) = hsCLM (mulConjL V) * hsCLM (mulConjL W) :=
  clm_ext_vecE fun X => by
    rw [← hsCLM_comp, hsCLM_vecE, hsCLM_vecE, LinearMap.comp_apply]
    simp only [mulConjL_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem hsCLM_mulConjL_one : hsCLM (mulConjL (1 : Matrix ι ι ℂ)) = 1 :=
  clm_ext_vecE fun X => by
    rw [hsCLM_vecE, mulConjL_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, one_apply_eq_self]

omit [DecidableEq ι] in
theorem star_hsCLM_mulConjL (W : Matrix ι ι ℂ) : star (hsCLM (mulConjL W)) = hsCLM (mulConjL Wᴴ) :=
  star_hsCLM fun X Y => by
    simp only [mulConjL_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm W]
    simp only [Matrix.mul_assoc]

theorem hsCLM_mulConjL_mem_unitary {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    hsCLM (mulConjL W) ∈ unitary (EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)) := by
  rw [Unitary.mem_iff, star_hsCLM_mulConjL, ← hsCLM_mulConjL_mul, ← hsCLM_mulConjL_mul,
    conjTranspose_mul_self_of_mem_unitaryGroup hW, mul_conjTranspose_self_of_mem_unitaryGroup hW, hsCLM_mulConjL_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] in
theorem continuous_hsCLM_mulConjL {Y : Type*} [TopologicalSpace Y] {W : Y → Matrix ι ι ℂ} (hW : Continuous W) :
    Continuous fun y => hsCLM (mulConjL (W y)) := by
  rw [continuous_clm_apply (𝕜 := ℂ)]
  intro x
  obtain ⟨X, rfl⟩ := vecE.surjective x
  simp only [hsCLM_vecE, mulConjL_apply]
  exact (LinearMap.continuous_of_finiteDimensional vecE.toLinearMap).comp
    ((hW.matrix_mul continuous_const).matrix_mul hW.matrix_conjTranspose)

/-- If `X` commutes with `(1 + (z - 1) p)^{⊗t}` for all `z` of modulus `1`, then it commutes with the infinitesimal
action of `p`. -/
theorem lieActι_comm_of_forall_norm_one {t : ℕ} {p : Matrix ι ι ℂ} {X : Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → tpowι t (1 + (z - 1) • p) * X = X * tpowι t (1 + (z - 1) • p)) :
    lieActι t p * X = X * lieActι t p := by
  let γ : ℝ → Matrix ι ι ℂ := fun s => 1 + (Complex.exp ((s : ℂ) * Complex.I) - 1) • p
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hγ : ∀ i j, HasDerivAt (fun s => γ s i j) ((Complex.I • p) i j) 0 := fun i j =>
    ((hexp.sub_const 1).mul_const (p i j)).const_add ((1 : Matrix ι ι ℂ) i j)
  have h0 : γ 0 = 1 := by simp [γ]
  have hT : ∀ i j : Fin t → ι, HasDerivAt (fun s => tpowι t (γ s) i j) (lieActι t (Complex.I • p) i j) 0 := by
    intro i j
    have h1 := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ))
      (f := fun m s => γ s (i m) (j m)) (f' := fun m => (Complex.I • p) (i m) (j m)) fun m _ => hγ (i m) (j m)
    have hG : lieActι t (Complex.I • p) i j =
        ∑ m, (∏ m' ∈ Finset.univ.erase m, γ 0 (i m') (j m')) • (Complex.I • p) (i m) (j m) := by
      rw [h0]
      rfl
    rw [hG]
    exact h1
  have h1 : lieActι t (Complex.I • p) * X = X * lieActι t (Complex.I • p) := by
    ext i j
    have h2 : HasDerivAt (fun s => ∑ l, tpowι t (γ s) i l * X l j) (∑ l, lieActι t (Complex.I • p) i l * X l j) 0 :=
      HasDerivAt.fun_sum fun l _ => (hT i l).mul_const (X l j)
    have h3 : HasDerivAt (fun s => ∑ l, X i l * tpowι t (γ s) l j) (∑ l, X i l * lieActι t (Complex.I • p) l j) 0 :=
      HasDerivAt.fun_sum fun l _ => (hT l j).const_mul (X i l)
    have h4 : (fun s => ∑ l, tpowι t (γ s) i l * X l j) = fun s => ∑ l, X i l * tpowι t (γ s) l j := by
      funext s
      have h5 := h _ (Complex.norm_exp_ofReal_mul_I s)
      simpa only [Matrix.mul_apply] using congrFun (congrFun h5 i) j
    rw [h4] at h2
    simpa only [Matrix.mul_apply] using h2.unique h3
  rw [lieActι_smul, Matrix.smul_mul, Matrix.mul_smul] at h1
  exact smul_right_injective _ Complex.I_ne_zero h1

end Maps

/-! ## The instance -/

section Instance

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ)

/-- **The action on operators on `t` copies.** A matrix `M` acts by the commutator with `lieActι t M`, a unitary `g` by
conjugation with `g^{⊗t}`; the Hilbert space is the space of operators with the Hilbert–Schmidt inner product. -/
def copiesAction : LieAction ι (EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) where
  rho :=
    { toFun := fun M => hsCLM (lieCommL t M)
      map_add' := fun M N => clm_ext_vecE fun X => by
        rw [_root_.add_apply, hsCLM_vecE, hsCLM_vecE, hsCLM_vecE, ← map_add]
        simp only [lieCommL_apply, lieActι_add, add_mul, mul_add]
        congr 1
        abel
      map_smul' := fun c M => clm_ext_vecE fun X => by
        rw [_root_.smul_apply, hsCLM_vecE, hsCLM_vecE, ← map_smul]
        simp only [lieCommL_apply, lieActι_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply] }
  map_lie M N := clm_ext_vecE fun X => by
    change hsCLM (lieCommL t (M * N - N * M)) (vecE X) =
      hsCLM (lieCommL t M) (hsCLM (lieCommL t N) (vecE X)) - hsCLM (lieCommL t N) (hsCLM (lieCommL t M) (vecE X))
    simp only [hsCLM_vecE, ← map_sub, lieCommL_apply, lieActι_commutator]
    congr 1
    noncomm_ring
  map_conjTranspose M := (star_hsCLM (trace_lieCommL t M)).symm
  map_one := clm_ext_vecE fun X => by
    change hsCLM (lieCommL t 1) (vecE X) = 0
    rw [hsCLM_vecE, lieCommL_apply, lieActι_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      sub_self, map_zero]
  R :=
    { toFun := fun g => ⟨hsCLM (mulConjL (tpowι t (g : Matrix ι ι ℂ))),
        hsCLM_mulConjL_mem_unitary (tpowι_mem_unitaryGroup t g)⟩
      map_one' := Subtype.ext (by
        change hsCLM (mulConjL (tpowι t (1 : Matrix ι ι ℂ))) = 1
        rw [tpowι_one, hsCLM_mulConjL_one])
      map_mul' := fun g g' => Subtype.ext (by
        change hsCLM (mulConjL (tpowι t ((g : Matrix ι ι ℂ) * (g' : Matrix ι ι ℂ)))) =
          hsCLM (mulConjL (tpowι t (g : Matrix ι ι ℂ))) * hsCLM (mulConjL (tpowι t (g' : Matrix ι ι ℂ)))
        rw [tpowι_mul, hsCLM_mulConjL_mul]) }
  continuous_R := continuous_hsCLM_mulConjL (continuous_tpowι t)
  R_conj g M := clm_ext_vecE fun X => by
    change hsCLM (mulConjL (tpowι t (g : Matrix ι ι ℂ))) (hsCLM (lieCommL t M)
      ((star (hsCLM (mulConjL (tpowι t (g : Matrix ι ι ℂ))))) (vecE X))) =
        hsCLM (lieCommL t ((g : Matrix ι ι ℂ) * M * (g : Matrix ι ι ℂ)ᴴ)) (vecE X)
    have hW : tpowι t (g : Matrix ι ι ℂ) * (tpowι t (g : Matrix ι ι ℂ))ᴴ = 1 :=
      mul_conjTranspose_self_of_mem_unitaryGroup (tpowι_mem_unitaryGroup t g)
    have hW' : ∀ Z : Matrix (Fin t → ι) (Fin t → ι) ℂ,
        tpowι t (g : Matrix ι ι ℂ) * ((tpowι t (g : Matrix ι ι ℂ))ᴴ * Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
    rw [star_hsCLM_mulConjL, hsCLM_vecE, hsCLM_vecE, hsCLM_vecE, hsCLM_vecE,
      lieCommL_apply t ((g : Matrix ι ι ℂ) * M * (g : Matrix ι ι ℂ)ᴴ), ← conj_lieActι t g.2]
    simp only [mulConjL_apply, lieCommL_apply, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hW, hW', Matrix.mul_one]
  rho_eq_zero_of_fixed p hp hpp φ h := by
    obtain ⟨X, rfl⟩ := vecE.surjective φ
    change hsCLM (lieCommL t p) (vecE X) = 0
    have h1 : lieActι t p * X = X * lieActι t p := lieActι_comm_of_forall_norm_one fun z hz => by
      let g : Matrix.unitaryGroup ι ℂ := ⟨_, one_add_smul_mem_unitaryGroup hp hpp hz⟩
      have h2 : hsCLM (mulConjL (tpowι t (g : Matrix ι ι ℂ))) (vecE X) = vecE X := h g z hz rfl
      rw [hsCLM_vecE] at h2
      exact mul_comm_of_conj_eq (tpowι_mem_unitaryGroup t g) (vecE.injective h2)
    rw [hsCLM_vecE, lieCommL_apply, h1, sub_self, map_zero]

variable {ι t}

/-! ## The operators of the action on matrices -/

theorem copiesAction_rho (M : Matrix ι ι ℂ) : (copiesAction ι t).rho M = hsCLM (lieCommL t M) := rfl

theorem copiesAction_rho_vecE (M : Matrix ι ι ℂ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (copiesAction ι t).rho M (vecE X) = vecE (lieActι t M * X - X * lieActι t M) := hsCLM_vecE _ _

theorem copiesAction_R (g : Matrix.unitaryGroup ι ℂ) :
    ((copiesAction ι t).R g : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] _) =
      hsCLM (mulConjL (tpowι t (g : Matrix ι ι ℂ))) := rfl

theorem copiesAction_R_vecE (g : Matrix.unitaryGroup ι ℂ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ((copiesAction ι t).R g : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] _) (vecE X) =
      vecE (tpowι t (g : Matrix ι ι ℂ) * X * (tpowι t (g : Matrix ι ι ℂ))ᴴ) := hsCLM_vecE _ _

/-- The Casimir operator of the action is `casimir`. -/
theorem copiesAction_cas_vecE (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (copiesAction ι t).cas (vecE X) = vecE (casimir X) := by
  simp only [LieAction.cas, casimir, _root_.sum_apply, mul_apply_eq_comp, copiesAction_rho, hsCLM_vecE,
    lieCommL_single, map_sum]

variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- The Casimir operator of a tensor factor is `X ↦ ∑_{a, b} [e_ab ⊗ 1, [e_ba ⊗ 1, X]]`. -/
theorem copiesAction_casOn_vecE (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (copiesAction ι t).casOn e (vecE X) = vecE (∑ a : κ, ∑ b : κ,
      lieCommL t (embFst e (Matrix.single a b 1)) (lieCommL t (embFst e (Matrix.single b a 1)) X)) := by
  simp only [LieAction.casOn_eq_sum, _root_.sum_apply, mul_apply_eq_comp, copiesAction_rho, hsCLM_vecE, map_sum]

theorem copiesAction_V_vecE (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (copiesAction ι t).V e (vecE X) = vecE ((((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : κ, ∑ b : κ,
      lieCommL t (embFst e (Matrix.single a b 1)) (lieCommL t (embFst e (Matrix.single b a 1)) X)) := by
  rw [LieAction.V, _root_.smul_apply, copiesAction_casOn_vecE, map_smul]

/-! ## Averages over the unitary group of a tensor factor -/

/-- The representation `u ↦ (u ⊗ 1)^{⊗t}` of the unitary group of the tensor factor `κ`. -/
def embTpowRep (t : ℕ) (e : ι ≃ κ × σ) : UGι κ →ₜ* Matrix.unitaryGroup (Fin t → ι) ℂ :=
  (tpowRepι t ι).comp ⟨embFstU e, continuous_embFstU e⟩

@[simp] theorem coe_embTpowRep (t : ℕ) (e : ι ≃ κ × σ) (u : UGι κ) :
    (embTpowRep t e u : Matrix (Fin t → ι) (Fin t → ι) ℂ) = tpowι t (embFst e (u : Matrix κ κ ℂ)) := rfl

/-- The average of `R (u ⊗ 1) (vecE X)` over `u` is the twirl of `X`. -/
theorem copiesAction_integral_R_vecE (e : ι ≃ κ × σ) (ν : Measure (UGι κ)) [IsProbabilityMeasure ν]
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ∫ u, ((copiesAction ι t).R (embFstU e u) : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] _) (vecE X) ∂ν =
      vecE (groupTwirl ν (embTpowRep t e) X) := by
  have hc := continuous_conj_rep (embTpowRep t e) X
  ext p
  rw [eval_integral_piLp fun q => ?_]
  · rfl
  · exact integrable_of_continuous ν (hc.matrix_elem q.1 q.2)

/-- **Averages over a tensor factor.** The average of `R (u ⊗ 1)` over a probability measure on the unitary group of the
tensor factor `κ` is the twirl over the representation `u ↦ (u ⊗ 1)^{⊗t}`. -/
theorem copiesAction_integral_R (e : ι ≃ κ × σ) (ν : Measure (UGι κ)) [IsProbabilityMeasure ν] :
    ∫ u, ((copiesAction ι t).R (embFstU e u) : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] _) ∂ν =
      hsCLM (groupTwirl ν (embTpowRep t e)) :=
  clm_ext_vecE fun X => by
    have hc : Continuous fun u : UGι κ => ((copiesAction ι t).R (embFstU e u) :
        EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) :=
      (copiesAction ι t).continuous_R.comp (continuous_embFstU e)
    have hi := integrable_of_continuous ν hc
    rw [ContinuousLinearMap.integral_apply hi, copiesAction_integral_R_vecE, hsCLM_vecE]

/-- The average over a tensor factor, applied to a vector. -/
theorem copiesAction_integral_R_apply (e : ι ≃ κ × σ) (ν : Measure (UGι κ)) [IsProbabilityMeasure ν]
    (φ : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) :
    ∫ u, ((copiesAction ι t).R (embFstU e u) : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] _) φ ∂ν =
      hsCLM (groupTwirl ν (embTpowRep t e)) φ := by
  obtain ⟨X, rfl⟩ := vecE.surjective φ
  rw [copiesAction_integral_R_vecE, hsCLM_vecE]

/-! ## The lower bound on traceless operators -/

variable (ι t) in
/-- The subspace of the vectors `vecE X` with `X` traceless. -/
def tracelessE : Submodule ℂ (EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) where
  carrier := {x | IsTraceless (vecE.symm x)}
  add_mem' {x y} hx hy r s I J := by
    simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib, hx r s I J, hy r s I J, add_zero]
  zero_mem' r s I J := by simp
  smul_mem' c x hx r s I J := by
    simp only [map_smul, Matrix.smul_apply, ← Finset.smul_sum, hx r s I J, smul_zero]

omit [DecidableEq ι] in
theorem mem_tracelessE {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} : vecE X ∈ tracelessE ι t ↔ IsTraceless X := Iff.rfl

/-- The infinitesimal action maps traceless operators to traceless operators. -/
theorem isTraceless_lieCommL {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) (M : Matrix ι ι ℂ) :
    IsTraceless (lieCommL t M X) := by
  rw [← mem_tracelessE, ← hsCLM_vecE, ← copiesAction_rho, LieAction.rho_eq_sum, _root_.sum_apply]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [_root_.smul_apply, copiesAction_rho, hsCLM_vecE, lieCommL_single]
  exact Submodule.smul_mem _ _ (mem_tracelessE.2 (hX.genAct _ _))

/-- The Casimir operator of the whole index type is at least `t |ι|` on traceless operators. -/
theorem mul_norm_sq_le_re_inner_cas {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) :
    (t : ℝ) * Fintype.card ι * ‖vecE X‖ ^ 2 ≤ (⟪vecE X, (copiesAction ι t).cas (vecE X)⟫_ℂ).re := by
  -- the proof only uses that the operator is self-adjoint and acts by `casimir`
  have key : ∀ T : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)),
      IsSelfAdjoint T → (∀ Y, T (vecE Y) = vecE (casimir Y)) →
      (t : ℝ) * Fintype.card ι * ‖vecE X‖ ^ 2 ≤ (⟪vecE X, T (vecE X)⟫_ℂ).re := by
    intro T hT hcas
    refine le_re_inner_of_le_eigenvalue hT.isSymmetric (S := tracelessE ι t) (fun x hx => ?_) (fun L x hx hx0 hL => ?_)
      (mem_tracelessE.2 hX)
    · obtain ⟨Y, rfl⟩ := vecE.surjective x
      rw [ContinuousLinearMap.coe_coe, hcas]
      exact mem_tracelessE.2 (mem_tracelessE.1 hx).casimir
    · obtain ⟨Y, rfl⟩ := vecE.surjective x
      rw [ContinuousLinearMap.coe_coe, hcas, ← map_smul] at hL
      exact casimir_ge_card_mul_of_isTraceless (fun h0 => hx0 (by rw [h0, map_zero])) (mem_tracelessE.1 hx)
        (vecE.injective hL)
  exact key _ (copiesAction ι t).isSelfAdjoint_cas copiesAction_cas_vecE

/-- **`V ≥ t` on traceless operators on `t` copies.** Here `V e` is the Casimir operator of the whole index type divided
by its dimension: the factor `σ` that is left out is one-dimensional. -/
theorem mul_norm_sq_le_re_inner_V [Unique σ] (e : ι ≃ κ × σ) {X : Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (hX : IsTraceless X) : (t : ℝ) * ‖vecE X‖ ^ 2 ≤ (⟪vecE X, (copiesAction ι t).V e (vecE X)⟫_ℂ).re := by
  rw [LieAction.V_eq_of_unique, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  have h := mul_norm_sq_le_re_inner_cas hX
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- without indices there are no operators on `t ≥ 1` copies
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have h0 : X = 0 := by
        ext I
        exact (hι.false (I ⟨0, ht⟩)).elim
      simp [h0]
  · have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    calc _ = (Fintype.card ι : ℝ)⁻¹ * ((t : ℝ) * Fintype.card ι * ‖vecE X‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)

/-- A nonzero traceless eigenvector of `V` on `t` copies has eigenvalue at least `t`. -/
theorem le_of_V_eigenvector [Unique σ] (e : ι ≃ κ × σ) {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X)
    (hX0 : X ≠ 0) {L : ℝ} (hL : (copiesAction ι t).V e (vecE X) = (L : ℂ) • vecE X) : (t : ℝ) ≤ L := by
  have h := mul_norm_sq_le_re_inner_V e hX
  have h0 : 0 < ‖vecE X‖ ^ 2 := by
    rw [norm_sq_vecE]
    exact hsRe_self_pos hX0
  have h1 : (⟪vecE X, vecE X⟫_ℂ).re = ‖vecE X‖ ^ 2 := by rw [re_inner_vecE, norm_sq_vecE]
  rw [hL, inner_smul_right, Complex.re_ofReal_mul, h1] at h
  exact le_of_mul_le_mul_right h h0

end Instance

end Weingarten

end Rqc

end
