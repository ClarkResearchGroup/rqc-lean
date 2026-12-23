import RqcLean.Haar.Weingarten.LieIndex

/-!
# The adjoint action of matrix units on `t` copies, and its Casimir operator

Operators on `(ℂ^ι)^{⊗t}` are matrices `X` indexed by `Fin t → ι`. The matrix unit `e_ab` acts on them by the commutator
with its infinitesimal action, `genAct a b X = [lieActι t e_ab, X]`; entrywise it replaces one index at a time. The
Casimir operator is `casimir X = ∑_{a, b} genAct a b (genAct b a X)`.

## Main definitions

* `genAct a b`: the action of the matrix unit `e_ab`, defined by its entries;
* `casimir`: the Casimir operator of this action;
* `IsTraceless X`: every contraction of a row index with a column index of `X` vanishes;
* `genActL a b`, `casimirL`: the first two as linear maps;
* `doubleComm X`: the bilinear map `(M, N) ↦ [M, [N, X]]`, where `M` and `N` act infinitesimally.

## Main results

* `genAct_eq_commutator`: `genAct a b X = lieActι t e_ab * X - X * lieActι t e_ab`;
* `trace_genAct_conjTranspose_mul`, `trace_casimir_conjTranspose_mul`: for the Hilbert–Schmidt inner product the adjoint
  of `genAct a b` is `genAct b a`, and `casimir` is self-adjoint;
* `genAct_genAct_sub`: the commutation relations of matrix units;
* `casimir_genAct`: the Casimir operator commutes with every `genAct a b`;
* `sum_bilin_conj_single`: `∑_{a, b} B(e_ab, e_ba)` is unchanged when both matrix units are conjugated by a unitary;
* `casimir_eq_sum_doubleComm`: `casimir X = ∑_{a, b} [e_ab, [e_ba, X]]`;
* **`casimir_conj`**: the Casimir operator commutes with conjugation by `g^{⊗t}` for every unitary `g`;
* `IsTraceless.genAct`, `IsTraceless.casimir`: traceless operators are preserved.
-/

open Matrix

namespace Rqc.Weingarten

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The action of the matrix unit `e_ab` on operators on `t` copies:
`(e_ab X)(I, J) = ∑_{r : I_r = a} X(I[r ↦ b], J) − ∑_{s : J_s = b} X(I, J[s ↦ a])`. -/
def genAct (a b : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun I J => (∑ r, if I r = a then X (Function.update I r b) J else 0) -
    ∑ s, if J s = b then X I (Function.update J s a) else 0

/-- The Casimir operator `X ↦ ∑_{a, b} e_ab (e_ba X)`. -/
def casimir (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  ∑ a : ι, ∑ b : ι, genAct a b (genAct b a X)

/-- Every contraction of a row index with a column index vanishes: `∑_c X(I[r ↦ c], J[s ↦ c]) = 0`. -/
def IsTraceless (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : Prop :=
  ∀ (r s : Fin t) (I J : Fin t → ι), ∑ c : ι, X (Function.update I r c) (Function.update J s c) = 0

/-! ## Matrix form and linearity -/

omit [Fintype ι] in
/-- entries of the infinitesimal action of a matrix unit, indexed by the slot and the row -/
theorem lieActι_single_apply_row [Finite ι] (a b : ι) (I K : Fin t → ι) :
    lieActι t (Matrix.single a b (1 : ℂ)) I K = ∑ m, if I m = a ∧ K = Function.update I m b then 1 else 0 := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have h : Matrix.single a b (1 : ℂ) = (Matrix.single (e a) (e b) (1 : ℂ)).submatrix e e := by
    ext i j
    simp [Matrix.single_apply]
  have h2 : lieActι t (Matrix.single a b (1 : ℂ)) I K =
      lieAct t (Matrix.single (e a) (e b) (1 : ℂ)) (e ∘ I) (e ∘ K) := by
    rw [h, lieActι_submatrix]
    rfl
  rw [h2, lieAct_single_apply_row]
  refine Finset.sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  rw [← Function.comp_update, e.injective.comp_left.eq_iff, Function.comp_apply, e.injective.eq_iff]

omit [Fintype ι] in
/-- the adjoint of the infinitesimal action of `e_ab` is the infinitesimal action of `e_ba` -/
theorem conjTranspose_lieActι_single (a b : ι) :
    (lieActι t (Matrix.single a b (1 : ℂ)))ᴴ = lieActι t (Matrix.single b a (1 : ℂ)) := by
  ext I J
  simp only [Matrix.conjTranspose_apply, lieActι_apply, star_sum, star_mul', star_prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  · refine Finset.prod_congr rfl fun m' _ => ?_
    simp [Matrix.one_apply, eq_comm]
  · simp [Matrix.single_apply, and_comm, apply_ite]

/-- left multiplication by the infinitesimal action of `e_ab` -/
theorem lieActι_single_mul_apply (a b : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) (I J : Fin t → ι) :
    (lieActι t (Matrix.single a b (1 : ℂ)) * X) I J =
      ∑ r, if I r = a then X (Function.update I r b) J else 0 := by
  simp only [Matrix.mul_apply, lieActι_single_apply_row, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : I m = a <;> simp [hm]

/-- right multiplication by the infinitesimal action of `e_ab` -/
theorem mul_lieActι_single_apply (a b : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) (I J : Fin t → ι) :
    (X * lieActι t (Matrix.single a b (1 : ℂ))) I J =
      ∑ s, if J s = b then X I (Function.update J s a) else 0 := by
  have h : X * lieActι t (Matrix.single a b (1 : ℂ)) = (lieActι t (Matrix.single b a (1 : ℂ)) * Xᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_lieActι_single]
  rw [h, Matrix.conjTranspose_apply, lieActι_single_mul_apply, star_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- `genAct a b` is the commutator with the infinitesimal action of `e_ab`. -/
theorem genAct_eq_commutator (a b : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    genAct a b X = lieActι t (Matrix.single a b (1 : ℂ)) * X - X * lieActι t (Matrix.single a b (1 : ℂ)) := by
  ext I J
  rw [Matrix.sub_apply, lieActι_single_mul_apply, mul_lieActι_single_apply]
  rfl

/-- `genAct a b` as a linear map. -/
def genActL (a b : ι) : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ where
  toFun := genAct a b
  map_add' X Y := by
    simp only [genAct_eq_commutator, mul_add, add_mul]
    abel
  map_smul' c X := by
    simp only [genAct_eq_commutator, Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

@[simp] theorem genActL_apply (a b : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : genActL a b X = genAct a b X := rfl

/-- `casimir` as a linear map. -/
def casimirL : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ where
  toFun := casimir
  map_add' X Y := by
    simp only [casimir, ← genActL_apply, map_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [casimir, ← genActL_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem casimirL_apply (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : casimirL X = casimir X := rfl

/-! ## Adjoints -/

/-- For the Hilbert–Schmidt inner product the adjoint of `genAct a b` is `genAct b a`. -/
theorem trace_genAct_conjTranspose_mul (a b : ι) (X Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ((genAct a b X)ᴴ * Y).trace = (Xᴴ * genAct b a Y).trace := by
  simp only [genAct_eq_commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, conjTranspose_lieActι_single,
    sub_mul, mul_sub, Matrix.trace_sub, ← mul_assoc]
  congr 1
  rw [mul_assoc, Matrix.trace_mul_comm]

/-- The Casimir operator is self-adjoint for the Hilbert–Schmidt inner product. -/
theorem trace_casimir_conjTranspose_mul (X Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ((casimir X)ᴴ * Y).trace = (Xᴴ * casimir Y).trace := by
  simp only [casimir, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    trace_genAct_conjTranspose_mul]

/-! ## Commutation relations -/

/-- The commutation relations of matrix units: `[e_ab, e_cd] = δ_bc e_ad - δ_da e_cb`. -/
theorem genAct_genAct_sub (a b c d : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    genAct a b (genAct c d X) - genAct c d (genAct a b X) =
      (if b = c then genAct a d X else 0) - if d = a then genAct c b X else 0 := by
  have h0 : lieActι t (0 : Matrix ι ι ℂ) = 0 := by simpa using lieActι_smul t 0 (0 : Matrix ι ι ℂ)
  have hneg : ∀ M N : Matrix ι ι ℂ, lieActι t (M - N) = lieActι t M - lieActι t N := fun M N => by
    rw [sub_eq_add_neg, lieActι_add, ← neg_one_smul ℂ N, lieActι_smul, neg_one_smul, ← sub_eq_add_neg]
  have h := lieActι_commutator t (Matrix.single a b (1 : ℂ)) (Matrix.single c d (1 : ℂ))
  have h1 : genAct a b (genAct c d X) - genAct c d (genAct a b X) =
      lieActι t (Matrix.single a b 1 * Matrix.single c d 1 - Matrix.single c d 1 * Matrix.single a b 1) * X -
        X * lieActι t (Matrix.single a b 1 * Matrix.single c d 1 - Matrix.single c d 1 * Matrix.single a b 1) := by
    rw [h]
    simp only [genAct_eq_commutator]
    noncomm_ring
  have hs : ∀ a b c d : ι, Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d 1 else 0 := by
    intro a b c d
    by_cases hbc : b = c
    · subst hbc
      simp
    · simp [hbc]
  rw [h1, hs, hs, hneg]
  split_ifs <;> simp only [genAct_eq_commutator, h0] <;> noncomm_ring

/-- The Casimir operator commutes with the action of every matrix unit. -/
theorem casimir_genAct (c d : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    casimir (genAct c d X) = genAct c d (casimir X) := by
  have hstep : ∀ a b : ι, genAct c d (genAct a b (genAct b a X)) - genAct a b (genAct b a (genAct c d X)) =
      ((if d = a then genAct c b (genAct b a X) else 0) - if b = c then genAct a d (genAct b a X) else 0) +
        ((if d = b then genAct a b (genAct c a X) else 0) - if a = c then genAct a b (genAct b d X) else 0) := by
    intro a b
    have h1 := genAct_genAct_sub c d a b (genAct b a X)
    have h2 := congrArg (genActL a b) (genAct_genAct_sub c d b a X)
    simp only [map_sub, apply_ite (genActL a b), map_zero, genActL_apply] at h2
    rw [← h1, ← h2]
    abel
  rw [eq_comm, ← sub_eq_zero]
  have h : genAct c d (casimir X) - casimir (genAct c d X) =
      ∑ a, ∑ b, (genAct c d (genAct a b (genAct b a X)) - genAct a b (genAct b a (genAct c d X))) := by
    simp only [Finset.sum_sub_distrib, casimir]
    rw [← genActL_apply c d, map_sum]
    simp only [map_sum, genActL_apply]
  rw [h]
  simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  abel

/-! ## Conjugation by tensor powers of unitaries -/

/-- `∑_{a, b} B(g e_ab gᴴ, g e_ba gᴴ) = ∑_{a, b} B(e_ab, e_ba)` for a bilinear map `B` and a unitary `g`. -/
theorem sum_bilin_conj_single {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] M) {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ) :
    ∑ a, ∑ b, B (g * Matrix.single a b 1 * gᴴ) (g * Matrix.single b a 1 * gᴴ) =
      ∑ a, ∑ b, B (Matrix.single a b 1) (Matrix.single b a 1) := by
  have hl : ∀ (N : Matrix ι ι ℂ) (a b : ι), N * Matrix.single a b 1 = ∑ c, N c a • Matrix.single c b (1 : ℂ) := by
    intro N a b
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hr : ∀ (N : Matrix ι ι ℂ) (a b : ι), Matrix.single a b 1 * N = ∑ c, N b c • Matrix.single a c (1 : ℂ) := by
    intro N a b
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  -- a factor on the left of the first argument moves to the right of the second one, and conversely
  have h1 : ∀ (C : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] M) (N : Matrix ι ι ℂ),
      ∑ a, ∑ b, C (N * Matrix.single a b 1) (Matrix.single b a 1) =
        ∑ a, ∑ b, C (Matrix.single a b 1) (Matrix.single b a 1 * N) := by
    intro C N
    simp only [hl, hr, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  have h2 : ∀ (C : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] M) (N : Matrix ι ι ℂ),
      ∑ a, ∑ b, C (Matrix.single a b 1 * N) (Matrix.single b a 1) =
        ∑ a, ∑ b, C (Matrix.single a b 1) (N * Matrix.single b a 1) := by
    intro C N
    simp only [hl, hr, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have e1 := h1 (B.compl₁₂ (LinearMap.mulRight ℂ gᴴ) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulRight ℂ gᴴ)) g
  have e2 := h2 (B.compl₂ (LinearMap.mulLeft ℂ g)) gᴴ
  simp only [LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at e1 e2
  simp only [Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup hg, Matrix.mul_one] at e1 e2 ⊢
  rw [e1, e2]
  simp only [← Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup hg, Matrix.one_mul]

/-- The map `(M, N) ↦ [M, [N, X]]`, where `M` and `N` act infinitesimally on `t` copies. -/
def doubleComm (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  LinearMap.mk₂ ℂ (fun M N => lieActι t M * (lieActι t N * X - X * lieActι t N) -
      (lieActι t N * X - X * lieActι t N) * lieActι t M)
    (fun M M' N => by rw [lieActι_add]; noncomm_ring)
    (fun c M N => by rw [lieActι_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    (fun M N N' => by rw [lieActι_add]; noncomm_ring)
    (fun c M N => by
      simp only [lieActι_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub])

/-- `doubleComm X M N = [M, [N, X]]`, written out. -/
theorem doubleComm_apply (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) (M N : Matrix ι ι ℂ) :
    doubleComm X M N = lieActι t M * (lieActι t N * X - X * lieActι t N) -
      (lieActι t N * X - X * lieActι t N) * lieActι t M := rfl

/-- The Casimir operator is `X ↦ ∑_{a, b} [e_ab, [e_ba, X]]`. -/
theorem casimir_eq_sum_doubleComm (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    casimir X = ∑ a, ∑ b, doubleComm X (Matrix.single a b 1) (Matrix.single b a 1) := by
  simp only [casimir, genAct_eq_commutator, doubleComm_apply]

/-- The Casimir operator commutes with conjugation by `g^{⊗t}` for every unitary `g`. -/
theorem casimir_conj {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    casimir (tpowι t g * X * (tpowι t g)ᴴ) =
      tpowι t g * casimir X * (tpowι t g)ᴴ := by
  have hP : (tpowι t g)ᴴ * tpowι t g = 1 :=
    conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_mem_unitaryGroup t ⟨g, hg⟩)
  have hc : ∀ A A' : Matrix (Fin t → ι) (Fin t → ι) ℂ, tpowι t g * (A * A') * (tpowι t g)ᴴ =
      (tpowι t g * A * (tpowι t g)ᴴ) * (tpowι t g * A' * (tpowι t g)ᴴ) := fun A A' =>
    calc _ = tpowι t g * A * 1 * A' * (tpowι t g)ᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← hP]; simp only [Matrix.mul_assoc]
  rw [casimir_eq_sum_doubleComm, casimir_eq_sum_doubleComm, ← sum_bilin_conj_single _ hg]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [doubleComm_apply, ← conj_lieActι t hg, Matrix.mul_sub, Matrix.sub_mul, hc]

/-! ## Traceless operators -/

/-- The action of matrix units preserves traceless operators. -/
theorem IsTraceless.genAct {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) (a b : ι) :
    IsTraceless (genAct a b X) := by
  intro r s I J
  have hrow : ∑ c, (∑ r', if Function.update I r c r' = a then
      X (Function.update (Function.update I r c) r' b) (Function.update J s c) else 0) =
      X (Function.update I r b) (Function.update J s a) := by
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      simp only [Function.update_of_ne hr']
      split_ifs
      · simp only [Function.update_comm hr'.symm]
        exact hX r s _ J
      · simp
    · simp
  have hcol : ∑ c, (∑ s', if Function.update J s c s' = b then
      X (Function.update I r c) (Function.update (Function.update J s c) s' a) else 0) =
      X (Function.update I r b) (Function.update J s a) := by
    rw [Finset.sum_comm, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      simp only [Function.update_of_ne hs']
      split_ifs
      · simp only [Function.update_comm hs'.symm]
        exact hX r s I _
      · simp
    · simp
  simp only [Weingarten.genAct, Matrix.of_apply, Finset.sum_sub_distrib]
  rw [hrow, hcol, sub_self]

/-- The Casimir operator preserves traceless operators. -/
theorem IsTraceless.casimir {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) :
    IsTraceless (casimir X) := by
  intro r s I J
  simp only [Weingarten.casimir, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ => (hX.genAct b a).genAct a b r s I J

end Rqc.Weingarten
