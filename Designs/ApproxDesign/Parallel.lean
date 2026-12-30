import Designs.ApproxDesign.Basic

/-!
# Parallel queries as an adaptive experiment

`exists_parallel`: Bob can apply `U^{⊗t} ⊗ 1` to any state on `t` copies and a reference and then measure, with `t`
queries to `U` one after the other. He keeps the copies in his memory and swaps them into the black box one by one.
`exists_parallel_piTensor` is the general version, where copy `k` is queried with its own type `w k`.

* `piTensor A` is the tensor product `⨂ j, A j` of a family of matrices; `tensorPow t U` is the constant case.
* `swapMat k` exchanges the system with copy `k`. Conjugating `U ⊗ 1` by it gives `U` on copy `k`
  (`swapMat_conj_query`), so after `k` queries `A j` has been applied to every copy `j < k` (`piTensor_step`), where
  `A j` is the operator of the `j`-th query.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Tensor products of a family of matrices -/

/-- The tensor product `⨂ j, A j`, as a matrix on `(ℂ^ι)^{⊗t}`. -/
def piTensor {t : ℕ} (A : Fin t → Matrix ι ι ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  of fun f g => ∏ j, A j (f j) (g j)

omit [DecidableEq ι] in
theorem piTensor_mul {t : ℕ} (A B : Fin t → Matrix ι ι ℂ) :
    piTensor A * piTensor B = piTensor fun j => A j * B j := by
  ext f g
  simp only [piTensor, mul_apply, of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

omit [Fintype ι] in
theorem piTensor_one {t : ℕ} : piTensor (fun _ : Fin t => (1 : Matrix ι ι ℂ)) = 1 := by
  ext f g
  simp [piTensor, one_apply, Finset.prod_ite_zero, funext_iff]

/-- Applying `A k` to copy `k`, after `A j` was applied to every copy `j` before `k`. -/
theorem piTensor_step {t : ℕ} (A : Fin t → Matrix ι ι ℂ) (k : Fin t) :
    piTensor (fun j => if j = k then A k else 1) * piTensor (fun j => if (j : ℕ) < k then A j else 1) =
      piTensor fun j => if (j : ℕ) < k + 1 then A j else 1 := by
  rw [piTensor_mul]
  congr 1
  funext j
  rcases lt_trichotomy (j : ℕ) k with h | h | h
  · simp [h, Fin.ne_of_lt h, Nat.lt_succ_of_lt h]
  · simp [Fin.ext h]
  · simp [Fin.ne_of_gt h, h.not_gt, show ¬ (j : ℕ) < k + 1 by omega]

/-! ## Swapping a copy into the black box -/

variable {t : ℕ} {R : Type}

/-- Exchange the system with copy `k`. -/
def swapPerm (k : Fin t) : Equiv.Perm (ι × ((Fin t → ι) × R)) where
  toFun p := (p.2.1 k, Function.update p.2.1 k p.1, p.2.2)
  invFun p := (p.2.1 k, Function.update p.2.1 k p.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype ι] [DecidableEq ι] in
theorem swapPerm_apply (k : Fin t) (a : ι) (f : Fin t → ι) (r : R) :
    swapPerm k (a, f, r) = (f k, Function.update f k a, r) := rfl

variable [Fintype R] [DecidableEq R]

/-- The unitary that exchanges the system with copy `k`. -/
def swapMat (k : Fin t) : Matrix (ι × ((Fin t → ι) × R)) (ι × ((Fin t → ι) × R)) ℂ :=
  (swapPerm k).permMatrix ℂ

omit [Fintype ι] [Fintype R] in
theorem swapMat_conjTranspose (k : Fin t) : (swapMat k : Matrix (ι × ((Fin t → ι) × R)) _ ℂ)ᴴ = swapMat k := by
  rw [swapMat, conjTranspose_permMatrix]
  rfl

theorem swapMat_mul_self (k : Fin t) : swapMat k * swapMat k = (1 : Matrix (ι × ((Fin t → ι) × R)) _ ℂ) := by
  have h : (swapPerm k : Equiv.Perm (ι × ((Fin t → ι) × R))).trans (swapPerm k) = Equiv.refl _ :=
    Equiv.self_trans_symm (swapPerm k)
  rw [swapMat, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, h, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- With copy `k` swapped into the black box, the query applies `U` to copy `k`. -/
theorem swapMat_conj_query (U : Matrix ι ι ℂ) (k : Fin t) :
    swapMat k * (U ⊗ₖ (1 : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ)) * swapMat k =
      1 ⊗ₖ (piTensor (fun j => if j = k then U else 1) ⊗ₖ (1 : Matrix R R ℂ)) := by
  have h : (swapPerm k : Equiv.Perm (ι × ((Fin t → ι) × R))).symm = swapPerm k := rfl
  rw [swapMat, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, h, ← one_kronecker_one, ← piTensor_one]
  ext ⟨a, f, r⟩ ⟨b, g, s⟩
  simp only [submatrix_apply, id, swapPerm_apply, kroneckerMap_apply, piTensor, of_apply]
  have h₁ : ∏ j, (1 : Matrix ι ι ℂ) (Function.update f k a j) (Function.update g k b j) =
      (1 : Matrix ι ι ℂ) a b * ∏ j ∈ Finset.univ.erase k, (1 : Matrix ι ι ℂ) (f j) (g j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h₂ : ∏ j, (if j = k then U else 1) (f j) (g j) =
      U (f k) (g k) * ∏ j ∈ Finset.univ.erase k, (1 : Matrix ι ι ℂ) (f j) (g j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [h₁, h₂]
  ring

/-! ## The experiment -/

/-- The value of a fold, from a formula for its partial results. -/
theorem foldl_eq {α : Type*} : ∀ {t : ℕ} (f : α → Fin t → α) (F : ℕ → α), (∀ k : Fin t, f (F k) k = F (k + 1)) →
    Fin.foldl t f (F 0) = F t
  | 0, _, _, _ => Fin.foldl_zero _ _
  | t + 1, f, F, h => by
    rw [Fin.foldl_succ_last, foldl_eq (fun x (k : Fin t) => f x k.castSucc) F fun k => h k.castSucc]
    exact h (Fin.last t)

/-- Where the copies are after `k` queries: copy `k - 1` is still exchanged with the system. -/
def position (t : ℕ) : ℕ → Matrix (ι × ((Fin t → ι) × R)) (ι × ((Fin t → ι) × R)) ℂ
  | 0 => 1
  | k + 1 => if h : k < t then swapMat ⟨k, h⟩ else 1

omit [Fintype ι] [Fintype R] in
theorem position_succ (k : Fin t) :
    (position t (k + 1) : Matrix (ι × ((Fin t → ι) × R)) _ ℂ) = swapMat k := by
  simp [position]

theorem position_unitary (k : ℕ) :
    (position t k : Matrix (ι × ((Fin t → ι) × R)) _ ℂ)ᴴ * position t k = 1 ∧
      (position t k : Matrix (ι × ((Fin t → ι) × R)) _ ℂ) * (position t k)ᴴ = 1 := by
  rcases k with _ | k
  · simp [position]
  · by_cases h : k < t <;> simp [position, h, swapMat_conjTranspose, swapMat_mul_self]

/-- One round: bring copy `k` into the system and query. -/
theorem query_step (A : Fin t → Matrix ι ι ℂ) (k : Fin t) :
    (A k ⊗ₖ (1 : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ)) * (swapMat k * (position t k)ᴴ) *
        (position t k * (1 ⊗ₖ (piTensor (fun j => if (j : ℕ) < k then A j else 1) ⊗ₖ (1 : Matrix R R ℂ)))) =
      position t (k + 1) *
        (1 ⊗ₖ (piTensor (fun j => if (j : ℕ) < k + 1 then A j else 1) ⊗ₖ (1 : Matrix R R ℂ))) := by
  have h : (1 : Matrix ι ι ℂ) ⊗ₖ (piTensor (fun j => if (j : ℕ) < k + 1 then A j else 1) ⊗ₖ (1 : Matrix R R ℂ)) =
      swapMat k * (A k ⊗ₖ 1) * swapMat k *
        (1 ⊗ₖ (piTensor (fun j => if (j : ℕ) < k then A j else 1) ⊗ₖ (1 : Matrix R R ℂ))) := by
    rw [swapMat_conj_query, ← mul_kronecker_mul, ← mul_kronecker_mul, piTensor_step, one_mul, one_mul]
  rw [h, position_succ]
  simp only [← Matrix.mul_assoc, swapMat_mul_self, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (position t k)ᴴ, (position_unitary _).1, Matrix.one_mul]

/-- Every measurement after `t` parallel queries, the `k`-th of type `w k`, is an experiment with `t` queries of these
types. -/
theorem exists_parallel_piTensor [Nonempty ι] (w : Fin t → StrongDesign.Query) {R Ω : Type} [Fintype R]
    [DecidableEq R] [Fintype Ω]
    (ρ : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Ω → Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hM : ∀ o, (M o).PosSemidef) (hM1 : ∑ o, M o = 1) :
    ∃ (x : Experiment ι t) (e : x.Outcome ≃ Ω), x.query = w ∧ ∀ (U : Matrix ι ι ℂ) (o : x.Outcome),
      (x.M o * x.run U).trace = (M (e o) * ((piTensor (fun k => (w k).apply U) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (piTensor (fun k => (w k).apply U) ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let C : ℕ → Matrix (ι × ((Fin t → ι) × R)) (ι × ((Fin t → ι) × R)) ℂ := position t
  have hC (k : ℕ) : (C k)ᴴ * C k = 1 ∧ C k * (C k)ᴴ = 1 := position_unitary k
  let x : Experiment ι t :=
    { Memory := (Fin t → ι) × R
      Kraus := Unit
      Outcome := Ω
      query := w
      ρ := single i₀ i₀ 1 ⊗ₖ ρ
      ρ_psd := by
        refine PosSemidef.kronecker ?_ hρ
        rw [← diagonal_single]
        exact PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)
      ρ_trace := by rw [trace_kronecker, hρ1, trace_single_eq_same, one_mul]
      K := fun k _ => swapMat k * (C k)ᴴ
      K_sum := fun k => by
        rw [Fintype.sum_unique, conjTranspose_mul, conjTranspose_conjTranspose, swapMat_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_assoc (swapMat k), swapMat_mul_self, Matrix.one_mul, (hC k).2]
      M := fun o => C t * (1 ⊗ₖ M o) * (C t)ᴴ
      M_psd := fun o => (PosSemidef.one.kronecker (hM o)).mul_mul_conjTranspose_same _
      M_sum := by
        have h : ∑ o, (1 : Matrix ι ι ℂ) ⊗ₖ M o = 1 := by
          rw [← one_kronecker_one, ← hM1]
          ext a b
          simp [Matrix.sum_apply, Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum, h, Matrix.mul_one, (hC t).2] }
  refine ⟨x, Equiv.refl _, rfl, fun U o => ?_⟩
  let A : Fin t → Matrix ι ι ℂ := fun k => (w k).apply U
  -- the operator applied to the initial state in the first `k` queries
  let B : ℕ → Matrix (ι × ((Fin t → ι) × R)) (ι × ((Fin t → ι) × R)) ℂ := fun k =>
    C k * (1 ⊗ₖ (piTensor (fun j : Fin t => if (j : ℕ) < k then A j else 1) ⊗ₖ (1 : Matrix R R ℂ)))
  have hB0 : B 0 = 1 := by simp [B, C, position, piTensor_one]
  have hBt : B t = C t * (1 ⊗ₖ (piTensor A ⊗ₖ (1 : Matrix R R ℂ))) := by
    simp only [B, Fin.is_lt, ite_true]
  have hrun : x.run U = B t * x.ρ * (B t)ᴴ := by
    have h := foldl_eq (fun σ (k : Fin t) =>
      let Q := (x.query k).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ)
      Q * (∑ j, x.K k j * σ * (x.K k j)ᴴ) * Qᴴ) (fun k => B k * x.ρ * (B k)ᴴ) fun k => by
        have hs : B (k + 1) = (A k ⊗ₖ 1) * (swapMat k * (C k)ᴴ) * B k := (query_step A k).symm
        simp only [hs, conjTranspose_mul, Matrix.mul_assoc]
        simp [x, A, Matrix.mul_assoc]
    simp only [hB0, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
    exact h
  set T := piTensor A ⊗ₖ (1 : Matrix R R ℂ)
  calc (x.M o * x.run U).trace
      = (C t * ((1 ⊗ₖ M o) * ((C t)ᴴ * C t) * (1 ⊗ₖ T) * x.ρ * (1 ⊗ₖ T)ᴴ) * (C t)ᴴ).trace := by
        rw [hrun, hBt, conjTranspose_mul]
        simp only [x, Matrix.mul_assoc]
    _ = ((1 ⊗ₖ M o) * (1 ⊗ₖ T) * (single i₀ i₀ 1 ⊗ₖ ρ) * (1 ⊗ₖ T)ᴴ).trace := by
        rw [trace_mul_comm, ← Matrix.mul_assoc, (hC t).1, Matrix.one_mul, Matrix.mul_one]
    _ = (M o * (T * ρ * Tᴴ)).trace := by
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          ← mul_kronecker_mul, trace_kronecker]
        simp [Matrix.mul_assoc]

/-- Every measurement on `(U^{⊗t} ⊗ 1) ρ (U^{⊗t} ⊗ 1)†` is an experiment with `t` queries to `U`. -/
theorem exists_parallel [Nonempty ι] (t : ℕ) {R Ω : Type} [Fintype R] [DecidableEq R] [Fintype Ω]
    (ρ : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Ω → Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hM : ∀ o, (M o).PosSemidef) (hM1 : ∑ o, M o = 1) :
    ∃ (x : Experiment ι t) (e : x.Outcome ≃ Ω), x.QueriesOnlyU ∧ ∀ (U : Matrix ι ι ℂ) (o : x.Outcome),
      (x.M o * x.run U).trace =
        (M (e o) * ((tensorPow t U ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (tensorPow t U ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace := by
  obtain ⟨x, e, hx, h⟩ := exists_parallel_piTensor (fun _ : Fin t => .fwd) ρ hρ hρ1 M hM hM1
  exact ⟨x, e, congrFun hx, h⟩

end ApproxDesign
