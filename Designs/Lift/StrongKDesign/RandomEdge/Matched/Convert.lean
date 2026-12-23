import StrongKDesign.RandomEdge.Exp.SandwichW
import RqcLean.Channel.CoStrategyConj

/-!
# Strong and parallel errors of random gates drawn from `w`

Conversions between the strong error `SErrLe` (adaptive experiments) and the parallel error `AFwdLe` (parallel
tests), and the amplification step at `k = 2`, for the law `iidLawW n q w T` of `T` independent random gates whose
edges are drawn from the probability vector `w`.

## Method

* **A parallel test is an adaptive experiment** (`parComb'`). For the sector `(p, p')` put `r = p + p'` and take the
  word `U, …, U, Ū, …, Ū` (`parWord p p'`). The memory holds the `r` copies of the register and the reference `α`;
  the register itself is a scratch system prepared in a basis state. The channel before query `j` swaps the register
  with slot `j`, after undoing the swap with slot `j − 1`; so query `j` acts on slot `j`, and after the last swap is
  undone (as part of the measurement) the state is the output of the parallel test. The outcome probabilities agree
  for every matrix `U` (`kProb_parComb'`), so the conversion holds for every ensemble.
* **`k = 1`.** One level of the sandwich recursion (`iidLevelW`) with an empty outer block and `δ = 0`: the words
  `U`, `Ū` are parallel tests, the words `U†`, `Uᵀ` are parallel tests of the inverse law, which is the law itself.
* **Appending gates**: the abstract monotonicity `wordErrLe_sand`, `parErrLe_sand` (`StrongKDesign/Mono.lean`).

## Main results

* `aFwdLe_of_sErrLe`: `SErrLe μ k ε → AFwdLe μ k ε` for every ensemble `μ` (nonempty register), and
  `aFwdLe_iidLawW_of_sErrLe` for `iidLawW n q w T`;
* `sErrLe_one_iff_aFwdLe_one_iidLawW`: `SErrLe (iidLawW n q w T) 1 ε ↔ AFwdLe (iidLawW n q w T) 1 ε`;
* `sErrLe_iidLawW_add`, `aFwdLe_iidLawW_add` and the `T ≤ T'` forms `sErrLe_iidLawW_of_le`, `aFwdLe_iidLawW_of_le`;
* `sErrLe_two_iidLawW_of_aFwdLe`: `a→_1 ≤ δ` from `T₁` gates on and `a→_2 ≤ η` from `T₂` gates on give
  `s_2 ≤ η + 2δ + 4√(2δ)` from `T₁ + T₂` gates on.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The swap of the register with a slot of the memory -/

section Slot

variable {ι α : Type*} {r : ℕ}

/-- The swap of the register with slot `m`: `(x, (f, a)) ↦ (f m, (f[m ↦ x], a))`. -/
def slotSwap (α : Type*) (m : Fin r) : ι × ((Fin r → ι) × α) ≃ ι × ((Fin r → ι) × α) where
  toFun u := (u.2.1 m, (Function.update u.2.1 m u.1, u.2.2))
  invFun u := (u.2.1 m, (Function.update u.2.1 m u.1, u.2.2))
  left_inv u := by simp
  right_inv u := by simp

/-- `W_1 ⊗ ⋯ ⊗ W_r` on the slots, the identity on the register and on `α`. -/
def slotOp [DecidableEq ι] [DecidableEq α] (W : Fin r → Matrix ι ι ℂ) :
    Matrix (ι × ((Fin r → ι) × α)) (ι × ((Fin r → ι) × α)) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ (Rqc.kronPi W ⊗ₖ (1 : Matrix α α ℂ))

variable [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem slotOp_mul (V W : Fin r → Matrix ι ι ℂ) :
    slotOp (α := α) V * slotOp W = slotOp fun j => V j * W j := by
  rw [slotOp, slotOp, slotOp, ← mul_kronecker_mul, ← mul_kronecker_mul, Rqc.kronPi_mul, Matrix.one_mul,
    Matrix.one_mul]

omit [Fintype ι] [Fintype α] in
theorem slotOp_one : slotOp (α := α) (fun _ : Fin r => (1 : Matrix ι ι ℂ)) = 1 := by
  have h : Rqc.kronPi (fun _ : Fin r => (1 : Matrix ι ι ℂ)) = 1 := by
    ext x y
    simp only [Rqc.kronPi_apply, one_apply, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff]
  rw [slotOp, h, one_kronecker_one, one_kronecker_one]

omit [Fintype ι] [Fintype α] in
/-- An operator on the register, conjugated by the swap with slot `m`, acts on slot `m`. -/
theorem kron_one_submatrix_slotSwap (A : Matrix ι ι ℂ) (m : Fin r) :
    (A ⊗ₖ (1 : Matrix ((Fin r → ι) × α) ((Fin r → ι) × α) ℂ)).submatrix (slotSwap α m) (slotSwap α m) =
      slotOp fun j => if j = m then A else 1 := by
  ext ⟨x, f, a⟩ ⟨y, g, b⟩
  simp only [slotOp, slotSwap, submatrix_apply, Equiv.coe_fn_mk, kroneckerMap_apply, Rqc.kronPi_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m), ite_eq_left rfl]
  have h1 : ∏ j ∈ Finset.univ.erase m, (if j = m then A else 1) (f j) (g j) =
      if ∀ j ∈ Finset.univ.erase m, f j = g j then (1 : ℂ) else 0 := by
    refine Eq.trans (Finset.prod_congr rfl fun j hj => ?_) (Finset.prod_boole.trans (by congr))
    simp [Finset.ne_of_mem_erase hj, one_apply]
  have h2 : (Function.update f m x = Function.update g m y) ↔ x = y ∧ ∀ j ∈ Finset.univ.erase m, f j = g j := by
    constructor
    · intro h
      refine ⟨by simpa using congrFun h m, fun j hj => ?_⟩
      simpa [Finset.ne_of_mem_erase hj] using congrFun h j
    · rintro ⟨rfl, h⟩
      funext j
      by_cases hj : j = m
      · subst hj; simp
      · simpa [hj] using h j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  rw [h1]
  simp only [one_apply, Prod.mk.injEq, h2]
  by_cases hx : x = y <;> by_cases ha : a = b <;>
    by_cases hj : ∀ j ∈ Finset.univ.erase m, f j = g j <;> simp only [hx, ha, hj] <;> simp

end Slot

/-! ## Rounds that visit the slots one after the other -/

section Rounds

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Experiments with one unitary per round, `K_j = B_{j+1} B_j†`: the unitaries telescope, and query `j` acts as
`B_{j+1}† (Q_j(U) ⊗ 1) B_{j+1}`. -/
theorem foldl_telescope (U : Matrix (Reg n q) (Reg n q) ℂ) (B D : ℕ → Matrix (Reg n q × β) (Reg n q × β) ℂ)
    (hB0 : B 0 = 1) (hD0 : D 0 = 1) (hB : ∀ j, (B j)ᴴ * B j = 1) (hB' : ∀ j, B j * (B j)ᴴ = 1)
    (X0 : Matrix (Reg n q × β) (Reg n q × β) ℂ) :
    ∀ (r : ℕ) (w : Word r)
      (_ : ∀ j : Fin r, D (j.1 + 1) = (B (j.1 + 1))ᴴ * ((w j).apply U ⊗ₖ (1 : Matrix β β ℂ)) * B (j.1 + 1) * D j.1),
      Fin.foldl r (fun S j => queryStep (w j) U (fun _ : Unit => B (j.1 + 1) * (B j.1)ᴴ) S) X0 =
        (B r * D r) * X0 * (B r * D r)ᴴ
  | 0, w, _ => by simp [hB0, hD0]
  | r + 1, w, hD => by
    rw [Fin.foldl_succ_last]
    have ih := foldl_telescope U B D hB0 hD0 hB hB' X0 r (fun j => w j.castSucc) fun j => hD j.castSucc
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hl := hD (Fin.last r)
    simp only [Fin.val_last] at hl
    have e1 : B (r + 1) * D (r + 1) =
        ((w (Fin.last r)).apply U ⊗ₖ (1 : Matrix β β ℂ)) * (B (r + 1) * D r) := by
      rw [hl]
      simp only [← Matrix.mul_assoc]
      rw [hB', Matrix.one_mul]
    have e2 : B (r + 1) * (B r)ᴴ * (B r * D r) = B (r + 1) * D r := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (B r), hB, Matrix.one_mul]
    rw [e1, ← e2]
    simp only [queryStep, krausApply, Finset.univ_unique, Finset.sum_singleton, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]

end Rounds

/-! ## The parallel test as an adaptive experiment -/

section ParComb

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω] {p p' : ℕ}

/-- The word `U, …, U, Ū, …, Ū` with `p` letters `U` and `p'` letters `Ū`. -/
def parWord (p p' : ℕ) : Word (p + p') := Fin.append (fun _ : Fin p => Query.fwd) (fun _ : Fin p' => Query.conj)

/-- The slots as the two groups of copies of the register, next to the reference. -/
def slotE (α : Type*) (p p' : ℕ) : (Fin (p + p') → Reg n q) × α ≃ PReg n q p p' × α :=
  (Fin.appendEquiv p p').symm.prodCongr (Equiv.refl α)

omit [Fintype α] in
theorem parRep_submatrix_slotE (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)).submatrix (slotE α p p') (slotE α p p') =
      Rqc.kronPi (fun j => (parWord p p' j).apply U) ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨f, a⟩ ⟨g, b⟩
  have h : ∀ (u : Fin (p + p') → Reg n q) (c : α), slotE α p p' (u, c) =
      ((fun i => u (Fin.castAdd p' i), fun i => u (Fin.natAdd p i)), c) := fun _ _ => rfl
  simp only [submatrix_apply, h, kroneckerMap_apply, Rqc.kronPi_apply, Fin.prod_univ_add]
  simp [parWord, parRep, Query.apply]

/-- The unitary that brings slot `j − 1` to the register (`1` for `j = 0` and beyond the last slot). -/
def slotB (n q : ℕ) (α : Type*) [DecidableEq α] (r : ℕ) :
    ℕ → Matrix (Reg n q × ((Fin r → Reg n q) × α)) (Reg n q × ((Fin r → Reg n q) × α)) ℂ
  | 0 => 1
  | j + 1 => if h : j < r then (permM (slotSwap α ⟨j, h⟩))ᴴ else 1

theorem slotB_mul (r j : ℕ) : (slotB n q α r j)ᴴ * slotB n q α r j = 1 ∧
    slotB n q α r j * (slotB n q α r j)ᴴ = 1 := by
  cases j with
  | zero => simp [slotB]
  | succ j =>
    by_cases h : j < r
    · simp only [slotB, h, dite_true]
      have hm := permM_mem (slotSwap (ι := Reg n q) α (⟨j, h⟩ : Fin r))
      rw [conjTranspose_conjTranspose]
      exact ⟨Rqc.mem_unitaryGroup_iff_mul_conjTranspose.1 hm, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hm⟩
    · simp [slotB, h]

/-- The first `j` queries, each on its own slot. -/
def slotD (α : Type*) [DecidableEq α] {r : ℕ} (w : Word r) (U : Matrix (Reg n q) (Reg n q) ℂ) (j : ℕ) :
    Matrix (Reg n q × ((Fin r → Reg n q) × α)) (Reg n q × ((Fin r → Reg n q) × α)) ℂ :=
  slotOp fun i => if i.1 < j then (w i).apply U else 1

theorem slotD_succ {r : ℕ} (w : Word r) (U : Matrix (Reg n q) (Reg n q) ℂ) (j : Fin r) :
    slotD α w U (j.1 + 1) = (slotB n q α r (j.1 + 1))ᴴ *
      ((w j).apply U ⊗ₖ (1 : Matrix ((Fin r → Reg n q) × α) ((Fin r → Reg n q) × α) ℂ)) *
        slotB n q α r (j.1 + 1) * slotD α w U j.1 := by
  have h : slotB n q α r (j.1 + 1) = (permM (slotSwap α j))ᴴ := by simp [slotB]
  rw [h, conjTranspose_conjTranspose, permM_conj, kron_one_submatrix_slotSwap, slotD, slotD, slotOp_mul]
  congr 1
  funext i
  rcases lt_trichotomy i.1 j.1 with hi | hi | hi
  · have hne : i ≠ j := fun e => by rw [e] at hi; exact lt_irrefl _ hi
    rw [ite_eq_left (by omega), ite_eq_right hne, ite_eq_left hi, Matrix.one_mul]
  · have he : i = j := Fin.ext hi
    subst he
    rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _), Matrix.mul_one]
  · have hne : i ≠ j := fun e => by rw [e] at hi; exact lt_irrefl _ hi
    rw [ite_eq_right (by omega), ite_eq_right hne, ite_eq_right (by omega), Matrix.one_mul]

/-- **The parallel test `t` of the sector `(p, p')` as an adaptive experiment** on the word `parWord p p'`: the
memory holds the `p + p'` copies and the reference, the register is a scratch system in the state `|x₀⟩`, and the
channels move the copies one after the other into the register. -/
def parComb' (t : ParTest n q p p' α Ω) (x₀ : Reg n q) :
    KComb n q (p + p') ((Fin (p + p') → Reg n q) × α) Unit Ω where
  ρ := pure x₀ ⊗ₖ t.ρ.submatrix (slotE α p p') (slotE α p p')
  ρ_psd := (posSemidef_pure x₀).kronecker (t.ρ_psd.submatrix _)
  ρ_trace := by rw [trace_kronecker, trace_pure, Rqc.trace_submatrix_equiv, t.ρ_trace, one_mul]
  K := fun j _ => slotB n q α (p + p') (j.1 + 1) * (slotB n q α (p + p') j.1)ᴴ
  K_tp := by
    intro j
    simp only [Finset.univ_unique, Finset.sum_singleton, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (slotB n q α (p + p') (j.1 + 1)), (slotB_mul _ _).1,
      Matrix.one_mul, (slotB_mul _ _).2]
  M := fun o => slotB n q α (p + p') (p + p') *
    ((1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (t.M o).submatrix (slotE α p p') (slotE α p p')) *
      (slotB n q α (p + p') (p + p'))ᴴ
  M_psd := fun o => (PosSemidef.one.kronecker ((t.M_psd o).submatrix _)).mul_mul_conjTranspose_same _
  M_sum := by
    have h : ∑ o, (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (t.M o).submatrix (slotE α p p') (slotE α p p') = 1 := by
      have h1 : ∑ o, (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (t.M o).submatrix (slotE α p p') (slotE α p p') =
          (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ ∑ o, (t.M o).submatrix (slotE α p p') (slotE α p p') := by
        ext u v
        simp [Matrix.sum_apply, Finset.mul_sum]
      rw [h1, ← sum_submatrix, t.M_sum, submatrix_one_equiv, one_kronecker_one]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h, Matrix.mul_one, (slotB_mul _ _).2]

/-- The experiment has the outcome probabilities of the parallel test, for every matrix `U`. -/
theorem kProb_parComb' (t : ParTest n q p p' α Ω) (x₀ : Reg n q) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    kProb (parWord p p') (parComb' t x₀) U o = parProb t U o := by
  have hout : kOutput (parWord p p') (parComb' t x₀) U = _ :=
    foldl_telescope U (slotB n q α (p + p')) (slotD α (parWord p p') U) rfl
      (by simp only [slotD, Nat.not_lt_zero, ite_false]; exact slotOp_one)
      (fun j => (slotB_mul _ j).1) (fun j => (slotB_mul _ j).2) (parComb' t x₀).ρ (p + p') (parWord p p')
      fun j => slotD_succ _ U j
  have hD : slotD α (parWord p p') U (p + p') = (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
      (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)).submatrix (slotE α p p') (slotE α p p') := by
    rw [parRep_submatrix_slotE, slotD, slotOp]
    simp only [Fin.is_lt, ite_true]
  unfold kProb parProb
  rw [hout]
  set B := slotB n q α (p + p') (p + p') with hBdef
  have hB : Bᴴ * B = 1 := (slotB_mul _ _).1
  have hM : (parComb' t x₀).M o = B *
      ((1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (t.M o).submatrix (slotE α p p') (slotE α p p')) * Bᴴ := rfl
  have hρ : (parComb' t x₀).ρ = pure x₀ ⊗ₖ t.ρ.submatrix (slotE α p p') (slotE α p p') := rfl
  rw [hM, hρ]
  set D := slotD α (parWord p p') U (p + p') with hDdef
  set N := (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (t.M o).submatrix (slotE α p p') (slotE α p p')
  set X := pure x₀ ⊗ₖ t.ρ.submatrix (slotE α p p') (slotE α p p')
  have e1 : (B * N * Bᴴ * (B * D * X * (B * D)ᴴ)).trace = (N * (D * X * Dᴴ)).trace := by
    have e2 : B * N * Bᴴ * (B * D * X * (B * D)ᴴ) = B * (N * (D * X * Dᴴ)) * Bᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Bᴴ B, hB, Matrix.one_mul]
    rw [e2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  rw [e1, hD]
  simp only [N, X]
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_submatrix, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    trace_kronecker, Rqc.trace_submatrix_equiv, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, trace_pure,
    one_mul]

end ParComb

/-! ## The strong error bounds the parallel error -/

/-- The error on the word `U, …, U, Ū, …, Ū` bounds the parallel error of the sector `(p, p')`. -/
theorem parErrLe_of_wordErrLe [Nonempty (Reg n q)] {μ : Avg n q} {p p' : ℕ} {ε : ℝ}
    (h : WordErrLe μ (parWord p p') ε) : ParErrLe μ p p' ε := by
  intro α Ω _ _ _ t
  have h1 := h ((Fin (p + p') → Reg n q) × α) Unit Ω (parComb' t (Classical.arbitrary _))
  unfold wordErr at h1
  simp only [kProb_parComb'] at h1
  exact h1

/-- **The strong error bounds the parallel error**, for every ensemble: `a→_k(μ) ≤ s_k(μ)`. -/
theorem aFwdLe_of_sErrLe [Nonempty (Reg n q)] {μ : Avg n q} {k : ℕ} {ε : ℝ} (h : SErrLe μ k ε) : AFwdLe μ k ε :=
  fun p p' hp => parErrLe_of_wordErrLe (h (p + p') hp (parWord p p'))

theorem nonempty_reg (hq : 1 ≤ q) : Nonempty (Reg n q) := ⟨fun _ => ⟨0, by omega⟩⟩

/-- `a→_k ≤ s_k` for `T` random gates drawn from `w` (no assumption on `w`). -/
theorem aFwdLe_iidLawW_of_sErrLe (hq : 1 ≤ q) {w : Edge n → ℝ} {T k : ℕ} {ε : ℝ}
    (h : SErrLe (iidLawW n q w T) k ε) : AFwdLe (iidLawW n q w T) k ε :=
  have := nonempty_reg (n := n) hq
  aFwdLe_of_sErrLe h

/-! ## The case `k = 1` -/

/-- Experiments without queries have error `0`. -/
theorem sErrLe_zero_iidLawW {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    SErrLe (iidLawW n q w T) 0 0 := by
  intro r hr wd α κ Ω _ _ _ _ _ c
  obtain rfl : r = 0 := by omega
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T
  have h1 : ∀ o, iidLawW n q w T (fun U => kProb wd c U o) = (c.M o * c.ρ).trace.re := by
    intro o
    refine (IidMeasW.law_eq_integral hw0 hw1 (continuous_kProb wd c continuous_id o)).trans ?_
    simp [kProb, kOutput]
  have h2 : ∀ o, haarLaw (fun U => kProb wd c U o) = (c.M o * c.ρ).trace.re := by
    intro o
    simp [haarLaw, kProb, kOutput]
  unfold wordErr tv
  simp [h1, h2]

/-- `s_1 ≤ a→_1` for `T` random gates drawn from `w`: the law is invariant under `U ↦ U†`. -/
theorem sErrLe_one_iidLawW_of_aFwdLe {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ}
    (h : AFwdLe (iidLawW n q w T) 1 ε) : SErrLe (iidLawW n q w T) 1 ε := by
  have h0 := sErrLe_zero_iidLawW (q := q) hw0 hw1 0
  simpa using iidLevelW hw0 hw1 1 le_rfl 0 ε 0 T 0 T (by omega) h0 h h0 h

/-- **At `k = 1` the strong and the parallel error agree** for `T` random gates drawn from `w`. -/
theorem sErrLe_one_iff_aFwdLe_one_iidLawW (hq : 1 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ} :
    SErrLe (iidLawW n q w T) 1 ε ↔ AFwdLe (iidLawW n q w T) 1 ε :=
  ⟨aFwdLe_iidLawW_of_sErrLe hq, sErrLe_one_iidLawW_of_aFwdLe hw0 hw1⟩

/-! ## Appending gates -/

/-- On continuous test functions, the law of `T + m` gates is the law of `Y X` with `Y` a block of `T` gates and
`X` an independent block of `m` gates that fires first. -/
theorem iidLawW_add_eq_sandAvg {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T m : ℕ)
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    iidLawW n q w (T + m) f = sandAvg (IidMeasW.measure n q w m) (IidMeasW.measure n q w T) IidMeas.circ
      (fun _ => 1) (fun x => (⟨IidMeas.circ x, IidMeas.circ_mem_unitary x⟩ : UG (Reg n q))) f := by
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 m
  have hF : Continuous fun z : IidSpace n q m × IidSpace n q T => f (IidMeas.circ z.2 * IidMeas.circ z.1) :=
    hf.comp ((IidMeas.continuous_circ.comp continuous_snd).matrix_mul
      (IidMeas.continuous_circ.comp continuous_fst))
  rw [Nat.add_comm, IidMeasW.law_add_eq_integral hw0 hw1 hf, sandAvg]
  simp only [OneMemClass.coe_one, Matrix.one_mul]
  exact (integral_prod _ (Rqc.integrable_of_continuous _ hF)).symm

/-- **Appending gates does not increase the strong error.** -/
theorem sErrLe_iidLawW_add {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T k : ℕ} {ε : ℝ}
    (h : SErrLe (iidLawW n q w T) k ε) (m : ℕ) : SErrLe (iidLawW n q w (T + m)) k ε := by
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 m
  intro r hr wd
  refine (IidMeas.wordErrLe_congr (fun f hf => iidLawW_add_eq_sandAvg hw0 hw1 T m hf) wd).2 ?_
  exact wordErrLe_sand _ _ IidMeas.continuous_circ continuous_const (IidMeas.continuous_circ.subtype_mk _) wd
    ((IidMeas.wordErrLe_congr (fun f hf => IidMeasW.law_eq_integral hw0 hw1 hf) wd).1 (h r hr wd))

/-- **Appending gates does not increase the parallel error**, in every sector. -/
theorem aFwdLe_iidLawW_add {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T k : ℕ} {ε : ℝ}
    (h : AFwdLe (iidLawW n q w T) k ε) (m : ℕ) : AFwdLe (iidLawW n q w (T + m)) k ε := by
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 m
  intro p p' hp
  refine (IidMeas.parErrLe_congr fun f hf => iidLawW_add_eq_sandAvg hw0 hw1 T m hf).2 ?_
  exact parErrLe_sand _ _ IidMeas.continuous_circ continuous_const (IidMeas.continuous_circ.subtype_mk _)
    ((IidMeas.parErrLe_congr fun f hf => IidMeasW.law_eq_integral hw0 hw1 hf).1 (h p p' hp))

theorem sErrLe_iidLawW_of_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T T' k : ℕ} {ε : ℝ}
    (h : SErrLe (iidLawW n q w T) k ε) (hT : T ≤ T') : SErrLe (iidLawW n q w T') k ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
  exact sErrLe_iidLawW_add hw0 hw1 h m

theorem aFwdLe_iidLawW_of_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T T' k : ℕ} {ε : ℝ}
    (h : AFwdLe (iidLawW n q w T) k ε) (hT : T ≤ T') : AFwdLe (iidLawW n q w T') k ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
  exact aFwdLe_iidLawW_add hw0 hw1 h m

/-! ## From parallel errors to the strong error at `k = 2` -/

/-- **The amplification step.** If `a→_1 ≤ δ` for every number `m ≥ T₁` of gates and `a→_2 ≤ η` for every
`m ≥ T₂`, then `s_2 ≤ η + 2δ + 4√(2δ)` for every `m ≥ T₁ + T₂`. -/
theorem sErrLe_two_iidLawW_of_aFwdLe {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ T₂ : ℕ}
    {δ η : ℝ} (h1 : ∀ m, T₁ ≤ m → AFwdLe (iidLawW n q w m) 1 δ)
    (h2 : ∀ m, T₂ ≤ m → AFwdLe (iidLawW n q w m) 2 η) {m : ℕ} (hm : T₁ + T₂ ≤ m) :
    SErrLe (iidLawW n q w m) 2 (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  have hs := sErrLe_one_iidLawW_of_aFwdLe hw0 hw1 (h1 T₁ le_rfl)
  have hv := h2 (m - T₁) (by omega)
  have h := iidLevelW hw0 hw1 2 (by norm_num) δ η T₁ (m - T₁) T₁ (m - T₁) (by omega) hs hv hs hv
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- The amplification step from the errors at `T₁` and `T₂` gates only (appending gates does not increase them). -/
theorem sErrLe_two_iidLawW_of_aFwdLe_at {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ T₂ : ℕ}
    {δ η : ℝ} (h1 : AFwdLe (iidLawW n q w T₁) 1 δ) (h2 : AFwdLe (iidLawW n q w T₂) 2 η) {m : ℕ}
    (hm : T₁ + T₂ ≤ m) : SErrLe (iidLawW n q w m) 2 (η + 2 * δ + 4 * Real.sqrt (2 * δ)) :=
  sErrLe_two_iidLawW_of_aFwdLe hw0 hw1 (fun _ h => aFwdLe_iidLawW_of_le hw0 hw1 h1 h)
    (fun _ h => aFwdLe_iidLawW_of_le hw0 hw1 h2 h) hm

end StrongKDesign
