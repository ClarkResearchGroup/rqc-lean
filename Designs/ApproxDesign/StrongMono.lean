import Designs.ApproxDesign.Basic

/-!
# A design for `t + 1` queries is a design for `t` queries

* `Experiment.exists_succ`: every experiment with `t` queries can be done with `t + 1` queries.
* `IsStrongDesign.of_succ`, `IsRelativeDesign.of_succ`: hence a design for `t + 1` queries is one for `t` queries, with
  the same `ε`.
* `IsStrongDesign.of_le`, `IsRelativeDesign.of_le`: the same for any smaller number of queries.

Bob keeps a second copy of the system, in a fixed state, in his memory. After `t` queries he swaps it into the black
box, so that the last query does not touch the state that he measures.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar)

variable {ι : Type} [DecidableEq ι]

/-! ## Adding a spare system -/

/-- Regroup system, memory and spare system. -/
def spareEquiv (ι N : Type) : ι × (N × ι) ≃ (ι × N) × ι := (Equiv.prodAssoc ι N ι).symm

/-- The same with system and spare system exchanged. -/
def swapEquiv (ι N : Type) : ι × (N × ι) ≃ (ι × N) × ι where
  toFun a := ((a.2.2, a.2.1), a.1)
  invFun a := (a.2, (a.1.2, a.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

section Join

variable {α β γ κ : Type}

/-- `A ⊗ B` as a matrix on the regrouped index set `γ`. -/
def join (e : γ ≃ α × β) (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix γ γ ℂ := (A ⊗ₖ B).submatrix e e

theorem join_conjTranspose (e : γ ≃ α × β) (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (join e A B)ᴴ = join e Aᴴ Bᴴ := by
  rw [join, conjTranspose_submatrix, conjTranspose_kronecker, join]

theorem join_sum [Fintype κ] (e : γ ≃ α × β) (A : κ → Matrix α α ℂ) (B : Matrix β β ℂ) :
    ∑ j, join e (A j) B = join e (∑ j, A j) B := by
  ext a b
  simp [join, Matrix.sum_apply, Finset.sum_mul]

theorem join_one [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e : γ ≃ α × β) : join e 1 1 = 1 := by
  rw [join, one_kronecker_one, submatrix_one_equiv]

variable [Fintype α] [Fintype β] [Fintype γ]

theorem join_mul (e : γ ≃ α × β) (A C : Matrix α α ℂ) (B D : Matrix β β ℂ) :
    join e A B * join e C D = join e (A * C) (B * D) := by
  rw [join, join, submatrix_mul_equiv, ← mul_kronecker_mul, join]

theorem join_trace (e : γ ≃ α × β) (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (join e A B).trace = A.trace * B.trace := by
  rw [← trace_kronecker]
  exact e.sum_comp fun i => (A ⊗ₖ B) i i

end Join

theorem kronecker_one_eq_join_spare {N : Type} [DecidableEq N] (A : Matrix ι ι ℂ) :
    A ⊗ₖ (1 : Matrix (N × ι) (N × ι) ℂ) = join (spareEquiv ι N) (A ⊗ₖ (1 : Matrix N N ℂ)) 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [join, spareEquiv, one_apply, kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_symm_apply,
    Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

theorem kronecker_one_eq_join_swap {N : Type} [DecidableEq N] (A : Matrix ι ι ℂ) :
    A ⊗ₖ (1 : Matrix (N × ι) (N × ι) ℂ) = join (swapEquiv ι N) 1 A := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [join, swapEquiv, one_apply, and_comm]

/-- If `φ` intertwines the steps of two iterations, it maps one result to the other. -/
theorem foldl_intertwine {α β : Type} (φ : α → β) (n : ℕ) (f : α → Fin n → α) (g : β → Fin n → β)
    (h : ∀ a k, g (φ a) k = φ (f a k)) (a : α) : Fin.foldl n g (φ a) = φ (Fin.foldl n f a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih _ _ fun a k => h a k.castSucc, h]

/-! ## One more query -/

variable [Fintype ι] {t : ℕ} {ν : Measure (UG ι)} {ε : ℝ}

/-- Every experiment with `t` queries can be done with `t + 1` queries. -/
theorem Experiment.exists_succ (x : Experiment ι t) :
    ∃ (y : Experiment ι (t + 1)) (f : y.Outcome ≃ x.Outcome), (x.QueriesOnlyU → y.QueriesOnlyU) ∧
      ∀ ν o, y.prob ν o = x.prob ν (f o) := by
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa [trace] using x.ρ_trace
  -- the state of the spare system
  let τ : Matrix ι ι ℂ := Matrix.diagonal (Pi.single i 1)
  have hτ : τ.PosSemidef := PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)
  have hτ1 : τ.trace = 1 := by simp [τ, trace_diagonal]
  let e := spareEquiv ι x.Memory
  let s := swapEquiv ι x.Memory
  -- the swap of system and spare system
  let S : Matrix (ι × (x.Memory × ι)) (ι × (x.Memory × ι)) ℂ :=
    (1 : Matrix ((ι × x.Memory) × ι) _ ℂ).submatrix s e
  have hSt : Sᴴ = (1 : Matrix ((ι × x.Memory) × ι) _ ℂ).submatrix e s := by
    rw [conjTranspose_submatrix, conjTranspose_one]
  have hS1 : Sᴴ * S = 1 := by rw [hSt, submatrix_mul_equiv, one_mul, submatrix_one_equiv]
  have hS (A : Matrix (ι × x.Memory) (ι × x.Memory) ℂ) : S * join e A τ * Sᴴ = join s A τ := by
    rw [hSt, join, submatrix_mul_equiv, submatrix_mul_equiv, one_mul, mul_one, join]
  let y : Experiment ι (t + 1) :=
    { Memory := x.Memory × ι
      Kraus := Option x.Kraus
      Outcome := x.Outcome
      query := Fin.snoc x.query .fwd
      ρ := join e x.ρ τ
      ρ_psd := (x.ρ_psd.kronecker hτ).submatrix e
      ρ_trace := by rw [join_trace, x.ρ_trace, hτ1, one_mul]
      K := Fin.snoc (fun k j => j.elim 0 fun j => join e (x.K k j) 1) fun j => j.elim S fun _ => 0
      K_sum := Fin.lastCases (by simp [Fintype.sum_option, hS1]) fun k => by
        simp [Fintype.sum_option, join_conjTranspose, join_mul, join_sum, x.K_sum, join_one]
      M := fun o => join s (x.M o) 1
      M_psd := fun o => ((x.M_psd o).kronecker PosSemidef.one).submatrix s
      M_sum := by rw [join_sum, x.M_sum, join_one] }
  have hrun (U : Matrix ι ι ℂ) : y.run U = join s (x.run U) (U * τ * Uᴴ) := by
    rw [Experiment.run, Fin.foldl_succ_last, show y.ρ = join e x.ρ τ from rfl,
      foldl_intertwine (fun σ => join e σ τ) t fun σ k =>
        (x.query k).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ) * (∑ j, x.K k j * σ * (x.K k j)ᴴ) *
          ((x.query k).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ))ᴴ]
    swap
    · intro σ k
      simp [y, Fintype.sum_option, kronecker_one_eq_join_spare, e, join_conjTranspose, join_mul, join_sum]
    simp [y, Fintype.sum_option, hS, StrongDesign.Query.apply, kronecker_one_eq_join_swap, s, join_conjTranspose,
      join_mul, Experiment.run]
  refine ⟨y, Equiv.refl _, fun hx => Fin.lastCases (by simp [y]) fun k => by simpa [y] using hx k, fun ν o => ?_⟩
  refine integral_congr_ae (.of_forall fun U => ?_)
  have hU : (U : Matrix ι ι ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have h : (y.M o * y.run U).trace = (x.M o * x.run U).trace := by
    rw [hrun, join_mul, join_trace, one_mul, trace_mul_comm (U * τ : Matrix ι ι ℂ), ← mul_assoc, hU, one_mul, hτ1,
      mul_one]
  exact congrArg Complex.re h

/-- A strong design for `t + 1` queries is one for `t` queries. -/
theorem IsStrongDesign.of_succ (h : IsStrongDesign ν (t + 1) ε) : IsStrongDesign ν t ε := by
  refine ⟨h.1, fun x guess => ?_⟩
  obtain ⟨y, f, -, hy⟩ := x.exists_succ
  refine le_of_eq_of_le ?_ (h.2 y (guess ∘ f))
  simp only [Experiment.successProb, hy, Function.comp_apply]
  exact congrArg (1 / 2 * ·) (f.sum_comp fun o => if guess o then x.prob ν o else x.prob (haar ι) o).symm

/-- A relative-error design for `t + 1` queries is one for `t` queries. -/
theorem IsRelativeDesign.of_succ (h : IsRelativeDesign ν (t + 1) ε) : IsRelativeDesign ν t ε := by
  refine ⟨h.1, fun x hx o => ?_⟩
  obtain ⟨y, f, hf, hy⟩ := x.exists_succ
  simpa [hy] using h.2 y (hf hx) (f.symm o)

/-- A strong design for `t` queries is one for any smaller number of queries. -/
theorem IsStrongDesign.of_le {s : ℕ} (hst : s ≤ t) (h : IsStrongDesign ν t ε) : IsStrongDesign ν s ε := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- A relative-error design for `t` queries is one for any smaller number of queries. -/
theorem IsRelativeDesign.of_le {s : ℕ} (hst : s ≤ t) (h : IsRelativeDesign ν t ε) : IsRelativeDesign ν s ε := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

end ApproxDesign
