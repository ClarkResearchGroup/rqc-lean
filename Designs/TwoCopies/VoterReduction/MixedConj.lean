import Designs.TwoCopies.VoterReduction.SameTypes

/-!
# Strong designs, mixed types: complex conjugation of experiments

`cq` exchanges `U ↔ Ū` and `Uᵀ ↔ U†`; `conjExp x` is the entrywise complex conjugate of an experiment. Then
`output (cq Q₁) (cq Q₂) (conjExp x) U` is the entrywise conjugate of `output Q₁ Q₂ x U`, so the two
experiments have the same acceptance probability for every `U` (`accept_conjExp`) and the same advantage
(`advantage_conjExp`).
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- Complex conjugation of the query type. -/
def cq : Query → Query
  | .fwd => .conj
  | .trans => .adj
  | .adj => .trans
  | .conj => .fwd

@[simp] theorem cq_cq (Q : Query) : cq (cq Q) = Q := by cases Q <;> rfl

theorem cq_forward (Q : Query) : (cq Q).forward = !Q.forward := by cases Q <;> rfl

theorem cq_apply {ι : Type*} (Q : Query) (U : Matrix ι ι ℂ) : (cq Q).apply U = (Q.apply U).map star := by
  cases Q
  · rfl
  · rfl
  · ext i j; simp [cq, Query.apply]
  · ext i j; simp [cq, Query.apply]

theorem map_star_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

theorem map_star_kron_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A : Matrix ι ι ℂ) : (A ⊗ₖ (1 : Matrix α α ℂ)).map star = A.map star ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;> simp [Matrix.kroneckerMap_apply, h]

theorem map_star_conjTranspose {ι : Type*} (A : Matrix ι ι ℂ) : (Aᴴ).map star = (A.map star)ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The entrywise complex conjugate of an experiment. -/
def conjExp (x : Experiment n q α) : Experiment n q α where
  ρ := x.ρ.map star
  ρ_psd := by
    have : x.ρ.map star = x.ρᵀ := by ext i j; exact x.ρ_psd.1.apply j i
    rw [this]; exact x.ρ_psd.transpose
  ρ_trace := by
    have : x.ρ.map star = x.ρᵀ := by ext i j; exact x.ρ_psd.1.apply j i
    rw [this, Matrix.trace_transpose, x.ρ_trace]
  V := x.V.map star
  V_unitary := by
    have h : x.V ∈ Matrix.unitaryGroup (Reg n q × α) ℂ := x.V_unitary
    exact Matrix.map_star_mem_unitaryGroup_iff.mpr h
  E := x.E.map star
  E_psd := by
    have : x.E.map star = x.Eᵀ := by ext i j; exact x.E_psd.1.apply j i
    rw [this]; exact x.E_psd.transpose
  E_le_one := by
    have : (1 - x.E).map star = (1 - x.E)ᵀ := by ext i j; exact x.E_le_one.1.apply j i
    have h2 : (1 - x.E.map star) = (1 - x.E).map star := by
      ext i j; simp [Matrix.one_apply]
    rw [h2, this]; exact x.E_le_one.transpose

theorem output_conjExp (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    output (cq Q₁) (cq Q₂) (conjExp x) U = (output Q₁ Q₂ x U).map star := by
  unfold output
  simp only [cq_apply, conjExp]
  simp only [map_star_mul, map_star_kron_one, map_star_conjTranspose]

theorem accept_conjExp (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    accept (cq Q₁) (cq Q₂) (conjExp x) U = accept Q₁ Q₂ x U := by
  unfold accept
  rw [output_conjExp]
  have : (conjExp x).E = x.E.map star := rfl
  rw [this, ← map_star_mul]
  have h : ∀ A : Matrix (Reg n q × α) (Reg n q × α) ℂ, (A.map star).trace = star A.trace := fun A => by
    simp [Matrix.trace, star_sum]
  rw [h, Complex.star_def, Complex.conj_re]

theorem advantage_conjExp {L : ℕ} (S : Fin L → Edge n) (Q₁ Q₂ : Query) (x : Experiment n q α) :
    advantage S (cq Q₁) (cq Q₂) (conjExp x) = advantage S Q₁ Q₂ x := by
  unfold advantage
  simp only [accept_conjExp]

end StrongDesign
