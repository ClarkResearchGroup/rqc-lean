import Designs.TwoCopies.VoterReduction.MixedMain
import Designs.TwoCopies.VoterReduction.MixedTwirl

/-!
# Strong designs, mixed types: algebra of Pauli strings and the swap

* `sum_mul_pauli_star`: `∑_s (A P_s B)(i,k) conj(P_s(b,c)) = q^n A(i,b) B(c,k)`;
* `Y_entry`: the entries of `(Q₂U ⊗ 1) V (Q₁U ⊗ 1)`;
* `sum_star_pauli_mul`, `sum_star_pauli_mul_swap`: orthogonality of the Pauli strings as vectors on `Reg × Reg`;
* `swapMat`: the swap of two registers, unitary.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ} [NeZero q]

theorem sum_mul_pauli_star (A B : Matrix (Reg n q) (Reg n q) ℂ) (i k b c : Reg n q) :
    ∑ s, (A * pauli s * B) i k * star (pauli s b c) = (q : ℂ) ^ n * (A i b * B c k) := by
  have h : ∀ s : PString n q, (A * pauli s * B) i k * star (pauli s b c) =
      ∑ x, ∑ y, A i x * B y k * (Rqc.pauliStr s x y * star (Rqc.pauliStr s b c)) := by
    intro s
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    change _ = A i x * B y k * (pauli s x y * star (pauli s b c))
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Reg n q, ∑ s : PString n q, ∑ y : Reg n q,
      A i x * B y k * (Rqc.pauliStr s x y * star (Rqc.pauliStr s b c)) =
      ∑ y : Reg n q, A i x * B y k * (if x = b ∧ y = c then (q : ℂ) ^ n else 0) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, Rqc.sum_pauliStr_mul_star]
  simp_rw [h2]
  simp only [mul_ite, mul_zero, ite_and]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c]
    · simp; ring
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx; simp [hx]
  · simp

omit [NeZero q] in
theorem Y_entry {α : Type*} [Fintype α] [DecidableEq α] (X Z : Matrix (Reg n q) (Reg n q) ℂ)
    (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (a d : Reg n q) (i j : α) :
    ((X ⊗ₖ (1 : Matrix α α ℂ)) * V * (Z ⊗ₖ (1 : Matrix α α ℂ))) (a, i) (d, j) =
      ∑ b, ∑ c, X a b * V (b, i) (c, j) * Z c d := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem sum_ite_and {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : ι) (d : κ)
    (f : ι → κ → ℂ) : ∑ i, ∑ k, (if a = i ∧ d = k then f i k else 0) = f a d := by
  simp [ite_and]

omit [NeZero q] in
/-- The averaged output from an expansion `Y = ∑_{s,i,k} M_s(i,k) β_{s,i,k}`. -/
theorem avg_of_decomp {Q₁ Q₂ : Query}
    {Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ}
    (hMc : ∀ s, Continuous (Mf s)) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α)
    (β : PString n q → Reg n q → Reg n q → Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (hY : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, (Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * x.V *
      (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ)) = ∑ s, ∑ i, ∑ k, Mf s U i k • β s i k)
    {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Ψ : Ω → Matrix (Reg n q) (Reg n q) ℂ) (hΨ : Continuous Ψ)
    (K : Matrix (PString n q) (PString n q) ℝ) (hK : Cov μ (fun s ω => Mf s (Ψ ω)) K) :
    mavg μ (fun ω => output Q₁ Q₂ x (Ψ ω)) =
      ∑ s, ∑ s', (K s s' : ℂ) • (Lg β s s' * x.ρ * (Lg β s s')ᴴ) :=
  mavg_sandwich μ (fun s ω => Mf s (Ψ ω)) K hK
    (fun s t i k j l => integrable_cov_entry μ _ _ ((hMc s).comp hΨ) ((hMc t).comp hΨ) i k j l)
    β x.ρ (fun ω => (Q₂.apply (Ψ ω) ⊗ₖ (1 : Matrix α α ℂ)) * x.V * (Q₁.apply (Ψ ω) ⊗ₖ (1 : Matrix α α ℂ)))
    (fun ω => hY (Ψ ω))

end StrongDesign
