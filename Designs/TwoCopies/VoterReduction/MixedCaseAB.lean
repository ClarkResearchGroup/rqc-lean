import Designs.TwoCopies.VoterReduction.MixedAlg
import Designs.TwoCopies.VoterReduction.MixedExp

/-!
# Strong designs, mixed types: the cases `(U, U†)` and `(U†, U)`

With `V_s = d⁻¹ ∑_{b,c} conj(P_s(b,c)) V(b,·; c,·)` one has `V = ∑_s P_s ⊗ V_s`, so that
`(U† ⊗ 1) V (U ⊗ 1) = ∑_s (U† P_s U) ⊗ V_s` and `(U ⊗ 1) V (U† ⊗ 1) = ∑_s (U P_s U†) ⊗ V_s`
(`Y_fwdadj`, `Y_adjfwd`). The operator `L_{s,s'}` is `P_{s'} ⊗ V_s = (P_{s'} ⊗ 1)(1 ⊗ V_s)`.
`caseA` is the `MixedCase` for `(Q₁, Q₂) = (fwd, adj)` with `tw1`, `caseB` the one for `(adj, fwd)` with `tw2`.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ} [NeZero q]

theorem sum_tw_mul (A B : Matrix (Reg n q) (Reg n q) ℂ) (i k b c : Reg n q) :
    ∑ s, (A * pauli s * B) i k * (((q : ℂ) ^ n)⁻¹ * star (pauli s b c)) = A i b * B c k := by
  have h := sum_mul_pauli_star A B i k b c
  have hd : ((q : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have : ∀ s : PString n q, (A * pauli s * B) i k * (((q : ℂ) ^ n)⁻¹ * star (pauli s b c)) =
      ((q : ℂ) ^ n)⁻¹ * ((A * pauli s * B) i k * star (pauli s b c)) := fun s => by ring
  simp_rw [this]
  rw [← Finset.mul_sum, h]
  field_simp

section AB

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `V_s = d⁻¹ ∑_{b,c} conj(P_s(b,c)) V(b, i; c, j)`. -/
def Vs (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s : PString n q) : Matrix α α ℂ :=
  Matrix.of fun i j => ((q : ℂ) ^ n)⁻¹ * ∑ b, ∑ c, star (pauli s b c) * V (b, i) (c, j)

/-- The coefficient operators of the expansion `Y = ∑_s ∑_{i,k} M_s(i,k) β_{s,i,k}`. -/
def betaAB (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s : PString n q) (i k : Reg n q) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  Matrix.of fun x y => if x.1 = i ∧ y.1 = k then Vs V s x.2 y.2 else 0

omit [Fintype α] [DecidableEq α] in
theorem sum_tw_Vs (A B : Matrix (Reg n q) (Reg n q) ℂ) (V : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (a d : Reg n q) (i j : α) :
    ∑ s, (A * pauli s * B) a d * Vs V s i j = ∑ b, ∑ c, A a b * V (b, i) (c, j) * B c d := by
  have : ∀ s : PString n q, (A * pauli s * B) a d * Vs V s i j =
      ∑ b, ∑ c, V (b, i) (c, j) * ((A * pauli s * B) a d * (((q : ℂ) ^ n)⁻¹ * star (pauli s b c))) := by
    intro s
    simp only [Vs, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, sum_tw_mul]
  ring

omit [NeZero q] [Fintype α] [DecidableEq α] in
theorem sum_betaAB (M : PString n q → Matrix (Reg n q) (Reg n q) ℂ)
    (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (a d : Reg n q) (i j : α) :
    (∑ s, ∑ i₀, ∑ k₀, M s i₀ k₀ • betaAB V s i₀ k₀) (a, i) (d, j) = ∑ s, M s a d * Vs V s i j := by
  simp [Matrix.sum_apply, betaAB, ite_and]

theorem Y_fwdadj (U : Matrix (Reg n q) (Reg n q) ℂ) (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (Uᴴ ⊗ₖ (1 : Matrix α α ℂ)) * V * (U ⊗ₖ (1 : Matrix α α ℂ)) =
      ∑ s, ∑ i, ∑ k, tw1 s U i k • betaAB V s i k := by
  ext ⟨a, i⟩ ⟨d, j⟩
  rw [Y_entry, sum_betaAB]
  exact (sum_tw_Vs Uᴴ U V a d i j).symm

theorem Y_adjfwd (U : Matrix (Reg n q) (Reg n q) ℂ) (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (U ⊗ₖ (1 : Matrix α α ℂ)) * V * (Uᴴ ⊗ₖ (1 : Matrix α α ℂ)) =
      ∑ s, ∑ i, ∑ k, tw2 s U i k • betaAB V s i k := by
  ext ⟨a, i⟩ ⟨d, j⟩
  rw [Y_entry, sum_betaAB]
  exact (sum_tw_Vs U Uᴴ V a d i j).symm

omit [NeZero q] in
theorem Lg_betaAB (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s s' : PString n q) :
    Lg (betaAB V) s s' = (pauli s' ⊗ₖ (1 : Matrix α α ℂ)) * (1 ⊗ₖ Vs V s) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  ext ⟨a, i⟩ ⟨d, j⟩
  simp [Lg, betaAB, Matrix.sum_apply, ite_and]

end AB

theorem Vs_pauli_kron (s s₀ : PString n q) :
    Vs (pauli s₀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) s = if s = s₀ then 1 else 0 := by
  ext i j
  have hd : ((q : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  simp only [Vs, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have : ∀ b c : Reg n q, star (pauli s b c) * (pauli s₀ b c * if i = j then (1 : ℂ) else 0) =
      (if i = j then 1 else 0) * (star (pauli s b c) * pauli s₀ b c) := fun b c => by ring
  simp_rw [this]
  have h2 : ∑ b : Reg n q, ∑ c : Reg n q, (if i = j then (1 : ℂ) else 0) * (star (pauli s b c) * pauli s₀ b c) =
      (if i = j then 1 else 0) * ∑ z : Reg n q × Reg n q, star (pauli s z.1 z.2) * pauli s₀ z.1 z.2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  rw [h2, sum_star_pauli_mul]
  by_cases h : s = s₀
  · subst h; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, hd]
  · simp [h]

/-- The `MixedCase` for `(Q₁, Q₂) = (fwd, adj)` with `tw1`, and `(adj, fwd)` with `tw2`: the shared data. -/
def caseAB (Q₁ Q₂ : Query) (Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ)
    (hMc : ∀ s, Continuous (Mf s))
    (hY : ∀ (α : Type) [Fintype α] [DecidableEq α] (V : Matrix (Reg n q × α) (Reg n q × α) ℂ)
      (U : Matrix (Reg n q) (Reg n q) ℂ), (Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * V *
      (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ)) = ∑ s, ∑ i, ∑ k, Mf s U i k • betaAB V s i k) :
    MixedCase n q Q₁ Q₂ Mf where
  W α _ _ s' := pauli s' ⊗ₖ (1 : Matrix α α ℂ)
  R α _ _ V s := (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ Vs V s
  W_unitary α _ _ s' := kron_one_mem_unitary (Rqc.pauliStr_mem_unitary s')
  avg α _ _ x Ω _ _ _ _ μ _ Ψ hΨ K hK := by
    rw [avg_of_decomp hMc x (betaAB x.V) (hY α x.V) μ Ψ hΨ K hK]
    simp only [Lg_betaAB]
  exists_exp s₀ := by
    let φ : Reg n q × Reg n q → ℂ := fun z => omega0 n q z / cc n q
    refine ⟨mkExp φ sum_omega0 (pauli s₀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ))
      (kron_one_mem_unitary (Rqc.pauliStr_mem_unitary s₀)), bellA, orth_bellA, ?_⟩
    intro s s'
    refine cond_of_vectors (fun s' => pauli s' ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ))
      (fun s => (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ Vs (pauli s₀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) s)
      φ φ s₀ bellA ?_ ?_ s s'
    · intro s
      rw [Vs_pauli_kron]
      split_ifs
      · simp
      · simp
    · intro s'
      ext ⟨a, i⟩
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, φ, omega0, bellA, mul_ite, div_eq_mul_inv]

/-- The case `(Q₁, Q₂) = (U, U†)`. -/
def caseA : MixedCase n q .fwd .adj tw1 :=
  caseAB .fwd .adj tw1 continuous_tw1 fun _ _ _ V U => Y_fwdadj U V

/-- The case `(Q₁, Q₂) = (U†, U)`. -/
def caseB : MixedCase n q .adj .fwd tw2 :=
  caseAB .adj .fwd tw2 continuous_tw2 fun _ _ _ V U => Y_adjfwd U V

end StrongDesign
