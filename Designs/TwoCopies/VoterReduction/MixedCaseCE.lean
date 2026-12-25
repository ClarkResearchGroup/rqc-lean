import Designs.TwoCopies.VoterReduction.MixedCaseAB
import Designs.TwoCopies.VoterReduction.MixedExp

/-!
# Strong designs, mixed types: the cases `(U, Ū)` and `(Uᵀ, U†)`

* `(Q₁, Q₂) = (fwd, conj)` with `tw2`: `Ū(a,b) U(c,d) = d⁻¹ ∑_s (U P_s U†)(c,a) conj(P_s(d,b))`, so that
  `L_{s,s'} = (P_{s'}ᵀ ⊗ 1) R_s` with `R_s(z, y) = d⁻¹ ∑_b conj(P_s(y₁,b)) V((b,z₂),(z₁,y₂))` (`caseC`);
* `(Q₁, Q₂) = (trans, adj)` with `tw1`: `U†(a,b) Uᵀ(c,d) = d⁻¹ ∑_s (U† P_s U)(a,c) conj(P_s(b,d))`, so that
  `L_{s,s'} = (P_{s'} ⊗ 1) R_s` with `R_s(z, y) = d⁻¹ ∑_b conj(P_s(b,y₁)) V((b,z₂),(z₁,y₂))` (`caseE`).

The optimal experiments take `V` the swap of the register and its copy.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ} [NeZero q]

section CE

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Expansion coefficients for `(fwd, conj)`. -/
def betaC (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s : PString n q) (i k : Reg n q) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  Matrix.of fun x y => if x.1 = k then ((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s y.1 b) * V (b, x.2) (i, y.2) else 0

/-- `R_s` for `(fwd, conj)`. -/
def RC (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s : PString n q) : Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  Matrix.of fun z y => ((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s y.1 b) * V (b, z.2) (z.1, y.2)

/-- Expansion coefficients for `(trans, adj)`. -/
def betaE (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s : PString n q) (i k : Reg n q) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  Matrix.of fun x y => if x.1 = i then ((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s b y.1) * V (b, x.2) (k, y.2) else 0

/-- `R_s` for `(trans, adj)`. -/
def RE (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s : PString n q) : Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  Matrix.of fun z y => ((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s b y.1) * V (b, z.2) (z.1, y.2)

theorem Y_fwdconj (U : Matrix (Reg n q) (Reg n q) ℂ) (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (U.map star ⊗ₖ (1 : Matrix α α ℂ)) * V * (U ⊗ₖ (1 : Matrix α α ℂ)) =
      ∑ s, ∑ i, ∑ k, tw2 s U i k • betaC V s i k := by
  ext ⟨a, i'⟩ ⟨d, j'⟩
  rw [Y_entry]
  have h1 : (∑ s, ∑ i, ∑ k, tw2 s U i k • betaC V s i k) (a, i') (d, j') =
      ∑ s, ∑ c, (U * pauli s * Uᴴ) c a * (((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s d b) * V (b, i') (c, j')) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, betaC, Matrix.of_apply, smul_eq_mul, tw2, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1]
  have h2 : ∀ s : PString n q, ∀ c : Reg n q, (U * pauli s * Uᴴ) c a *
      (((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s d b) * V (b, i') (c, j')) =
      ∑ b, V (b, i') (c, j') * ((U * pauli s * Uᴴ) c a * (((q : ℂ) ^ n)⁻¹ * star (pauli s d b))) := by
    intro s c
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h2]
  have h3 : ∀ b c : Reg n q, U.map star a b * V (b, i') (c, j') * U c d =
      ∑ s, V (b, i') (c, j') * ((U * pauli s * Uᴴ) c a * (((q : ℂ) ^ n)⁻¹ * star (pauli s d b))) := by
    intro b c
    rw [← Finset.mul_sum, sum_tw_mul U Uᴴ c a d b]
    simp only [Matrix.map_apply, Matrix.conjTranspose_apply]
    ring
  simp_rw [h3]
  rw [Finset.sum_comm]
  have h4 : ∀ c : Reg n q, ∑ b : Reg n q, ∑ s : PString n q, V (b, i') (c, j') *
      ((U * pauli s * Uᴴ) c a * (((q : ℂ) ^ n)⁻¹ * star (pauli s d b))) =
      ∑ s : PString n q, ∑ b : Reg n q, V (b, i') (c, j') *
      ((U * pauli s * Uᴴ) c a * (((q : ℂ) ^ n)⁻¹ * star (pauli s d b))) := fun c => Finset.sum_comm
  simp_rw [h4]
  rw [Finset.sum_comm]

theorem Y_transadj (U : Matrix (Reg n q) (Reg n q) ℂ) (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (Uᴴ ⊗ₖ (1 : Matrix α α ℂ)) * V * (Uᵀ ⊗ₖ (1 : Matrix α α ℂ)) =
      ∑ s, ∑ i, ∑ k, tw1 s U i k • betaE V s i k := by
  ext ⟨a, i'⟩ ⟨d, j'⟩
  rw [Y_entry]
  have h1 : (∑ s, ∑ i, ∑ k, tw1 s U i k • betaE V s i k) (a, i') (d, j') =
      ∑ s, ∑ c, (Uᴴ * pauli s * U) a c * (((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s b d) * V (b, i') (c, j')) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, betaE, Matrix.of_apply, smul_eq_mul, tw1, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1]
  have h2 : ∀ s : PString n q, ∀ c : Reg n q, (Uᴴ * pauli s * U) a c *
      (((q : ℂ) ^ n)⁻¹ * ∑ b, star (pauli s b d) * V (b, i') (c, j')) =
      ∑ b, V (b, i') (c, j') * ((Uᴴ * pauli s * U) a c * (((q : ℂ) ^ n)⁻¹ * star (pauli s b d))) := by
    intro s c
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h2]
  have h3 : ∀ b c : Reg n q, Uᴴ a b * V (b, i') (c, j') * Uᵀ c d =
      ∑ s, V (b, i') (c, j') * ((Uᴴ * pauli s * U) a c * (((q : ℂ) ^ n)⁻¹ * star (pauli s b d))) := by
    intro b c
    rw [← Finset.mul_sum, sum_tw_mul Uᴴ U a c b d]
    simp only [Matrix.transpose_apply]
    ring
  simp_rw [h3]
  rw [Finset.sum_comm]
  have h4 : ∀ c : Reg n q, ∑ b : Reg n q, ∑ s : PString n q, V (b, i') (c, j') *
      ((Uᴴ * pauli s * U) a c * (((q : ℂ) ^ n)⁻¹ * star (pauli s b d))) =
      ∑ s : PString n q, ∑ b : Reg n q, V (b, i') (c, j') *
      ((Uᴴ * pauli s * U) a c * (((q : ℂ) ^ n)⁻¹ * star (pauli s b d))) := fun c => Finset.sum_comm
  simp_rw [h4]
  rw [Finset.sum_comm]

omit [NeZero q] in
theorem Lg_betaC (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s s' : PString n q) :
    Lg (betaC V) s s' = ((pauli s')ᵀ ⊗ₖ (1 : Matrix α α ℂ)) * RC V s := by
  ext ⟨a, i⟩ ⟨d, j⟩
  simp [Lg, betaC, RC, Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite]

omit [NeZero q] in
theorem Lg_betaE (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (s s' : PString n q) :
    Lg (betaE V) s s' = (pauli s' ⊗ₖ (1 : Matrix α α ℂ)) * RE V s := by
  ext ⟨a, i⟩ ⟨d, j⟩
  simp [Lg, betaE, RE, Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite]

end CE

omit [NeZero q] in
theorem RC_swap (s : PString n q) (z y : Reg n q × Reg n q) :
    RC (swapMat n q) s z y = if z.1 = z.2 then ((q : ℂ) ^ n)⁻¹ * star (pauli s y.1 y.2) else 0 := by
  simp only [RC, swapMat, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  by_cases h : z.1 = z.2
  · simp only [h, ↓reduceIte]
    simp [eq_comm]
  · simp only [h, ↓reduceIte]
    simp [eq_comm]

omit [NeZero q] in
theorem RE_swap (s : PString n q) (z y : Reg n q × Reg n q) :
    RE (swapMat n q) s z y = if z.1 = z.2 then ((q : ℂ) ^ n)⁻¹ * star (pauli s y.2 y.1) else 0 := by
  simp only [RE, swapMat, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  by_cases h : z.1 = z.2
  · simp only [h, ↓reduceIte]
    simp [eq_comm]
  · simp only [h, ↓reduceIte]
    simp [eq_comm]

theorem sum_bellA_self (s : PString n q) :
    ∑ z : Reg n q × Reg n q, bellA s z * star (bellA s z) = 1 := by
  have := orth_bellA (n := n) (q := q) s s
  simp only [ite_true] at this
  rw [← this]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

theorem sum_bellT_self (s : PString n q) :
    ∑ z : Reg n q × Reg n q, bellT s z * star (bellT s z) = 1 := by
  have := orth_bellT (n := n) (q := q) s s
  simp only [ite_true] at this
  rw [← this]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

theorem RC_swap_mulVec (s s₀ : PString n q) :
    RC (swapMat n q) s *ᵥ bellA s₀ = if s = s₀ then (fun z => omega0 n q z / cc n q) else 0 := by
  have hd : ((q : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  ext z
  simp only [Matrix.mulVec, dotProduct, RC_swap, ite_mul, zero_mul]
  by_cases hz : z.1 = z.2
  · simp only [hz, ite_true, omega0]
    have : ∀ y : Reg n q × Reg n q, ((q : ℂ) ^ n)⁻¹ * star (pauli s y.1 y.2) * bellA s₀ y =
        ((q : ℂ) ^ n)⁻¹ * (cc n q)⁻¹ * (star (pauli s y.1 y.2) * pauli s₀ y.1 y.2) := by
      intro y; simp only [bellA, div_eq_mul_inv]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, sum_star_pauli_mul]
    by_cases h : s = s₀
    · subst h; simp only [ite_true]; field_simp; simp only [hz, ↓reduceIte]
    · simp [h]
  · simp [hz, omega0]
    by_cases h : s = s₀ <;> simp [h, hz]

theorem RE_swap_mulVec (s s₀ : PString n q) :
    RE (swapMat n q) s *ᵥ bellT s₀ = if s = s₀ then (fun z => omega0 n q z / cc n q) else 0 := by
  have hd : ((q : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  ext z
  simp only [Matrix.mulVec, dotProduct, RE_swap, ite_mul, zero_mul]
  by_cases hz : z.1 = z.2
  · simp only [hz, ite_true, omega0]
    have : ∀ y : Reg n q × Reg n q, ((q : ℂ) ^ n)⁻¹ * star (pauli s y.2 y.1) * bellT s₀ y =
        ((q : ℂ) ^ n)⁻¹ * (cc n q)⁻¹ * (star (pauli s y.2 y.1) * pauli s₀ y.2 y.1) := by
      intro y; simp only [bellT, div_eq_mul_inv]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, sum_star_pauli_mul_swap]
    by_cases h : s = s₀
    · subst h; simp only [ite_true]; field_simp; simp only [hz, ↓reduceIte]
    · simp [h]
  · simp [hz, omega0]
    by_cases h : s = s₀ <;> simp [h, hz]

omit [NeZero q] in
theorem kron_one_mulVec_omega0 (A : Matrix (Reg n q) (Reg n q) ℂ) :
    (A ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ (fun z => omega0 n q z / cc n q) =
      fun z => A z.1 z.2 / cc n q := by
  ext ⟨a, i⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, omega0,
    mul_ite, div_eq_mul_inv]

theorem pauliT_mem_unitary (s : PString n q) :
    (pauli s)ᵀ ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
  have h : pauli s ∈ Matrix.unitaryGroup (Reg n q) ℂ := Rqc.pauliStr_mem_unitary s
  exact Matrix.transpose_mem_unitaryGroup_iff.mpr h

/-- The case `(Q₁, Q₂) = (U, Ū)`. -/
def caseC : MixedCase n q .fwd .conj tw2 where
  W α _ _ s' := (pauli s')ᵀ ⊗ₖ (1 : Matrix α α ℂ)
  R α _ _ V s := RC V s
  W_unitary α _ _ s' := kron_one_mem_unitary (pauliT_mem_unitary s')
  avg α _ _ x Ω _ _ _ _ μ _ Ψ hΨ K hK := by
    rw [avg_of_decomp (Q₁ := .fwd) (Q₂ := .conj) continuous_tw2 x (betaC x.V) (fun U => Y_fwdconj U x.V) μ Ψ hΨ K hK]
    simp only [Lg_betaC]
  exists_exp s₀ := by
    refine ⟨mkExp (bellA s₀) (sum_bellA_self s₀) (swapMat n q) swapMat_mem_unitary, bellT, orth_bellT, ?_⟩
    intro s s'
    refine cond_of_vectors (fun s' => (pauli s')ᵀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ))
      (fun s => RC (swapMat n q) s) (bellA s₀) (fun z => omega0 n q z / cc n q) s₀ bellT
      (fun s => RC_swap_mulVec s s₀) ?_ s s'
    intro s'
    rw [kron_one_mulVec_omega0]
    ext z
    simp [bellT, Matrix.transpose_apply]

/-- The case `(Q₁, Q₂) = (Uᵀ, U†)`. -/
def caseE : MixedCase n q .trans .adj tw1 where
  W α _ _ s' := pauli s' ⊗ₖ (1 : Matrix α α ℂ)
  R α _ _ V s := RE V s
  W_unitary α _ _ s' := kron_one_mem_unitary (Rqc.pauliStr_mem_unitary s')
  avg α _ _ x Ω _ _ _ _ μ _ Ψ hΨ K hK := by
    rw [avg_of_decomp (Q₁ := .trans) (Q₂ := .adj) continuous_tw1 x (betaE x.V) (fun U => Y_transadj U x.V) μ Ψ hΨ K hK]
    simp only [Lg_betaE]
  exists_exp s₀ := by
    refine ⟨mkExp (bellT s₀) (sum_bellT_self s₀) (swapMat n q) swapMat_mem_unitary, bellA, orth_bellA, ?_⟩
    intro s s'
    refine cond_of_vectors (fun s' => pauli s' ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ))
      (fun s => RE (swapMat n q) s) (bellT s₀) (fun z => omega0 n q z / cc n q) s₀ bellA
      (fun s => RE_swap_mulVec s s₀) ?_ s s'
    intro s'
    rw [kron_one_mulVec_omega0]
    rfl

end StrongDesign
