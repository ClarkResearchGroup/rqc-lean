import RqcLean.Haar.Twirl2
import RqcLean.Haar.Twirl2Operator
import RqcLean.Haar.MatrixIntegral

/-!
# The Haar twirl of a superoperator `X ↦ P X Q†`, and twirls in an orthogonal unitary operator basis

For `ι` finite with `D = card ι ≥ 2` and arbitrary `P Q X : Matrix ι ι ℂ`:
`∫ (U†PU) X (U†QU)† dU = x • X + (y · tr X) • 1`,
`x = (D tr P tr Q† − tr(P Q†)) / (D (D²−1))`, `y = (D tr(P Q†) − tr P tr Q†) / (D (D²−1))`
(`integral_conj_PXQ`, in the form `U P U†` : `integral_cj_PXQ`; both are entrywise integrals).
It is the degree-two twirl `twirl2gι_eq` applied to `A ⊗ B` and contracted with `X`.

* `integral_conj_basis`, `integral_cj_basis`: if `P : β → Matrix ι ι ℂ` is an orthogonal operator basis with
  `P b₀ = 1` and `∑ b, P b Y (P b)† = D tr Y · 1`, then the twirl of `P b X (P c)†` is `0` for `b ≠ c`, `X` for
  `b = c = b₀`, and `(D²−1)⁻¹ ∑_{r ≠ b₀} P r X (P r)†` for `b = c ≠ b₀`.
* `entrywise_integral_lift_kron`: lifting such a twirl identity to `ι × κ` (`F u ⊗ₖ 1`), via the purely algebraic
  `kron_one_mul_mul_apply`.
* Blocks `blk M a b` of a matrix on `n × α`: `blk_kron_one_mul`, `blk_mul_kron_one`, `blk_kron_one_mul_mul`
  (`(A ⊗ 1) M (B ⊗ 1)` has blocks `A (blk M a b) B`), `blk_ext`, `ofBlk` (the matrix with given blocks),
  `commute_kron_one_of_blk`; `sub_kronecker'`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contract_one_swap (X : Matrix ι ι ℂ) (a b : ℂ) (i j : ι) :
    ∑ l, ∑ k, X k l * (((a • (1 : Matrix (ι × ι) (ι × ι) ℂ) + b • (swapOp : Matrix (ι × ι) (ι × ι) ℂ)) :
        Matrix (ι × ι) (ι × ι) ℂ) (i, l) (k, j))
      = (a • X + (b * X.trace) • (1 : Matrix ι ι ℂ)) i j := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, swapOp, Matrix.of_apply,
    smul_eq_mul, Prod.mk.injEq, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro l _ hl; apply Finset.sum_eq_zero; intro k _; simp [hl]
    · simp
  · by_cases hij : i = j
    · subst hij
      simp [Matrix.trace, Matrix.diag, Finset.mul_sum, mul_comm]
    · simp [hij]

/-- the `U P U†` form of the twirl of `X ↦ P X Q†` -/
theorem integral_cj_PXQ (hd : 2 ≤ Fintype.card ι) (P Q X : Matrix ι ι ℂ) :
    (Matrix.of fun i j => ∫ u : UGι ι, (cjι u P * X * (cjι u Q)ᴴ) i j ∂haarι ι)
      = (((Fintype.card ι : ℂ) * (P.trace * Qᴴ.trace) - (P * Qᴴ).trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) • X
        + ((((Fintype.card ι : ℂ) * (P * Qᴴ).trace - P.trace * Qᴴ.trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) * X.trace) • (1 : Matrix ι ι ℂ) := by
  have hT := twirl2gι_eq P Qᴴ hd
  have hconj : ∀ u : UGι ι, (cjι u Q)ᴴ = cjι u Qᴴ := by
    intro u; simp [cjι, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  ext i j
  have hent : ∀ u : UGι ι, (cjι u P * X * (cjι u Q)ᴴ) i j
      = ∑ l, ∑ k, X k l * (cjι u P ⊗ₖ cjι u Qᴴ) (i, l) (k, j) := by
    intro u
    rw [hconj, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.kroneckerMap_apply]; ring
  have hint : ∀ k l, Integrable (fun u : UGι ι => X k l * (cjι u P ⊗ₖ cjι u Qᴴ) (i, l) (k, j)) (haarι ι) :=
    fun k l => ((integrable_of_continuous (haarι ι)
      ((continuous_kron P Qᴴ).matrix_elem (i, l) (k, j)))).const_mul _
  simp only [Matrix.of_apply, hent]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hint k l]
  have h1 : ∀ l, ∫ u : UGι ι, ∑ k, X k l * (cjι u P ⊗ₖ cjι u Qᴴ) (i, l) (k, j) ∂haarι ι
      = ∑ k, X k l * twirl2gι ι P Qᴴ (i, l) (k, j) := by
    intro l
    rw [integral_finsetSum _ fun k _ => hint k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]; rfl
  simp only [h1, hT]
  exact contract_one_swap X _ _ i j

/-- the `U† P U` form of the twirl of `X ↦ P X Q†` (inversion invariance of the Haar measure) -/
theorem integral_conj_PXQ (hd : 2 ≤ Fintype.card ι) (P Q X : Matrix ι ι ℂ) :
    (Matrix.of fun i j => ∫ u : UGι ι,
        (((u : Matrix ι ι ℂ)ᴴ * P * (u : Matrix ι ι ℂ)) * X *
          ((u : Matrix ι ι ℂ)ᴴ * Q * (u : Matrix ι ι ℂ))ᴴ) i j ∂haarι ι)
      = (((Fintype.card ι : ℂ) * (P.trace * Qᴴ.trace) - (P * Qᴴ).trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) • X
        + ((((Fintype.card ι : ℂ) * (P * Qᴴ).trace - P.trace * Qᴴ.trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) * X.trace) • (1 : Matrix ι ι ℂ) := by
  rw [← integral_cj_PXQ hd P Q X]
  ext i j
  simp only [Matrix.of_apply]
  rw [← integral_inv_eq_self (fun u : UGι ι => (cjι u P * X * (cjι u Q)ᴴ) i j) (haarι ι)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hu : ((u⁻¹ : UGι ι) : Matrix ι ι ℂ) = (u : Matrix ι ι ℂ)ᴴ := rfl
  simp only [cjι, hu, Matrix.conjTranspose_conjTranspose]

section Basis

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- the two constants of `integral_conj_PXQ` for an orthogonal operator basis: the twirl of `P b X (P c)†` -/
theorem basis_twirl_rhs (hd : 2 ≤ Fintype.card ι) (P : β → Matrix ι ι ℂ) (b₀ : β) (h1 : P b₀ = 1)
    (horth : ∀ b c, ((P b)ᴴ * P c).trace = if b = c then (Fintype.card ι : ℂ) else 0)
    (hcomp : ∀ Y : Matrix ι ι ℂ, ∑ b, P b * Y * (P b)ᴴ = ((Fintype.card ι : ℂ) * Y.trace) • (1 : Matrix ι ι ℂ))
    (b c : β) (X : Matrix ι ι ℂ) :
    (((Fintype.card ι : ℂ) * ((P b).trace * ((P c)ᴴ).trace) - (P b * (P c)ᴴ).trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) • X
        + ((((Fintype.card ι : ℂ) * (P b * (P c)ᴴ).trace - (P b).trace * ((P c)ᴴ).trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) * X.trace) • (1 : Matrix ι ι ℂ)
      = if b = c then (if b = b₀ then X else ((Fintype.card ι : ℂ) ^ 2 - 1)⁻¹ •
          ∑ r ∈ Finset.univ.erase b₀, P r * X * (P r)ᴴ) else 0 := by
  have hD : (Fintype.card ι : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hD1 : (Fintype.card ι : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have htr : ∀ b, (P b).trace = if b = b₀ then (Fintype.card ι : ℂ) else 0 := by
    intro b
    have h := horth b b₀
    rw [h1, Matrix.mul_one, Matrix.trace_conjTranspose] at h
    have h' := congrArg star h
    simp only [star_star] at h'
    rw [h']
    split_ifs <;> simp
  have htr' : ∀ b, ((P b)ᴴ).trace = if b = b₀ then (Fintype.card ι : ℂ) else 0 := by
    intro b
    have h := horth b b₀
    rwa [h1, Matrix.mul_one] at h
  have hPQ : ∀ b c, (P b * (P c)ᴴ).trace = if b = c then (Fintype.card ι : ℂ) else 0 := by
    intro b c
    rw [Matrix.trace_mul_comm]
    have := horth c b
    rw [this]
    by_cases h : b = c <;> simp [h, eq_comm]
  rw [htr, htr', hPQ]
  by_cases hbc : b = c
  · subst hbc
    by_cases hb : b = b₀
    · subst hb
      simp only [ite_true]
      have e1 : ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) * (Fintype.card ι : ℂ)) - (Fintype.card ι : ℂ))
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1)) = 1 := by
        field_simp
      have e2 : ((Fintype.card ι : ℂ) * (Fintype.card ι : ℂ) - (Fintype.card ι : ℂ) * (Fintype.card ι : ℂ))
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1)) = 0 := by
        simp
      rw [e1, e2, one_smul, zero_mul, zero_smul, add_zero]
    · simp only [hb, ite_true, ite_false]
      have hs : ∑ r ∈ Finset.univ.erase b₀, P r * X * (P r)ᴴ
          = ((Fintype.card ι : ℂ) * X.trace) • (1 : Matrix ι ι ℂ) - X := by
        have := hcomp X
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b₀), h1] at this
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] at this
        rw [← this]; abel
      rw [hs, smul_sub, smul_smul]
      have e1 : ((Fintype.card ι : ℂ) * (0 * 0) - (Fintype.card ι : ℂ))
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1)) = -((Fintype.card ι : ℂ) ^ 2 - 1)⁻¹ := by
        field_simp; ring
      have e2 : ((Fintype.card ι : ℂ) * (Fintype.card ι : ℂ) - 0 * 0)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))
            * X.trace = ((Fintype.card ι : ℂ) ^ 2 - 1)⁻¹ * ((Fintype.card ι : ℂ) * X.trace) := by
        field_simp; ring
      rw [e1, e2, neg_smul]; abel
  · have hb : ¬ (b = b₀ ∧ c = b₀) := fun h => hbc (h.1.trans h.2.symm)
    have e : (if b = b₀ then (Fintype.card ι : ℂ) else 0) * (if c = b₀ then (Fintype.card ι : ℂ) else 0) = 0 := by
      by_cases h1 : b = b₀
      · have : c ≠ b₀ := fun h2 => hb ⟨h1, h2⟩
        simp [this]
      · simp [h1]
    simp only [hbc, ite_false, e, mul_zero, zero_div, zero_smul, zero_mul, add_zero, sub_self]

/-- **Twirl in an orthogonal unitary operator basis** (`U† P U` form): for the basis `P` with `P b₀ = 1`,
orthogonality and completeness, the Haar twirl of `X ↦ P b X (P c)†` is `0` if `b ≠ c`, `X` if `b = c = b₀`, and
`(D²−1)⁻¹ ∑_{r ≠ b₀} P r X (P r)†` if `b = c ≠ b₀`. -/
theorem integral_conj_basis (hd : 2 ≤ Fintype.card ι) (P : β → Matrix ι ι ℂ) (b₀ : β) (h1 : P b₀ = 1)
    (horth : ∀ b c, ((P b)ᴴ * P c).trace = if b = c then (Fintype.card ι : ℂ) else 0)
    (hcomp : ∀ Y : Matrix ι ι ℂ, ∑ b, P b * Y * (P b)ᴴ = ((Fintype.card ι : ℂ) * Y.trace) • (1 : Matrix ι ι ℂ))
    (b c : β) (X : Matrix ι ι ℂ) :
    (Matrix.of fun i j => ∫ u : UGι ι,
        (((u : Matrix ι ι ℂ)ᴴ * P b * (u : Matrix ι ι ℂ)) * X *
          ((u : Matrix ι ι ℂ)ᴴ * P c * (u : Matrix ι ι ℂ))ᴴ) i j ∂haarι ι)
      = if b = c then (if b = b₀ then X else ((Fintype.card ι : ℂ) ^ 2 - 1)⁻¹ •
          ∑ r ∈ Finset.univ.erase b₀, P r * X * (P r)ᴴ) else 0 := by
  rw [integral_conj_PXQ hd]
  exact basis_twirl_rhs hd P b₀ h1 horth hcomp b c X

/-- The same with `U P U†` in place of `U† P U` (inversion invariance of `haarι`). -/
theorem integral_cj_basis (hd : 2 ≤ Fintype.card ι) (P : β → Matrix ι ι ℂ) (b₀ : β) (h1 : P b₀ = 1)
    (horth : ∀ b c, ((P b)ᴴ * P c).trace = if b = c then (Fintype.card ι : ℂ) else 0)
    (hcomp : ∀ Y : Matrix ι ι ℂ, ∑ b, P b * Y * (P b)ᴴ = ((Fintype.card ι : ℂ) * Y.trace) • (1 : Matrix ι ι ℂ))
    (b c : β) (X : Matrix ι ι ℂ) :
    (Matrix.of fun i j => ∫ u : UGι ι,
        (cjι u (P b) * X * (cjι u (P c))ᴴ) i j ∂haarι ι)
      = if b = c then (if b = b₀ then X else ((Fintype.card ι : ℂ) ^ 2 - 1)⁻¹ •
          ∑ r ∈ Finset.univ.erase b₀, P r * X * (P r)ᴴ) else 0 := by
  rw [integral_cj_PXQ hd]
  exact basis_twirl_rhs hd P b₀ h1 horth hcomp b c X

end Basis

section Lift

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- the `κ`-block `(a, b)` of an operator on `ι × κ` -/
def blk (X : Matrix (ι × κ) (ι × κ) ℂ) (a b : κ) : Matrix ι ι ℂ := Matrix.of fun k l => X (k, a) (l, b)

omit [DecidableEq ι] in
/-- Conjugation-type products with `A ⊗ 1`, `B ⊗ 1` act blockwise on the `κ` blocks. -/
theorem kron_one_mul_mul_apply (A B : Matrix ι ι ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) (a b : κ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * X * (B ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) (i, a) (j, b)
      = (A * blk X a b * Bᴴ) i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blk, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

omit [DecidableEq ι] in
/-- **Lifting a twirl identity to an extra tensor factor.** If an entrywise integral identity
`∫ F u * Y * (G u)ᴴ = ∑ r, c r • (C r * Y * (D' r)ᴴ)` holds for all `Y` on `ℂ^ι`, then the same holds on
`ℂ^ι ⊗ ℂ^κ` with `F u ⊗ₖ 1`, `C r ⊗ₖ 1`, `D' r ⊗ₖ 1`, for any measure and any integrable family. -/
theorem entrywise_integral_lift_kron {Ω σ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype σ]
    (F G : Ω → Matrix ι ι ℂ) (c : σ → ℂ) (C D' : σ → Matrix ι ι ℂ)
    (h : ∀ Y : Matrix ι ι ℂ,
      (Matrix.of fun i j => ∫ u, (F u * Y * (G u)ᴴ) i j ∂μ) = ∑ r, c r • (C r * Y * (D' r)ᴴ))
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    (Matrix.of fun p q => ∫ u, ((F u ⊗ₖ (1 : Matrix κ κ ℂ)) * X * (G u ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) p q ∂μ)
      = ∑ r, c r • ((C r ⊗ₖ (1 : Matrix κ κ ℂ)) * X * (D' r ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.of_apply, kron_one_mul_mul_apply, Matrix.sum_apply, Matrix.smul_apply]
  have := congrFun (congrFun (h (blk X a b)) i) j
  simpa only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, kron_one_mul_mul_apply] using this

end Lift

/-! ## Blocks of a matrix on `n × α` and products with `A ⊗ 1` -/

section Blocks

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α]

theorem sub_kronecker' {m k : Type*} (A B : Matrix m m ℂ) (C : Matrix k k ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

omit [DecidableEq n] in
theorem blk_kron_one_mul (A : Matrix n n ℂ) (M : Matrix (n × α) (n × α) ℂ) (a b : α) :
    blk ((A ⊗ₖ (1 : Matrix α α ℂ)) * M) a b = A * blk M a b := by
  ext i j
  simp only [blk, of_apply, mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

omit [DecidableEq n] in
theorem blk_mul_kron_one (A : Matrix n n ℂ) (M : Matrix (n × α) (n × α) ℂ) (a b : α) :
    blk (M * (A ⊗ₖ (1 : Matrix α α ℂ))) a b = blk M a b * A := by
  ext i j
  simp only [blk, of_apply, mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp

omit [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α] in
theorem blk_ext {M N : Matrix (n × α) (n × α) ℂ} (h : ∀ a b, blk M a b = blk N a b) : M = N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have := congrArg (fun X : Matrix n n ℂ => X i j) (h a b)
  simpa [blk] using this

/-- The matrix with blocks `f a b`. -/
def ofBlk (f : α → α → Matrix n n ℂ) : Matrix (n × α) (n × α) ℂ := Matrix.of fun x y => f x.2 y.2 x.1 y.1

omit [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α] in
theorem blk_ofBlk (f : α → α → Matrix n n ℂ) (a b : α) : blk (ofBlk f) a b = f a b := rfl

omit [DecidableEq n] in
theorem commute_kron_one_of_blk {A : Matrix n n ℂ} {M : Matrix (n × α) (n × α) ℂ}
    (h : ∀ a b, Commute A (blk M a b)) : Commute (A ⊗ₖ (1 : Matrix α α ℂ)) M :=
  blk_ext fun a b => by rw [blk_kron_one_mul, blk_mul_kron_one]; exact h a b

omit [DecidableEq n] in
theorem blk_kron_one_mul_mul (A B : Matrix n n ℂ) (M : Matrix (n × α) (n × α) ℂ) (a b : α) :
    blk ((A ⊗ₖ (1 : Matrix α α ℂ)) * M * (B ⊗ₖ (1 : Matrix α α ℂ))) a b = A * blk M a b * B := by
  rw [blk_mul_kron_one, blk_kron_one_mul]

end Blocks

end Rqc
