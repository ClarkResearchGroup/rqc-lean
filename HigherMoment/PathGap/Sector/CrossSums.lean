import PathGap.Sector.ActionDefs
import RqcLean.Matrix.Basic

/-!
# Sums over matrix units on one tensor leg

For a bilinear map `f` on matrices of size `n`:

* `Cross.sum_unit`: `∑ f(e_{ij}, e_{ji}) = ∑ f(ê_{ij}, ê_{ji}) + f(1, 1) / n`, with `ê_{ij} = tl i j` the
  traceless part;
* `Cross.sum_commutator`: `∑ f([e_{ij}, e_{kl}], [e_{ji}, e_{lk}]) = 2 f(1, 1) − 2 n ∑ f(e_{ij}, e_{ji})`;
* `Cross.sum_double_commutator`: `∑ [e_{xy}, [e_{yx}, Z]] = 2 n Z − 2 tr(Z) 1`.
-/

open Matrix Kronecker Rqc

noncomputable section

namespace PathGap

namespace Cross

variable {κ E : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup E] [Module ℂ E]

/-- The matrix unit `e_{ij}`. -/
abbrev mu (i j : κ) : Matrix κ κ ℂ := Matrix.single i j 1

theorem mu_mul_mu (i j k l : κ) : mu i j * mu k l = if j = k then mu i l else 0 := by
  split_ifs with h
  · subst h; simp [mu]
  · simp [mu, h]

theorem sum_mu_diag : ∑ i : κ, mu i i = 1 := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]

theorem conjTranspose_tl (i j : κ) : (tl i j)ᴴ = tl j i := by
  unfold tl
  rcases eq_or_ne i j with h | h
  · subst h; simp [Matrix.conjTranspose_single]
  · simp [Matrix.conjTranspose_single, h, h.symm]

omit [DecidableEq κ] [Module ℂ E] in
theorem sum_comm_pairs {κ' : Type*} [Fintype κ'] (g : κ → κ → κ' → κ' → E) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d := by
  simpa only [Fintype.sum_prod_type] using
    Finset.sum_comm (s := (Finset.univ : Finset (κ × κ))) (t := (Finset.univ : Finset (κ' × κ')))
      (f := fun p r => g p.1 p.2 r.1 r.2)

/-- `Z ↦ B ⊗ Z`. -/
def kronLeft {κ' : Type*} (B : Matrix κ κ ℂ) : Matrix κ' κ' ℂ →ₗ[ℂ] Matrix (κ × κ') (κ × κ') ℂ where
  toFun Z := B ⊗ₖ Z
  map_add' := kronecker_add B
  map_smul' r Z := kronecker_smul r B Z

omit [Fintype κ] [DecidableEq κ] in
theorem kronLeft_apply {κ' : Type*} (B : Matrix κ κ ℂ) (Z : Matrix κ' κ' ℂ) : kronLeft B Z = B ⊗ₖ Z := rfl

/-- Replacing the matrix units by their traceless parts. -/
theorem sum_unit [Nonempty κ] (f : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ →ₗ[ℂ] E) :
    ∑ i, ∑ j, f (mu i j) (mu j i) = ∑ i, ∑ j, f (tl i j) (tl j i) + (Fintype.card κ : ℂ)⁻¹ • f 1 1 := by
  have hc : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ i : κ, f (mu i i) 1 = f 1 1 := by
    rw [← LinearMap.sum_apply, ← map_sum, sum_mu_diag]
  have h2 : ∑ i : κ, f 1 (mu i i) = f 1 1 := by rw [← map_sum, sum_mu_diag]
  have key : ∀ i j : κ, f (tl i j) (tl j i) = f (mu i j) (mu j i)
      - (if i = j then (Fintype.card κ : ℂ)⁻¹ • f (mu i i) 1 else 0)
      - (if i = j then (Fintype.card κ : ℂ)⁻¹ • f 1 (mu i i) else 0)
      + (if i = j then ((Fintype.card κ : ℂ)⁻¹ * (Fintype.card κ : ℂ)⁻¹) • f 1 1 else 0) := by
    intro i j
    unfold tl
    rcases eq_or_ne i j with h | h
    · subst h
      simp only [ite_true, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
      module
    · simp [h, h.symm]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.smul_sum, h1, h2, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  abel

/-- The sum of `f` over the commutators of matrix units. -/
theorem sum_commutator (f : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ →ₗ[ℂ] E) :
    ∑ i, ∑ j, ∑ k, ∑ l, f (mu i j * mu k l - mu k l * mu i j) (mu j i * mu l k - mu l k * mu j i) =
      (2 : ℂ) • f 1 1 - (2 * Fintype.card κ : ℂ) • ∑ i, ∑ j, f (mu i j) (mu j i) := by
  have h11 : ∑ i : κ, ∑ j : κ, f (mu i i) (mu j j) = f 1 1 := by
    simp only [← map_sum, sum_mu_diag, ← LinearMap.sum_apply]
  have key : ∀ i j k l : κ,
      f (mu i j * mu k l - mu k l * mu i j) (mu j i * mu l k - mu l k * mu j i) =
        (if j = k then if i = l then f (mu i i) (mu j j) else 0 else 0)
        - (if j = k then f (mu i l) (mu l i) else 0)
        - (if l = i then f (mu k j) (mu j k) else 0)
        + (if l = i then if k = j then f (mu j j) (mu i i) else 0 else 0) := by
    intro i j k l
    simp only [mu_mul_mu]
    by_cases h1 : j = k <;> by_cases h2 : i = l <;> (simp [h1, h2, eq_comm]; try abel)
  have h2 : ∑ i : κ, ∑ j : κ, ∑ k : κ, f (mu k j) (mu j k) =
      (Fintype.card κ : ℂ) • ∑ i, ∑ j, f (mu i j) (mu j i) := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, Finset.sum_comm]
  have h3 : ∑ i : κ, ∑ j : κ, ∑ l : κ, f (mu i l) (mu l i) =
      (Fintype.card κ : ℂ) • ∑ i, ∑ j, f (mu i j) (mu j i) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum]
  have h4 : ∑ i : κ, ∑ j : κ, f (mu j j) (mu i i) = f 1 1 := by rw [Finset.sum_comm, h11]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, h11, h2, h3, h4]
  module

/-- The double commutator with the matrix units. -/
theorem sum_double_commutator (Z : Matrix κ κ ℂ) :
    ∑ x, ∑ y, (mu x y * (mu y x * Z - Z * mu y x) - (mu y x * Z - Z * mu y x) * mu x y) =
      (2 * Fintype.card κ : ℂ) • Z - (2 * Z.trace) • (1 : Matrix κ κ ℂ) := by
  have h1 : ∑ x : κ, ∑ y : κ, mu x y * mu y x = (Fintype.card κ : ℂ) • (1 : Matrix κ κ ℂ) := by
    simp only [mu_mul_mu, ite_true, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, sum_mu_diag,
      Nat.cast_smul_eq_nsmul]
  have h2 : ∑ x : κ, ∑ y : κ, mu x y * Z * mu y x = Z.trace • (1 : Matrix κ κ ℂ) := by
    have : ∀ x y : κ, mu x y * Z * mu y x = Z y y • mu x x := by
      intro x y
      simp [mu, Matrix.single_mul_mul_single, Matrix.smul_single]
    simp only [this, ← Finset.sum_smul, ← Finset.smul_sum, sum_mu_diag, Matrix.trace, Matrix.diag_apply]
  have h1' : ∑ x : κ, ∑ y : κ, mu y x * mu x y = (Fintype.card κ : ℂ) • (1 : Matrix κ κ ℂ) := by
    rw [Finset.sum_comm, h1]
  have h2' : ∑ x : κ, ∑ y : κ, mu y x * Z * mu x y = Z.trace • (1 : Matrix κ κ ℂ) := by
    rw [Finset.sum_comm, h2]
  have key : ∀ x y : κ, mu x y * (mu y x * Z - Z * mu y x) - (mu y x * Z - Z * mu y x) * mu x y =
      mu x y * mu y x * Z - mu x y * Z * mu y x - mu y x * Z * mu x y + Z * (mu y x * mu x y) := by
    intro x y
    noncomm_ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, h1', h2,
    h2', smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

end Cross

end PathGap

end
