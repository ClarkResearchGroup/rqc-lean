import RqcLean.Haar.Weingarten.Casimir
import RqcLean.Matrix.Adjoint
import RqcLean.Matrix.HilbertSchmidt.Norm
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Unitary representations with their infinitesimal action, Casimir operators of tensor factors, and quadratic operators

A `LieAction ι H` consists of a continuous unitary representation `R` of the unitary group of `ℂ^ι` on a
finite-dimensional complex inner product space `H`, and of its infinitesimal version `rho`: a linear map from matrices
to operators on `H` that turns commutators into commutators and adjoints into adjoints, and vanishes on the identity
matrix. The two are linked by covariance (`R_conj`) and by the condition that a projection `p` acts by zero on every
vector that is fixed by all unitaries `1 + (z - 1) p`, `‖z‖ = 1` (`rho_eq_zero_of_fixed`). The main example is `H` =
operators on `t` copies, on which a matrix acts by commutators (`copiesAction` in `Weingarten/LieActionCopies`).

For a splitting `e : ι ≃ κ × σ` of the index type, matrices on `κ` act by `M ⊗ 1`. This gives a `LieAction κ H`
(`LieAction.restrict`), so everything proved about the Casimir operator of the whole index type holds for the Casimir
operator `casOn e` of a tensor factor.

## Main definitions

* `LieAction`, `LieAction.restrict`;
* `embFst e M`, `embSnd e M`: the matrices `M ⊗ 1` and `1 ⊗ M`, transported to `ι`;
* `LieAction.cas = ∑_{a, b} rho(e_ab) rho(e_ba)`, `LieAction.casOn e` (the same for a tensor factor), and
  `LieAction.V e = casOn e / |κ|`;
* `LieAction.quadS c h k = c⁻¹ ∑_u rho(u ⊗ h) rho(u ⊗ k)*`, where `u` runs over the matrix units of the first factor,
  and its symmetric part `LieAction.quadQ c h k`.

## Main results

* `LieAction.cas_nonneg`, `LieAction.commute_rho_cas`, `LieAction.commute_R_cas`: the Casimir operator is positive and
  commutes with the whole action; for a tensor factor `commute_rho_embFst_casOn`, `commute_rho_embSnd_casOn`,
  `commute_R_embFst_casOn`, `commute_R_embSnd_casOn`;
* `LieAction.commute_casOn_casOn_of_nested`, `LieAction.commute_casOn_prodComm`: Casimir operators of nested and of
  complementary factors commute;
* **`LieAction.casOn_apply_eq_zero_of_fixed`**, `LieAction.V_apply_eq_zero_of_fixed`: a vector that is fixed by the
  unitaries of a tensor factor is annihilated by the Casimir operator of that factor;
* `LieAction.casOn_eq_cas_of_unique`: if the complementary factor is one-dimensional, `casOn e` is `cas`;
* `LieAction.casOn_congr`, `LieAction.V_congr`: the operators do not depend on how the tensor factor is labelled;
  `LieAction.commute_R_casOn_of_conj`: a unitary that normalises the matrices of the factor commutes with `casOn`;
* `LieAction.rho_apply_eq_zero_of_cas`: the kernel of the Casimir operator is killed by the infinitesimal action;
* `LieAction.sum_rho_mul_star_eq_cas`: the Casimir operator can be computed in every orthonormal basis of matrices;
* **`LieAction.norm_commutator_quadQ_le`**: on the eigenspace of the Casimir operator with eigenvalue `|α × δ| v`,
  `v > 0`, the commutator of two operators `quadQ` with `h, h', k, k'` of Hilbert–Schmidt norm at most `1` has norm at
  most `8 v^(-1/2)`; `norm_commutator_quadQ_le_sqrt` is the sharper bound `8 (|δ| v)^(-1/2)`;
* `LieAction.commute_quadQ_casOn_fst`, `LieAction.norm_quadQ_apply_le`: `quadQ` commutes with the Casimir operator of
  the first factor, and does not increase the norm on the eigenspace of the Casimir operator with eigenvalue `c > 0` if
  `h, k` have Hilbert–Schmidt norm at most `1`;
* `LieAction.quadQ_self_nonneg`, `LieAction.sum_quadQ_traceless`: positivity of `quadQ c h h`, and its sum over an
  orthonormal basis of the traceless matrices.
-/

open Matrix
open scoped Kronecker InnerProductSpace

namespace Rqc.Weingarten

/-! ## Sums of squared moduli of the entries -/

section Entries

variable {κ : Type*} [Fintype κ]

/-- The sum of the squared moduli of the entries of a matrix, as one sum over pairs of indices. It equals the squared
Hilbert–Schmidt norm `StrongKDesign.hsN` (`entrySq_eq_hsN`); the estimates below use it in the form of a sum. -/
noncomputable def entrySq (M : Matrix κ κ ℂ) : ℝ := ∑ r : κ × κ, ‖M r.1 r.2‖ ^ 2

theorem entrySq_eq_sum_sum (M : Matrix κ κ ℂ) : entrySq M = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [entrySq, Fintype.sum_prod_type]

theorem entrySq_nonneg (M : Matrix κ κ ℂ) : 0 ≤ entrySq M := Finset.sum_nonneg fun _ _ => by positivity

theorem entrySq_transpose (M : Matrix κ κ ℂ) : entrySq Mᵀ = entrySq M :=
  Fintype.sum_equiv (Equiv.prodComm κ κ) _ _ fun _ => rfl

theorem entrySq_conjTranspose (M : Matrix κ κ ℂ) : entrySq Mᴴ = entrySq M :=
  Fintype.sum_equiv (Equiv.prodComm κ κ) _ _ fun r => by simp [Matrix.conjTranspose_apply]

theorem entrySq_sub_le (M N : Matrix κ κ ℂ) : entrySq (M - N) ≤ 2 * (entrySq M + entrySq N) := by
  simp only [entrySq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have h := norm_sub_le (M r.1 r.2) (N r.1 r.2)
  have h0 := norm_nonneg (M r.1 r.2 - N r.1 r.2)
  rw [Matrix.sub_apply]
  nlinarith only [h, h0, sq_nonneg (‖M r.1 r.2‖ - ‖N r.1 r.2‖), norm_nonneg (M r.1 r.2), norm_nonneg (N r.1 r.2)]

/-- `entrySq` is the squared Hilbert–Schmidt norm `hsN M = re tr(Mᴴ M)`. -/
theorem entrySq_eq_hsN (M : Matrix κ κ ℂ) : entrySq M = StrongKDesign.hsN M := by
  rw [StrongKDesign.hsN_eq_sum, entrySq_eq_sum_sum, Finset.sum_comm]

theorem entrySq_eq_one_of_trace {M : Matrix κ κ ℂ} (h : (Mᴴ * M).trace = 1) : entrySq M = 1 := by
  rw [entrySq_eq_hsN, StrongKDesign.hsN, h, Complex.one_re]

theorem trace_mul_eq_sum_prod (M N : Matrix κ κ ℂ) : (M * N).trace = ∑ r : κ × κ, M r.1 r.2 * N r.2 r.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]

/-- the Cauchy–Schwarz inequality for a sum of products of complex numbers -/
theorem norm_sum_mul_sq_le {S : Type*} [Fintype S] (f g : S → ℂ) :
    ‖∑ s, f s * g s‖ ^ 2 ≤ (∑ s, ‖f s‖ ^ 2) * ∑ s, ‖g s‖ ^ 2 :=
  calc _ ≤ (∑ s, ‖f s‖ * ‖g s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun _ _ => (norm_mul _ _).le) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Entries

/-! ## Row times scalar matrix times column -/

section Sandwich

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {U S : Type*} [Fintype U] [Fintype S] {F : U → S → ℂ} {L : ℝ}

/-- A bound for a matrix on scalar columns holds for columns of vectors. -/
theorem sum_norm_sq_sum_smul_le (hF : ∀ x : S → ℂ, ∑ u, ‖∑ s, F u s * x s‖ ^ 2 ≤ L * ∑ s, ‖x s‖ ^ 2) (ξ : S → H) :
    ∑ u, ‖∑ s, F u s • ξ s‖ ^ 2 ≤ L * ∑ s, ‖ξ s‖ ^ 2 := by
  have h : ∀ y : H, ‖y‖ ^ 2 = ∑ i, ‖⟪stdOrthonormalBasis ℂ H i, y⟫_ℂ‖ ^ 2 := fun y =>
    ((stdOrthonormalBasis ℂ H).sum_sq_norm_inner_right y).symm
  have h1 : ∑ s, ‖ξ s‖ ^ 2 = ∑ i, ∑ s, ‖⟪stdOrthonormalBasis ℂ H i, ξ s⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => h _
  have h2 : ∑ u, ‖∑ s, F u s • ξ s‖ ^ 2 =
      ∑ i, ∑ u, ‖∑ s, F u s * ⟪stdOrthonormalBasis ℂ H i, ξ s⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h]
    simp only [inner_sum, inner_smul_right]
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hF _

/-- `|∑_{u, s} F_us ⟪a_u, b_s⟫| ≤ √L α β` if `F` has squared norm at most `L` and `∑ ‖a_u‖² ≤ α²`, `∑ ‖b_s‖² ≤ β²`. -/
theorem norm_sum_mul_inner_le (hL : 0 ≤ L) (hF : ∀ x : S → ℂ, ∑ u, ‖∑ s, F u s * x s‖ ^ 2 ≤ L * ∑ s, ‖x s‖ ^ 2)
    (a : U → H) (b : S → H) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∑ u, ‖a u‖ ^ 2 ≤ α ^ 2)
    (hb : ∑ s, ‖b s‖ ^ 2 ≤ β ^ 2) : ‖∑ u, ∑ s, F u s * ⟪a u, b s⟫_ℂ‖ ≤ √L * α * β := by
  have h1 : ∑ u, ∑ s, F u s * ⟪a u, b s⟫_ℂ = ∑ u, ⟪a u, ∑ s, F u s • b s⟫_ℂ := by
    simp only [inner_sum, inner_smul_right]
  have h2 : √(∑ u, ‖a u‖ ^ 2) ≤ α := Real.sqrt_le_iff.mpr ⟨hα, ha⟩
  have h3 : √(∑ u, ‖∑ s, F u s • b s‖ ^ 2) ≤ √L * β := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (sum_norm_sq_sum_smul_le hF b).trans ?_⟩
    rw [mul_pow, Real.sq_sqrt hL]
    exact mul_le_mul_of_nonneg_left hb hL
  calc _ ≤ ∑ u, ‖a u‖ * ‖∑ s, F u s • b s‖ := by
        rw [h1]
        exact norm_sum_le_of_le _ fun u _ => norm_inner_le_norm _ _
    _ ≤ √(∑ u, ‖a u‖ ^ 2) * √(∑ u, ‖∑ s, F u s • b s‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ α * (√L * β) := mul_le_mul h2 h3 (Real.sqrt_nonneg _) hα
    _ = _ := by ring

/-- `norm_sum_mul_inner_le` with the bound for the transposed matrix as hypothesis. -/
theorem norm_sum_mul_inner_le' (hL : 0 ≤ L) (hF : ∀ x : U → ℂ, ∑ s, ‖∑ u, F u s * x u‖ ^ 2 ≤ L * ∑ u, ‖x u‖ ^ 2)
    (a : U → H) (b : S → H) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∑ u, ‖a u‖ ^ 2 ≤ α ^ 2)
    (hb : ∑ s, ‖b s‖ ^ 2 ≤ β ^ 2) : ‖∑ u, ∑ s, F u s * ⟪a u, b s⟫_ℂ‖ ≤ √L * α * β := by
  have hF' : ∀ x : U → ℂ, ∑ s, ‖∑ u, star (F u s) * x u‖ ^ 2 ≤ L * ∑ u, ‖x u‖ ^ 2 := fun x => by
    have h := hF fun u => star (x u)
    simp only [norm_star] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ => ?_) h
    rw [← norm_star, star_sum]
    simp only [star_mul', star_star]
  have h := norm_sum_mul_inner_le (F := fun s u => star (F u s)) hL hF' b a hβ hα hb ha
  have h1 : ∑ u, ∑ s, F u s * ⟪a u, b s⟫_ℂ = star (∑ s, ∑ u, star (F u s) * ⟪b s, a u⟫_ℂ) := by
    rw [Finset.sum_comm]
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
    rw [← inner_conj_symm, starRingEnd_apply]
  rw [h1, norm_star]
  exact h.trans (le_of_eq (by ring))

end Sandwich

/-! ## Families of matrices that are small as rows and columns -/

section Families

variable {κ υ ω : Type*} [Fintype κ] [Fintype υ] [Fintype ω]

/-- Bounds for a finite family `Z` of matrices: it is at most as large as an orthonormal family for the
Hilbert–Schmidt inner product, and `∑ Z_u Z_uᴴ` and `∑ Z_uᴴ Z_u` are at most `m`, expressed by the squared entries. -/
structure IsSmallFamily (m : ℝ) (Z : υ → Matrix κ κ ℂ) : Prop where
  bessel : ∀ M : Matrix κ κ ℂ, ∑ u, ‖∑ r : κ × κ, Z u r.1 r.2 * M r.1 r.2‖ ^ 2 ≤ entrySq M
  synthesis : ∀ x : υ → ℂ, entrySq (∑ u, x u • Z u) ≤ ∑ u, ‖x u‖ ^ 2
  mul_left : ∀ M : Matrix κ κ ℂ, ∑ u, entrySq (Z u * M) ≤ m * entrySq M
  mul_right : ∀ M : Matrix κ κ ℂ, ∑ u, entrySq (M * Z u) ≤ m * entrySq M

variable {m : ℝ} {Z : υ → Matrix κ κ ℂ} {A : ω → Matrix κ κ ℂ}

theorem IsSmallFamily.conjTranspose (hZ : IsSmallFamily m Z) : IsSmallFamily m fun u => (Z u)ᴴ where
  bessel M := by
    rw [← entrySq_conjTranspose M]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ => ?_) (hZ.bessel Mᴴ)
    rw [← norm_star, star_sum, ← (Equiv.prodComm κ κ).sum_comp]
    simp [Matrix.conjTranspose_apply]
  synthesis x := by
    have h := hZ.synthesis fun u => star (x u)
    rw [← entrySq_conjTranspose, Matrix.conjTranspose_sum] at h
    simpa only [Matrix.conjTranspose_smul, star_star, norm_star] using h
  mul_left M := by
    rw [← entrySq_conjTranspose M]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ => ?_) (hZ.mul_right Mᴴ)
    rw [← entrySq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  mul_right M := by
    rw [← entrySq_conjTranspose M]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ => ?_) (hZ.mul_left Mᴴ)
    rw [← entrySq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- the commutators of a fixed matrix with the members of a small family -/
theorem IsSmallFamily.sum_entrySq_commutator_le (hZ : IsSmallFamily m Z) (Y : Matrix κ κ ℂ) :
    ∑ u, entrySq (Y * Z u - Z u * Y) ≤ 4 * m * entrySq Y := by
  calc _ ≤ ∑ u, 2 * (entrySq (Y * Z u) + entrySq (Z u * Y)) := Finset.sum_le_sum fun u _ => entrySq_sub_le _ _
    _ = 2 * (∑ u, entrySq (Y * Z u) + ∑ u, entrySq (Z u * Y)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (m * entrySq Y + m * entrySq Y) := by
        linarith only [hZ.mul_left Y, hZ.mul_right Y]
    _ = _ := by ring

/-- The entries of the commutators `[A_w, Z_u]`, as a matrix with rows `(w, u)` and columns the pairs of indices,
have squared norm at most `4 m`. -/
theorem sum_norm_sq_commutator_entries_le (hA : IsSmallFamily m A) (hZ : IsSmallFamily m Z)
    (x : κ × κ → ℂ) :
    ∑ p : ω × υ, ‖∑ r : κ × κ, (A p.1 * Z p.2 - Z p.2 * A p.1) r.1 r.2 * x r‖ ^ 2 ≤ 4 * m * ∑ r, ‖x r‖ ^ 2 := by
  let Y : Matrix κ κ ℂ := Matrix.of fun i j => x (j, i)
  have hY : entrySq Y = ∑ r, ‖x r‖ ^ 2 := Fintype.sum_equiv (Equiv.prodComm κ κ) _ _ fun _ => rfl
  have h : ∀ (w : ω) (u : υ), ∑ r : κ × κ, (A w * Z u - Z u * A w) r.1 r.2 * x r =
      ∑ r : κ × κ, Z u r.1 r.2 * (Y * A w - A w * Y)ᵀ r.1 r.2 := by
    intro w u
    have h1 := trace_mul_eq_sum_prod (A w * Z u - Z u * A w) Y
    have h2 := trace_mul_eq_sum_prod (Z u) (Y * A w - A w * Y)
    have h3 : ((A w * Z u - Z u * A w) * Y).trace = (Z u * (Y * A w - A w * Y)).trace := by
      rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, ← Matrix.mul_assoc (Z u), Matrix.mul_assoc (A w),
        Matrix.trace_mul_comm (A w), Matrix.mul_assoc (Z u) (A w)]
    exact h1.symm.trans (h3.trans h2)
  rw [Fintype.sum_prod_type, ← hY]
  simp only [h]
  calc _ ≤ ∑ w, entrySq (Y * A w - A w * Y) := Finset.sum_le_sum fun w _ => by
        rw [← entrySq_transpose]
        exact hZ.bessel _
    _ ≤ _ := hA.sum_entrySq_commutator_le Y

/-- The entries of the commutators `[A_w, Z_u]`, as a matrix with rows `(u, r)` (`r` a pair of indices) and columns `w`,
have squared norm at most `4 m`. -/
theorem sum_norm_sq_commutator_entries_le' (hm : 0 ≤ m) (hA : IsSmallFamily m A) (hZ : IsSmallFamily m Z)
    (x : ω → ℂ) :
    ∑ p : υ × (κ × κ), ‖∑ w, (A w * Z p.1 - Z p.1 * A w) p.2.1 p.2.2 * x w‖ ^ 2 ≤ 4 * m * ∑ w, ‖x w‖ ^ 2 := by
  have h : ∀ (u : υ) (r : κ × κ), ∑ w, (A w * Z u - Z u * A w) r.1 r.2 * x w =
      ((∑ w, x w • A w) * Z u - Z u * ∑ w, x w • A w) r.1 r.2 := by
    intro u r
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [Fintype.sum_prod_type]
  simp only [h]
  exact (hZ.sum_entrySq_commutator_le _).trans (mul_le_mul_of_nonneg_left (hA.synthesis x) (by positivity))

end Families

/-! ## Matrix units of one factor times a fixed matrix on the other factor -/

section TensorFamily

variable {α δ : Type*} [Fintype α] [DecidableEq α] [Fintype δ]

omit [DecidableEq α] in
/-- a sum over pairs of pairs, reordered -/
theorem sum_prod_prod_comm {M : Type*} [AddCommMonoid M] (f : (α × δ) × (α × δ) → M) :
    ∑ r, f r = ∑ v : α × α, ∑ s : δ × δ, f ((v.1, s.1), (v.2, s.2)) := by
  rw [← Fintype.sum_prod_type' (f := fun (v : α × α) (s : δ × δ) => f ((v.1, s.1), (v.2, s.2)))]
  exact Fintype.sum_equiv (Equiv.prodProdProdComm α δ α δ) _ _ fun _ => rfl

omit [Fintype α] [Fintype δ] in
theorem single_kronecker_apply (u v : α × α) (h : Matrix δ δ ℂ) (s : δ × δ) :
    (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h) (v.1, s.1) (v.2, s.2) = if u = v then h s.1 s.2 else 0 := by
  simp only [Matrix.kronecker_apply, Matrix.single_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul]

theorem sum_entrySq_single_kronecker_mul_le (h : Matrix δ δ ℂ) (M : Matrix (α × δ) (α × δ) ℂ) :
    ∑ u : α × α, entrySq ((Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h) * M) ≤ Fintype.card α * (entrySq h * entrySq M) := by
  have h1 : ∀ (u : α × α) (a : α) (i : δ) (y : α × δ), ((Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h) * M) (a, i) y =
      if u.1 = a then ∑ j, h i j * M (u.2, j) y else 0 := by
    intro u a i y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.single_apply, ite_and]
    split_ifs with hu
    · rw [Finset.sum_eq_single u.2]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · simp
    · simp
  have h2 : ∀ u : α × α, entrySq ((Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h) * M) ≤
      entrySq h * ∑ j, ∑ y, ‖M (u.2, j) y‖ ^ 2 := by
    intro u
    rw [entrySq_eq_sum_sum, Fintype.sum_prod_type, Finset.sum_eq_single u.1]
    · simp only [h1, ite_true]
      calc _ ≤ ∑ i, ∑ y, (∑ j, ‖h i j‖ ^ 2) * ∑ j, ‖M (u.2, j) y‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => norm_sum_mul_sq_le _ _
        _ = _ := by
            rw [entrySq_eq_sum_sum, Finset.sum_mul, Finset.sum_comm (f := fun j y => ‖M (u.2, j) y‖ ^ 2)]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    · intro a _ ha
      simp [h1, ha.symm]
    · simp
  refine (Finset.sum_le_sum fun u _ => h2 u).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [entrySq_eq_sum_sum M, Fintype.sum_prod_type]

/-- The matrices `u ⊗ h`, `u` a matrix unit of the first factor and `h` of Hilbert–Schmidt norm at most `1`, form a
small family; the bound for the sums of products is the dimension of the first factor. -/
theorem isSmallFamily_single_kronecker {h : Matrix δ δ ℂ} (hh : entrySq h ≤ 1) :
    IsSmallFamily (Fintype.card α : ℝ) fun u : α × α => Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h where
  bessel M := by
    have h1 : ∀ u : α × α, ∑ r : (α × δ) × (α × δ), (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h) r.1 r.2 * M r.1 r.2 =
        ∑ s : δ × δ, h s.1 s.2 * M (u.1, s.1) (u.2, s.2) := by
      intro u
      rw [sum_prod_prod_comm, Finset.sum_eq_single u]
      · simp only [single_kronecker_apply, ite_true]
      · intro v _ hv
        simp only [single_kronecker_apply, hv.symm, ite_false, zero_mul, Finset.sum_const_zero]
      · simp
    simp only [h1]
    rw [entrySq, sum_prod_prod_comm]
    refine Finset.sum_le_sum fun u _ => (norm_sum_mul_sq_le _ _).trans ?_
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity) hh
  synthesis x := by
    have h1 : ∀ (v : α × α) (s : δ × δ), (∑ u : α × α, x u • (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h))
        (v.1, s.1) (v.2, s.2) = x v * h s.1 s.2 := by
      intro v s
      simp only [Matrix.sum_apply, Matrix.smul_apply, single_kronecker_apply, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [entrySq, sum_prod_prod_comm]
    simp only [h1, norm_mul, mul_pow, ← Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_right (by positivity) hh
  mul_left M := by
    refine (sum_entrySq_single_kronecker_mul_le h M).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (entrySq_nonneg M) hh) (by positivity)
  mul_right M := by
    have h1 : ∀ u : α × α, entrySq (M * (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h)) =
        entrySq ((Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ hᴴ) * Mᴴ) := by
      intro u
      rw [← entrySq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_single, star_one]
    simp only [h1]
    rw [← (Equiv.prodComm α α).sum_comp]
    refine (sum_entrySq_single_kronecker_mul_le hᴴ Mᴴ).trans ?_
    rw [entrySq_conjTranspose, entrySq_conjTranspose]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (entrySq_nonneg M) hh) (by positivity)

end TensorFamily

/-! ## Moving a factor between the two matrix units -/

section Bilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- `∑_{a, b} B(N e_ab, e_ba) = ∑_{a, b} B(e_ab, e_ba N)` for a bilinear map `B`. -/
theorem sum_bilin_mul_left (B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] M) (N : Matrix ι ι ℂ) :
    ∑ a, ∑ b, B (N * Matrix.single a b 1) (Matrix.single b a 1) =
      ∑ a, ∑ b, B (Matrix.single a b 1) (Matrix.single b a 1 * N) := by
  have hl : ∀ a b : ι, N * Matrix.single a b 1 = ∑ c, N c a • Matrix.single c b (1 : ℂ) := by
    intro a b
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hr : ∀ a b : ι, Matrix.single a b 1 * N = ∑ c, N b c • Matrix.single a c (1 : ℂ) := by
    intro a b
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  simp only [hl, hr, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

/-- `∑_{a, b} B(e_ab N, e_ba) = ∑_{a, b} B(e_ab, N e_ba)` for a bilinear map `B`. -/
theorem sum_bilin_mul_right (B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] M) (N : Matrix ι ι ℂ) :
    ∑ a, ∑ b, B (Matrix.single a b 1 * N) (Matrix.single b a 1) =
      ∑ a, ∑ b, B (Matrix.single a b 1) (N * Matrix.single b a 1) := by
  have h := sum_bilin_mul_left B.flip N
  simp only [LinearMap.flip_apply] at h
  rw [Finset.sum_comm, ← h, Finset.sum_comm]

end Bilinear

/-! ## Matrices on a tensor factor -/

section Embedding

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- The matrix `M ⊗ 1`, transported from `κ × σ` to `ι` along `e`. -/
def embFst (e : ι ≃ κ × σ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun M := (M ⊗ₖ (1 : Matrix σ σ ℂ)).submatrix e e
  map_add' M N := by rw [Matrix.add_kronecker]; rfl
  map_smul' c M := by rw [Matrix.smul_kronecker]; rfl

/-- The matrix `1 ⊗ M`, transported from `κ × σ` to `ι` along `e`. -/
def embSnd (e : ι ≃ κ × σ) : Matrix σ σ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun M := ((1 : Matrix κ κ ℂ) ⊗ₖ M).submatrix e e
  map_add' M N := by rw [Matrix.kronecker_add]; rfl
  map_smul' c M := by rw [Matrix.kronecker_smul]; rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] in
theorem embFst_apply (e : ι ≃ κ × σ) (M : Matrix κ κ ℂ) :
    embFst e M = (M ⊗ₖ (1 : Matrix σ σ ℂ)).submatrix e e := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ] [DecidableEq σ] in
theorem embSnd_apply (e : ι ≃ κ × σ) (M : Matrix σ σ ℂ) :
    embSnd e M = ((1 : Matrix κ κ ℂ) ⊗ₖ M).submatrix e e := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] in
theorem embFst_refl (M : Matrix κ κ ℂ) : embFst (Equiv.refl (κ × σ)) M = M ⊗ₖ (1 : Matrix σ σ ℂ) := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ] [DecidableEq σ] in
theorem embSnd_refl (M : Matrix σ σ ℂ) : embSnd (Equiv.refl (κ × σ)) M = (1 : Matrix κ κ ℂ) ⊗ₖ M := rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem embFst_mul (e : ι ≃ κ × σ) (M N : Matrix κ κ ℂ) : embFst e (M * N) = embFst e M * embFst e N := by
  rw [embFst_apply, embFst_apply, embFst_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [DecidableEq ι] [DecidableEq σ] in
theorem embSnd_mul (e : ι ≃ κ × σ) (M N : Matrix σ σ ℂ) : embSnd e (M * N) = embSnd e M * embSnd e N := by
  rw [embSnd_apply, embSnd_apply, embSnd_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [Fintype ι] [Fintype κ] [Fintype σ] in
theorem embFst_one (e : ι ≃ κ × σ) : embFst e 1 = 1 := by
  rw [embFst_apply, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Fintype ι] [Fintype κ] [Fintype σ] in
theorem embSnd_one (e : ι ≃ κ × σ) : embSnd e 1 = 1 := by
  rw [embSnd_apply, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] in
theorem embFst_conjTranspose (e : ι ≃ κ × σ) (M : Matrix κ κ ℂ) : embFst e Mᴴ = (embFst e M)ᴴ := by
  rw [embFst_apply, embFst_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ] [DecidableEq σ] in
theorem embSnd_conjTranspose (e : ι ≃ κ × σ) (M : Matrix σ σ ℂ) : embSnd e Mᴴ = (embSnd e M)ᴴ := by
  rw [embSnd_apply, embSnd_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

omit [DecidableEq ι] in
/-- matrices on complementary factors commute -/
theorem commute_embFst_embSnd (e : ι ≃ κ × σ) (M : Matrix κ κ ℂ) (N : Matrix σ σ ℂ) :
    Commute (embFst e M) (embSnd e N) := by
  rw [commute_iff_eq, embFst_apply, embSnd_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ] [DecidableEq σ] in
/-- exchanging the two factors exchanges the two embeddings -/
theorem embFst_prodComm (e : ι ≃ κ × σ) (M : Matrix σ σ ℂ) :
    embFst (e.trans (Equiv.prodComm κ σ)) M = embSnd e M := by
  ext i j
  simp only [embFst_apply, embSnd_apply, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodComm_apply]
  exact mul_comm _ _

/-- `u ↦ u ⊗ 1` on unitary groups. -/
def embFstU (e : ι ≃ κ × σ) : Matrix.unitaryGroup κ ℂ →* Matrix.unitaryGroup ι ℂ where
  toFun u := ⟨embFst e u, by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, ← embFst_conjTranspose, ← embFst_mul,
      mul_conjTranspose_self_of_mem_unitaryGroup u.2, embFst_one]⟩
  map_one' := Subtype.ext (embFst_one e)
  map_mul' u v := Subtype.ext (embFst_mul e u v)

/-- `w ↦ 1 ⊗ w` on unitary groups. -/
def embSndU (e : ι ≃ κ × σ) : Matrix.unitaryGroup σ ℂ →* Matrix.unitaryGroup ι ℂ where
  toFun u := ⟨embSnd e u, by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, ← embSnd_conjTranspose, ← embSnd_mul,
      mul_conjTranspose_self_of_mem_unitaryGroup u.2, embSnd_one]⟩
  map_one' := Subtype.ext (embSnd_one e)
  map_mul' u v := Subtype.ext (embSnd_mul e u v)

@[simp] theorem coe_embFstU (e : ι ≃ κ × σ) (u : Matrix.unitaryGroup κ ℂ) :
    (embFstU e u : Matrix ι ι ℂ) = embFst e u := rfl

@[simp] theorem coe_embSndU (e : ι ≃ κ × σ) (u : Matrix.unitaryGroup σ ℂ) :
    (embSndU e u : Matrix ι ι ℂ) = embSnd e u := rfl

theorem continuous_embFstU (e : ι ≃ κ × σ) : Continuous (embFstU e) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  exact (continuous_subtype_val.matrix_elem _ _).mul continuous_const

/-- The splitting of `ι` that belongs to a factor `κ₁` of a factor `κ`. -/
def nestEquiv {κ₁ κ₂ : Type*} (e : ι ≃ κ × σ) (f : κ ≃ κ₁ × κ₂) : ι ≃ κ₁ × (κ₂ × σ) :=
  e.trans ((f.prodCongr (Equiv.refl σ)).trans (Equiv.prodAssoc κ₁ κ₂ σ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] in
theorem embFst_embFst {κ₁ κ₂ : Type*} [DecidableEq κ₂] (e : ι ≃ κ × σ) (f : κ ≃ κ₁ × κ₂) (M : Matrix κ₁ κ₁ ℂ) :
    embFst e (embFst f M) = embFst (nestEquiv e f) M := by
  ext i j
  simp only [embFst_apply, nestEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.prodAssoc_apply, Equiv.refl_apply,
    Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] in
/-- Two splittings with corresponding regions and the same equivalence relation on the other sites give the same
matrices. -/
theorem embFst_submatrix_eq {κ' σ' : Type*} [DecidableEq σ'] {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'}
    (f : κ → κ') (h1 : ∀ x, f (e x).1 = (e' x).1) (h2 : ∀ x y, (e x).2 = (e y).2 ↔ (e' x).2 = (e' y).2)
    (M : Matrix κ' κ' ℂ) : embFst e (M.submatrix f f) = embFst e' M := by
  ext x y
  simp only [embFst_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, h1]
  congr 1
  simp only [Matrix.one_apply, h2]

end Embedding

/-! ## Projections -/

section Projections

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For an orthogonal projection `p` and `‖z‖ = 1` the matrix `1 + (z - 1) p` is unitary. -/
theorem one_add_smul_mem_unitaryGroup {p : Matrix κ κ ℂ} (hp : pᴴ = p) (hpp : p * p = p) {z : ℂ} (hz : ‖z‖ = 1) :
    1 + (z - 1) • p ∈ Matrix.unitaryGroup κ ℂ := by
  have hz' : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have h1 : (1 + (z - 1) • p) * (1 + (star z - 1) • p) = 1 + (z * star z - 1) • p := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hpp]
    module
  rw [mem_unitaryGroup_iff_mul_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hp, star_sub, star_one, h1, hz', sub_self, zero_smul, add_zero]

/-- Orthogonal projections span the space of all matrices. -/
theorem mem_of_projections (L : Submodule ℂ (Matrix κ κ ℂ))
    (hL : ∀ p : Matrix κ κ ℂ, pᴴ = p → p * p = p → p ∈ L) (M : Matrix κ κ ℂ) : M ∈ L := by
  have hd : ∀ a : κ, Matrix.single a a (1 : ℂ) ∈ L := fun a =>
    hL _ (by rw [Matrix.conjTranspose_single, star_one]) (by rw [Matrix.single_mul_single_same, one_mul])
  have ho : ∀ a b : κ, Matrix.single a b (1 : ℂ) ∈ L := by
    intro a b
    rcases eq_or_ne a b with rfl | hab
    · exact hd a
    -- the projection onto the vector `(e_a + z̄ e_b) / √2`
    have hp : ∀ z : ℂ, z * star z = 1 → (1 / 2 : ℂ) • (Matrix.single a a (1 : ℂ) + Matrix.single b b 1 +
        z • Matrix.single a b 1 + star z • Matrix.single b a 1) ∈ L := by
      intro z hz
      refine hL _ ?_ ?_
      · have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_single, star_one,
          star_star, h2]
        congr 1
        abel
      · have h3 : (Matrix.single a a (1 : ℂ) + Matrix.single b b 1 + z • Matrix.single a b 1 +
            star z • Matrix.single b a 1) * (Matrix.single a a (1 : ℂ) + Matrix.single b b 1 +
            z • Matrix.single a b 1 + star z • Matrix.single b a 1) = (2 : ℂ) • (Matrix.single a a (1 : ℂ) +
            Matrix.single b b 1 + z • Matrix.single a b 1 + star z • Matrix.single b a 1) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.single_mul_single_same,
            Matrix.single_mul_single_of_ne _ _ _ _ hab, Matrix.single_mul_single_of_ne _ _ _ _ hab.symm, mul_one,
            smul_zero, add_zero, zero_add]
          match_scalars <;> first | ring1 | linear_combination hz
        rw [smul_mul_smul_comm, h3, smul_smul]
        norm_num
    have h1 := hp 1 (by simp)
    have h2 := hp Complex.I (by simp)
    have e : Matrix.single a b (1 : ℂ) = (1 / 2 : ℂ) • (Matrix.single a a (1 : ℂ) + Matrix.single b b 1 +
        (1 : ℂ) • Matrix.single a b 1 + star (1 : ℂ) • Matrix.single b a 1) + (-Complex.I) • (1 / 2 : ℂ) •
        (Matrix.single a a (1 : ℂ) + Matrix.single b b 1 + Complex.I • Matrix.single a b 1 +
          star Complex.I • Matrix.single b a 1) +
        (-(1 - Complex.I) / 2) • (Matrix.single a a (1 : ℂ) + Matrix.single b b 1) := by
      have hI : -Complex.I * (1 / 2 * Complex.I) = 1 / 2 := by linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
      have hI' : -Complex.I * (1 / 2 * star Complex.I) = -(1 / 2) := by
        rw [Complex.star_def, Complex.conj_I]
        linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
      simp only [smul_add, smul_smul, hI, hI', star_one]
      module
    rw [e]
    exact L.add_mem (L.add_mem h1 (L.smul_mem _ h2)) (L.smul_mem _ (L.add_mem (hd a) (hd b)))
  rw [Matrix.matrix_eq_sum_single M]
  refine L.sum_mem fun a _ => L.sum_mem fun b _ => ?_
  have h := L.smul_mem (M a b) (ho a b)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at h

end Projections

/-! ## The structure -/

/-- A continuous unitary representation `R` of the unitary group of `ℂ^ι` on `H` together with its infinitesimal version
`rho`, extended linearly to all matrices. The identity matrix acts by zero. The last field links `rho` to `R`: it says,
for the one-parameter group of a projection, that fixed vectors are annihilated by the infinitesimal action. -/
structure LieAction (ι H : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] where
  /-- the infinitesimal action -/
  rho : Matrix ι ι ℂ →ₗ[ℂ] (H →L[ℂ] H)
  /-- commutators go to commutators -/
  map_lie : ∀ X Y, rho (X * Y - Y * X) = rho X * rho Y - rho Y * rho X
  /-- adjoints go to adjoints -/
  map_conjTranspose : ∀ X, rho Xᴴ = star (rho X)
  /-- the identity matrix acts by zero -/
  map_one : rho 1 = 0
  /-- the unitary representation -/
  R : Matrix.unitaryGroup ι ℂ →* unitary (H →L[ℂ] H)
  /-- the representation is continuous -/
  continuous_R : Continuous fun g => (R g : H →L[ℂ] H)
  /-- the infinitesimal action is covariant -/
  R_conj : ∀ (g : Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ),
    (R g : H →L[ℂ] H) * rho X * star (R g : H →L[ℂ] H) = rho ((g : Matrix ι ι ℂ) * X * (g : Matrix ι ι ℂ)ᴴ)
  /-- a projection `p` acts by zero on the vectors fixed by all unitaries `1 + (z - 1) p`, `‖z‖ = 1` -/
  rho_eq_zero_of_fixed : ∀ p : Matrix ι ι ℂ, pᴴ = p → p * p = p → ∀ φ : H,
    (∀ (g : Matrix.unitaryGroup ι ℂ) (z : ℂ), ‖z‖ = 1 → (g : Matrix ι ι ℂ) = 1 + (z - 1) • p →
      (R g : H →L[ℂ] H) φ = φ) → rho p φ = 0

namespace LieAction

variable {ι κ σ H : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Two actions with the same `rho` and the same `R` are equal. -/
theorem ext' {P Q : LieAction ι H} (h : P.rho = Q.rho) (h' : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  cases h'
  rfl

variable (P : LieAction ι H)

theorem star_rho_single (a b : ι) :
    star (P.rho (Matrix.single a b 1)) = P.rho (Matrix.single b a 1) := by
  rw [← P.map_conjTranspose, Matrix.conjTranspose_single, star_one]

theorem inner_rho_conjTranspose (X : Matrix ι ι ℂ) (ψ φ : H) : ⟪P.rho Xᴴ ψ, φ⟫_ℂ = ⟪ψ, P.rho X φ⟫_ℂ := by
  rw [P.map_conjTranspose, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- commuting matrices act by commuting operators -/
theorem commute_rho_of_commute {X Y : Matrix ι ι ℂ} (h : Commute X Y) : Commute (P.rho X) (P.rho Y) := by
  have h1 := P.map_lie X Y
  rw [h.eq, sub_self, map_zero] at h1
  exact sub_eq_zero.mp h1.symm

omit [FiniteDimensional ℂ H] in
/-- if conjugation by a unitary operator fixes an operator, the two commute -/
theorem commute_of_conj_eq {A : H →L[ℂ] H} (g : unitary (H →L[ℂ] H))
    (h : (g : H →L[ℂ] H) * A * star (g : H →L[ℂ] H) = A) : Commute (g : H →L[ℂ] H) A := by
  have h1 : star (g : H →L[ℂ] H) * (g : H →L[ℂ] H) = 1 := Unitary.coe_star_mul_self g
  calc (g : H →L[ℂ] H) * A = g * A * (star (g : H →L[ℂ] H) * g) := by rw [h1, mul_one]
    _ = g * A * star (g : H →L[ℂ] H) * g := by simp only [mul_assoc]
    _ = A * g := by rw [h]

omit [FiniteDimensional ℂ H] in
theorem conj_mul (g : unitary (H →L[ℂ] H)) (A B : H →L[ℂ] H) :
    (g : H →L[ℂ] H) * (A * B) * star (g : H →L[ℂ] H) =
      (g * A * star (g : H →L[ℂ] H)) * (g * B * star (g : H →L[ℂ] H)) := by
  have h1 : star (g : H →L[ℂ] H) * (g : H →L[ℂ] H) = 1 := Unitary.coe_star_mul_self g
  calc _ = (g : H →L[ℂ] H) * A * 1 * B * star (g : H →L[ℂ] H) := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← h1]; simp only [mul_assoc]

theorem commute_R_rho_of_commute (g : Matrix.unitaryGroup ι ℂ) {X : Matrix ι ι ℂ} (h : Commute (g : Matrix ι ι ℂ) X) :
    Commute (P.R g : H →L[ℂ] H) (P.rho X) := by
  refine commute_of_conj_eq _ ?_
  rw [P.R_conj, h.eq, Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup g.2, Matrix.mul_one]

/-- the infinitesimal action in matrix units -/
theorem rho_eq_sum (M : Matrix ι ι ℂ) :
    P.rho M = ∑ r : ι × ι, M r.1 r.2 • P.rho (Matrix.single r.1 r.2 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-! ## The Casimir operator -/

/-- The Casimir operator `∑_{a, b} rho(e_ab) rho(e_ba)`. -/
noncomputable def cas : H →L[ℂ] H :=
  ∑ a : ι, ∑ b : ι, P.rho (Matrix.single a b 1) * P.rho (Matrix.single b a 1)

theorem cas_eq_sum_mul_star :
    P.cas = ∑ r : ι × ι, P.rho (Matrix.single r.1 r.2 1) * star (P.rho (Matrix.single r.1 r.2 1)) := by
  simp only [cas, Fintype.sum_prod_type, star_rho_single]

omit [FiniteDimensional ℂ H] in
/-- a nonnegative multiple of a sum of operators `A A*` is nonnegative -/
theorem smul_sum_mul_star_nonneg {υ : Type*} [Fintype υ] {a : ℝ} (ha : 0 ≤ a) (A : υ → H →L[ℂ] H) :
    0 ≤ (a : ℂ) • ∑ u, A u * star (A u) := by
  rw [Finset.smul_sum]
  refine Finset.sum_nonneg fun u _ => ?_
  have h : (a : ℂ) • (A u * star (A u)) = (((√a : ℝ) : ℂ) • A u) * star (((√a : ℝ) : ℂ) • A u) := by
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ha]
  rw [h]
  exact mul_star_self_nonneg _

/-- The Casimir operator is positive. -/
theorem cas_nonneg : 0 ≤ P.cas := by
  have h := smul_sum_mul_star_nonneg zero_le_one fun r : ι × ι => P.rho (Matrix.single r.1 r.2 1)
  rwa [Complex.ofReal_one, one_smul, ← cas_eq_sum_mul_star] at h

/-- The Casimir operator is self-adjoint. -/
theorem isSelfAdjoint_cas : IsSelfAdjoint P.cas := IsSelfAdjoint.of_nonneg P.cas_nonneg

/-- the bilinear map `(M, N) ↦ rho(M) rho(N)` -/
noncomputable def rhoMul : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] (H →L[ℂ] H) :=
  (LinearMap.mul ℂ (H →L[ℂ] H)).compl₁₂ P.rho P.rho

theorem rhoMul_apply (M N : Matrix ι ι ℂ) : P.rhoMul M N = P.rho M * P.rho N := rfl

/-- The Casimir operator commutes with the infinitesimal action. -/
theorem commute_rho_cas (M : Matrix ι ι ℂ) : Commute (P.rho M) P.cas := by
  have h1 := sum_bilin_mul_left P.rhoMul M
  have h2 := sum_bilin_mul_right P.rhoMul M
  have h : ∀ X Y : Matrix ι ι ℂ, P.rho M * (P.rho X * P.rho Y) - P.rho X * P.rho Y * P.rho M =
      (P.rhoMul (M * X) Y - P.rhoMul (X * M) Y) + (P.rhoMul X (M * Y) - P.rhoMul X (Y * M)) := by
    intro X Y
    have e1 := P.map_lie M X
    have e2 := P.map_lie M Y
    rw [map_sub] at e1 e2
    simp only [rhoMul_apply]
    rw [← sub_mul, ← mul_sub, e1, e2]
    noncomm_ring
  rw [commute_iff_eq, ← sub_eq_zero, cas, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2]
  abel

/-- The Casimir operator commutes with the unitary representation. -/
theorem commute_R_cas (g : Matrix.unitaryGroup ι ℂ) : Commute (P.R g : H →L[ℂ] H) P.cas := by
  refine commute_of_conj_eq _ ?_
  have h := sum_bilin_conj_single P.rhoMul g.2
  simp only [rhoMul_apply, ← P.R_conj] at h
  simp only [cas, Finset.mul_sum, Finset.sum_mul, conj_mul]
  exact h

/-- the infinitesimal action preserves the eigenspaces of the Casimir operator -/
theorem cas_rho_apply (M : Matrix ι ι ℂ) {c : ℂ} {φ : H} (h : P.cas φ = c • φ) :
    P.cas (P.rho M φ) = c • P.rho M φ := by
  have h1 := congrArg (fun T : H →L[ℂ] H => T φ) (P.commute_rho_cas M).eq
  simp only [mul_apply_eq_comp] at h1
  rw [← h1, h, map_smul]

/-! ### Fixed vectors of the unitary representation -/

/-- **A vector fixed by the unitary representation is annihilated by the infinitesimal action.** -/
theorem rho_apply_eq_zero_of_fixed {φ : H} (h : ∀ g, (P.R g : H →L[ℂ] H) φ = φ) (M : Matrix ι ι ℂ) :
    P.rho M φ = 0 := by
  let L : Submodule ℂ (Matrix ι ι ℂ) :=
    LinearMap.ker ((ContinuousLinearMap.apply ℂ H φ).toLinearMap ∘ₗ P.rho)
  exact LinearMap.mem_ker.mp (mem_of_projections L (fun p hp hpp =>
    LinearMap.mem_ker.mpr (P.rho_eq_zero_of_fixed p hp hpp φ fun g _ _ _ => h g)) M)

/-- A vector fixed by the unitary representation is annihilated by the Casimir operator. -/
theorem cas_apply_eq_zero_of_fixed {φ : H} (h : ∀ g, (P.R g : H →L[ℂ] H) φ = φ) : P.cas φ = 0 := by
  simp only [cas, _root_.sum_apply, mul_apply_eq_comp, P.rho_apply_eq_zero_of_fixed h, map_zero,
    Finset.sum_const_zero]

/-! ### Independence of the orthonormal basis -/

/-- `∑_u rho(T_u) rho(T_u)*`, expanded in matrix units -/
theorem sum_rho_mul_star {υ : Type*} [Fintype υ] (T : υ → Matrix ι ι ℂ) :
    ∑ u, P.rho (T u) * star (P.rho (T u)) = ∑ r : ι × ι, ∑ s : ι × ι, (∑ u, T u r.1 r.2 * star (T u s.1 s.2)) •
      (P.rho (Matrix.single r.1 r.2 1) * star (P.rho (Matrix.single s.1 s.2 1))) := by
  have h : ∀ u, P.rho (T u) * star (P.rho (T u)) = ∑ r : ι × ι, ∑ s : ι × ι, (T u r.1 r.2 * star (T u s.1 s.2)) •
      (P.rho (Matrix.single r.1 r.2 1) * star (P.rho (Matrix.single s.1 s.2 1))) := by
    intro u
    rw [P.rho_eq_sum (T u), star_sum, Finset.sum_mul_sum]
    simp only [star_smul, smul_mul_smul_comm]
  simp only [h, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- The Casimir operator in a family of matrices that satisfies the completeness relation. -/
theorem sum_rho_mul_star_eq_cas_of_complete {υ : Type*} [Fintype υ] (T : υ → Matrix ι ι ℂ)
    (hT : ∀ r s : ι × ι, ∑ u, T u r.1 r.2 * star (T u s.1 s.2) = if r = s then 1 else 0) :
    ∑ u, P.rho (T u) * star (P.rho (T u)) = P.cas := by
  rw [sum_rho_mul_star, cas_eq_sum_mul_star]
  simp only [hT, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end LieAction

/-- An orthonormal family of `|κ|²` matrices for the Hilbert–Schmidt inner product satisfies the completeness
relation. -/
theorem sum_mul_star_of_orthonormal {κ υ : Type*} [Fintype κ] [DecidableEq κ] [Fintype υ] [DecidableEq υ]
    (T : υ → Matrix κ κ ℂ) (hT : ∀ u v, ((T u)ᴴ * T v).trace = if u = v then 1 else 0)
    (hcard : Fintype.card υ = Fintype.card κ * Fintype.card κ) (r s : κ × κ) :
    ∑ u, T u r.1 r.2 * star (T u s.1 s.2) = if r = s then 1 else 0 := by
  let G : Matrix υ (κ × κ) ℂ := Matrix.of fun u r => T u r.1 r.2
  have h1 : G * Gᴴ = 1 := by
    ext u v
    have h := hT v u
    rw [trace_mul_eq_sum_prod, ← (Equiv.prodComm κ κ).sum_comp] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [eq_comm (a := v)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have h2 : Gᴴ * G = 1 := (Matrix.mul_eq_one_comm_of_card_eq υ (κ × κ) ℂ (by rw [hcard, Fintype.card_prod])).mp h1
  have h3 := congrFun (congrFun h2 s) r
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  simp only [eq_comm (a := s)] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

namespace LieAction

variable {ι κ σ H : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  (P : LieAction ι H)

/-- **The Casimir operator can be computed in every orthonormal basis** of matrices for the Hilbert–Schmidt inner
product. -/
theorem sum_rho_mul_star_eq_cas {υ : Type*} [Fintype υ] [DecidableEq υ] (T : υ → Matrix ι ι ℂ)
    (hT : ∀ u v, ((T u)ᴴ * T v).trace = if u = v then 1 else 0)
    (hcard : Fintype.card υ = Fintype.card ι * Fintype.card ι) :
    ∑ u, P.rho (T u) * star (P.rho (T u)) = P.cas :=
  P.sum_rho_mul_star_eq_cas_of_complete T (sum_mul_star_of_orthonormal T hT hcard)

/-! ## Restriction to a tensor factor -/

/-- The action of a tensor factor: `M` acts as `M ⊗ 1` and `u` as `u ⊗ 1`. -/
noncomputable def restrict (e : ι ≃ κ × σ) : LieAction κ H where
  rho := P.rho ∘ₗ embFst e
  map_lie X Y := by
    simp only [LinearMap.comp_apply, map_sub, embFst_mul]
    rw [← map_sub, P.map_lie]
  map_conjTranspose X := by
    simp only [LinearMap.comp_apply, embFst_conjTranspose, P.map_conjTranspose]
  map_one := by rw [LinearMap.comp_apply, embFst_one, P.map_one]
  R := P.R.comp (embFstU e)
  continuous_R := P.continuous_R.comp (continuous_embFstU e)
  R_conj g X := by
    simp only [MonoidHom.comp_apply, LinearMap.comp_apply, P.R_conj, coe_embFstU, embFst_mul, embFst_conjTranspose]
  rho_eq_zero_of_fixed p hp hpp φ h := by
    refine P.rho_eq_zero_of_fixed (embFst e p) (by rw [← embFst_conjTranspose, hp]) (by rw [← embFst_mul, hpp]) φ
      fun g z hz hg => ?_
    have h1 : g = embFstU e ⟨_, one_add_smul_mem_unitaryGroup hp hpp hz⟩ := Subtype.ext (by
      rw [hg, coe_embFstU, map_add, map_smul, embFst_one])
    rw [h1]
    exact h _ z hz rfl

@[simp] theorem restrict_rho (e : ι ≃ κ × σ) (M : Matrix κ κ ℂ) : (P.restrict e).rho M = P.rho (embFst e M) := rfl

@[simp] theorem restrict_R (e : ι ≃ κ × σ) (u : Matrix.unitaryGroup κ ℂ) :
    (P.restrict e).R u = P.R (embFstU e u) := rfl

/-- Restricting twice is restricting once to the smaller factor. -/
theorem restrict_restrict {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e : ι ≃ κ × σ) (f : κ ≃ κ₁ × κ₂) : (P.restrict e).restrict f = P.restrict (nestEquiv e f) := by
  refine ext' (LinearMap.ext fun M => ?_) (MonoidHom.ext fun u => ?_)
  · rw [restrict_rho, restrict_rho, restrict_rho, embFst_embFst]
  · rw [restrict_R, restrict_R, restrict_R]
    exact congrArg P.R (Subtype.ext (embFst_embFst e f _))

/-- The Casimir operator of the tensor factor `κ`: `∑_{a, b} rho(e_ab ⊗ 1) rho(e_ba ⊗ 1)`. -/
noncomputable def casOn (e : ι ≃ κ × σ) : H →L[ℂ] H := (P.restrict e).cas

theorem casOn_eq_sum (e : ι ≃ κ × σ) : P.casOn e = ∑ a : κ, ∑ b : κ,
    P.rho (embFst e (Matrix.single a b 1)) * P.rho (embFst e (Matrix.single b a 1)) := rfl

/-- The Casimir operator of the tensor factor `κ`, divided by its dimension. -/
noncomputable def V (e : ι ≃ κ × σ) : H →L[ℂ] H := (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) • P.casOn e

/-- The operator `V` of a factor of the tensor factor `κ`, computed in the action of `κ`. -/
theorem V_restrict {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e : ι ≃ κ × σ) (f : κ ≃ κ₁ × κ₂) : (P.restrict e).V f = P.V (nestEquiv e f) := by
  simp only [V, casOn, restrict_restrict]

theorem casOn_nonneg (e : ι ≃ κ × σ) : 0 ≤ P.casOn e := (P.restrict e).cas_nonneg

theorem isSelfAdjoint_casOn (e : ι ≃ κ × σ) : IsSelfAdjoint (P.casOn e) := (P.restrict e).isSelfAdjoint_cas

theorem V_nonneg (e : ι ≃ κ × σ) : 0 ≤ P.V e := by
  rw [V, casOn, cas_eq_sum_mul_star]
  exact smul_sum_mul_star_nonneg (by positivity) _

theorem isSelfAdjoint_V (e : ι ≃ κ × σ) : IsSelfAdjoint (P.V e) := IsSelfAdjoint.of_nonneg (P.V_nonneg e)

/-- **A vector fixed by the unitaries of a tensor factor is annihilated by the Casimir operator of that factor.** -/
theorem casOn_apply_eq_zero_of_fixed (e : ι ≃ κ × σ) {φ : H}
    (h : ∀ u, (P.R (embFstU e u) : H →L[ℂ] H) φ = φ) : P.casOn e φ = 0 :=
  (P.restrict e).cas_apply_eq_zero_of_fixed h

/-- A vector fixed by the unitaries of a tensor factor is annihilated by `V e`. -/
theorem V_apply_eq_zero_of_fixed (e : ι ≃ κ × σ) {φ : H}
    (h : ∀ u, (P.R (embFstU e u) : H →L[ℂ] H) φ = φ) : P.V e φ = 0 := by
  rw [V, _root_.smul_apply, P.casOn_apply_eq_zero_of_fixed e h, smul_zero]

omit [Fintype ι] [Fintype κ] [Fintype σ] in
/-- if the second factor is one-dimensional, `e_ab ⊗ 1` is a matrix unit -/
theorem embFst_single_of_unique [Unique σ] (e : ι ≃ κ × σ) (a b : κ) : embFst e (Matrix.single a b (1 : ℂ)) =
    Matrix.single (e.symm (a, default)) (e.symm (b, default)) 1 := by
  have h : ∀ (x : ι) (c : κ), e.symm (c, default) = x ↔ c = (e x).1 := fun x c => by
    rw [Equiv.symm_apply_eq, Prod.ext_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  ext i j
  simp only [embFst_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, h,
    Matrix.one_apply, Subsingleton.elim (e i).2 (e j).2, ite_true, mul_one]

/-- If the second factor is one-dimensional, the Casimir operator of the first factor is that of the whole index
type. -/
theorem casOn_eq_cas_of_unique [Unique σ] (e : ι ≃ κ × σ) : P.casOn e = P.cas := by
  let f : κ ≃ ι := (Equiv.prodUnique κ σ).symm.trans e.symm
  rw [casOn_eq_sum, cas]
  simp only [embFst_single_of_unique]
  refine Fintype.sum_equiv f _ _ fun a => ?_
  exact Fintype.sum_equiv f _ _ fun b => rfl

theorem V_eq_of_unique [Unique σ] (e : ι ≃ κ × σ) :
    P.V e = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • P.cas := by
  rw [V, P.casOn_eq_cas_of_unique e, Fintype.card_congr (e.trans (Equiv.prodUnique κ σ))]

/-- An operator that commutes with `casOn e` commutes with `V e`. -/
theorem _root_.Commute.lieAction_V {P : LieAction ι H} {e : ι ≃ κ × σ} {A : H →L[ℂ] H}
    (h : Commute A (P.casOn e)) : Commute A (P.V e) := h.smul_right _

theorem commute_rho_embFst_casOn (e : ι ≃ κ × σ) (M : Matrix κ κ ℂ) :
    Commute (P.rho (embFst e M)) (P.casOn e) := (P.restrict e).commute_rho_cas M

theorem commute_R_embFst_casOn (e : ι ≃ κ × σ) (u : Matrix.unitaryGroup κ ℂ) :
    Commute (P.R (embFstU e u) : H →L[ℂ] H) (P.casOn e) := (P.restrict e).commute_R_cas u

/-- an operator that commutes with the action of a tensor factor commutes with its Casimir operator -/
theorem commute_casOn_of_forall (e : ι ≃ κ × σ) {A : H →L[ℂ] H}
    (h : ∀ M : Matrix κ κ ℂ, Commute A (P.rho (embFst e M))) : Commute A (P.casOn e) := by
  rw [casOn_eq_sum]
  exact Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => (h _).mul_right (h _)

theorem commute_rho_embSnd_casOn (e : ι ≃ κ × σ) (M : Matrix σ σ ℂ) :
    Commute (P.rho (embSnd e M)) (P.casOn e) :=
  P.commute_casOn_of_forall e fun N => (P.commute_rho_of_commute (commute_embFst_embSnd e N M)).symm

theorem commute_R_embSnd_casOn (e : ι ≃ κ × σ) (w : Matrix.unitaryGroup σ ℂ) :
    Commute (P.R (embSndU e w) : H →L[ℂ] H) (P.casOn e) :=
  P.commute_casOn_of_forall e fun N => P.commute_R_rho_of_commute _ (commute_embFst_embSnd e N _).symm

/-- The Casimir operator of a tensor factor commutes with that of the whole index type. -/
theorem commute_casOn_cas (e : ι ≃ κ × σ) : Commute (P.casOn e) P.cas :=
  (P.commute_casOn_of_forall e fun _ => (P.commute_rho_cas _).symm).symm

/-- The Casimir operators of nested tensor factors `κ₁ ⊆ κ` commute. -/
theorem commute_casOn_casOn_of_nested {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e : ι ≃ κ × σ) (f : κ ≃ κ₁ × κ₂) : Commute (P.casOn (nestEquiv e f)) (P.casOn e) := by
  have h := (P.restrict e).commute_casOn_cas f
  rwa [casOn, restrict_restrict] at h

/-- The Casimir operators of the two factors of `κ × σ` commute. -/
theorem commute_casOn_prodComm (e : ι ≃ κ × σ) : Commute (P.casOn (e.trans (Equiv.prodComm κ σ))) (P.casOn e) :=
  (P.commute_casOn_of_forall _ fun M => by
    rw [embFst_prodComm]
    exact (P.commute_rho_embSnd_casOn e M).symm).symm

/-! ## Rows and columns of operators on an eigenspace of the Casimir operator -/

section Eigenspace

variable {c : ℝ} {ψ χ φ : H}

/-- `∑_{a, b} ‖rho(e_ab) φ‖² = c ‖φ‖²` on the eigenspace of the Casimir operator with eigenvalue `c` -/
theorem sum_norm_rho_single_sq (h : P.cas φ = (c : ℂ) • φ) :
    ∑ r : ι × ι, ‖P.rho (Matrix.single r.1 r.2 1) φ‖ ^ 2 = c * ‖φ‖ ^ 2 := by
  have h1 : ∀ a b : ι, ⟪φ, (P.rho (Matrix.single a b 1) * P.rho (Matrix.single b a 1)) φ⟫_ℂ =
      ((‖P.rho (Matrix.single b a 1) φ‖ ^ 2 : ℝ) : ℂ) := by
    intro a b
    rw [mul_apply_eq_comp, ← P.inner_rho_conjTranspose, Matrix.conjTranspose_single, star_one,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : ⟪φ, P.cas φ⟫_ℂ = ((c * ‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  have h3 : ⟪φ, P.cas φ⟫_ℂ = ((∑ a, ∑ b, ‖P.rho (Matrix.single b a 1) φ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [cas, _root_.sum_apply, inner_sum, h1, Complex.ofReal_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Complex.ofReal_injective (h3.symm.trans h2)

theorem sum_norm_rho_single_conjTranspose_sq (h : P.cas φ = (c : ℂ) • φ) :
    ∑ r : ι × ι, ‖P.rho (Matrix.single r.1 r.2 (1 : ℂ))ᴴ φ‖ ^ 2 = c * ‖φ‖ ^ 2 := by
  rw [← P.sum_norm_rho_single_sq h, ← (Equiv.prodComm ι ι).sum_comp]
  simp only [Matrix.conjTranspose_single, star_one, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]

variable {υ ω : Type*} [Fintype υ] [Fintype ω] {m : ℝ}
  {A B : υ → Matrix ι ι ℂ} {C D : ω → Matrix ι ι ℂ}

theorem sum_norm_rho_sq_le (hA : IsSmallFamily m A) (h : P.cas φ = (c : ℂ) • φ) :
    ∑ u, ‖P.rho (A u) φ‖ ^ 2 ≤ c * ‖φ‖ ^ 2 := by
  have h1 := sum_norm_sq_sum_smul_le (F := fun u (r : ι × ι) => A u r.1 r.2) (L := 1)
    (fun x => by
      rw [one_mul]
      exact hA.bessel (Matrix.of fun i j => x (i, j))) fun r => P.rho (Matrix.single r.1 r.2 1) φ
  rw [one_mul, P.sum_norm_rho_single_sq h] at h1
  refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ => ?_) h1
  conv_lhs => rw [P.rho_eq_sum (A u)]
  simp only [_root_.sum_apply, _root_.smul_apply]

theorem sum_norm_rho_rho_sq_le (hc : 0 ≤ c) (hA : IsSmallFamily m A) (hC : IsSmallFamily m C)
    (h : P.cas φ = (c : ℂ) • φ) :
    ∑ p : υ × ω, ‖P.rho (C p.2) (P.rho (A p.1) φ)‖ ^ 2 ≤ (c * ‖φ‖) ^ 2 := by
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ u, c * ‖P.rho (A u) φ‖ ^ 2 :=
        Finset.sum_le_sum fun u _ => P.sum_norm_rho_sq_le hC (P.cas_rho_apply (A u) h)
    _ ≤ c * (c * ‖φ‖ ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (P.sum_norm_rho_sq_le hA h) hc
    _ = _ := by ring

/-- matrix elements of `rho(X) rho(M)`, with `M` expanded in matrix units -/
theorem inner_rho_mul_rho (X M : Matrix ι ι ℂ) (ψ φ : H) : ⟪ψ, P.rho X (P.rho M φ)⟫_ℂ =
    ∑ r : ι × ι, M r.1 r.2 * ⟪P.rho Xᴴ ψ, P.rho (Matrix.single r.1 r.2 1) φ⟫_ℂ := by
  rw [← P.inner_rho_conjTranspose]
  conv_lhs => rw [P.rho_eq_sum M]
  simp only [_root_.sum_apply, _root_.smul_apply, inner_sum, inner_smul_right]

/-- the term with the commutator between a row and a column -/
theorem norm_inner_middle_le (hm : 0 ≤ m) (hc : 0 ≤ c) (hA : IsSmallFamily m A) (hB : IsSmallFamily m B)
    (hC : IsSmallFamily m C) (hD : IsSmallFamily m D) (hψ : P.cas ψ = (c : ℂ) • ψ) (hχ : P.cas χ = (c : ℂ) • χ) :
    ‖∑ u, ∑ w, ⟪ψ, P.rho (A u) (P.rho (B u * C w - C w * B u) (P.rho (D w) χ))⟫_ℂ‖ ≤
      √(4 * m) * (√c * ‖ψ‖) * (c * ‖χ‖) := by
  have h := norm_sum_mul_inner_le' (F := fun u (p : ω × (ι × ι)) => (B u * C p.1 - C p.1 * B u) p.2.1 p.2.2)
    (by positivity) (sum_norm_sq_commutator_entries_le' hm hB hC) (fun u => P.rho (A u)ᴴ ψ)
    (fun p => P.rho (Matrix.single p.2.1 p.2.2 1) (P.rho (D p.1) χ)) (α := √c * ‖ψ‖) (β := c * ‖χ‖)
    (by positivity) (by positivity)
    (by
      rw [mul_pow, Real.sq_sqrt hc]
      exact P.sum_norm_rho_sq_le hA.conjTranspose hψ)
    (by
      rw [Fintype.sum_prod_type]
      simp only [P.sum_norm_rho_single_sq (P.cas_rho_apply _ hχ)]
      rw [← Finset.mul_sum, mul_pow, sq c, mul_assoc]
      exact mul_le_mul_of_nonneg_left (P.sum_norm_rho_sq_le hD hχ) hc)
  refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun u _ => ?_)) h
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun w _ => P.inner_rho_mul_rho _ _ _ _

/-- the term with the commutator at the right end -/
theorem norm_inner_right_le (hm : 0 ≤ m) (hc : 0 ≤ c) (hA : IsSmallFamily m A) (hB : IsSmallFamily m B)
    (hC : IsSmallFamily m C) (hD : IsSmallFamily m D) (hψ : P.cas ψ = (c : ℂ) • ψ) (hχ : P.cas χ = (c : ℂ) • χ) :
    ‖∑ u, ∑ w, ⟪ψ, P.rho (A u) (P.rho (C w) (P.rho (B u * D w - D w * B u) χ))⟫_ℂ‖ ≤
      √(4 * m) * (c * ‖ψ‖) * (√c * ‖χ‖) := by
  have ha := P.sum_norm_rho_rho_sq_le (A := fun u => (A u)ᴴ) (C := fun w => (C w)ᴴ) hc hA.conjTranspose
    hC.conjTranspose hψ
  have h := norm_sum_mul_inner_le
    (F := fun (p : υ × ω) (r : ι × ι) => (B p.1 * D p.2 - D p.2 * B p.1) r.1 r.2)
    (by positivity) (sum_norm_sq_commutator_entries_le hB hD) (fun p => P.rho (C p.2)ᴴ (P.rho (A p.1)ᴴ ψ))
    (fun r => P.rho (Matrix.single r.1 r.2 1) χ) (α := c * ‖ψ‖) (β := √c * ‖χ‖)
    (by positivity) (by positivity) ha
    (by rw [mul_pow, Real.sq_sqrt hc, P.sum_norm_rho_single_sq hχ])
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← P.inner_rho_conjTranspose (A u), P.inner_rho_mul_rho]

/-- the term with the commutator at the left end -/
theorem norm_inner_left_le (hm : 0 ≤ m) (hc : 0 ≤ c) (hA : IsSmallFamily m A) (hB : IsSmallFamily m B)
    (hC : IsSmallFamily m C) (hD : IsSmallFamily m D) (hψ : P.cas ψ = (c : ℂ) • ψ) (hχ : P.cas χ = (c : ℂ) • χ) :
    ‖∑ u, ∑ w, ⟪ψ, P.rho (A u * C w - C w * A u) (P.rho (D w) (P.rho (B u) χ))⟫_ℂ‖ ≤
      √(4 * m) * (√c * ‖ψ‖) * (c * ‖χ‖) := by
  have h := norm_sum_mul_inner_le'
    (F := fun (r : ι × ι) (p : υ × ω) => (A p.1 * C p.2 - C p.2 * A p.1) r.1 r.2)
    (by positivity) (sum_norm_sq_commutator_entries_le hA hC)
    (fun r => P.rho (Matrix.single r.1 r.2 (1 : ℂ))ᴴ ψ) (fun p => P.rho (D p.2) (P.rho (B p.1) χ))
    (α := √c * ‖ψ‖) (β := c * ‖χ‖) (by positivity) (by positivity)
    (by rw [mul_pow, Real.sq_sqrt hc, P.sum_norm_rho_single_conjTranspose_sq hψ])
    (P.sum_norm_rho_rho_sq_le hc hB hD hχ)
  refine le_of_eq_of_le (congrArg norm ?_) h
  symm
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  conv_rhs => rw [P.rho_eq_sum (A u * C w - C w * A u)]
  simp only [_root_.sum_apply, _root_.smul_apply, inner_sum, inner_smul_right,
    P.inner_rho_conjTranspose]

/-- **The commutator of two sums of products.** For small families `A, B, C, D` and a vector in the eigenspace of the
Casimir operator with eigenvalue `c`, the commutator of `∑ rho(A_u) rho(B_u)` and `∑ rho(C_w) rho(D_w)` is at most
`8 √m c^(3/2)`. -/
theorem norm_commutator_sum_le (hm : 0 ≤ m) (hc : 0 ≤ c) (hA : IsSmallFamily m A) (hB : IsSmallFamily m B)
    (hC : IsSmallFamily m C) (hD : IsSmallFamily m D) (hχ : P.cas χ = (c : ℂ) • χ) :
    ‖((∑ u, P.rho (A u) * P.rho (B u)) * (∑ w, P.rho (C w) * P.rho (D w)) -
      (∑ w, P.rho (C w) * P.rho (D w)) * ∑ u, P.rho (A u) * P.rho (B u)) χ‖ ≤ 8 * √m * (c * √c) * ‖χ‖ := by
  set T : H →L[ℂ] H := (∑ u, P.rho (A u) * P.rho (B u)) * (∑ w, P.rho (C w) * P.rho (D w)) -
    (∑ w, P.rho (C w) * P.rho (D w)) * ∑ u, P.rho (A u) * P.rho (B u) with hT
  -- the vector `T χ` is in the same eigenspace
  have h1 : Commute P.cas (∑ u, P.rho (A u) * P.rho (B u)) := Commute.sum_right _ _ _ fun u _ =>
    (P.commute_rho_cas _).symm.mul_right (P.commute_rho_cas _).symm
  have h2 : Commute P.cas (∑ w, P.rho (C w) * P.rho (D w)) := Commute.sum_right _ _ _ fun w _ =>
    (P.commute_rho_cas _).symm.mul_right (P.commute_rho_cas _).symm
  have h3 : Commute P.cas T := (h1.mul_right h2).sub_right (h2.mul_right h1)
  have hψ : P.cas (T χ) = (c : ℂ) • T χ := by
    have h := congrArg (fun S : H →L[ℂ] H => S χ) h3.eq
    simp only [mul_apply_eq_comp] at h
    rw [h, hχ, map_smul]
  -- expansion of the commutator into four sums
  have h4 : T = ∑ u, ∑ w, (P.rho (A u) * (P.rho (B u * C w - C w * B u) * P.rho (D w)) +
      P.rho (A u) * (P.rho (C w) * P.rho (B u * D w - D w * B u)) +
      P.rho (A u * C w - C w * A u) * (P.rho (D w) * P.rho (B u)) -
      P.rho (C w) * (P.rho (D w * A u - A u * D w) * P.rho (B u))) := by
    rw [hT, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := (Finset.univ : Finset ω)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [P.map_lie]
    noncomm_ring
  have h5 : ∀ ψ : H, ⟪ψ, T χ⟫_ℂ =
      ∑ u, ∑ w, ⟪ψ, P.rho (A u) (P.rho (B u * C w - C w * B u) (P.rho (D w) χ))⟫_ℂ +
      ∑ u, ∑ w, ⟪ψ, P.rho (A u) (P.rho (C w) (P.rho (B u * D w - D w * B u) χ))⟫_ℂ +
      ∑ u, ∑ w, ⟪ψ, P.rho (A u * C w - C w * A u) (P.rho (D w) (P.rho (B u) χ))⟫_ℂ -
      ∑ w, ∑ u, ⟪ψ, P.rho (C w) (P.rho (D w * A u - A u * D w) (P.rho (B u) χ))⟫_ℂ := by
    intro ψ
    rw [h4, Finset.sum_comm (s := (Finset.univ : Finset ω))]
    simp only [_root_.sum_apply, _root_.sub_apply, _root_.add_apply,
      mul_apply_eq_comp, inner_sum, inner_add_right, inner_sub_right, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  have b1 := P.norm_inner_middle_le hm hc hA hB hC hD hψ hχ
  have b2 := P.norm_inner_right_le hm hc hA hB hC hD hψ hχ
  have b3 := P.norm_inner_left_le hm hc hA hB hC hD hψ hχ
  have b4 := P.norm_inner_middle_le hm hc hC hD hA hB hψ hχ
  have hs : √(4 * m) = 2 * √m := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h6 : ‖T χ‖ * ‖T χ‖ ≤ 8 * √m * (c * √c) * ‖χ‖ * ‖T χ‖ := by
    have h7 : ‖T χ‖ * ‖T χ‖ = ‖⟪T χ, T χ⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]
      simp
    rw [h7, h5]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4).trans (le_of_eq ?_))
    rw [hs]
    ring
  rcases (norm_nonneg (T χ)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h6 h0

end Eigenspace

/-! ## The quadratic operators of a second factor -/

section Quad

variable {α δ : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ] (P : LieAction (α × δ) H)

/-- `c⁻¹ ∑_u rho(u ⊗ h) rho(u ⊗ k)*`, where `u` runs over the matrix units of the first factor. -/
noncomputable def quadS (c : ℝ) (h k : Matrix δ δ ℂ) : H →L[ℂ] H := ((c⁻¹ : ℝ) : ℂ) • ∑ u : α × α,
  P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h) * star (P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ k))

/-- The symmetric part `(quadS c h k + quadS c k h) / 2` of `quadS`. It is self-adjoint and symmetric in `h` and `k`,
and `quadQ c h h = quadS c h h`. -/
noncomputable def quadQ (c : ℝ) (h k : Matrix δ δ ℂ) : H →L[ℂ] H :=
  (1 / 2 : ℂ) • (P.quadS c h k + P.quadS c k h)

variable (c : ℝ) (h k : Matrix δ δ ℂ)

theorem star_quadS : star (P.quadS c h k) = P.quadS c k h := by
  rw [quadS, quadS, star_smul, star_sum, Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul, star_star]

theorem quadQ_self : P.quadQ c h h = P.quadS c h h := by
  rw [quadQ, ← two_smul ℂ, smul_smul]
  norm_num

theorem quadQ_comm : P.quadQ c h k = P.quadQ c k h := by rw [quadQ, quadQ, add_comm]

theorem isSelfAdjoint_quadQ : IsSelfAdjoint (P.quadQ c h k) := by
  rw [isSelfAdjoint_iff, quadQ, star_smul, star_add, star_quadS, star_quadS, add_comm]
  simp

theorem quadS_add_left (h' : Matrix δ δ ℂ) : P.quadS c (h + h') k = P.quadS c h k + P.quadS c h' k := by
  simp only [quadS, Matrix.kronecker_add, map_add, add_mul, Finset.sum_add_distrib, smul_add]

theorem quadS_smul_left (a : ℂ) : P.quadS c (a • h) k = a • P.quadS c h k := by
  simp only [quadS, Matrix.kronecker_smul, map_smul, smul_mul_assoc, ← Finset.smul_sum]
  rw [smul_comm]

theorem quadS_add_right (k' : Matrix δ δ ℂ) : P.quadS c h (k + k') = P.quadS c h k + P.quadS c h k' := by
  rw [← star_quadS, quadS_add_left, star_add, star_quadS, star_quadS]

theorem quadS_smul_right (a : ℂ) : P.quadS c h (a • k) = star a • P.quadS c h k := by
  rw [← star_quadS, quadS_smul_left, star_smul, star_quadS]

theorem quadQ_add_left (h' : Matrix δ δ ℂ) : P.quadQ c (h + h') k = P.quadQ c h k + P.quadQ c h' k := by
  rw [quadQ, quadQ, quadQ, quadS_add_left, quadS_add_right, ← smul_add]
  congr 1
  abel

theorem quadQ_smul_left (a : ℝ) : P.quadQ c ((a : ℂ) • h) k = (a : ℂ) • P.quadQ c h k := by
  rw [quadQ, quadQ, quadS_smul_left, quadS_smul_right, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]

/-- `quadS` commutes with the Casimir operator of the whole index type. -/
theorem commute_quadS_cas : Commute (P.quadS c h k) P.cas := by
  refine Commute.smul_left (Commute.sum_left _ _ _ fun u _ => ?_) _
  rw [← P.map_conjTranspose]
  exact (P.commute_rho_cas _).mul_left (P.commute_rho_cas _)

/-- `quadQ` commutes with the Casimir operator of the whole index type. -/
theorem commute_quadQ_cas : Commute (P.quadQ c h k) P.cas :=
  ((P.commute_quadS_cas c h k).add_left (P.commute_quadS_cas c k h)).smul_left _

/-- `quadS` commutes with the infinitesimal action of the first factor. -/
theorem commute_rho_kronecker_one_quadS (M : Matrix α α ℂ) :
    Commute (P.rho (M ⊗ₖ (1 : Matrix δ δ ℂ))) (P.quadS c h k) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ →ₗ[ℂ] (H →L[ℂ] H),
      ∀ X Y, B X Y = P.rho (X ⊗ₖ h) * P.rho (Y ⊗ₖ kᴴ) :=
    let K : Matrix δ δ ℂ → Matrix α α ℂ →ₗ[ℂ] Matrix (α × δ) (α × δ) ℂ := fun N =>
      { toFun := fun A => A ⊗ₖ N
        map_add' := fun _ _ => Matrix.add_kronecker _ _ _
        map_smul' := fun _ _ => Matrix.smul_kronecker _ _ _ }
    ⟨(LinearMap.mul ℂ (H →L[ℂ] H)).compl₁₂ (P.rho ∘ₗ K h) (P.rho ∘ₗ K kᴴ), fun _ _ => rfl⟩
  have h1 := sum_bilin_mul_left B M
  have h2 := sum_bilin_mul_right B M
  have hstep : ∀ X Y : Matrix α α ℂ, P.rho (M ⊗ₖ (1 : Matrix δ δ ℂ)) * (P.rho (X ⊗ₖ h) * P.rho (Y ⊗ₖ kᴴ)) -
      P.rho (X ⊗ₖ h) * P.rho (Y ⊗ₖ kᴴ) * P.rho (M ⊗ₖ (1 : Matrix δ δ ℂ)) =
      (B (M * X) Y - B (X * M) Y) + (B X (M * Y) - B X (Y * M)) := by
    intro X Y
    have e1 := P.map_lie (M ⊗ₖ (1 : Matrix δ δ ℂ)) (X ⊗ₖ h)
    have e2 := P.map_lie (M ⊗ₖ (1 : Matrix δ δ ℂ)) (Y ⊗ₖ kᴴ)
    rw [map_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at e1 e2
    rw [hB, hB, hB, hB, ← sub_mul, ← mul_sub, e1, e2]
    noncomm_ring
  have hS : P.quadS c h k = ((c⁻¹ : ℝ) : ℂ) • ∑ a : α, ∑ b : α,
      P.rho (Matrix.single a b (1 : ℂ) ⊗ₖ h) * P.rho (Matrix.single b a (1 : ℂ) ⊗ₖ kᴴ) := by
    simp only [quadS, Fintype.sum_prod_type, ← P.map_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_single, star_one]
  simp only [hB] at h1 h2
  rw [hS]
  refine Commute.smul_right ?_ _
  rw [commute_iff_eq, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hB]
  rw [h1, h2]
  abel

/-- `quadQ` commutes with the infinitesimal action of the first factor. -/
theorem commute_rho_kronecker_one_quadQ (M : Matrix α α ℂ) :
    Commute (P.rho (M ⊗ₖ (1 : Matrix δ δ ℂ))) (P.quadQ c h k) :=
  ((P.commute_rho_kronecker_one_quadS c h k M).add_right (P.commute_rho_kronecker_one_quadS c k h M)).smul_right _

/-- `quadQ` commutes with the Casimir operator of the first factor. -/
theorem commute_quadQ_casOn_fst : Commute (P.quadQ c h k) (P.casOn (Equiv.refl (α × δ))) :=
  P.commute_casOn_of_forall _ fun M => (P.commute_rho_kronecker_one_quadQ c h k M).symm

/-- Conjugation by `R(1 ⊗ g)` conjugates the arguments of `quadS` by `g`. -/
theorem conj_quadS (g : Matrix.unitaryGroup δ ℂ) :
    (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) * P.quadS c h k *
      star (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) =
    P.quadS c ((g : Matrix δ δ ℂ) * h * (g : Matrix δ δ ℂ)ᴴ) ((g : Matrix δ δ ℂ) * k * (g : Matrix δ δ ℂ)ᴴ) := by
  have h1 : ∀ (M : Matrix α α ℂ) (N : Matrix δ δ ℂ),
      (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) * P.rho (M ⊗ₖ N) *
        star (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) =
      P.rho (M ⊗ₖ ((g : Matrix δ δ ℂ) * N * (g : Matrix δ δ ℂ)ᴴ)) := by
    intro M N
    rw [P.R_conj, coe_embSndU, embSnd_refl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [quadS, ← P.map_conjTranspose, Matrix.conjTranspose_kronecker, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul, conj_mul, h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Conjugation by `R(1 ⊗ g)` conjugates the arguments of `quadQ` by `g`. -/
theorem conj_quadQ (g : Matrix.unitaryGroup δ ℂ) :
    (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) * P.quadQ c h k *
      star (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) =
    P.quadQ c ((g : Matrix δ δ ℂ) * h * (g : Matrix δ δ ℂ)ᴴ) ((g : Matrix δ δ ℂ) * k * (g : Matrix δ δ ℂ)ᴴ) := by
  simp only [quadQ, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, conj_quadS]

variable {c h k}

/-- `quadQ c h h` is positive. -/
theorem quadQ_self_nonneg (hc : 0 ≤ c) : 0 ≤ P.quadQ c h h := by
  rw [quadQ_self]
  exact smul_sum_mul_star_nonneg (inv_nonneg.mpr hc) _

variable {h' k' : Matrix δ δ ℂ} {ψ : H}

/-- On the eigenspace of the Casimir operator with eigenvalue `c > 0`, `quadS c h k` does not increase the norm if `h`
and `k` have Hilbert–Schmidt norm at most `1`. -/
theorem norm_quadS_apply_le (hc : 0 < c) (hh : entrySq h ≤ 1) (hk : entrySq k ≤ 1) (hψ : P.cas ψ = (c : ℂ) • ψ) :
    ‖P.quadS c h k ψ‖ ≤ ‖ψ‖ := by
  have e : ∀ η : H, ⟪η, P.quadS c h k ψ⟫_ℂ = ((c⁻¹ : ℝ) : ℂ) * ∑ u : α × α,
      ⟪P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h)ᴴ η, P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ k)ᴴ ψ⟫_ℂ := by
    intro η
    simp only [quadS, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp, inner_smul_right, inner_sum,
      ← P.map_conjTranspose, P.inner_rho_conjTranspose]
  have hχ : P.cas (P.quadS c h k ψ) = (c : ℂ) • P.quadS c h k ψ := by
    have h1 := congrArg (fun S : H →L[ℂ] H => S ψ) (P.commute_quadS_cas c h k).eq
    simp only [mul_apply_eq_comp] at h1
    rw [← h1, hψ, map_smul]
  specialize e (P.quadS c h k ψ)
  revert e hχ
  generalize P.quadS c h k ψ = χ
  intro e hχ
  have b1 := P.sum_norm_rho_sq_le (isSmallFamily_single_kronecker (α := α) hh).conjTranspose hχ
  have b2 := P.sum_norm_rho_sq_le (isSmallFamily_single_kronecker (α := α) hk).conjTranspose hψ
  have hs : ∀ φ : H, √(c * ‖φ‖ ^ 2) = √c * ‖φ‖ := fun φ => by
    rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)]
  have h6 : ‖χ‖ * ‖χ‖ ≤ ‖ψ‖ * ‖χ‖ := by
    have h7 : ‖χ‖ * ‖χ‖ = ‖⟪χ, χ⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]
      simp
    rw [h7, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    calc _ ≤ c⁻¹ * ∑ u : α × α, ‖P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h)ᴴ χ‖ *
          ‖P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ k)ᴴ ψ‖ := by
          gcongr
          exact norm_sum_le_of_le _ fun u _ => norm_inner_le_norm _ _
      _ ≤ c⁻¹ * ((√c * ‖χ‖) * (√c * ‖ψ‖)) := by
          gcongr
          refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
          rw [← hs, ← hs]
          exact mul_le_mul (Real.sqrt_le_sqrt b1) (Real.sqrt_le_sqrt b2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = c⁻¹ * (√c * √c) * (‖ψ‖ * ‖χ‖) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne', one_mul]
  rcases (norm_nonneg χ).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h6 h0

/-- **`quadQ` is a contraction on the eigenspace.** On the eigenspace of the Casimir operator with eigenvalue `c > 0`,
`quadQ c h k` does not increase the norm if `h` and `k` have Hilbert–Schmidt norm at most `1`. -/
theorem norm_quadQ_apply_le (hc : 0 < c) (hh : entrySq h ≤ 1) (hk : entrySq k ≤ 1) (hψ : P.cas ψ = (c : ℂ) • ψ) :
    ‖P.quadQ c h k ψ‖ ≤ ‖ψ‖ := by
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [quadQ, _root_.smul_apply, norm_smul, _root_.add_apply, h2]
  linarith only [norm_add_le (P.quadS c h k ψ) (P.quadS c k h ψ), P.norm_quadS_apply_le hc hh hk hψ,
    P.norm_quadS_apply_le hc hk hh hψ]

/-- The commutator bound for `quadS`. -/
theorem norm_commutator_quadS_le (hc : 0 ≤ c) (hh : entrySq h ≤ 1) (hh' : entrySq h' ≤ 1) (hk : entrySq k ≤ 1)
    (hk' : entrySq k' ≤ 1) (hψ : P.cas ψ = (c : ℂ) • ψ) :
    ‖(P.quadS c h h' * P.quadS c k k' - P.quadS c k k' * P.quadS c h h') ψ‖ ≤
      8 * √(Fintype.card α / c) * ‖ψ‖ := by
  rcases hc.eq_or_lt with rfl | hc0
  · simp [quadS]
  have h1 := P.norm_commutator_sum_le (Nat.cast_nonneg (Fintype.card α)) hc
    (isSmallFamily_single_kronecker (α := α) hh) (isSmallFamily_single_kronecker (α := α) hh').conjTranspose
    (isSmallFamily_single_kronecker (α := α) hk) (isSmallFamily_single_kronecker (α := α) hk').conjTranspose hψ
  simp only [quadS, ← P.map_conjTranspose, smul_mul_smul_comm, ← smul_sub, _root_.smul_apply]
  rw [norm_smul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  have h2 : √(Fintype.card α / c) = √(Fintype.card α) * √c / c := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_div_iff (Real.sqrt_pos.mpr hc0).ne' hc0.ne', mul_assoc,
      Real.mul_self_sqrt hc]
  rw [h2]
  field_simp

/-- The commutator bound for `quadQ`, with the eigenvalue `c` of the Casimir operator. -/
theorem norm_commutator_quadQ_le_of_eigenvalue (hc : 0 ≤ c) (hh : entrySq h ≤ 1) (hh' : entrySq h' ≤ 1)
    (hk : entrySq k ≤ 1) (hk' : entrySq k' ≤ 1) (hψ : P.cas ψ = (c : ℂ) • ψ) :
    ‖(P.quadQ c h h' * P.quadQ c k k' - P.quadQ c k k' * P.quadQ c h h') ψ‖ ≤
      8 * √(Fintype.card α / c) * ‖ψ‖ := by
  have e : (P.quadQ c h h' * P.quadQ c k k' - P.quadQ c k k' * P.quadQ c h h') = (1 / 4 : ℂ) •
      ((P.quadS c h h' * P.quadS c k k' - P.quadS c k k' * P.quadS c h h') +
        (P.quadS c h h' * P.quadS c k' k - P.quadS c k' k * P.quadS c h h') +
        (P.quadS c h' h * P.quadS c k k' - P.quadS c k k' * P.quadS c h' h) +
        (P.quadS c h' h * P.quadS c k' k - P.quadS c k' k * P.quadS c h' h)) := by
    simp only [quadQ, smul_mul_smul_comm, ← smul_sub]
    congr 1
    · norm_num
    · noncomm_ring
  have b1 := P.norm_commutator_quadS_le hc hh hh' hk hk' hψ
  have b2 := P.norm_commutator_quadS_le hc hh hh' hk' hk hψ
  have b3 := P.norm_commutator_quadS_le hc hh' hh hk hk' hψ
  have b4 := P.norm_commutator_quadS_le hc hh' hh hk' hk hψ
  rw [e, _root_.smul_apply, norm_smul, _root_.add_apply, _root_.add_apply,
    _root_.add_apply]
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h4]
  linarith only [b1, b2, b3, b4, (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)]

/-- **Commutator bound, with the dimension of the second factor.** Here `v` is the eigenvalue of the Casimir operator
divided by the dimension `|α| |δ|`. -/
theorem norm_commutator_quadQ_le_sqrt {v : ℝ} (hv : 0 < v) (hh : entrySq h ≤ 1) (hh' : entrySq h' ≤ 1)
    (hk : entrySq k ≤ 1) (hk' : entrySq k' ≤ 1) (hc : c = Fintype.card (α × δ) * v)
    (hψ : P.cas ψ = (c : ℂ) • ψ) :
    ‖(P.quadQ c h h' * P.quadQ c k k' - P.quadQ c k k' * P.quadQ c h h') ψ‖ ≤
      8 * √(1 / (Fintype.card δ * v)) * ‖ψ‖ := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine (P.norm_commutator_quadQ_le_of_eigenvalue hc0 hh hh' hk hk' hψ).trans ?_
  gcongr 8 * √?_ * _
  rw [hc, Fintype.card_prod, Nat.cast_mul, mul_assoc]
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card α)).eq_or_lt with h0 | h0
  · rw [← h0, zero_div]
    positivity
  · exact le_of_eq (by rw [← div_div, div_self h0.ne'])

/-- **Commutator bound** (Li, Lemma 29). On the eigenspace of the Casimir operator with eigenvalue `c = |α × δ| v`,
`v > 0`, the commutator of `quadQ c h h'` and `quadQ c k k'` has norm at most `8 v^(-1/2)` if `h, h', k, k'` have
Hilbert–Schmidt norm at most `1`. -/
theorem norm_commutator_quadQ_le {v : ℝ} (hv : 0 < v) (hh : ∑ i, ∑ j, ‖h i j‖ ^ 2 ≤ 1)
    (hh' : ∑ i, ∑ j, ‖h' i j‖ ^ 2 ≤ 1) (hk : ∑ i, ∑ j, ‖k i j‖ ^ 2 ≤ 1) (hk' : ∑ i, ∑ j, ‖k' i j‖ ^ 2 ≤ 1)
    (hc : c = Fintype.card (α × δ) * v) (hψ : P.cas ψ = (c : ℂ) • ψ) :
    ‖(P.quadQ c h h' * P.quadQ c k k' - P.quadQ c k k' * P.quadQ c h h') ψ‖ ≤ 8 * v ^ (-(1 / 2) : ℝ) * ‖ψ‖ := by
  rw [← entrySq_eq_sum_sum] at hh hh' hk hk'
  refine (P.norm_commutator_quadQ_le_sqrt hv hh hh' hk hk' hc hψ).trans ?_
  have h1 : v ^ (-(1 / 2) : ℝ) = √(1 / v) := by
    rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  rw [h1]
  gcongr 8 * √?_ * _
  rcases Nat.eq_zero_or_pos (Fintype.card δ) with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul, div_zero]
    positivity
  · have h2 : (1 : ℝ) ≤ Fintype.card δ := by exact_mod_cast h0
    exact one_div_le_one_div_of_le hv (le_mul_of_one_le_left hv.le h2)

/-! ### Sums over orthonormal bases -/

/-- The sum of `quadQ c (T_s) (T_s)` over an orthonormal basis of all matrices on the second factor is the Casimir
operator divided by `c`. -/
theorem sum_quadQ_basis {υ : Type*} [Fintype υ] [DecidableEq υ] (T : υ → Matrix δ δ ℂ)
    (hT : ∀ s t, ((T s)ᴴ * T t).trace = if s = t then 1 else 0)
    (hcard : Fintype.card υ = Fintype.card δ * Fintype.card δ) :
    ∑ s, P.quadQ c (T s) (T s) = ((c⁻¹ : ℝ) : ℂ) • P.cas := by
  have hT' := sum_mul_star_of_orthonormal T hT hcard
  rw [← P.sum_rho_mul_star_eq_cas_of_complete
    (fun p : υ × (α × α) => Matrix.single p.2.1 p.2.2 (1 : ℂ) ⊗ₖ T p.1), Fintype.sum_prod_type, Finset.smul_sum]
  · exact Finset.sum_congr rfl fun s _ => P.quadQ_self c (T s)
  · rintro ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨a', i'⟩, ⟨b', j'⟩⟩
    rw [Fintype.sum_prod_type]
    have h1 : ∀ s, ∑ u : α × α, (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ T s) (a, i) (b, j) *
        star ((Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ T s) (a', i') (b', j')) =
        if (a, b) = (a', b') then T s i j * star (T s i' j') else 0 := by
      intro s
      have e1 := fun u : α × α => single_kronecker_apply u (a, b) (T s) (i, j)
      have e2 := fun u : α × α => single_kronecker_apply u (a', b') (T s) (i', j')
      simp only at e1 e2
      simp only [e1, e2]
      rw [Finset.sum_eq_single (a, b)]
      · by_cases hab : (a, b) = (a', b') <;> simp [hab]
      · intro u _ hu
        simp [hu]
      · simp
    simp only [h1]
    by_cases hab : (a, b) = (a', b')
    · simp only [hab, ite_true]
      rw [hT' (i, j) (i', j')]
      simp only [Prod.mk.injEq] at hab ⊢
      simp [hab]
    · simp only [hab, ite_false, Finset.sum_const_zero]
      simp only [Prod.mk.injEq] at hab ⊢
      rw [ite_eq_right]
      tauto

/-- The sum of `quadQ c (T_s) (T_s)` over an orthonormal basis of the traceless matrices on the second factor is
`c⁻¹ (C - |δ|⁻¹ C_α)`, where `C` is the Casimir operator of the whole index type and `C_α` that of the first factor. -/
theorem sum_quadQ_traceless [Nonempty δ] {υ : Type*} [Fintype υ] [DecidableEq υ] (T : υ → Matrix δ δ ℂ)
    (hT : ∀ s t, ((T s)ᴴ * T t).trace = if s = t then 1 else 0) (htr : ∀ s, (T s).trace = 0)
    (hcard : Fintype.card υ + 1 = Fintype.card δ * Fintype.card δ) :
    ∑ s, P.quadQ c (T s) (T s) =
      ((c⁻¹ : ℝ) : ℂ) • (P.cas - (((Fintype.card δ : ℝ)⁻¹ : ℝ) : ℂ) • P.casOn (Equiv.refl (α × δ))) := by
  have hd : (0 : ℝ) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  set z : ℂ := (((√(Fintype.card δ : ℝ))⁻¹ : ℝ) : ℂ) with hz
  have hzz : z * z = (((Fintype.card δ : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hz, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd.le]
  have hzs : star z = z := by rw [hz, Complex.star_def, Complex.conj_ofReal]
  let T' : Option υ → Matrix δ δ ℂ := fun s => s.elim (z • 1) T
  have h1 : ∑ s, P.quadQ c (T' s) (T' s) = ((c⁻¹ : ℝ) : ℂ) • P.cas := by
    refine P.sum_quadQ_basis T' ?_ (by rw [Fintype.card_option, hcard])
    rintro (_ | s) (_ | t)
    · simp only [T', Option.elim_none, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, hzs, smul_eq_mul, ite_true]
      rw [← mul_assoc, hzz, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one]
    · simp [T', htr]
    · simp [T', htr, Matrix.trace_conjTranspose]
    · simpa [T'] using hT s t
  have h2 : P.quadQ c (z • 1) (z • 1) =
      ((c⁻¹ : ℝ) : ℂ) • (((Fintype.card δ : ℝ)⁻¹ : ℝ) : ℂ) • P.casOn (Equiv.refl (α × δ)) := by
    rw [quadQ_self, quadS_smul_left, quadS_smul_right, hzs, smul_smul, hzz, smul_comm, casOn, cas_eq_sum_mul_star]
    rfl
  rw [Fintype.sum_option] at h1
  rw [smul_sub, ← h1, ← h2]
  simp only [T', Option.elim_none, Option.elim_some, add_sub_cancel_left]

end Quad

/-! ## Relabelling the region, and the kernel of the Casimir operator -/

section Relabel

variable {ι κ σ κ' σ' H : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
  [Fintype κ'] [DecidableEq κ'] [Fintype σ'] [DecidableEq σ']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]

/-- The Casimir operator of a region does not depend on how the region is labelled. -/
theorem casOn_congr (P : LieAction ι H) {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (f : κ ≃ κ')
    (h : ∀ M : Matrix κ' κ' ℂ, embFst e (M.submatrix f f) = embFst e' M) : P.casOn e = P.casOn e' := by
  have hu : ∀ a b : κ, embFst e (Matrix.single a b (1 : ℂ)) = embFst e' (Matrix.single (f a) (f b) 1) := fun a b => by
    rw [← h]
    congr 1
    ext i j
    simp [Matrix.single_apply]
  rw [casOn_eq_sum, casOn_eq_sum]
  refine Fintype.sum_equiv f _ _ fun a => Fintype.sum_equiv f _ _ fun b => ?_
  rw [hu, hu]

/-- The normalised Casimir operator of a region does not depend on how the region is labelled. -/
theorem V_congr (P : LieAction ι H) {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (f : κ ≃ κ')
    (h : ∀ M : Matrix κ' κ' ℂ, embFst e (M.submatrix f f) = embFst e' M) : P.V e = P.V e' := by
  rw [V, V, P.casOn_congr f h, Fintype.card_congr f]

/-- The Casimir operator of a region with one configuration vanishes. -/
theorem V_eq_zero_of_unique [Unique κ] (P : LieAction ι H) (e : ι ≃ κ × σ) : P.V e = 0 := by
  have h : ∀ a b : κ, Matrix.single a b (1 : ℂ) = 1 := fun a b => by
    ext i j
    obtain rfl := Subsingleton.elim a i
    obtain rfl := Subsingleton.elim a b
    obtain rfl := Subsingleton.elim a j
    simp
  rw [V, casOn_eq_sum]
  simp only [h, embFst_one, P.map_one, mul_zero, Finset.sum_const_zero, smul_zero]

/-- An eigenvector of the normalised Casimir operator is one of the Casimir operator. -/
theorem casOn_apply_of_V_eigenvector [Nonempty κ] (P : LieAction ι H) (e : ι ≃ κ × σ) {ψ : H} {v : ℝ}
    (h : P.V e ψ = (v : ℂ) • ψ) : P.casOn e ψ = ((Fintype.card κ * v : ℝ) : ℂ) • ψ := by
  have hd : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Complex.ofReal_mul, mul_smul, ← h, V, _root_.smul_apply, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd,
    Complex.ofReal_one, one_smul]

/-- A vector in the kernel of the Casimir operator is killed by the whole Lie algebra. -/
theorem rho_apply_eq_zero_of_cas (P : LieAction ι H) {ψ : H} (h : P.cas ψ = 0) (M : Matrix ι ι ℂ) :
    P.rho M ψ = 0 := by
  have h1 := P.sum_norm_rho_single_sq (c := 0) (φ := ψ) (by rw [h, Complex.ofReal_zero, zero_smul])
  rw [zero_mul, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h1
  rw [rho_eq_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [_root_.smul_apply, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1 r hr)), smul_zero]

/-- A vector in the kernel of the Casimir operator is in the kernel of the Casimir operator of every region. -/
theorem V_apply_eq_zero_of_cas (P : LieAction ι H) (e : ι ≃ κ × σ) {ψ : H} (h : P.cas ψ = 0) : P.V e ψ = 0 := by
  simp only [V, casOn_eq_sum, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp, P.rho_apply_eq_zero_of_cas h,
    map_zero, Finset.sum_const_zero, smul_zero]

/-- If conjugation by `g` maps the matrices on a region to themselves, as conjugation by a unitary `u` of the region,
then `R g` commutes with the Casimir operator of the region. -/
theorem commute_R_casOn_of_conj (P : LieAction ι H) (e : ι ≃ κ × σ) (g : Matrix.unitaryGroup ι ℂ) {u : Matrix κ κ ℂ}
    (hu : u ∈ Matrix.unitaryGroup κ ℂ)
    (h : ∀ M, (g : Matrix ι ι ℂ) * embFst e M * (g : Matrix ι ι ℂ)ᴴ = embFst e (u * M * uᴴ)) :
    Commute (P.R g : H →L[ℂ] H) (P.casOn e) := by
  refine commute_of_conj_eq _ ?_
  have h1 := sum_bilin_conj_single (P.restrict e).rhoMul hu
  simp only [rhoMul_apply, restrict_rho, ← h, ← P.R_conj] at h1
  simp only [casOn_eq_sum, Finset.mul_sum, Finset.sum_mul, conj_mul]
  exact h1

end Relabel

end LieAction

end Rqc.Weingarten
