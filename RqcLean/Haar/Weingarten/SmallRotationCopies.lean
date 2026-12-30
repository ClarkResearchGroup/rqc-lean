import RqcLean.Haar.Weingarten.CasimirRows
import RqcLean.Haar.Weingarten.RotationMoments

/-!
# A small rotation on `d` copies

A rotation by angles of at most `θ` (`IsSmallRotation`) moves an operator `Y` on `d` copies, under the conjugation with
its `d`-th tensor power, by at most `8 d θ ‖Y‖` in the Hilbert–Schmidt norm. The bound does not depend on the dimension.

## Main results

* `NearlyFixes W c`: `W` is unitary and `‖W X - X‖ ≤ c ‖X‖` for all `X`; the numbers `c` add up in products;
* **`norm_conj_tpowι_sub_le_of_isSmallRotation`**: `‖h^{⊗d} Y (h^{⊗d})ᴴ - Y‖ ≤ 8 d θ ‖Y‖`.

**Proof idea.** A small rotation is a product of four unitaries `1 + (e^(i φ) - 1) p` with projections `p`. On one copy
such a unitary moves `X` by at most `|e^(i φ) - 1| ‖p X‖ ≤ φ ‖X‖`. There are `4 d` factors on each side.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

section Nearly

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `W` is a unitary that moves no operator by more than `c` times its norm, by multiplication from the left. -/
def NearlyFixes (W : Matrix m m ℂ) (c : ℝ) : Prop :=
  W ∈ Matrix.unitaryGroup m ℂ ∧ ∀ X : Matrix m m ℂ, ‖vecE (W * X - X)‖ ≤ c * ‖vecE X‖

/-- Left multiplication by a unitary preserves the norm. -/
theorem norm_vecE_unitary_mul {W : Matrix m m ℂ} (hW : W ∈ Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    ‖vecE (W * X)‖ = ‖vecE X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE, hsRe_unitary_mul hW]

omit [DecidableEq m] in
/-- The adjoint of a matrix has the same norm. -/
theorem norm_vecE_conjTranspose (X : Matrix m m ℂ) : ‖vecE Xᴴ‖ = ‖vecE X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE, hsRe, hsRe,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem nearlyFixes_one : NearlyFixes (1 : Matrix m m ℂ) 0 :=
  ⟨one_mem _, fun X => by rw [Matrix.one_mul, sub_self, map_zero, norm_zero, zero_mul]⟩

theorem NearlyFixes.mul {V W : Matrix m m ℂ} {c c' : ℝ} (hV : NearlyFixes V c) (hW : NearlyFixes W c') :
    NearlyFixes (V * W) (c + c') := by
  refine ⟨mul_mem hV.1 hW.1, fun X => ?_⟩
  have h1 : V * W * X - X = V * (W * X - X) + (V * X - X) := by
    rw [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [h1, map_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_vecE_unitary_mul hV.1]
  have h2 := hV.2 X
  have h3 := hW.2 X
  linarith only [h2, h3]

/-- Conjugation with a unitary that nearly fixes operators. -/
theorem NearlyFixes.norm_conj_sub_le {W : Matrix m m ℂ} {c : ℝ} (hW : NearlyFixes W c) (X : Matrix m m ℂ) :
    ‖vecE (W * X * Wᴴ - X)‖ ≤ 2 * c * ‖vecE X‖ := by
  have h1 : W * X * Wᴴ - X = W * (X * Wᴴ - X) + (W * X - X) := by
    rw [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h2 : ‖vecE (X * Wᴴ - X)‖ ≤ c * ‖vecE X‖ := by
    have h3 := hW.2 Xᴴ
    have h4 : (X * Wᴴ - X)ᴴ = W * Xᴴ - Xᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rwa [← h4, norm_vecE_conjTranspose, norm_vecE_conjTranspose] at h3
  rw [h1, map_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_vecE_unitary_mul hW.1]
  have h5 := hW.2 X
  linarith only [h2, h5]

/-- A projection does not increase the norm, by multiplication from the left. -/
theorem norm_vecE_proj_mul_le {p : Matrix m m ℂ} (hp : pᴴ = p) (hpp : p * p = p) (X : Matrix m m ℂ) :
    ‖vecE (p * X)‖ ≤ ‖vecE X‖ := by
  have hE : IsHSProjection (LinearMap.mulLeft ℂ p) :=
    { idem := fun Y => by
        rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← Matrix.mul_assoc, hpp]
      trace_symm := fun Y Z => by
        rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, Matrix.conjTranspose_mul, hp, Matrix.mul_assoc] }
  have h1 := (hsRe_proj_self hE X).trans_le (hsRe_proj_le hE X)
  rw [LinearMap.mulLeft_apply, ← norm_sq_vecE, ← norm_sq_vecE] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The rotation `1 + (e^(i φ) - 1) p` moves operators by at most `φ`. -/
theorem nearlyFixes_phase {p : Matrix m m ℂ} (hp : pᴴ = p) (hpp : p * p = p) {φ : ℝ} (hφ : 0 ≤ φ) :
    NearlyFixes (1 + (Complex.exp (φ * Complex.I) - 1) • p) φ := by
  refine ⟨one_add_smul_mem_unitaryGroup hp hpp (Complex.norm_exp_ofReal_mul_I φ), fun X => ?_⟩
  have h1 : (1 + (Complex.exp (φ * Complex.I) - 1) • p) * X - X = (Complex.exp (φ * Complex.I) - 1) • (p * X) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    abel
  have h2 : ‖Complex.exp (φ * Complex.I) - 1‖ ≤ φ := by
    have h3 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := φ)
    rwa [mul_comm, Real.norm_of_nonneg hφ] at h3
  rw [h1, map_smul, norm_smul]
  exact mul_le_mul h2 (norm_vecE_proj_mul_le hp hpp X) (norm_nonneg _) hφ

end Nearly

section Copies

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {d : ℕ}

/-- The tensor power as a product over the copies. -/
theorem nearlyFixes_tpowι {p : Matrix δ δ ℂ} (hp : pᴴ = p) (hpp : p * p = p) {φ : ℝ} (hφ : 0 ≤ φ) :
    NearlyFixes (tpowι d (1 + (Complex.exp (φ * Complex.I) - 1) • p)) (d * φ) := by
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + (Complex.exp (φ * Complex.I) - 1) • p := ⟨_, rfl⟩
  rw [← hg]
  have hone : ∀ r : Fin d, NearlyFixes (copyOp r g) φ := fun r => by
    rw [hg, map_add, map_smul, copyOp_one]
    exact nearlyFixes_phase (by rw [conjTranspose_copyOp, hp]) (by rw [← copyOp_mul, hpp]) hφ
  -- the product over a set of copies
  have key : ∀ A : Finset (Fin d), NearlyFixes (kronPi fun m => if m ∈ A then g else 1) (A.card * φ) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h1 : kronPi (fun m : Fin d => if m ∈ (∅ : Finset (Fin d)) then g else 1) = 1 := by
        simp only [Finset.notMem_empty, if_false]
        exact tpowι_one d
      rw [h1, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact nearlyFixes_one
    | insert r A hr ih =>
      have h1 : kronPi (fun m => if m ∈ insert r A then g else 1) =
          copyOp r g * kronPi fun m => if m ∈ A then g else 1 := by
        rw [copyOp_eq_kronPi, kronPi_mul]
        congr 1
        funext m
        by_cases hm : m = r
        · subst hm
          simp [hr]
        · simp [Function.update_of_ne hm, Finset.mem_insert, hm]
      have h2 : φ + (A.card : ℝ) * φ = ((insert r A).card : ℝ) * φ := by
        rw [Finset.card_insert_of_notMem hr]
        push_cast
        ring
      rw [h1, ← h2]
      exact (hone r).mul ih
  have h1 := key Finset.univ
  have h2 : kronPi (fun m : Fin d => if m ∈ (Finset.univ : Finset (Fin d)) then g else 1) = tpowι d g := by
    simp only [Finset.mem_univ, if_true]
    rfl
  rwa [h2, Finset.card_univ, Fintype.card_fin] at h1

/-- **A small rotation moves an operator on `d` copies by at most `8 d θ` times its norm.** -/
theorem norm_conj_tpowι_sub_le_of_isSmallRotation {θ : ℝ} (hθ : 0 ≤ θ) {h : UGι δ} (hh : IsSmallRotation θ h)
    (Y : Matrix (Fin d → δ) (Fin d → δ) ℂ) :
    ‖vecE (tpowι d (h : Matrix δ δ ℂ) * Y * (tpowι d (h : Matrix δ δ ℂ))ᴴ - Y)‖ ≤ 8 * d * θ * ‖vecE Y‖ := by
  obtain ⟨p, φ, hp, hprod⟩ := hh
  have hj : ∀ j, NearlyFixes (tpowι d (1 + (Complex.exp (φ j * Complex.I) - 1) • p j)) (d * θ) := fun j => by
    obtain ⟨h1, h2, h3, h4⟩ := hp j
    have h5 := nearlyFixes_tpowι (d := d) h1 h2 h3
    refine ⟨h5.1, fun X => (h5.2 X).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg d)) (norm_nonneg _)
  have h1 : tpowι d (h : Matrix δ δ ℂ) =
      tpowι d (1 + (Complex.exp (φ 0 * Complex.I) - 1) • p 0) *
          tpowι d (1 + (Complex.exp (φ 1 * Complex.I) - 1) • p 1) *
        tpowι d (1 + (Complex.exp (φ 2 * Complex.I) - 1) • p 2) *
          tpowι d (1 + (Complex.exp (φ 3 * Complex.I) - 1) • p 3) := by
    rw [hprod, List.prod_ofFn, Fin.prod_univ_four, tpowι_mul, tpowι_mul, tpowι_mul]
  have h2 := (((hj 0).mul (hj 1)).mul (hj 2)).mul (hj 3)
  rw [← h1] at h2
  refine (h2.norm_conj_sub_le Y).trans_eq ?_
  ring

end Copies

end Rqc.Weingarten

end
