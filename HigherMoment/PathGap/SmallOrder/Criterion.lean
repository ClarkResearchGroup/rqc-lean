import PathGap.Spectral
import PathGap.SmallOrder.Multiplicity
import RqcLean.Matrix.Eigenvalues.LinearMapTrace

/-!
# The trace criterion for the three-site bound

`E₁ E₀ E₁` is a positive operator that maps into the range of `xi`, where it acts as the transfer map. So the trace of
the `k`-th power of the transfer map is the sum of the `k`-th powers of the eigenvalues of `E₁ E₀ E₁`. The eigenvalues
`1` and `overlap q ^ 2` contribute at least `t!` and `(t choose 2) t! overlap q ^ (2 k)`. If the rest is at most
`overlap q ^ (2 k)`, then no eigenvalue lies strictly between `overlap q ^ 2` and `1`.

## Main results

* `trace_transfer_pow`: the rational and the complex transfer map have the same traces;
* `trace_transferC_pow`: the trace of the `k`-th power of the transfer map is the one of `E₁ E₀ E₁`;
* **`threeSiteBound_of_traceCriterion`**: the trace criterion implies the three-site bound for `t ≤ q²`.
-/

open Matrix Equiv Rqc Rqc.Weingarten

noncomputable section

namespace PathGap

variable {q t : ℕ}

/-! ## From rational to complex matrices -/

/-- A rational matrix as a complex matrix. -/
private def castC (X : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ) : PermMat t := X.map (Rat.castHom ℂ)

private theorem castC_mul (X Y : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ) : castC (X * Y) = castC X * castC Y :=
  Matrix.map_mul

private theorem castC_hadamard (X Y : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ) :
    castC (X ⊙ Y) = castC X ⊙ castC Y := by
  ext
  simp [castC]

private theorem castC_permGram (d t : ℕ) : castC (permGram d t) = gram d t := by
  ext π σ
  rw [gram_eq_pow_numCycles, numCycles_eq_card_cycleType_add_card_fixed]
  simp [castC, permGram, cyc]

private theorem castC_eq_Wg {d : ℕ} (ht : t ≤ d) {W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ}
    (hW : W * permGram d t = 1) : castC W = Wg d t := by
  have h : castC W * gram d t = 1 := by
    rw [← castC_permGram, ← castC_mul, hW]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  calc castC W = castC W * (gram d t * Wg d t) := by rw [gram_mul_Wg_of_le ht, Matrix.mul_one]
    _ = Wg d t := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The rational and the complex transfer map have the same traces of powers. -/
theorem trace_transfer_pow (ht : t ≤ q ^ 2) {W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ}
    (hW : W * permGram (q ^ 2) t = 1) (k : ℕ) :
    ((LinearMap.trace ℚ _ (transfer q W ^ k) : ℚ) : ℂ) = LinearMap.trace ℂ _ (transferC q t ^ k) := by
  have h1 : ∀ X, castC (transfer q W X) = transferC q t (castC X) := fun X => by
    change castC ((((W * ((permGram q t * X) ⊙ permGram q t)) * permGram q t) ⊙ permGram q t) * W) = _
    simp only [castC_mul, castC_hadamard, castC_permGram, castC_eq_Wg ht hW, transferC_apply]
  have hk : ∀ X, castC ((transfer q W ^ k) X) = (transferC q t ^ k) (castC X) := fun X => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h1, ih]
  rw [trace_eq_sum_single, trace_eq_sum_single, Rat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : castC (Matrix.single p.1 p.2 1) = Matrix.single p.1 p.2 1 := by
    ext a b
    simp only [castC, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [← hs, ← hk]
  rfl

/-! ## The operator `E₁ E₀ E₁` -/

/-- The operator `E₁ E₀ E₁` on `t` copies of three sites. -/
def tripleTwirl (q t : ℕ) : Op 3 q t →ₗ[ℂ] Op 3 q t :=
  edgeTwirlL q t (n := 3) 1 ∘ₗ edgeTwirlL q t (n := 3) 0 ∘ₗ edgeTwirlL q t (n := 3) 1

theorem tripleTwirl_of_fixed {X : Op 3 q t} (h : edgeTwirl q t (n := 3) 1 X = X) :
    tripleTwirl q t X = edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X) := by
  simp only [tripleTwirl, LinearMap.comp_apply, edgeTwirlL_apply, h]

/-- The trace of the `k`-th power of the transfer map is the trace of `(E₁ E₀ E₁) ^ k`. -/
theorem trace_transferC_pow (ht : t ≤ q ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.trace ℂ _ (transferC q t ^ k) = LinearMap.trace ℂ _ (tripleTwirl q t ^ k) :=
  trace_pow_eq_of_intertwine (xi q t)
    (fun X => by rw [tripleTwirl_of_fixed (edgeTwirl_one_xi ht X), edgeTwirl_edgeTwirl_xi ht])
    (fun _ h => transferC_eq_zero_of_xi_eq_zero ht h) (fun X => edgeTwirl_edgeTwirl_mem_range ht _) hk

private theorem card_le_finrank_tripleTwirl {κ : Type*} [Fintype κ] {u : κ → Op 3 q t} {μ : ℝ}
    (hu : LinearIndependent ℂ u) (h : ∀ i, tripleTwirl q t (u i) = (μ : ℂ) • u i) :
    (Fintype.card κ : ℝ) ≤ Module.finrank ℂ (Module.End.eigenspace (hsOp (tripleTwirl q t)) (μ : ℂ)) :=
  Nat.cast_le.2 (card_le_finrank_eigenspace (hu.map' vecE.toLinearMap vecE.ker) fun i => by
    change hsOp (tripleTwirl q t) (vecE _) = _ • vecE _
    rw [hsOp_vecE, h, map_smul])

/-- Eigenvalue count for `E₁ E₀ E₁`: independent families of eigenvectors with eigenvalues `1` and `y`, and one
eigenvector with a third eigenvalue `x`, bound the trace of the `k`-th power from below. -/
private theorem card_add_le_trace {κ κ' : Type*} [Fintype κ] [Fintype κ'] {v : κ → Op 3 q t} {w : κ' → Op 3 q t}
    (hv : LinearIndependent ℂ v) (hw : LinearIndependent ℂ w) {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≠ 1)
    (hx1 : x ≠ 1) (hxy : x ≠ y) (h1 : ∀ i, tripleTwirl q t (v i) = v i)
    (hy : ∀ i, tripleTwirl q t (w i) = (y : ℂ) • w i) {Y : Op 3 q t} (hY0 : Y ≠ 0)
    (hx : tripleTwirl q t Y = (x : ℂ) • Y) (k : ℕ) :
    (Fintype.card κ : ℝ) + Fintype.card κ' * y ^ k + x ^ k ≤ (LinearMap.trace ℂ _ (tripleTwirl q t ^ k)).re := by
  have p0 := isHSProjection_edgeTwirlL q t (n := 3) 0
  have p1 := isHSProjection_edgeTwirlL q t (n := 3) 1
  have hsym : (hsOp (tripleTwirl q t)).IsSymmetric := fun a b => by
    obtain ⟨A, rfl⟩ := vecE.surjective a
    obtain ⟨B, rfl⟩ := vecE.surjective b
    rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE]
    simp only [tripleTwirl, LinearMap.comp_apply, p0.trace_symm, p1.trace_symm]
  have hpos : ∀ a, 0 ≤ (inner ℂ a (hsOp (tripleTwirl q t) a)).re := fun a => by
    obtain ⟨A, rfl⟩ := vecE.surjective a
    rw [hsOp_vecE, re_inner_vecE, hsRe]
    simp only [tripleTwirl, LinearMap.comp_apply]
    rw [← p1.trace_symm, ← p0.idem, ← p0.trace_symm]
    exact hsRe_self_nonneg _
  have hle := sum_finrank_mul_pow_le_trace hsym hpos {1, y, x} k
  rw [trace_hsOp_pow, Finset.sum_insert (by simp [hy1.symm, hx1.symm]), Finset.sum_insert (by simp [hxy.symm]),
    Finset.sum_singleton, one_pow, mul_one, ← add_assoc] at hle
  refine le_trans (add_le_add (add_le_add (card_le_finrank_tripleTwirl hv fun i => ?_)
    (mul_le_mul_of_nonneg_right (card_le_finrank_tripleTwirl hw hy) (pow_nonneg hy0 k))) ?_) hle
  · rw [h1, Complex.ofReal_one, one_smul]
  · have h := card_le_finrank_tripleTwirl (κ := Unit) (u := fun _ => Y)
      (LinearIndependent.of_subsingleton () hY0) fun _ => hx
    rw [Fintype.card_unit, Nat.cast_one] at h
    exact le_mul_of_one_le_left (pow_nonneg hx0 k) h

/-! ## The criterion -/

private theorem overlapSq_cast (q : ℕ) : ((overlapSq q : ℚ) : ℝ) = overlap q ^ 2 := by
  simp [overlapSq, overlap]

/-- **The trace criterion of order `t ≤ q²` with an exponent `k ≥ 1` implies the three-site bound at order `t`.**
The criterion `TraceCriterion q t k` is a hypothesis; it is a finite computation for given `q, t, k`. -/
theorem threeSiteBound_of_traceCriterion {q t k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (ht : t ≤ q ^ 2)
    (h : TraceCriterion q t k) : ThreeSiteBound q t := by
  classical
  obtain ⟨W, hW, hT⟩ := h
  rw [threeSiteBound_iff_eigenvalue hq]
  intro x X hX0 hX hx1
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < x := lt_of_le_of_lt (sq_nonneg _) hlt
  -- `Y = E₁ X` is an eigenvector of `E₁ E₀ E₁`
  have h0 : edgeTwirl q t (n := 3) 0 X = X := edgeTwirl_eq_of_eigenvector hx0.ne' hX
  rw [h0] at hX
  have hY0 : edgeTwirl q t (n := 3) 1 X ≠ 0 := fun h => by
    rw [h, ← edgeTwirlL_apply, map_zero] at hX
    exact (smul_ne_zero (Complex.ofReal_ne_zero.2 hx0.ne') hX0) hX.symm
  have hY1 : edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 1 X) = edgeTwirl q t (n := 3) 1 X :=
    (isHSProjection_edgeTwirlL q t (n := 3) 1).idem X
  have hY : tripleTwirl q t (edgeTwirl q t (n := 3) 1 X) = (x : ℂ) • edgeTwirl q t (n := 3) 1 X := by
    rw [tripleTwirl_of_fixed hY1, hX, ← edgeTwirlL_apply, map_smul, edgeTwirlL_apply]
  have key := card_add_le_trace (linearIndependent_diagTri hq ht) (linearIndependent_knownVec hq ht) hx0.le
    (sq_nonneg (overlap q)) (overlap_sq_lt_one q).ne hx1.ne hlt.ne'
    (fun σ => by rw [tripleTwirl_of_fixed (edgeTwirl_diagTri 1 σ), edgeTwirl_diagTri, edgeTwirl_diagTri])
    (fun p => by
      rw [tripleTwirl_of_fixed (edgeTwirl_one_knownVec ht _ _), edgeTwirl_edgeTwirl_knownVec hq _ p.2.2]) hY0 hY k
  rw [← trace_transferC_pow ht hk, ← trace_transfer_pow ht hW, Complex.ratCast_re, Fintype.card_prod, card_isSwap,
    Fintype.card_perm, Fintype.card_fin] at key
  have hT' := (Rat.cast_le (K := ℝ)).2 hT
  push_cast at hT' key
  rw [overlapSq_cast] at hT'
  have hlt' : (overlap q ^ 2) ^ k < x ^ k := pow_lt_pow_left₀ hlt (sq_nonneg _) (by omega)
  linarith only [key, hT', hlt', mul_comm (t.factorial : ℝ) (t.choose 2)]

end PathGap

end
