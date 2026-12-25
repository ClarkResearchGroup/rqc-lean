import Mathlib.Analysis.MeanInequalitiesPow
import Designs.Weak.Relative.HigherMoments.Sweeps.Projections

/-!
# Smoothing: from the weight to a bound for all eigenvalues

`S` is a positive unital linear map on `D × D` matrices and `W ≥ 1` an operator with `S† W S ≤ 1` for which
`‖y† y‖ ≤ Γ ⟨y, W^m y⟩`. Interpolation between the two bounds gives an estimate of the `p`-norm of `S x` by the 2-norm of `x`
for one `p > 2`, and Jensen's inequality makes it possible to iterate.

## Main results

* `exists_levels`: the decomposition of a vector into levels of a self-adjoint operator.
* `interp_step`: `(∑ |(S x)_{ii}|^p)^{1/p} ≤ C D^{-θ/2} ‖x‖` in every orthonormal basis, `θ = 1 / (4 m)`, `p = 2 / (1 - θ)`.
* `smoothing`: `(S^l x)² ≤ D^{a^{-l}} C^{8 m} ‖x‖² / D` for the eigenvalues of `S^l x`, `x ≥ 0`, `a = 1 / (1 - θ)`.
-/

open Matrix
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

/-! ## Levels of an operator -/

section Levels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- **Decomposition into levels.** -/
theorem exists_levels {W : H →L[ℂ] H} (hW : (W : H →ₗ[ℂ] H).IsSymmetric) (h1 : ∀ v, ‖v‖ ^ 2 ≤ (⟪v, W v⟫_ℂ).re)
    {β : ℝ} (hβ : 1 < β) (m : ℕ) (z : H) :
    ∃ (R : ℕ) (v : ℕ → H), z = ∑ r ∈ Finset.range R, v r ∧
      (∀ r, (⟪v r, (W ^ m) (v r)⟫_ℂ).re ≤ (β ^ (r + 1)) ^ m * ‖v r‖ ^ 2) ∧
      ∑ r ∈ Finset.range R, β ^ r * ‖v r‖ ^ 2 ≤ (⟪z, W z⟫_ℂ).re := by
  classical
  let e := hW.eigenvectorBasis rfl
  let w := hW.eigenvalues rfl
  have hWe : ∀ j, W (e j) = (w j : ℂ) • e j := fun j => hW.apply_eigenvectorBasis rfl j
  have hw : ∀ j, 1 ≤ w j := fun j => by
    have := h1 (e j)
    rw [hWe, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j] at this
    simpa using this
  have hWm : ∀ (m : ℕ) j, (W ^ m) (e j) = ((w j : ℂ) ^ m) • e j := fun m j => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hWe, smul_smul, pow_succ]
  -- the level of an eigenvalue
  have hlev : ∀ j, ∃ r : ℕ, β ^ r ≤ w j ∧ w j < β ^ (r + 1) := fun j => exists_nat_pow_near (hw j) hβ
  choose lev hlev1 hlev2 using hlev
  let co : Fin (Module.finrank ℂ H) → ℂ := fun j => ⟪e j, z⟫_ℂ
  let v : ℕ → H := fun r => ∑ j ∈ Finset.univ.filter (fun j => lev j = r), co j • e j
  have hform : ∀ (s : Finset (Fin (Module.finrank ℂ H))) (m : ℕ),
      (⟪∑ j ∈ s, co j • e j, (W ^ m) (∑ j ∈ s, co j • e j)⟫_ℂ).re = ∑ j ∈ s, w j ^ m * ‖co j‖ ^ 2 := by
    intro s m
    have h2 : (W ^ m) (∑ j ∈ s, co j • e j) = ∑ j ∈ s, (co j * (w j : ℂ) ^ m) • e j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hWm, smul_smul]
    rw [h2, e.orthonormal.inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : (starRingEnd ℂ) (co j) * (co j * (w j : ℂ) ^ m) = ((w j ^ m * ‖co j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h3, Complex.ofReal_re]
  have hnorm : ∀ s : Finset (Fin (Module.finrank ℂ H)), ‖∑ j ∈ s, co j • e j‖ ^ 2 = ∑ j ∈ s, ‖co j‖ ^ 2 := fun s => by
    have h2 := hform s 0
    rw [pow_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h2
    simp only [pow_zero, one_mul] at h2
    rw [← h2]
    norm_cast
  have hz : z = ∑ j, co j • e j := (e.sum_repr' z).symm
  let R := (Finset.univ.sup lev) + 1
  have hR : ∀ j ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ H))), lev j ∈ Finset.range R := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := lev) hj))
  refine ⟨R, v, ?_, fun r => ?_, ?_⟩
  · conv_lhs => rw [hz]
    exact (Finset.sum_fiberwise_of_maps_to hR _).symm
  · rw [hform, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hj : lev j = r := (Finset.mem_filter.1 hj).2
    rw [← hj]
    exact pow_le_pow_left₀ (zero_le_one.trans (hw j)) (hlev2 j).le m
  · have h2 := hform Finset.univ 1
    rw [pow_one, ← hz] at h2
    rw [h2, ← Finset.sum_fiberwise_of_maps_to hR]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hj : lev j = r := (Finset.mem_filter.1 hj).2
    rw [← hj, pow_one]
    exact hlev1 j

end Levels

/-! ## Interpolation of norms of sequences -/

section Holder

variable {ι : Type*} [Fintype ι]

/-- Interpolation between the exponents 2 and 4. -/
theorem sum_rpow_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i ^ (2 + 2 * δ) ≤ (∑ i, a i ^ 2) ^ (1 - δ) * (∑ i, a i ^ 4) ^ δ := by
  have h1' : 0 < 1 - δ := by linarith
  have hpq : (1 / (1 - δ)).HolderConjugate (1 / δ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ h1']; linarith, ?_⟩
    rw [one_div, one_div, inv_inv, inv_inv]
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (f := fun i => a i ^ (2 * (1 - δ)))
    (g := fun i => a i ^ (4 * δ)) (fun i _ => Real.rpow_nonneg (ha i) _) (fun i _ => Real.rpow_nonneg (ha i) _)
  have e1 : ∀ i, a i ^ (2 * (1 - δ)) * a i ^ (4 * δ) = a i ^ (2 + 2 * δ) := fun i => by
    rw [← Real.rpow_add_of_nonneg (ha i) (by positivity) (by positivity)]
    congr 1
    ring
  have e2 : ∀ i, (a i ^ (2 * (1 - δ))) ^ (1 / (1 - δ)) = a i ^ 2 := fun i => by
    rw [← Real.rpow_mul (ha i), mul_assoc, mul_one_div_cancel h1'.ne', mul_one]
    exact Real.rpow_natCast _ 2
  have e3 : ∀ i, (a i ^ (4 * δ)) ^ (1 / δ) = a i ^ 4 := fun i => by
    rw [← Real.rpow_mul (ha i), mul_assoc, mul_one_div_cancel h0.ne', mul_one]
    exact Real.rpow_natCast _ 4
  simp only [e1, e2, e3, one_div_one_div] at h
  exact h

/-- Minkowski's inequality for finitely many summands. -/
theorem minkowski_sum {p : ℝ} (hp : 1 ≤ p) {R : Type*} (s : Finset R) (a : R → ι → ℝ) (ha : ∀ r i, 0 ≤ a r i) :
    (∑ i, (∑ r ∈ s, a r i) ^ p) ^ (1 / p) ≤ ∑ r ∈ s, (∑ i, a r i ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  | insert r s hr ih =>
    rw [Finset.sum_insert hr]
    simp only [Finset.sum_insert hr]
    refine (Real.Lp_add_le_of_nonneg Finset.univ hp (fun i _ => ha r i)
      (fun i _ => Finset.sum_nonneg fun r' _ => ha r' i)).trans ?_
    linarith

end Holder

/-! ## One step -/

section Interp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The absolute values of the diagonal entries of `y` in the orthonormal basis given by the columns of `U`. -/
def dg (U y : Matrix ι ι ℂ) (i : ι) : ℝ := ‖(Uᴴ * y * U) i i‖

omit [DecidableEq ι] in
theorem dg_nonneg (U y : Matrix ι ι ℂ) (i : ι) : 0 ≤ dg U y i := norm_nonneg _

theorem hsN_conj {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (y : Matrix ι ι ℂ) : hsN (Uᴴ * y * U) = hsN y := by
  rw [hsN, hsN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have : Uᴴ * (yᴴ * U) * (Uᴴ * y * U) = Uᴴ * (yᴴ * (U * Uᴴ) * y) * U := by simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem sum_dg_sq_le {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (y : Matrix ι ι ℂ) : ∑ i, dg U y i ^ 2 ≤ hsN y := by
  rw [← hsN_conj hU y, hsN_eq_sum]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => ‖(Uᴴ * y * U) j i‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem dg_sq_le {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (y : Matrix ι ι ℂ) (i : ι) :
    dg U y i ^ 2 ≤ dg U (yᴴ * y) i := by
  have h1 : (Uᴴ * (yᴴ * y) * U) i i = ((∑ j, ‖(Uᴴ * y * U) j i‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : Uᴴ * (yᴴ * y) * U = (Uᴴ * y * U)ᴴ * (Uᴴ * y * U) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      have : Uᴴ * (yᴴ * U) * (Uᴴ * y * U) = Uᴴ * (yᴴ * (U * Uᴴ) * y) * U := by simp only [Matrix.mul_assoc]
      rw [this, hU, Matrix.mul_one]
    rw [h2, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [dg, dg, h1, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  exact Finset.single_le_sum (f := fun j => ‖(Uᴴ * y * U) j i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem sum_dg_four_le {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (y : Matrix ι ι ℂ) :
    ∑ i, dg U y i ^ 4 ≤ hsNorm (yᴴ * y) ^ 2 := by
  rw [hsNorm_sq]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_dg_sq_le hU (yᴴ * y))
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (dg_sq_le hU y i) 2
  rwa [← pow_mul] at h1

/-- The exponent `a = 4 m / (4 m - 1)`. -/
def aexp (m : ℕ) : ℝ := (1 - 1 / (4 * m : ℝ))⁻¹

theorem interp_theta {m : ℕ} (hm : 1 ≤ m) : 0 < 1 / (4 * m : ℝ) ∧ 1 / (4 * m : ℝ) ≤ 1 / 4 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem one_lt_aexp {m : ℕ} (hm : 1 ≤ m) : 1 < aexp m := by
  obtain ⟨h1, h2⟩ := interp_theta hm
  exact (one_lt_inv₀ (by linarith)).2 (by linarith)

/-- One level. -/
theorem level_le {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (y : Matrix ι ι ℂ) {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B)
    (h4 : hsNorm (yᴴ * y) ≤ B * hsN y) :
    (∑ i, dg U y i ^ (2 * aexp m)) ^ (1 / (2 * aexp m)) ≤ B ^ (1 / (4 * m : ℝ)) * hsNorm y := by
  obtain ⟨t1, t2⟩ := interp_theta hm
  set θ : ℝ := 1 / (4 * m : ℝ) with hθ
  have ha : aexp m = (1 - θ)⁻¹ := rfl
  have h1θ : 0 < 1 - θ := by linarith
  set δ : ℝ := θ / (1 - θ) with hδ
  have hδ0 : 0 < δ := div_pos t1 h1θ
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one h1θ]; linarith
  have hp : 2 * aexp m = 2 + 2 * δ := by
    rw [ha, hδ]
    field_simp
    ring
  have hp0 : 0 < 2 * aexp m := by rw [hp]; positivity
  set N := hsN y with hN
  have hN0 : 0 ≤ N := hsN_nonneg y
  have h1 := sum_rpow_le hδ0 hδ1 (dg U y) (dg_nonneg U y)
  have h2 : ∑ i, dg U y i ^ (2 + 2 * δ) ≤ N ^ (1 - δ) * ((B * N) ^ 2) ^ δ := by
    refine h1.trans (mul_le_mul (Real.rpow_le_rpow ?_ (sum_dg_sq_le hU y) (by linarith))
      (Real.rpow_le_rpow ?_ ((sum_dg_four_le hU y).trans ?_) hδ0.le) ?_ ?_)
    · exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · exact Finset.sum_nonneg fun i _ => by have := dg_nonneg U y i; positivity
    · exact pow_le_pow_left₀ (hsNorm_nonneg _) h4 2
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => by have := dg_nonneg U y i; positivity) _
    · exact Real.rpow_nonneg hN0 _
  have h3 : N ^ (1 - δ) * ((B * N) ^ 2) ^ δ = N ^ (1 + δ) * B ^ (2 * δ) := by
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N 2, ← Real.rpow_natCast B 2,
      ← Real.rpow_mul hN0, ← Real.rpow_mul hB, mul_comm (B ^ _), ← mul_assoc,
      ← Real.rpow_add_of_nonneg hN0 (by linarith) (by positivity)]
    congr 2
    push_cast
    ring
  have h5 : 0 ≤ ∑ i, dg U y i ^ (2 + 2 * δ) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (dg_nonneg U y i) _
  rw [hp]
  refine (Real.rpow_le_rpow h5 (h2.trans h3.le) (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0, ← Real.rpow_mul hB, mul_comm]
  have e1 : 2 * δ * (1 / (2 + 2 * δ)) = θ := by
    rw [hδ]
    field_simp
    ring
  have e2 : (1 + δ) * (1 / (2 + 2 * δ)) = 1 / 2 := by
    field_simp
  rw [e1, e2, hsNorm, Real.sqrt_eq_rpow]

/-- The constant of one smoothing step. -/
def stepK (s : ℝ) : ℝ := s ^ 4 / (1 - (s ^ 2)⁻¹)

theorem one_le_stepK {s : ℝ} (hs : 1 < s) : 1 ≤ stepK s := by
  have h1 : (s ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have h2 : 0 < (s ^ 2)⁻¹ := by positivity
  rw [stepK, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (s ^ 2 - 1)]

/-- **Interpolation.** -/
theorem interp_step {W : HS ι →L[ℂ] HS ι} (hW : IsSelfAdjoint W) (h1 : 1 ≤ W) {s : ℝ} (hs : 1 < s) {m : ℕ}
    (hm : 1 ≤ m) {d : ℝ} (hd : 0 < d)
    (h4 : ∀ y : Matrix ι ι ℂ, hsNorm (yᴴ * y) ≤ s ^ (4 * m) / Real.sqrt d * fm (W ^ m) y)
    {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (z : Matrix ι ι ℂ) :
    (∑ i, dg U z i ^ (2 * aexp m)) ^ (1 / aexp m) ≤ stepK s * d ^ (-(1 / (4 * m : ℝ))) * fm W z := by
  have hs0 : 0 < s := by linarith
  have hsym : (W : HS ι →ₗ[ℂ] HS ι).IsSymmetric := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hW
  have hge : ∀ v : HS ι, ‖v‖ ^ 2 ≤ (⟪v, W v⟫_ℂ).re := fun v => by
    obtain ⟨X, rfl⟩ := ten.surjective v
    have := fm_mono h1 X
    rwa [fm_one, ← norm_ten_sq] at this
  obtain ⟨R, v, hz, hv1, hv2⟩ := exists_levels hsym hge (one_lt_pow₀ hs (by norm_num : (4 : ℕ) ≠ 0)) m (ten z)
  let y : ℕ → Matrix ι ι ℂ := fun r => ten.symm (v r)
  have hy : ∀ r, ten (y r) = v r := fun r => ten.apply_symm_apply _
  have hzy : z = ∑ r ∈ Finset.range R, y r := ten.injective (by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl fun r _ => (hy r).symm)
  have hyN : ∀ r, ‖v r‖ ^ 2 = hsN (y r) := fun r => by rw [← hy, norm_ten_sq]
  set θ : ℝ := 1 / (4 * m : ℝ) with hθ
  obtain ⟨t1, t2⟩ := interp_theta hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have ha1 := one_lt_aexp hm
  -- the bound for one level
  have hlev : ∀ r, (∑ i, dg U (y r) i ^ (2 * aexp m)) ^ (1 / (2 * aexp m)) ≤
      s ^ 2 * d ^ (-(θ / 2)) * (s ^ r * hsNorm (y r)) := by
    intro r
    have h5 : hsNorm ((y r)ᴴ * y r) ≤ s ^ (4 * m) / Real.sqrt d * ((s ^ 4) ^ (r + 1)) ^ m * hsN (y r) := by
      refine (h4 (y r)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hv1 r
      rw [hyN, ← hy] at this
      exact this
    refine (level_le hU (y r) hm (by positivity) h5).trans (le_of_eq ?_)
    rw [← mul_assoc]
    congr 1
    have e1 : s ^ (4 * m) / Real.sqrt d * ((s ^ 4) ^ (r + 1)) ^ m =
        (s ^ ((2 : ℝ) + r)) ^ (4 * m : ℝ) * d ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le, div_mul_eq_mul_div, div_eq_mul_inv]
      congr 1
      rw [← pow_mul, ← pow_mul, ← pow_add, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul hd.le]
    have e2 : (4 * m : ℝ) * (1 / (4 * m : ℝ)) = 1 := by field_simp
    have e3 : -(1 / 2 : ℝ) * (1 / (4 * m : ℝ)) = -(θ / 2) := by rw [hθ]; ring
    rw [e2, e3, Real.rpow_one, Real.rpow_add hs0, Real.rpow_natCast]
    norm_cast
    ring
  -- the sum over the levels
  have hdg : ∀ i, dg U z i ≤ ∑ r ∈ Finset.range R, dg U (y r) i := fun i => by
    unfold dg
    rw [hzy, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    exact norm_sum_le _ _
  have hsum : (∑ i, dg U z i ^ (2 * aexp m)) ^ (1 / (2 * aexp m)) ≤
      s ^ 2 * d ^ (-(θ / 2)) * ∑ r ∈ Finset.range R, s ^ r * hsNorm (y r) := by
    refine le_trans (Real.rpow_le_rpow ?_ (Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (dg_nonneg U z i) (hdg i) (by linarith)) (by positivity)) ?_
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (dg_nonneg U z i) _
    · refine (minkowski_sum (by linarith) (Finset.range R) (fun r i => dg U (y r) i)
        fun r i => dg_nonneg U (y r) i).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => hlev r
  -- Cauchy-Schwarz
  have hs2 : (s ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hcs : (∑ r ∈ Finset.range R, s ^ r * hsNorm (y r)) ^ 2 ≤ (1 - (s ^ 2)⁻¹)⁻¹ * fm W z := by
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R) (fun r => (s⁻¹) ^ r) (fun r => s ^ (2 * r) * hsNorm (y r))
    have e1 : ∀ r : ℕ, (s⁻¹) ^ r * (s ^ (2 * r) * hsNorm (y r)) = s ^ r * hsNorm (y r) := fun r => by
      rw [two_mul, pow_add, inv_pow]
      field_simp
    simp only [e1] at h5
    refine h5.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.2 (by linarith)))
    · have e2 : ∀ r : ℕ, ((s⁻¹) ^ r) ^ 2 = ((s ^ 2)⁻¹) ^ r := fun r => by rw [← pow_mul, mul_comm, pow_mul, inv_pow]
      simp only [e2]
      have h6 := (summable_geometric_of_lt_one (by positivity) hs2).sum_le_tsum (Finset.range R)
        (fun r _ => by positivity)
      rwa [tsum_geometric_of_lt_one (by positivity) hs2] at h6
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)) hv2
      rw [hyN, mul_pow, hsNorm_sq, ← pow_mul, ← pow_mul]
      congr 2
      ring
  have hL0 : 0 ≤ ∑ i, dg U z i ^ (2 * aexp m) := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (dg_nonneg U z i) _
  have e4 : (∑ i, dg U z i ^ (2 * aexp m)) ^ (1 / aexp m) =
      ((∑ i, dg U z i ^ (2 * aexp m)) ^ (1 / (2 * aexp m))) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL0]
    congr 1
    have : aexp m ≠ 0 := by linarith
    push_cast
    field_simp
  rw [e4]
  refine (pow_le_pow_left₀ (Real.rpow_nonneg hL0 _) hsum 2).trans ?_
  rw [mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans (le_of_eq ?_)
  have e5 : (d ^ (-(θ / 2))) ^ 2 = d ^ (-θ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd.le]
    congr 1
    push_cast
    ring
  rw [e5, stepK, ← pow_mul]
  ring

end Interp

/-! ## Iteration -/

section Iterate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A = U diag(μ) U†` with a unitary `U` and `μ ≥ 0`. -/
structure DiagBy (A U : Matrix ι ι ℂ) (μ : ι → ℝ) : Prop where
  left : U * Uᴴ = 1
  right : Uᴴ * U = 1
  eq : A = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ
  nonneg : ∀ i, 0 ≤ μ i

theorem exists_diagBy {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∃ U μ, DiagBy A U μ := by
  refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, ?_, ?_, ?_, hA.eigenvalues_nonneg⟩
  · exact Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hA.1.eigenvectorUnitary.2
  · exact Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hA.1.eigenvectorUnitary.2
  · have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

theorem DiagBy.conj {A U : Matrix ι ι ℂ} {μ : ι → ℝ} (h : DiagBy A U μ) :
    Uᴴ * A * U = diagonal fun i => (μ i : ℂ) := by
  rw [h.eq]
  calc Uᴴ * (U * diagonal (fun i => (μ i : ℂ)) * Uᴴ) * U = (Uᴴ * U) * diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h.right, Matrix.one_mul, Matrix.mul_one]

theorem DiagBy.dg_eq {A U : Matrix ι ι ℂ} {μ : ι → ℝ} (h : DiagBy A U μ) (i : ι) : dg U A i = μ i := by
  rw [dg, h.conj, diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg i)]

theorem DiagBy.hsN_eq {A U : Matrix ι ι ℂ} {μ : ι → ℝ} (h : DiagBy A U μ) : hsN A = ∑ i, μ i ^ 2 := by
  rw [← hsN_conj h.left, h.conj, hsN_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ hj, norm_zero]; norm_num)
    (fun h => absurd (Finset.mem_univ _) h), diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Jensen's inequality** for a positive unital map. -/
theorem jensen_map {S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hS : ∀ X, X.PosSemidef → (S X).PosSemidef) (h1 : S 1 = 1)
    {x U V : Matrix ι ι ℂ} {μ ν : ι → ℝ} (hx : DiagBy x V μ) (hU : DiagBy (S x) U ν) {t : ℝ} (ht : 1 ≤ t) (i : ι) :
    ν i ^ t ≤ dg U (S (V * diagonal (fun j => ((μ j ^ t : ℝ) : ℂ)) * Vᴴ)) i := by
  let P : ι → Matrix ι ι ℂ := fun j => V * single j j 1 * Vᴴ
  have hP : ∀ f : ι → ℝ, V * diagonal (fun j => (f j : ℂ)) * Vᴴ = ∑ j, (f j : ℂ) • P j := by
    intro f
    have h2 : diagonal (fun j => (f j : ℂ)) = ∑ j, (f j : ℂ) • single j j (1 : ℂ) := by
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        rw [diagonal_apply_eq, Finset.sum_eq_single a]
        · simp
        · intro j _ hj
          simp [hj]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [diagonal_apply_ne _ hab]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        rw [Matrix.smul_apply, Matrix.single_apply, ite_eq_right, smul_zero]
        rintro ⟨rfl, rfl⟩
        exact hab rfl
    rw [h2, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hPp : ∀ j, (P j).PosSemidef := fun j => by
    have h2 : (single j j (1 : ℂ)).PosSemidef := by
      have : single j j (1 : ℂ) = diagonal fun l => if l = j then (1 : ℂ) else 0 := by
        ext a b
        by_cases hab : a = b
        · subst hab
          rw [diagonal_apply_eq, Matrix.single_apply]
          by_cases ha : j = a <;> simp [ha, eq_comm]
        · rw [diagonal_apply_ne _ hab, Matrix.single_apply, ite_eq_right]
          rintro ⟨rfl, rfl⟩
          exact hab rfl
      rw [this]
      refine Matrix.PosSemidef.diagonal fun l => ?_
      by_cases hl : l = j <;> simp [hl]
    exact h2.mul_mul_conjTranspose_same V
  have hw : ∀ j, 0 ≤ (Uᴴ * S (P j) * U) i i := fun j => ((hS _ (hPp j)).conjTranspose_mul_mul_same U).diag_nonneg
  let w : ι → ℝ := fun j => ((Uᴴ * S (P j) * U) i i).re
  have hw0 : ∀ j, 0 ≤ w j := fun j => (Complex.nonneg_iff.1 (hw j)).1
  have hwc : ∀ j, (Uᴴ * S (P j) * U) i i = (w j : ℂ) := fun j =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.1 (hw j)).2.symm)
  have hf : ∀ f : ι → ℝ, (Uᴴ * S (V * diagonal (fun j => (f j : ℂ)) * Vᴴ) * U) i i = ((∑ j, w j * f j : ℝ) : ℂ) := by
    intro f
    rw [hP, map_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hwc, smul_eq_mul, Complex.ofReal_mul, mul_comm]
  have hsum : ∑ j, w j = 1 := by
    have h2 := hf fun _ => 1
    have h3 : V * diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) * Vᴴ = 1 := by
      rw [Complex.ofReal_one, diagonal_one, Matrix.mul_one, hx.left]
    rw [h3, h1, Matrix.mul_one, hU.right, Matrix.one_apply_eq] at h2
    simp only [mul_one] at h2
    exact_mod_cast h2.symm
  have hν : ν i = ∑ j, w j * μ j := by
    have h2 := hf μ
    rw [← hx.eq, hU.conj, diagonal_apply_eq] at h2
    exact_mod_cast h2
  rw [hν, dg, hf fun j => μ j ^ t, Complex.norm_real]
  exact (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w μ (fun j _ => hw0 j) hsum (fun j _ => hx.nonneg j)
    ht).trans (le_abs_self _)

variable [Nonempty ι]

/-- The hypotheses for the smoothing estimate. -/
structure SmoothHyp (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (W : HS ι →L[ℂ] HS ι) (s : ℝ) (m : ℕ) : Prop where
  pos : ∀ X, X.PosSemidef → (S X).PosSemidef
  unital : S 1 = 1
  selfAdj : IsSelfAdjoint W
  one_le : 1 ≤ W
  one_lt : 1 < s
  one_le_m : 1 ≤ m
  conj : star (Op S) * W * Op S ≤ 1
  four : ∀ y : Matrix ι ι ℂ,
    hsNorm (yᴴ * y) ≤ s ^ (4 * m) / Real.sqrt (Fintype.card ι) * fm (W ^ m) y

variable {S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {W : HS ι →L[ℂ] HS ι} {s : ℝ} {m : ℕ}

theorem smooth_step (h : SmoothHyp S W s m) {x U V : Matrix ι ι ℂ} {μ ν : ι → ℝ} (hx : DiagBy x V μ)
    (hU : DiagBy (S x) U ν) {t : ℝ} (ht : 1 ≤ t) :
    (∑ i, ν i ^ (2 * aexp m * t)) ^ (1 / aexp m) ≤
      stepK s * (Fintype.card ι : ℝ) ^ (-(1 / (4 * m : ℝ))) * ∑ j, μ j ^ (2 * t) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ha := one_lt_aexp h.one_le_m
  set x' := V * diagonal (fun j => ((μ j ^ t : ℝ) : ℂ)) * Vᴴ with hx'
  have hd' : DiagBy x' V fun j => μ j ^ t := ⟨hx.left, hx.right, rfl, fun j => Real.rpow_nonneg (hx.nonneg j) _⟩
  have h1 := interp_step h.selfAdj h.one_le h.one_lt h.one_le_m hd h.four hU.left (S x')
  have h2 : fm W (S x') ≤ hsN x' := by
    have := fm_mono h.conj x'
    rwa [fm_conj (Op S) W S rfl, fm_one] at this
  have h3 : hsN x' = ∑ j, μ j ^ (2 * t) := by
    rw [hd'.hsN_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hx.nonneg j)]
    congr 1
    push_cast
    ring
  have hK : 0 ≤ stepK s := zero_le_one.trans (one_le_stepK h.one_lt)
  rw [← h3]
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hU.nonneg i) _)
    (Finset.sum_le_sum fun i _ => ?_) (by positivity)) (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [mul_comm (2 * aexp m) t, Real.rpow_mul (hU.nonneg i)]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (hU.nonneg i) _) (jensen_map h.pos h.unital hx hU ht i) (by linarith)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem posSemidef_iterate (h : ∀ X, X.PosSemidef → (S X).PosSemidef) {x : Matrix ι ι ℂ} (hx : x.PosSemidef) (l : ℕ) :
    (S^[l] x).PosSemidef := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

theorem smooth_iterate (h : SmoothHyp S W s m) {x : Matrix ι ι ℂ} (hx : x.PosSemidef) (l : ℕ) :
    ∀ (U : Matrix ι ι ℂ) (ν : ι → ℝ), DiagBy (S^[l] x) U ν →
      (∑ i, ν i ^ (2 * aexp m ^ l)) ^ ((1 / aexp m) ^ l) ≤
        stepK s ^ (∑ j ∈ Finset.range l, (1 / aexp m) ^ j) *
          (Fintype.card ι : ℝ) ^ ((1 / aexp m) ^ l - 1) * hsN x := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ha := one_lt_aexp h.one_le_m
  have hK1 := one_le_stepK h.one_lt
  have hK : 0 < stepK s := by linarith
  induction l with
  | zero =>
    intro U ν hU
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, Real.rpow_zero, sub_self, one_mul, Real.rpow_one]
    rw [Function.iterate_zero_apply] at hU
    rw [hU.hsN_eq]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact Real.rpow_natCast _ 2
  | succ l ih =>
    intro U ν hU
    obtain ⟨V, μ, hV⟩ := exists_diagBy (posSemidef_iterate h.pos hx l)
    rw [Function.iterate_succ_apply'] at hU
    have h1 := smooth_step h hV hU (t := aexp m ^ l) (one_le_pow₀ ha.le)
    have h2 := ih V μ hV
    set ρ : ℝ := 1 / aexp m with hρ
    have hρ0 : 0 < ρ := by positivity
    set Q := ∑ i, μ i ^ (2 * aexp m ^ l) with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hV.nonneg i) _
    set θ : ℝ := 1 / (4 * m : ℝ) with hθ
    have hρθ : ρ = 1 - θ := by rw [hρ, aexp, one_div, inv_inv]
    have e1 : (2 * aexp m ^ (l + 1) : ℝ) = 2 * aexp m * aexp m ^ l := by ring
    rw [e1, pow_succ' ρ l, Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hU.nonneg i) _)]
    refine (Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hU.nonneg i) _) _) h1
      (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) hQ0, Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hd.le]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_range_succ, Real.rpow_add hK]
    have e2 : (Fintype.card ι : ℝ) ^ (ρ * ρ ^ l - 1) =
        (Fintype.card ι : ℝ) ^ (-θ * ρ ^ l) * (Fintype.card ι : ℝ) ^ (ρ ^ l - 1) := by
      rw [← Real.rpow_add hd]
      congr 1
      rw [hρθ]
      ring
    rw [e2]
    ring

/-- **Smoothing.** After `l` steps all eigenvalues are bounded by the 2-norm of the input. -/
theorem smoothing (h : SmoothHyp S W s m) {x : Matrix ι ι ℂ} (hx : x.PosSemidef) (l : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hM2 : stepK s ^ (4 * m) * (Fintype.card ι : ℝ) ^ ((1 - 1 / (4 * m : ℝ)) ^ l - 1) * hsN x ≤ M ^ 2) :
    ((M : ℂ) • (1 : Matrix ι ι ℂ) - S^[l] x).PosSemidef := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ha := one_lt_aexp h.one_le_m
  have hK1 := one_le_stepK h.one_lt
  obtain ⟨t1, t2⟩ := interp_theta h.one_le_m
  obtain ⟨U, ν, hU⟩ := exists_diagBy (posSemidef_iterate h.pos hx l)
  have h1 := smooth_iterate h hx l U ν hU
  have hρ : 1 / aexp m = 1 - 1 / (4 * m : ℝ) := by rw [aexp, one_div, inv_inv]
  have hρ0 : 0 < 1 / aexp m := by positivity
  have hρ1 : 1 / aexp m < 1 := by rw [hρ]; linarith
  have hG : ∑ j ∈ Finset.range l, (1 / aexp m) ^ j ≤ (4 * m : ℕ) := by
    have h2 := (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum (Finset.range l) (fun r _ => by positivity)
    have h3 : (1 / (4 * m : ℝ))⁻¹ = 4 * m := by rw [one_div, inv_inv]
    rw [tsum_geometric_of_lt_one hρ0.le hρ1, hρ, sub_sub_cancel, h3] at h2
    rw [hρ]
    push_cast
    exact h2
  have hν : ∀ i, ν i ≤ M := by
    intro i
    refine abs_le_of_sq_le_sq' ?_ hM |>.2
    refine le_trans ?_ hM2
    have h3 : ν i ^ 2 = (ν i ^ (2 * aexp m ^ l)) ^ ((1 / aexp m) ^ l) := by
      rw [← Real.rpow_mul (hU.nonneg i), mul_assoc, ← mul_pow, mul_one_div_cancel (by linarith), one_pow, mul_one]
      exact (Real.rpow_natCast _ 2).symm
    rw [h3]
    refine (Real.rpow_le_rpow (Real.rpow_nonneg (hU.nonneg i) _) (Finset.single_le_sum
      (f := fun i => ν i ^ (2 * aexp m ^ l)) (fun j _ => Real.rpow_nonneg (hU.nonneg j) _) (Finset.mem_univ i))
      (by positivity)).trans (h1.trans ?_)
    rw [hρ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hsN_nonneg x)
    rw [← Real.rpow_natCast (stepK s)]
    rw [hρ] at hG
    exact Real.rpow_le_rpow_of_exponent_le hK1 hG
  have h4 : (M : ℂ) • (1 : Matrix ι ι ℂ) - S^[l] x = U * diagonal (fun i => ((M - ν i : ℝ) : ℂ)) * Uᴴ := by
    have h5 : diagonal (fun i => ((M - ν i : ℝ) : ℂ)) = (M : ℂ) • (1 : Matrix ι ι ℂ) - diagonal fun i => (ν i : ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [h5, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU.left, ← hU.eq]
  rw [h4]
  refine (Matrix.PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
  exact Complex.zero_le_real.2 (sub_nonneg.2 (hν i))

end Iterate

end IntervalProj

end StrongKDesign

end
