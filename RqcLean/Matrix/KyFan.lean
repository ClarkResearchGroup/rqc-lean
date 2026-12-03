import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ky Fan's eigenvalue inequality and the Fiedler determinant bound

Eigenvalues are sorted decreasingly (`Matrix.IsHermitian.eigenvalues₀`, `LinearMap.IsSymmetric.eigenvalues`).
Partial sums over the top `k` eigenvalues are written `∑ i : Fin n with i.val < k, λ i`.

* `Rqc.sum_mul_nonpos_of_partial_sums_nonneg`: Abel summation, `∑ cᵢ dᵢ ≤ 0` for nondecreasing `c` when the
  partial sums of `d` are nonnegative and the total vanishes.
* `Rqc.sum_log_le_sum_log_of_partial_sums`: if `x` is positive and antitone, `y` is positive, the partial sums of `x`
  are bounded by those of `y` and the totals agree, then `∑ log yᵢ ≤ ∑ log xᵢ`.
* `Rqc.sum_mul_le_sum_filter_lt_of_antitone`: for antitone `λ` and weights `0 ≤ w ≤ 1` with `∑ w = k`,
  `∑ λᵢ wᵢ ≤ ∑_{i<k} λᵢ`.
* `Rqc.re_inner_map_self_eq_sum_eigenvalues`: the frame identity `re ⟪v, T v⟫ = ∑ λᵢ ‖⟪uᵢ, v⟫‖²`.
* `Rqc.sum_re_inner_map_self_le`: Ky Fan's maximum principle (one direction): for an orthonormal family `v` and a
  finset `s`, `∑_{j ∈ s} re ⟪vⱼ, T vⱼ⟫ ≤ ∑_{i < #s} λ↓ᵢ(T)`; `Rqc.sum_re_inner_map_self_eigenvectorBasis` is the
  equality for any orthonormal basis indexed by `Fin n`.
* `Rqc.sum_eigenvalues₀_add_le` (Ky Fan): `∑_{i<k} λ↓ᵢ(A+B) ≤ ∑_{i<k} λ↓ᵢ(A) + ∑_{i<k} λ↓ᵢ(B)` for Hermitian
  `A, B`, and `Rqc.sum_eigenvalues₀_add` (equality of the totals).
* `Rqc.eigenvalues₀_pos`: the sorted eigenvalues of a positive definite matrix are positive.
* `Rqc.prod_eigenvalues₀_add_le_det` (Fiedler): `∏ᵢ (λ↓ᵢ(A) + λ↓ᵢ(B)) ≤ det (A + B)` for positive definite `A, B`.
-/

open Finset

open scoped ComplexOrder

namespace Rqc

/-! ### Scalar lemmas -/

/-- A sum over the first `k` elements of `Fin n` as a sum over `range k`. -/
theorem sum_fin_filter_lt_eq_sum_range {n : ℕ} (f : Fin n → ℝ) (g : ℕ → ℝ) (hfg : ∀ i : Fin n, f i = g i)
    {k : ℕ} (hk : k ≤ n) : ∑ i : Fin n with i.val < k, f i = ∑ i ∈ range k, g i := by
  refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    have hj' : j < k := by simpa using hj
    exact ⟨⟨j, by omega⟩, by simpa using hj', rfl⟩
  · intro i _
    exact hfg i

/-- Abel summation: if `c` is nondecreasing on `range N`, the partial sums of `d` are nonnegative and the total
vanishes, then `∑ cᵢ dᵢ ≤ 0`. -/
theorem sum_mul_nonpos_of_partial_sums_nonneg (N : ℕ) (c d : ℕ → ℝ)
    (hc : ∀ i, i + 1 < N → c i ≤ c (i + 1)) (hD : ∀ k ≤ N, 0 ≤ ∑ i ∈ range k, d i)
    (hN : ∑ i ∈ range N, d i = 0) : ∑ i ∈ range N, c i * d i ≤ 0 := by
  have key : ∀ m, 1 ≤ m → m ≤ N → ∑ i ∈ range m, c i * d i ≤ c (m - 1) * ∑ i ∈ range m, d i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; simp
    | succ m hm ih =>
      intro hmN
      have h1 := ih (by omega)
      have h2 : c (m - 1) ≤ c m := by
        have := hc (m - 1) (by omega)
        rwa [Nat.sub_add_cancel hm] at this
      have h3 := hD m (by omega)
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      rw [sum_range_succ, sum_range_succ, Nat.add_sub_cancel, mul_add]
      linarith
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp
  · have := key N h le_rfl
    rwa [hN, mul_zero] at this

/-- Majorization implies the log-sum inequality: if `x` is positive and antitone, `y` is positive, every partial sum
of `x` is at most the corresponding partial sum of `y`, and the totals agree, then `∑ log yᵢ ≤ ∑ log xᵢ`. -/
theorem sum_log_le_sum_log_of_partial_sums {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxa : Antitone x)
    (hpart : ∀ k, ∑ i : Fin n with i.val < k, x i ≤ ∑ i : Fin n with i.val < k, y i)
    (htot : ∑ i, x i = ∑ i, y i) : ∑ i, Real.log (y i) ≤ ∑ i, Real.log (x i) := by
  set g : (Fin n → ℝ) → ℕ → ℝ := fun f i => if h : i < n then f ⟨i, h⟩ else 0 with hg
  have hgf : ∀ (f : Fin n → ℝ) (i : Fin n), f i = g f i := fun f i => by simp [hg, i.isLt]
  have hfull : ∀ f : Fin n → ℝ, ∑ i, f i = ∑ i : Fin n with i.val < n, f i := fun f => by
    rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]
  have hterm : ∀ i, Real.log (y i) - Real.log (x i) ≤ (1 / x i) * (y i - x i) := by
    intro i
    have hxi := (hx i).ne'
    rw [← Real.log_div (hy i).ne' hxi]
    calc Real.log (y i / x i) ≤ y i / x i - 1 := Real.log_le_sub_one_of_pos (div_pos (hy i) (hx i))
      _ = (1 / x i) * (y i - x i) := by field_simp
  have habel : ∑ i, (1 / x i) * (y i - x i) ≤ 0 := by
    rw [hfull, sum_fin_filter_lt_eq_sum_range _
      (fun j => g (fun i => 1 / x i) j * g (fun i => y i - x i) j)
      (fun i => by rw [← hgf (fun i => 1 / x i), ← hgf (fun i => y i - x i)]) le_rfl]
    apply sum_mul_nonpos_of_partial_sums_nonneg
    · intro i hi
      have h1 : i < n := by omega
      simp only [hg, h1, hi, ↓reduceDIte]
      apply one_div_le_one_div_of_le (hx _)
      exact hxa (Fin.mk_le_mk.mpr (Nat.le_succ i))
    · intro k hk
      rw [← sum_fin_filter_lt_eq_sum_range (fun i => y i - x i) _ (hgf _) hk, sum_sub_distrib]
      linarith [hpart k]
    · rw [← sum_fin_filter_lt_eq_sum_range (fun i => y i - x i) _ (hgf _) le_rfl, ← hfull, sum_sub_distrib,
        htot, sub_self]
  have := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => hterm i)
  rw [sum_sub_distrib] at this
  linarith

/-- For antitone `l` and weights `0 ≤ w ≤ 1` with `∑ w = k`, `∑ lᵢ wᵢ ≤ ∑_{i<k} lᵢ`. -/
theorem sum_mul_le_sum_filter_lt_of_antitone {n : ℕ} (l w : Fin n → ℝ) (hl : Antitone l)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) {k : ℕ} (hk : k ≤ n) (hsum : ∑ i, w i = k) :
    ∑ i, l i * w i ≤ ∑ i : Fin n with i.val < k, l i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hw : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw0 j)).mp (by simpa using hsum) i (mem_univ _)
    simp [hw]
  · set c := l ⟨k - 1, by omega⟩ with hc
    set ind : Fin n → ℝ := fun i => if (i : ℕ) < k then 1 else 0 with hind
    have hterm : ∀ i : Fin n, 0 ≤ (l i - c) * (ind i - w i) := by
      intro i
      by_cases h : (i : ℕ) < k
      · have hle : i ≤ (⟨k - 1, by omega⟩ : Fin n) := Fin.mk_le_mk.mpr (by omega)
        have h1 : ind i = 1 := by simp [hind, h]
        rw [h1]
        exact mul_nonneg (sub_nonneg.mpr (hl hle)) (by linarith [hw1 i])
      · have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (by omega)
        have h1 : ind i = 0 := by simp [hind, h]
        rw [h1]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hl hle)) (by linarith [hw0 i])
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin n))) => hterm i)
    have hexp : ∀ i, (l i - c) * (ind i - w i) = l i * ind i - l i * w i - (c * ind i - c * w i) :=
      fun i => by ring
    simp_rw [hexp, sum_sub_distrib, ← Finset.mul_sum] at hs
    have e1 : ∑ i, l i * ind i = ∑ i : Fin n with i.val < k, l i := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by simp [hind, mul_ite]
    have e2 : ∑ i, ind i = k := by
      have : ∑ i, ind i = ∑ i : Fin n with i.val < k, (1 : ℝ) := by
        rw [sum_filter]
      rw [this, sum_const, Fin.card_filter_val_lt, nsmul_eq_mul, mul_one, min_eq_right hk]
    rw [e1, e2, hsum] at hs
    linarith

/-! ### Ky Fan for symmetric operators -/

section Operator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {T : E →ₗ[𝕜] E} {n : ℕ}

open scoped InnerProductSpace

/-- The frame identity: `re ⟪v, T v⟫ = ∑ λᵢ ‖⟪uᵢ, v⟫‖²` for the sorted eigenbasis `u` of a symmetric `T`. -/
theorem re_inner_map_self_eq_sum_eigenvalues (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (v : E) :
    RCLike.re ⟪v, T v⟫_𝕜 = ∑ i, hT.eigenvalues hn i * ‖⟪hT.eigenvectorBasis hn i, v⟫_𝕜‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner v (T v), map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← hT (hT.eigenvectorBasis hn i) v, hT.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal]
  have : ⟪v, hT.eigenvectorBasis hn i⟫_𝕜 * ((hT.eigenvalues hn i : 𝕜) * ⟪hT.eigenvectorBasis hn i, v⟫_𝕜) =
      (hT.eigenvalues hn i : 𝕜) * ((starRingEnd 𝕜) ⟪hT.eigenvectorBasis hn i, v⟫_𝕜 *
        ⟪hT.eigenvectorBasis hn i, v⟫_𝕜) := by
    rw [inner_conj_symm]
    ring
  rw [this, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Ky Fan's maximum principle (the inequality direction): for an orthonormal family `v` and a finset `s`,
`∑_{j ∈ s} re ⟪vⱼ, T vⱼ⟫ ≤ ∑_{i < #s} λ↓ᵢ(T)`. -/
theorem sum_re_inner_map_self_le (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) {κ : Type*} {v : κ → E}
    (hv : Orthonormal 𝕜 v) (s : Finset κ) :
    ∑ j ∈ s, RCLike.re ⟪v j, T (v j)⟫_𝕜 ≤ ∑ i : Fin n with i.val < s.card, hT.eigenvalues hn i := by
  set u := hT.eigenvectorBasis hn
  simp_rw [re_inner_map_self_eq_sum_eigenvalues hT hn]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hw0 : ∀ i, 0 ≤ ∑ j ∈ s, ‖⟪u i, v j⟫_𝕜‖ ^ 2 := fun i => sum_nonneg fun _ _ => by positivity
  have hw1 : ∀ i, ∑ j ∈ s, ‖⟪u i, v j⟫_𝕜‖ ^ 2 ≤ 1 := by
    intro i
    calc ∑ j ∈ s, ‖⟪u i, v j⟫_𝕜‖ ^ 2 = ∑ j ∈ s, ‖⟪v j, u i⟫_𝕜‖ ^ 2 := by
          refine sum_congr rfl fun j _ => ?_
          rw [norm_inner_symm]
      _ ≤ ‖u i‖ ^ 2 := Orthonormal.sum_inner_products_le (u i) hv
      _ = 1 := by simp [u.orthonormal.1 i]
  have hsum : ∑ i, ∑ j ∈ s, ‖⟪u i, v j⟫_𝕜‖ ^ 2 = (s.card : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [u.sum_sq_norm_inner_right, hv.1]
    simp
  have hk : s.card ≤ n := by
    have : ∑ i, ∑ j ∈ s, ‖⟪u i, v j⟫_𝕜‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => hw1 i
    rw [hsum] at this
    simp at this
    exact_mod_cast this
  exact sum_mul_le_sum_filter_lt_of_antitone _ _ (hT.eigenvalues_antitone hn) hw0 hw1 hk hsum

/-- For an orthonormal basis `b` indexed by `Fin n`, `∑ⱼ re ⟪bⱼ, T bⱼ⟫ = ∑ᵢ λᵢ(T)`. -/
theorem sum_re_inner_map_self_eigenvectorBasis (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    (b : OrthonormalBasis (Fin n) 𝕜 E) :
    ∑ j, RCLike.re ⟪b j, T (b j)⟫_𝕜 = ∑ i, hT.eigenvalues hn i := by
  simp_rw [re_inner_map_self_eq_sum_eigenvalues hT hn]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, b.sum_sq_norm_inner_left, (hT.eigenvectorBasis hn).orthonormal.1]
  simp

end Operator

/-! ### Ky Fan and Fiedler for matrices -/

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped InnerProductSpace

/-- The sorted eigenvalues of a Hermitian matrix are those of its Euclidean linear map. -/
theorem eigenvalues₀_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    hA.eigenvalues₀ =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace := rfl

/-- The eigenvalue sums `∑_{i ∈ s} λ↓ᵢ(A+B)` split as sums of `re ⟪uᵢ, A uᵢ⟫` and `re ⟪uᵢ, B uᵢ⟫` over the sorted
eigenbasis `u` of `A + B`. -/
theorem sum_eigenvalues₀_add_eq_sum_inner {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : Finset (Fin (Fintype.card ι))) :
    ∑ i ∈ s, (hA.add hB).eigenvalues₀ i =
      ∑ i ∈ s, RCLike.re ⟪(Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)).eigenvectorBasis
          finrank_euclideanSpace i, Matrix.toEuclideanLin A
            ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)).eigenvectorBasis finrank_euclideanSpace i)⟫_𝕜 +
      ∑ i ∈ s, RCLike.re ⟪(Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)).eigenvectorBasis
          finrank_euclideanSpace i, Matrix.toEuclideanLin B
            ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)).eigenvectorBasis finrank_euclideanSpace i)⟫_𝕜 := by
  set hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)
  set u := hS.eigenvectorBasis finrank_euclideanSpace
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_add, ← inner_add_right, ← LinearMap.add_apply, ← map_add, eigenvalues₀_eq]
  rw [hS.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]
  simp

/-- **Ky Fan's inequality**: for Hermitian `A, B` and every `k`, the sum of the `k` largest eigenvalues of `A + B` is
at most the sum of the `k` largest eigenvalues of `A` plus that of `B`. -/
theorem sum_eigenvalues₀_add_le {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    ∑ i : Fin (Fintype.card ι) with i.val < k, (hA.add hB).eigenvalues₀ i ≤
      ∑ i : Fin (Fintype.card ι) with i.val < k, hA.eigenvalues₀ i +
        ∑ i : Fin (Fintype.card ι) with i.val < k, hB.eigenvalues₀ i := by
  set hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)
  set u := hS.eigenvectorBasis finrank_euclideanSpace
  set s : Finset (Fin (Fintype.card ι)) := {i | (i : ℕ) < k}
  have hcard : ∀ (f : Fin (Fintype.card ι) → ℝ),
      ∑ i : Fin (Fintype.card ι) with i.val < s.card, f i = ∑ i ∈ s, f i := by
    intro f
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [s, mem_filter, mem_univ, true_and, Fin.card_filter_val_lt]
    have := i.isLt
    omega
  rw [sum_eigenvalues₀_add_eq_sum_inner hA hB s]
  have hAle := sum_re_inner_map_self_le (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace
    u.orthonormal s
  have hBle := sum_re_inner_map_self_le (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace
    u.orthonormal s
  rw [hcard] at hAle hBle
  exact add_le_add hAle hBle

/-- The sums of all eigenvalues agree: `∑ᵢ λ↓ᵢ(A+B) = ∑ᵢ λ↓ᵢ(A) + ∑ᵢ λ↓ᵢ(B)`. -/
theorem sum_eigenvalues₀_add {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i, (hA.add hB).eigenvalues₀ i = ∑ i, hA.eigenvalues₀ i + ∑ i, hB.eigenvalues₀ i := by
  rw [sum_eigenvalues₀_add_eq_sum_inner hA hB univ,
    sum_re_inner_map_self_eigenvectorBasis (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace,
    sum_re_inner_map_self_eigenvectorBasis (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace]
  rfl

/-- The sorted eigenvalues of a positive definite matrix are positive. -/
theorem eigenvalues₀_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) (j : Fin (Fintype.card ι)) :
    0 < hA.isHermitian.eigenvalues₀ j := by
  have := hA.eigenvalues_pos ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
  simpa [Matrix.IsHermitian.eigenvalues] using this

/-- `det A = ∏ᵢ λ↓ᵢ(A)` for a Hermitian matrix, in terms of the sorted eigenvalues. -/
theorem det_eq_prod_eigenvalues₀ {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.det = ∏ i, (hA.eigenvalues₀ i : 𝕜) := by
  rw [hA.det_eq_prod_eigenvalues]
  exact Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun i => (hA.eigenvalues₀ i : 𝕜))

/-- **Fiedler's determinant bound**: for positive definite `A, B` with decreasingly sorted eigenvalues `a↓, b↓`,
`∏ᵢ (a↓ᵢ + b↓ᵢ) ≤ det (A + B)`. -/
theorem prod_eigenvalues₀_add_le_det {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    ∏ i, (hA.isHermitian.eigenvalues₀ i + hB.isHermitian.eigenvalues₀ i) ≤ (A + B).det.re := by
  have hAB := hA.isHermitian.add hB.isHermitian
  have hx : ∀ i, 0 < hAB.eigenvalues₀ i := eigenvalues₀_pos (hA.add hB)
  have hy : ∀ i, 0 < hA.isHermitian.eigenvalues₀ i + hB.isHermitian.eigenvalues₀ i :=
    fun i => add_pos (eigenvalues₀_pos hA i) (eigenvalues₀_pos hB i)
  have hdet : (A + B).det.re = ∏ i, hAB.eigenvalues₀ i := by
    rw [det_eq_prod_eigenvalues₀ hAB, ← RCLike.ofReal_prod]
    exact Complex.ofReal_re _
  rw [hdet, ← Real.log_le_log_iff (prod_pos fun i _ => hy i) (prod_pos fun i _ => hx i),
    Real.log_prod (fun i _ => (hy i).ne'), Real.log_prod (fun i _ => (hx i).ne')]
  refine sum_log_le_sum_log_of_partial_sums _ _ hx hy hAB.eigenvalues₀_antitone ?_ ?_
  · intro k
    rw [sum_add_distrib]
    exact sum_eigenvalues₀_add_le hA.isHermitian hB.isHermitian k
  · rw [sum_add_distrib]
    exact sum_eigenvalues₀_add hA.isHermitian hB.isHermitian

end Matrix

end Rqc
