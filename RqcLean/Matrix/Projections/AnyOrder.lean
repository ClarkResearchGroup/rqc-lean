import RqcLean.Matrix.Projections.AlmostOrthogonal

/-!
# Products of projections in any order

Let `P i` be finitely many symmetric projections on a finite-dimensional complex inner product space, and let `F` be the
projection onto their common fixed vectors. Take a product `T` of the `P i` in any order and with any repetitions, in
which every `P i` occurs. This file bounds the norm of `T - F` by a number that does not depend on the order.

The main case is a path: `P₀, …, P_{N−1}` such that non-neighbours commute and neighbours satisfy
`‖P_{i+1} P_i − G‖ ≤ η` for a projection `G` onto common fixed vectors. Then `‖T − F‖ ≤ 2 η cos (π / (N + 1))`.
The product of the even projections and the odd projections (`Rqc.hsRe_even_odd_sub_le`) is one of these products.

## Proof

Let `d_i(x) = ‖x − P_i x‖`.

1. *One projection.* `d_i(P_i x) = 0`, and `d_j(P_i x) ≤ d_j(x) + w_ij d_i(x)` for `j ≠ i`. On a path `w_ij = η` for
   neighbours (`symProj_norm_sub_apply_le`) and `w_ij = 0` for all other pairs.
2. *All projections once.* Let `s_i > 0` with `Σ_j w_ij s_j ≤ ρ s_i` and `ρ ≤ 1`. Apply the projections one after the
   other, and follow the sum of `c_i s_i d_i`, where `c_i = ρ` before the first use of `P_i` and `c_i = 1` after it. The
   use of `P_i` removes at least `ρ s_i d_i` and adds at most `Σ_j w_ij s_j d_i ≤ ρ s_i d_i`. So the sum does not grow,
   and `Σ s_i d_i(T x) ≤ ρ Σ s_i d_i(x)` (`defectSum_seqComp_le`). On a path `s_i = sin (π (i + 1) / (N + 1))` and
   `ρ = 2 η cos (π / (N + 1))` (`sum_pathWeight_mul_sin`).
3. *The norm.* The product in the reversed order is the adjoint of `T`. So `Σ s_i d_i(T†T x) ≤ ρ² Σ s_i d_i(x)`. At an
   eigenvector of `T†T` with the eigenvalue `μ` this gives `μ ≤ ρ²`, unless the vector is fixed by every `P_i`. Hence
   `‖T x‖ ≤ ρ ‖x‖` if `F x = 0`.

## Main results

* `seqComp P l`: the composition of the `P i` over a list `l`, the first entry first.
* `defectSum_seqComp_le`: step 2. **`norm_seqComp_sub_le`**: `‖T x − F x‖ ≤ ρ ‖x‖` from any weights `w`, `s`.
* **`norm_path_seqComp_sub_le`**: the bound `2 η cos (π / (N + 1))` on a path.
* **`hsRe_path_seqComp_sub_le`**: the same for Hilbert–Schmidt projections on matrices.
-/

noncomputable section

namespace Rqc

/-! ## Compositions over a list -/

section SeqComp

variable {κ V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The composition of the maps `P i` over a list, the first entry of the list first. -/
def seqComp (P : κ → V →ₗ[ℂ] V) : List κ → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | i :: l => seqComp P l ∘ₗ P i

@[simp] theorem seqComp_nil (P : κ → V →ₗ[ℂ] V) (x : V) : seqComp P [] x = x := rfl

@[simp] theorem seqComp_cons (P : κ → V →ₗ[ℂ] V) (i : κ) (l : List κ) (x : V) :
    seqComp P (i :: l) x = seqComp P l (P i x) := rfl

theorem seqComp_append (P : κ → V →ₗ[ℂ] V) (l l' : List κ) (x : V) :
    seqComp P (l ++ l') x = seqComp P l' (seqComp P l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih _

theorem seqComp_of_fixed {P : κ → V →ₗ[ℂ] V} {x : V} (h : ∀ i, P i x = x) (l : List κ) : seqComp P l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [seqComp_cons, h, ih]

end SeqComp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The adjoint of a composition of symmetric projections is the composition in the reversed order. -/
theorem inner_seqComp_left {κ : Type*} {P : κ → V →ₗ[ℂ] V} (hP : ∀ i, (P i).IsSymmetricProjection) (l : List κ)
    (x y : V) : inner ℂ (seqComp P l x) y = inner ℂ x (seqComp P l.reverse y) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [seqComp_cons, ih, (hP i).isSymmetric, List.reverse_cons, seqComp_append]
    rfl

theorem norm_seqComp_le {κ : Type*} {P : κ → V →ₗ[ℂ] V} (hP : ∀ i, (P i).IsSymmetricProjection) (l : List κ)
    (x : V) : ‖seqComp P l x‖ ≤ ‖x‖ := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih => exact (ih _).trans (symProj_norm_apply_le (hP i) x)

/-! ## One projection -/

/-- Let `P G = G`, `P' G = G` and `‖P' P − G‖ ≤ η`. Then `‖(1 − P') P x‖ ≤ ‖(1 − P') x‖ + η ‖(1 − P) x‖`. -/
theorem symProj_norm_sub_apply_le [FiniteDimensional ℂ V] {P P' G : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hP' : P'.IsSymmetricProjection) (hG : G.IsSymmetricProjection) (hPG : ∀ x, P (G x) = G x)
    (hP'G : ∀ x, P' (G x) = G x) {η : ℝ} (hη : 0 ≤ η) (hle : ∀ x, ‖P' (P x) - G x‖ ≤ η * ‖x‖) (x : V) :
    ‖P x - P' (P x)‖ ≤ ‖x - P' x‖ + η * ‖x - P x‖ := by
  obtain ⟨a, ha⟩ : ∃ a, a = P x - P' (P x) := ⟨_, rfl⟩
  have ha' : P' a = 0 := by rw [ha, map_sub, symProj_idem hP', sub_self]
  -- `a` is orthogonal to `ker P ∩ ker P'`, so `‖(1 − P) a‖ ≤ η ‖a‖`
  have hort : ∀ w, P' w = 0 → P w = 0 → inner ℂ w a = 0 := fun w h' h => by
    have e1 : inner ℂ w (P x) = 0 := by rw [← hP.isSymmetric, h, inner_zero_left]
    have e2 : inner ℂ w (P' (P x)) = 0 := by rw [← hP'.isSymmetric, h', inner_zero_left]
    rw [ha, inner_sub_right, e1, e2, sub_zero]
  have h1 : ‖a - P a‖ ≤ η * ‖a‖ :=
    symProj_norm_sub_le_of_ker hP' hP hG hP'G hPG hη (symProj_norm_swap_sub_le hP hP' hG hle) ha' hort
  -- `‖a‖² = ⟨a, P x⟩ = ⟨a, (1 − P') x⟩ − ⟨(1 − P) a, (1 − P) x⟩`
  have e : inner ℂ a a = inner ℂ a (x - P' x) - inner ℂ (a - P a) (x - P x) := by
    have z1 : ∀ y, inner ℂ a (P' y) = 0 := fun y => by rw [← hP'.isSymmetric, ha', inner_zero_left]
    have z2 : inner ℂ (a - P a) (P x) = 0 := by
      rw [← hP.isSymmetric, map_sub, symProj_idem hP, sub_self, inner_zero_left]
    have z3 : inner ℂ a a = inner ℂ a (P x) := by
      have h : inner ℂ a (P x - P' (P x)) = inner ℂ a (P x) := by rw [inner_sub_right, z1, sub_zero]
      rwa [← ha] at h
    rw [z3, inner_sub_right a x, z1, inner_sub_right (a - P a), z2, inner_sub_left, hP.isSymmetric]
    ring
  have h2 : ‖a‖ ^ 2 ≤ ‖a‖ * ‖x - P' x‖ + ‖a - P a‖ * ‖x - P x‖ := by
    have h : (inner ℂ a a).re = ‖a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) a
    have h3 : (inner ℂ a (x - P' x)).re ≤ ‖a‖ * ‖x - P' x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    have h4 : -(inner ℂ (a - P a) (x - P x)).re ≤ ‖a - P a‖ * ‖x - P x‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [← h, e, Complex.sub_re]
    linarith only [h3, h4]
  have h5 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - P x))
  rw [← ha]
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_left (by linarith only [h2, h5]) h

/-- If `P` and `P'` commute, then `‖(1 − P') P x‖ ≤ ‖(1 − P') x‖`. -/
theorem symProj_norm_sub_apply_le_of_comm {P P' : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hcomm : ∀ x, P (P' x) = P' (P x)) (x : V) : ‖P x - P' (P x)‖ ≤ ‖x - P' x‖ := by
  rw [← hcomm, ← map_sub]
  exact symProj_norm_apply_le hP _

/-! ## All projections once -/

section Weights

variable {κ : Type*} [Fintype κ]

/-- The weighted sum `Σ_i s_i ‖x − P_i x‖`. -/
def defectSum (P : κ → V →ₗ[ℂ] V) (s : κ → ℝ) (x : V) : ℝ := ∑ i, s i * ‖x - P i x‖

theorem defectSum_nonneg {P : κ → V →ₗ[ℂ] V} {s : κ → ℝ} (hs : ∀ i, 0 ≤ s i) (x : V) : 0 ≤ defectSum P s x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (norm_nonneg _)

theorem defectSum_smul (P : κ → V →ₗ[ℂ] V) (s : κ → ℝ) (a : ℂ) (x : V) :
    defectSum P s (a • x) = ‖a‖ * defectSum P s x := by
  unfold defectSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← smul_sub, norm_smul]
  ring

/-- With positive weights the sum vanishes only at the common fixed vectors. -/
theorem fixed_of_defectSum_eq_zero {P : κ → V →ₗ[ℂ] V} {s : κ → ℝ} (hs : ∀ i, 0 < s i) {x : V}
    (h : defectSum P s x = 0) (i : κ) : P i x = x := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hs i).le (norm_nonneg (x - P i x))).1 h i
    (Finset.mem_univ i)
  exact (sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hs i).ne'))).symm

variable [DecidableEq κ] {P : κ → V →ₗ[ℂ] V} {w : κ → κ → ℝ} {s c : κ → ℝ} {ρ : ℝ}

/-- One projection `P i` does not increase the sum with the factors `c_j ∈ [ρ, 1]`, even if the factor of `i` is
replaced by `1`. -/
theorem sum_defect_apply_le (hP : ∀ i, (P i).IsSymmetricProjection)
    (hw : ∀ i j, i ≠ j → ∀ x, ‖P i x - P j (P i x)‖ ≤ ‖x - P j x‖ + w i j * ‖x - P i x‖) (hw0 : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, 0 ≤ s i) (hρ : 0 ≤ ρ) (hsum : ∀ i, ∑ j, w i j * s j ≤ ρ * s i) (hc0 : ∀ j, ρ ≤ c j)
    (hc1 : ∀ j, c j ≤ 1) (i : κ) (x : V) :
    ∑ j, Function.update c i 1 j * (s j * ‖P i x - P j (P i x)‖) ≤ ∑ j, c j * (s j * ‖x - P j x‖) := by
  have h1 : ∀ j, Function.update c i 1 j * (s j * ‖P i x - P j (P i x)‖) ≤
      c j * (s j * ‖x - P j x‖) + w i j * s j * ‖x - P i x‖ - (if j = i then ρ * s i * ‖x - P i x‖ else 0) :=
    fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [symProj_idem (hP j), sub_self, norm_zero, mul_zero, mul_zero, ite_eq_left rfl]
        have h2 := mul_le_mul_of_nonneg_right (hc0 j) (mul_nonneg (hs j) (norm_nonneg (x - P j x)))
        have h3 := mul_nonneg (mul_nonneg (hw0 j j) (hs j)) (norm_nonneg (x - P j x))
        linarith only [h2, h3]
      · rw [Function.update_of_ne h, ite_eq_right h, sub_zero]
        have h2 := mul_le_mul_of_nonneg_left (hw i j h.symm x) (mul_nonneg (hρ.trans (hc0 j)) (hs j))
        have h3 := mul_le_mul_of_nonneg_right (hc1 j)
          (mul_nonneg (mul_nonneg (hw0 i j) (hs j)) (norm_nonneg (x - P i x)))
        linarith only [h2, h3]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
    ← Finset.sum_mul]
  have h2 := mul_le_mul_of_nonneg_right (hsum i) (norm_nonneg (x - P i x))
  linarith only [h2]

/-- The projections of a list do not increase the sum with the factors `c_j ∈ [ρ, 1]`, even if the factors of all
members of the list are replaced by `1`. -/
theorem sum_defect_seqComp_le (hP : ∀ i, (P i).IsSymmetricProjection)
    (hw : ∀ i j, i ≠ j → ∀ x, ‖P i x - P j (P i x)‖ ≤ ‖x - P j x‖ + w i j * ‖x - P i x‖) (hw0 : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, 0 ≤ s i) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hsum : ∀ i, ∑ j, w i j * s j ≤ ρ * s i) (hc0 : ∀ j, ρ ≤ c j)
    (hc1 : ∀ j, c j ≤ 1) (l : List κ) (x : V) :
    ∑ j, (if j ∈ l then 1 else c j) * (s j * ‖seqComp P l x - P j (seqComp P l x)‖) ≤
      ∑ j, c j * (s j * ‖x - P j x‖) := by
  induction l generalizing c x with
  | nil => exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [ite_eq_right List.not_mem_nil, seqComp_nil])
  | cons i l ih =>
    have hu0 : ∀ j, ρ ≤ Function.update c i 1 j := fun j => by
      rcases eq_or_ne j i with rfl | h
      · rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hc0 j
    have hu1 : ∀ j, Function.update c i 1 j ≤ 1 := fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hc1 j
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) ((ih hu0 hu1 (P i x)).trans
      (sum_defect_apply_le hP hw hw0 hs hρ hsum hc0 hc1 i x))
    rw [seqComp_cons]
    refine congrArg (· * _) ?_
    by_cases h : j ∈ l
    · rw [ite_eq_left h, ite_eq_left (List.mem_cons_of_mem i h)]
    · rcases eq_or_ne j i with rfl | h'
      · rw [ite_eq_left List.mem_cons_self, ite_eq_right h, Function.update_self]
      · rw [ite_eq_right h, ite_eq_right fun hm => (List.mem_cons.1 hm).elim h' h, Function.update_of_ne h']

/-- **All projections once.** A composition in which every `P i` occurs brings `Σ_i s_i ‖x − P_i x‖` down by the factor
`ρ`, if `Σ_j w_ij s_j ≤ ρ s_i` for all `i`. -/
theorem defectSum_seqComp_le (hP : ∀ i, (P i).IsSymmetricProjection)
    (hw : ∀ i j, i ≠ j → ∀ x, ‖P i x - P j (P i x)‖ ≤ ‖x - P j x‖ + w i j * ‖x - P i x‖) (hw0 : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, 0 ≤ s i) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hsum : ∀ i, ∑ j, w i j * s j ≤ ρ * s i) {l : List κ}
    (hl : ∀ i, i ∈ l) (x : V) : defectSum P s (seqComp P l x) ≤ ρ * defectSum P s x := by
  have h := sum_defect_seqComp_le hP hw hw0 hs hρ hρ1 hsum (c := fun _ => ρ) (fun _ => le_rfl) (fun _ => hρ1) l x
  unfold defectSum
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  rw [ite_eq_left (hl j), one_mul]

/-! ## The norm -/

/-- **Products of projections in any order.** Let `F` be the projection onto the common fixed vectors of the symmetric
projections `P i`. Suppose `‖(1 − P_j) P_i x‖ ≤ ‖(1 − P_j) x‖ + w_ij ‖(1 − P_i) x‖` for `i ≠ j`, and
`Σ_j w_ij s_j ≤ ρ s_i` for positive numbers `s_i`. Then every composition `T` in which every `P i` occurs, in
any order and with any repetitions, satisfies `‖T x − F x‖ ≤ ρ ‖x‖`. -/
theorem norm_seqComp_sub_le [FiniteDimensional ℂ V] {F : V →ₗ[ℂ] V} (hP : ∀ i, (P i).IsSymmetricProjection)
    (hF : F.IsSymmetricProjection) (hfix : ∀ x, F x = x ↔ ∀ i, P i x = x)
    (hw : ∀ i j, i ≠ j → ∀ x, ‖P i x - P j (P i x)‖ ≤ ‖x - P j x‖ + w i j * ‖x - P i x‖) (hw0 : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, 0 < s i) (hρ : 0 ≤ ρ) (hsum : ∀ i, ∑ j, w i j * s j ≤ ρ * s i) {l : List κ} (hl : ∀ i, i ∈ l)
    (x : V) : ‖seqComp P l x - F x‖ ≤ ρ * ‖x‖ := by
  -- it suffices to treat vectors with `F y = 0`
  suffices key : ∀ y, F y = 0 → ‖seqComp P l y‖ ≤ ρ * ‖y‖ by
    have h1 := key (x - F x) (by rw [map_sub, symProj_idem hF, sub_self])
    rw [map_sub, seqComp_of_fixed ((hfix _).1 (symProj_idem hF x))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (symProj_norm_sub_le hF x) hρ)
  intro y hy
  rcases le_or_gt 1 ρ with hρ1 | hρ1
  · exact (norm_seqComp_le hP l y).trans (le_mul_of_one_le_left (norm_nonneg y) hρ1)
  have hs0 : ∀ i, 0 ≤ s i := fun i => (hs i).le
  -- `A = T† T`
  obtain ⟨A, hA⟩ : ∃ A, A = seqComp P (l ++ l.reverse) := ⟨_, rfl⟩
  have hAT : ∀ z, A z = seqComp P l.reverse (seqComp P l z) := fun z => by rw [hA, seqComp_append]
  have hAdef : ∀ z, defectSum P s (A z) ≤ ρ ^ 2 * defectSum P s z := fun z => by
    rw [hAT]
    have h1 := defectSum_seqComp_le hP hw hw0 hs0 hρ hρ1.le hsum (l := l.reverse) (fun i => List.mem_reverse.2 (hl i))
      (seqComp P l z)
    have h2 := mul_le_mul_of_nonneg_left (defectSum_seqComp_le hP hw hw0 hs0 hρ hρ1.le hsum hl z) hρ
    exact h1.trans (h2.trans_eq (by ring))
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ hρ1 two_ne_zero
  have hH : (LinearMap.id - A).IsSymmetric := fun u v => by
    have h : inner ℂ (A u) v = inner ℂ u (A v) := by
      rw [hA, inner_seqComp_left hP, List.reverse_append, List.reverse_reverse]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, h]
  have hzero : ∀ z, defectSum P s z = 0 → A z = z := fun z hz => by
    rw [hA]
    exact seqComp_of_fixed (fixed_of_defectSum_eq_zero hs hz) _
  -- the gap of `1 − A`
  have hgap := gap_of_eigenvalues_ge hH hF (c := 1 - ρ ^ 2) (fun z hz => ?_) (sub_nonneg.2 hρ2.le) (fun i => ?_) y
  · have e1 : inner ℂ y (A y) = inner ℂ (seqComp P l y) (seqComp P l y) := by
      rw [hAT, ← inner_seqComp_left hP]
    have e2 : (inner ℂ (seqComp P l y) (seqComp P l y)).re = ‖seqComp P l y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have e3 : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hy, sub_zero, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right, Complex.sub_re, e1, e2, e3] at hgap
    refine le_of_sq_le_sq ?_ (mul_nonneg hρ (norm_nonneg y))
    rw [mul_pow]
    linarith only [hgap]
  · -- the kernel of `1 − A`
    have hz' : A z = z := (sub_eq_zero.1 hz).symm
    have h1 := hAdef z
    rw [hz'] at h1
    have h2 : defectSum P s z = 0 := by
      refine le_antisymm ?_ (defectSum_nonneg hs0 z)
      by_contra h
      exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left (not_le.1 h) hρ2))
    exact (hfix z).2 (fixed_of_defectSum_eq_zero hs h2)
  · -- the eigenvalues of `1 − A`
    obtain ⟨b, hb⟩ : ∃ b, b = hH.eigenvectorBasis rfl i := ⟨_, rfl⟩
    have hb1 : ‖b‖ = 1 := by
      rw [hb]
      exact (hH.eigenvectorBasis rfl).orthonormal.1 i
    have hev : (LinearMap.id - A : V →ₗ[ℂ] V) b = ((hH.eigenvalues rfl i : ℝ) : ℂ) • b := by
      rw [hb]
      exact hH.apply_eigenvectorBasis rfl i
    generalize hH.eigenvalues rfl i = ν at hev ⊢
    rw [LinearMap.sub_apply, LinearMap.id_apply] at hev
    rcases (defectSum_nonneg hs0 b).eq_or_lt with h | h
    · left
      rw [hzero b h.symm, sub_self] at hev
      rcases smul_eq_zero.1 hev.symm with h1 | h1
      · exact Complex.ofReal_eq_zero.1 h1
      · rw [h1, norm_zero] at hb1
        exact absurd hb1 zero_ne_one
    · right
      have hAb : A b = ((1 - ν : ℝ) : ℂ) • b := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, ← hev]
        abel
      have h1 := hAdef b
      rw [hAb, defectSum_smul, Complex.norm_real] at h1
      have h2 := (le_abs_self _).trans (le_of_mul_le_mul_right h1 h)
      linarith only [h2]

end Weights

/-! ## The path -/

/-- **The sine is an eigenvector of the matrix of weights of a path**, with the eigenvalue `2 η cos (π / (N + 1))`. -/
theorem sum_pathWeight_mul_sin {N : ℕ} (η : ℝ) (i : Fin N) :
    ∑ j : Fin N, pathWeight η i j * Real.sin (((j.1 : ℝ) + 1) * (Real.pi / (N + 1))) =
      2 * η * Real.cos (Real.pi / (N + 1)) * Real.sin (((i.1 : ℝ) + 1) * (Real.pi / (N + 1))) := by
  have hN : ((N : ℝ) + 1) * (Real.pi / (N + 1)) = Real.pi := mul_div_cancel₀ _ (by positivity)
  generalize Real.pi / ((N : ℝ) + 1) = θ at hN ⊢
  -- the neighbour `i + 1`; for `i + 1 = N` the sine vanishes
  have h1 : ∑ j ∈ Finset.range N, (if i.1 + 1 = j then η * Real.sin (((j : ℝ) + 1) * θ) else 0) =
      η * Real.sin (((i.1 : ℝ) + 2) * θ) := by
    rw [Finset.sum_ite_eq]
    have e : ((i.1 + 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) + 2 := by
      push_cast
      ring
    split_ifs with h
    · rw [e]
    · have hi : i.1 + 1 = N := by
        have := i.2
        rw [Finset.mem_range] at h
        omega
      rw [← e, hi, hN, Real.sin_pi, mul_zero]
  -- the neighbour `i − 1`; for `i = 0` the sine vanishes
  have h2 : ∑ j ∈ Finset.range N, (if j + 1 = i.1 then η * Real.sin (((j : ℝ) + 1) * θ) else 0) =
      η * Real.sin ((i.1 : ℝ) * θ) := by
    obtain ⟨m, hm⟩ := i
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_eq_single m (fun j _ hj => ite_eq_right fun h => hj (Nat.succ_injective h))
        fun h => absurd (Finset.mem_range.2 (by omega)) h, ite_eq_left rfl]
      push_cast
      rfl
  have h3 : ∑ j : Fin N, pathWeight η i j * Real.sin (((j.1 : ℝ) + 1) * θ) =
      η * Real.sin (((i.1 : ℝ) + 2) * θ) + η * Real.sin ((i.1 : ℝ) * θ) := by
    rw [← h1, ← h2, ← Finset.sum_add_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pathWeight
    by_cases a : i.1 + 1 = j.1
    · have b : ¬ j.1 + 1 = i.1 := by omega
      simp [a, b]
    · by_cases b : j.1 + 1 = i.1 <;> simp [a, b]
  have e1 : ((i.1 : ℝ) + 2) * θ = ((i.1 : ℝ) + 1) * θ + θ := by ring
  have e2 : (i.1 : ℝ) * θ = ((i.1 : ℝ) + 1) * θ - θ := by ring
  rw [h3, e1, e2, Real.sin_add, Real.sin_sub]
  ring

/-- **The projections along a path in any order.** Let `P₀, …, P_{N−1}`, `N ≥ 1`, be symmetric projections such that
non-neighbours commute and neighbours satisfy `‖P_{i+1} P_i − G‖ ≤ η` for a projection `G` with
`P_i G = P_{i+1} G = G`. Let `F` be the projection onto their common fixed vectors. Then every composition `T` in which
every `P_i` occurs, in any order and with any repetitions, satisfies `‖T x − F x‖ ≤ 2 η cos (π / (N + 1)) ‖x‖`. -/
theorem norm_path_seqComp_sub_le [FiniteDimensional ℂ V] {N : ℕ} (hN : 1 ≤ N) {P : Fin N → V →ₗ[ℂ] V}
    {F : V →ₗ[ℂ] V} (hP : ∀ i, (P i).IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hfix : ∀ x, F x = x ↔ ∀ i, P i x = x)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ x, P i (P j x) = P j (P i x)) {η : ℝ} (hη : 0 ≤ η)
    (hnb : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : V →ₗ[ℂ] V, G.IsSymmetricProjection ∧ (∀ x, P i (G x) = G x) ∧
      (∀ x, P j (G x) = G x) ∧ ∀ x, ‖P j (P i x) - G x‖ ≤ η * ‖x‖)
    {l : List (Fin N)} (hl : ∀ i, i ∈ l) (x : V) :
    ‖seqComp P l x - F x‖ ≤ 2 * η * Real.cos (Real.pi / (N + 1)) * ‖x‖ := by
  refine norm_seqComp_sub_le (w := fun i j : Fin N => pathWeight η i j)
    (s := fun i : Fin N => Real.sin (((i.1 : ℝ) + 1) * (Real.pi / (N + 1)))) hP hF hfix (fun i j hij x => ?_)
    (fun i j => ?_) (fun i => ?_) (two_mul_cos_path_nonneg hN hη) (fun i => (sum_pathWeight_mul_sin η i).le) hl x
  · unfold pathWeight
    by_cases h1 : i.1 + 1 = j.1
    · obtain ⟨G, hG, g1, g2, g3⟩ := hnb i j h1
      rw [ite_eq_left (Or.inl h1)]
      exact symProj_norm_sub_apply_le (hP i) (hP j) hG g1 g2 hη g3 x
    by_cases h2 : j.1 + 1 = i.1
    · obtain ⟨G, hG, g1, g2, g3⟩ := hnb j i h2
      rw [ite_eq_left (Or.inr h2)]
      exact symProj_norm_sub_apply_le (hP i) (hP j) hG g2 g1 hη (symProj_norm_swap_sub_le (hP j) (hP i) hG g3) x
    rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), zero_mul, add_zero]
    refine symProj_norm_sub_apply_le_of_comm (hP i) (fun y => ?_) x
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_ge i.1 j.1 with h | h
    · exact hcomm i j (by omega) y
    · exact (hcomm j i (by omega) y).symm
  · unfold pathWeight
    split_ifs
    · exact hη
    · exact le_rfl
  · have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hi : (i.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.2
    refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_
    rw [mul_div_assoc', div_lt_iff₀ hN', mul_comm]
    exact mul_lt_mul_of_pos_left hi Real.pi_pos

/-! ## Hilbert–Schmidt projections on matrices -/

/-- The composition over a list, for the operators on `EuclideanSpace ℂ (ι × ι)`. -/
theorem seqComp_hsOp {κ ι : Type*} [Fintype ι] (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (l : List κ)
    (X : Matrix ι ι ℂ) : seqComp (fun i => hsOp (E i)) l (vecE X) = vecE (seqComp E l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih => rw [seqComp_cons, hsOp_vecE, ih, seqComp_cons]

/-- **Hilbert–Schmidt projections along a path in any order.** Let `E₀, …, E_{N−1}`, `N ≥ 1`, be Hilbert–Schmidt
projections on matrices such that non-neighbours commute and neighbours satisfy `‖(E_{i+1} E_i − G) X‖ ≤ η ‖X‖` for a
projection `G` with `E_i G = E_{i+1} G = G`. Let `F` be the projection onto their common fixed points. Then every
composition `T` in which every `E_i` occurs, in any order and with any repetitions, satisfies
`‖(T − F) X‖ ≤ 2 η cos (π / (N + 1)) ‖X‖`. -/
theorem hsRe_path_seqComp_sub_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 1 ≤ N)
    {E : Fin N → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : ∀ i, IsHSProjection (E i)) (hF : IsHSProjection F) (hfix : ∀ X, F X = X ↔ ∀ i, E i X = X)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ X, E i (E j X) = E j (E i X)) {η : ℝ} (hη : 0 ≤ η)
    (hnb : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, IsHSProjection G ∧
      (∀ X, E i (G X) = G X) ∧ (∀ X, E j (G X) = G X) ∧
      ∀ X, hsRe (E j (E i X) - G X) (E j (E i X) - G X) ≤ η ^ 2 * hsRe X X)
    {l : List (Fin N)} (hl : ∀ i, i ∈ l) (X : Matrix ι ι ℂ) :
    hsRe (seqComp E l X - F X) (seqComp E l X - F X) ≤ (2 * η * Real.cos (Real.pi / (N + 1))) ^ 2 * hsRe X X := by
  have h := norm_path_seqComp_sub_le hN (P := fun i => hsOp (E i)) (F := hsOp F)
    (fun i => (hE i).isSymmetricProjection_hsOp) hF.isSymmetricProjection_hsOp (fun x => ?_)
    (fun i j hij => hsOp_comm (hcomm i j hij)) hη (fun i j hij => ?_) hl (vecE X)
  · have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow, seqComp_hsOp, hsOp_vecE, ← map_sub, norm_sq_vecE, norm_sq_vecE] at h2
  · obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq]
    exact hfix Y
  · obtain ⟨G, hG, h1, h2, h3⟩ := hnb i j hij
    refine ⟨hsOp G, hG.isSymmetricProjection_hsOp, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
      obtain ⟨Y, rfl⟩ := vecE.surjective x
    · simp only [hsOp_vecE, h1]
    · simp only [hsOp_vecE, h2]
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub, norm_sq_vecE, norm_sq_vecE]
      exact h3 Y

end Rqc

end
