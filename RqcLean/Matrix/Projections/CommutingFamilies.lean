import RqcLean.Matrix.Projections.Chain

/-!
# Two families of commuting projections

Let `P i` and `R j` be two finite families of symmetric projections on a finite-dimensional complex inner product
space, such that the `P i` commute with each other and the `R j` commute with each other. Let `A`, `B` and `F` be the
projections onto the common fixed vectors of the `P i`, of the `R j`, and of both families. This file bounds the norm
of `A B - F` by the norm of a matrix of pairwise bounds.

## Main results

* `exists_decomposition_of_commute`: a vector `x` with `A x = 0` is a sum of vectors `a i` with `P i (a i) = 0` and
  `Σᵢ ‖a i‖² = ‖x‖²`;
* `norm_sq_sub_le_sum_of_commute`: `‖x - A x‖² ≤ Σᵢ ‖x - P i x‖²`;
* `norm_inner_le_of_orthogonal_right`: a bound on `|⟨a, b⟩|` for `a ∈ ker P`, `b ∈ ker R` with `a` orthogonal to
  `ker P ∩ ker R` also holds if `b`, instead of `a`, is orthogonal to `ker P ∩ ker R`;
* **`norm_layer_sub_le`**: if `|⟨a, b⟩| ≤ c i j ‖a‖ ‖b‖` for all `a ∈ ker P i` and `b ∈ ker R j` with `a` orthogonal to
  `ker P i ∩ ker R j`, and the matrix `c` has norm at most `M`, then `‖A B x - F x‖ ≤ M ‖x‖`;
* `listComp E l`: the composition of the linear maps `E i` on matrices over a list `l`; if the `E i` are pairwise
  commuting Hilbert–Schmidt projections, it is one (`isHSProjection_listComp`), and it fixes `X` iff every `E i` with
  `i ∈ l` does (`listComp_eq_self_iff`). It depends only on the set of members of `l` (`listComp_eq_of_mem_iff`), and
  for commuting maps not on the order of composition (`foldl_eq_listComp`).
-/

open Matrix

noncomputable section

namespace Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The kernel and the range of a symmetric projection are orthogonal. -/
theorem symProj_inner_eq_zero {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) {z a : V} (hz : P z = z)
    (ha : P a = 0) : inner ℂ z a = 0 := by
  rw [← hz, hP.isSymmetric, ha, inner_zero_right]

/-- Partial decomposition along a finite set of commuting projections: `x = r + Σ_{i ∈ s} a i` with `r` fixed by the
`P i`, `i ∈ s`, with `P i (a i) = 0`, and with `‖x‖² = ‖r‖² + Σ_{i ∈ s} ‖a i‖²`. -/
theorem exists_partial_decomposition_of_commute {κ : Type*} {P : κ → V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hcomm : ∀ i k x, P i (P k x) = P k (P i x)) (s : Finset κ) (x : V) :
    ∃ (r : V) (a : κ → V), (∀ i, P i (a i) = 0) ∧ (∀ i ∈ s, P i r = r) ∧ x = r + ∑ i ∈ s, a i ∧
      ‖x‖ ^ 2 = ‖r‖ ^ 2 + ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, fun _ => 0, by simp, by simp, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨r, a, h1, h2, h3, h4⟩ := ih
    have hne : ∀ i ∈ s, i ≠ k := fun i hi h => hk (h ▸ hi)
    refine ⟨P k r, Function.update a k (r - P k r), fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · rcases eq_or_ne i k with rfl | h
      · rw [Function.update_self, map_sub, symProj_idem (hP i), sub_self]
      · rw [Function.update_of_ne h, h1]
    · rcases Finset.mem_insert.1 hi with rfl | h
      · exact symProj_idem (hP i) r
      · rw [hcomm, h2 i h]
    · rw [Finset.sum_insert hk, Function.update_self,
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (hne i hi) _ _, ← add_assoc, add_sub_cancel]
      exact h3
    · rw [Finset.sum_insert hk, Function.update_self,
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (hne i hi)], symProj_norm_sq_sub (hP k), h4]
      ring

/-- Let `A` be the projection onto the common fixed vectors of commuting projections `P i`. A vector `x` with `A x = 0`
is a sum of vectors `a i` with `P i (a i) = 0` and `Σᵢ ‖a i‖² = ‖x‖²`. -/
theorem exists_decomposition_of_commute {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V} {A : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hcomm : ∀ i k x, P i (P k x) = P k (P i x))
    (hA : A.IsSymmetricProjection) (hfix : ∀ x, A x = x ↔ ∀ i, P i x = x) {x : V} (hx : A x = 0) :
    ∃ a : κ → V, (∀ i, P i (a i) = 0) ∧ x = ∑ i, a i ∧ ∑ i, ‖a i‖ ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨r, a, h1, h2, h3, h4⟩ := exists_partial_decomposition_of_commute hP hcomm Finset.univ x
  have hr : ∀ i, P i r = r := fun i => h2 i (Finset.mem_univ i)
  have h0 : inner ℂ r x = 0 := symProj_inner_eq_zero hA ((hfix r).2 hr) hx
  have h5 : r = 0 := by
    rw [h3, inner_add_right, inner_sum, Finset.sum_eq_zero fun i _ => symProj_inner_eq_zero (hP i) (hr i) (h1 i),
      add_zero, inner_self_eq_zero] at h0
    exact h0
  subst h5
  exact ⟨a, h1, by rw [← zero_add (∑ i, a i)]; exact h3, by rw [h4]; simp⟩

/-- `1 - A ≤ Σᵢ (1 - P i)` for the projection `A` onto the common fixed vectors of commuting projections `P i`, in the
form `‖x - A x‖² ≤ Σᵢ ‖x - P i x‖²`. -/
theorem norm_sq_sub_le_sum_of_commute {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V} {A : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hcomm : ∀ i k x, P i (P k x) = P k (P i x))
    (hA : A.IsSymmetricProjection) (hfix : ∀ x, A x = x ↔ ∀ i, P i x = x) (x : V) :
    ‖x - A x‖ ^ 2 ≤ ∑ i, ‖x - P i x‖ ^ 2 := by
  have hq : A (x - A x) = 0 := by rw [map_sub, symProj_idem hA, sub_self]
  obtain ⟨a, h1, h2, h3⟩ := exists_decomposition_of_commute hP hcomm hA hfix hq
  -- `‖x - A x‖² = Σᵢ re ⟨x - P i x, a i⟩`
  have h4 : ‖x - A x‖ ^ 2 = ∑ i, (inner ℂ (x - P i x) (a i)).re := by
    have e : inner ℂ x (x - A x) = ∑ i, inner ℂ (x - P i x) (a i) := by
      conv_lhs => rw [h2, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sub_left, symProj_inner_eq_zero (hP i) (symProj_idem (hP i) x) (h1 i), sub_zero]
    rw [← symProj_re_inner_sub hA, e, Complex.re_sum]
  have h5 : ∀ i, (inner ℂ (x - P i x) (a i)).re ≤ (‖x - P i x‖ ^ 2 + ‖a i‖ ^ 2) / 2 := fun i => by
    have h : (inner ℂ (x - P i x) (a i)).re ≤ ‖x - P i x‖ * ‖a i‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    nlinarith only [h, sq_nonneg (‖x - P i x‖ - ‖a i‖)]
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  rw [← h4, ← Finset.sum_div, Finset.sum_add_distrib, h3] at h6
  linarith only [h6]

/-- Suppose `|⟨a, b⟩| ≤ c ‖a‖ ‖b‖` for all `a ∈ ker P`, `b ∈ ker R` with `a` orthogonal to `ker P ∩ ker R`. Then the
same bound holds if `b`, instead of `a`, is orthogonal to `ker P ∩ ker R`. -/
theorem norm_inner_le_of_orthogonal_right [FiniteDimensional ℂ V] {P R : V →ₗ[ℂ] V} {c : ℝ} (hc : 0 ≤ c)
    (hpair : ∀ a b, P a = 0 → R b = 0 → (∀ w, P w = 0 → R w = 0 → inner ℂ w a = 0) →
      ‖inner ℂ a b‖ ≤ c * ‖a‖ * ‖b‖) {a b : V} (ha : P a = 0) (hb : R b = 0)
    (horth : ∀ w, P w = 0 → R w = 0 → inner ℂ w b = 0) : ‖inner ℂ a b‖ ≤ c * ‖a‖ * ‖b‖ := by
  -- `a = k + a'` with `k ∈ ker P ∩ ker R` and `a'` orthogonal to it
  obtain ⟨k, hk, a', ha', rfl⟩ := (LinearMap.ker P ⊓ LinearMap.ker R).exists_add_mem_mem_orthogonal a
  have hkP : P k = 0 := hk.1
  have hkR : R k = 0 := hk.2
  have ha'P : P a' = 0 := by rwa [map_add, hkP, zero_add] at ha
  have h1 := hpair a' b ha'P hb fun w hw hw' => (Submodule.mem_orthogonal _ _).1 ha' w ⟨hw, hw'⟩
  have h2 : inner ℂ k a' = 0 := (Submodule.mem_orthogonal _ _).1 ha' k hk
  have h3 : ‖a'‖ ≤ ‖k + a'‖ := by
    have h := norm_add_sq (𝕜 := ℂ) k a'
    rw [h2, map_zero, mul_zero, add_zero] at h
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [inner_add_left, horth k hkP hkR, zero_add]
  exact h1.trans (by gcongr)

/-- **Products of two commuting families of projections.** Let `A`, `B` and `F` be the projections onto the common fixed
vectors of the `P i`, of the `R j`, and of both families, where the `P i` commute with each other and the `R j` commute
with each other. Suppose `|⟨a, b⟩| ≤ c i j ‖a‖ ‖b‖` for `a ∈ ker P i` and `b ∈ ker R j` with `a` orthogonal to
`ker P i ∩ ker R j`, and suppose that the matrix `c` has norm at most `M`. Then `‖A B x - F x‖ ≤ M ‖x‖`. -/
theorem norm_layer_sub_le [FiniteDimensional ℂ V] {κ ι : Type*} [Fintype κ] [Fintype ι]
    {P : κ → V →ₗ[ℂ] V} {R : ι → V →ₗ[ℂ] V} {A B F : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hR : ∀ j, (R j).IsSymmetricProjection)
    (hPcomm : ∀ i k x, P i (P k x) = P k (P i x)) (hRcomm : ∀ j k x, R j (R k x) = R k (R j x))
    (hA : A.IsSymmetricProjection) (hB : B.IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hAfix : ∀ x, A x = x ↔ ∀ i, P i x = x) (hBfix : ∀ x, B x = x ↔ ∀ j, R j x = x)
    (hFfix : ∀ x, F x = x ↔ A x = x ∧ B x = x) {c : κ → ι → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (hpair : ∀ i j a b, P i a = 0 → R j b = 0 → (∀ w, P i w = 0 → R j w = 0 → inner ℂ w a = 0) →
      ‖inner ℂ a b‖ ≤ c i j * ‖a‖ * ‖b‖)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ξ : κ → ℝ, ∑ j, (∑ i, c i j * ξ i) ^ 2 ≤ M ^ 2 * ∑ i, ξ i ^ 2) (x : V) :
    ‖A (B x) - F x‖ ≤ M * ‖x‖ := by
  have hAF : ∀ v, A (F v) = F v := fun v => ((hFfix _).1 (symProj_idem hF v)).1
  have hBF : ∀ v, B (F v) = F v := fun v => ((hFfix _).1 (symProj_idem hF v)).2
  have hFA : ∀ v, F (A v) = F v := fun v => ext_inner_left ℂ fun w => by
    rw [← hF.isSymmetric, ← hA.isSymmetric, hAF, hF.isSymmetric]
  have hFB : ∀ v, F (B v) = F v := fun v => ext_inner_left ℂ fun w => by
    rw [← hF.isSymmetric, ← hB.isSymmetric, hBF, hF.isSymmetric]
  -- every eigenvalue `m` of `B A B - F` is at most `M²`
  have key : ∀ (m : ℝ) (y : V), y ≠ 0 → B (A (B y)) - F y = (m : ℂ) • y → m ≤ M ^ 2 := by
    intro m y hy0 hy
    rcases le_or_gt m 0 with hm | hm
    · exact hm.trans (sq_nonneg M)
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hFy : F y = 0 := by
      have h := congrArg F hy
      rw [map_sub, hFB, hFA, hFB, symProj_idem hF, sub_self, map_smul] at h
      exact (smul_eq_zero.1 h.symm).resolve_left hm'
    rw [hFy, sub_zero] at hy
    have hBy : B y = y := by
      have h := congrArg B hy
      rw [symProj_idem hB, hy, map_smul] at h
      exact (smul_right_injective V hm' h).symm
    rw [hBy] at hy
    -- the vector `a = (1 - A) y`
    set a := y - A y with ha
    have hAa : A a = 0 := by rw [ha, map_sub, symProj_idem hA, sub_self]
    have hAy : ‖A y‖ ^ 2 = m * ‖y‖ ^ 2 := by
      have e : inner ℂ y (A y) = inner ℂ y ((m : ℂ) • y) := by rw [← hy, ← hB.isSymmetric, hBy]
      have e2 : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
      rw [← symProj_re_inner hA, e, inner_smul_right, Complex.re_ofReal_mul, e2]
    have ha2 : ‖a‖ ^ 2 = (1 - m) * ‖y‖ ^ 2 := by rw [ha, symProj_norm_sq_sub hA, hAy]; ring
    have ha0 : a ≠ 0 := fun h => hy0 (by
      rw [← (hFfix y).2 ⟨(sub_eq_zero.1 h).symm, hBy⟩, hFy])
    have hBa : ‖a - B a‖ ^ 2 = m * ‖a‖ ^ 2 := by
      have e : B a = ((1 - m : ℝ) : ℂ) • y := by
        rw [ha, map_sub, hBy, hy, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
      rw [symProj_norm_sq_sub hB, e, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ha2]
      ring
    -- `a` is orthogonal to `ker P i ∩ ker R j`
    have horth : ∀ i j w, P i w = 0 → R j w = 0 → inner ℂ w a = 0 := fun i j w hw hw' => by
      have h1 : inner ℂ y w = 0 := symProj_inner_eq_zero (hR j) ((hBfix y).1 hBy j) hw'
      have h2 : inner ℂ (A y) w = 0 :=
        symProj_inner_eq_zero (hP i) ((hAfix _).1 (symProj_idem hA y) i) hw
      rw [← inner_conj_symm, ha, inner_sub_left, h1, h2, sub_zero, map_zero]
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_decomposition_of_commute hP hPcomm hA hAfix hAa
    have hp : ∀ j, ‖a - R j a‖ ≤ ∑ i, c i j * ‖u i‖ := fun j => by
      have hRp : R j (a - R j a) = 0 := by rw [map_sub, symProj_idem (hR j), sub_self]
      have h1 : ∀ i, ‖inner ℂ (u i) (a - R j a)‖ ≤ c i j * ‖u i‖ * ‖a - R j a‖ := fun i =>
        norm_inner_le_of_orthogonal_right (hc i j) (hpair i j) (hu1 i) hRp fun w hw hw' => by
          rw [inner_sub_right, horth i j w hw hw', ← (hR j).isSymmetric, hw', inner_zero_left, sub_zero]
      have h2 : ‖a - R j a‖ ^ 2 ≤ (∑ i, c i j * ‖u i‖) * ‖a - R j a‖ := by
        rw [← symProj_re_inner_sub (hR j)]
        refine (Complex.re_le_norm _).trans ?_
        have e : inner ℂ a (a - R j a) = ∑ i, inner ℂ (u i) (a - R j a) := by rw [← sum_inner, ← hu2]
        rw [e, Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h1 i)
      rcases (norm_nonneg (a - R j a)).eq_or_lt with h | h
      · rw [← h]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i j) (norm_nonneg _)
      · exact le_of_mul_le_mul_right (by rwa [sq] at h2) h
    have h3 : m * ‖a‖ ^ 2 ≤ M ^ 2 * ‖a‖ ^ 2 := by
      rw [← hBa, ← hu3]
      refine (norm_sq_sub_le_sum_of_commute hR hRcomm hB hBfix a).trans (le_trans ?_ (hM fun i => ‖u i‖))
      exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hp j) 2
    exact le_of_mul_le_mul_right h3 (by positivity)
  -- the quadratic form of `B A B - F` is `‖(A B - F) x‖²`
  have hquad : (inner ℂ x (B (A (B x)) - F x)).re = ‖A (B x) - F x‖ ^ 2 := by
    have e : inner ℂ (A (B x) - F x) (A (B x) - F x) = inner ℂ x (B (A (B x)) - F x) := by
      rw [inner_sub_left, hA.isSymmetric, hB.isSymmetric, hF.isSymmetric]
      simp only [map_sub, symProj_idem hA, symProj_idem hF, hAF, hBF, hFA, hFB, sub_self, inner_zero_right, sub_zero]
    rw [← e]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hH : (((M ^ 2 : ℝ) : ℂ) • LinearMap.id - (B ∘ₗ A ∘ₗ B - F)).IsSymmetric := fun v w => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hB.isSymmetric _ _, hA.isSymmetric _ _,
      hF.isSymmetric _ _]
  have h := gap_of_eigenvalues_ge (F := LinearMap.id) hH ⟨rfl, LinearMap.IsSymmetric.id⟩ (fun _ _ => rfl) le_rfl
    (fun i => Or.inr ?_) x
  · have e2 : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply] at h
    rw [zero_mul, inner_sub_right, Complex.sub_re, hquad, inner_smul_right, Complex.re_ofReal_mul, e2] at h
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    linarith only [h]
  · have h1 := hH.apply_eigenvectorBasis rfl i
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply] at h1
    have h3 := key (M ^ 2 - hH.eigenvalues rfl i) _ ((hH.eigenvectorBasis rfl).orthonormal.ne_zero i) (by
      rw [Complex.ofReal_sub, sub_smul]
      exact (sub_sub_cancel _ _).symm.trans (congrArg _ h1))
    linarith only [h3]

/-! ### Compositions of commuting Hilbert–Schmidt projections on matrices -/

section Matrix

variable {ι κ : Type*} [Fintype ι]

/-- The composition of two commuting Hilbert–Schmidt projections is a Hilbert–Schmidt projection. -/
theorem isHSProjection_comp_of_comm {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E)
    (hF : IsHSProjection F) (h : ∀ X, E (F X) = F (E X)) : IsHSProjection (E ∘ₗ F) where
  idem X := by
    simp only [LinearMap.comp_apply]
    rw [← h (F X), hF.idem, hE.idem]
  trace_symm X Y := by
    simp only [LinearMap.comp_apply]
    rw [hE.trace_symm, hF.trace_symm, h]

/-- The composition of two commuting Hilbert–Schmidt projections fixes `X` iff both of them do. -/
theorem comp_eq_self_iff_of_comm {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E)
    (hF : IsHSProjection F) (h : ∀ X, E (F X) = F (E X)) (X : Matrix ι ι ℂ) :
    E (F X) = X ↔ E X = X ∧ F X = X := by
  refine ⟨fun hX => ⟨?_, ?_⟩, fun hX => by rw [hX.2, hX.1]⟩
  · calc E X = E (E (F X)) := by rw [hX]
      _ = X := by rw [hE.idem, hX]
  · calc F X = F (E (F X)) := by rw [hX]
      _ = X := by rw [← h, hF.idem, hX]

omit [Fintype ι] in
/-- The composition `E i₁ ∘ E i₂ ∘ ⋯` of linear maps on matrices over the list `l = [i₁, i₂, …]`. -/
def listComp (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (l : List κ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  l.foldr (fun i F => E i ∘ₗ F) LinearMap.id

omit [Fintype ι] in
theorem listComp_cons (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (i : κ) (l : List κ) (X : Matrix ι ι ℂ) :
    listComp E (i :: l) X = E i (listComp E l X) := rfl

omit [Fintype ι] in
theorem listComp_apply (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (l : List κ) (X : Matrix ι ι ℂ) :
    listComp E l X = l.foldr (fun i Y => E i Y) X := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [listComp_cons, ih, List.foldr_cons]

omit [Fintype ι] in
/-- A map that commutes with every `E i`, `i ∈ l`, commutes with their composition. -/
theorem comm_listComp {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (h : ∀ i ∈ l, ∀ X, F (E i X) = E i (F X)) (X : Matrix ι ι ℂ) : F (listComp E l X) = listComp E l (F X) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [listComp_cons, listComp_cons, h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem i hj)]

/-- The composition over a list of pairwise commuting Hilbert–Schmidt projections is a Hilbert–Schmidt projection. -/
theorem isHSProjection_listComp {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (hE : ∀ i ∈ l, IsHSProjection (E i)) (h : ∀ i ∈ l, ∀ j ∈ l, ∀ X, E i (E j X) = E j (E i X)) :
    IsHSProjection (listComp E l) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | cons i l ih =>
    exact isHSProjection_comp_of_comm (hE i List.mem_cons_self)
      (ih (fun j hj => hE j (List.mem_cons_of_mem i hj))
        fun j hj k hk => h j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))
      (comm_listComp fun j hj => h i List.mem_cons_self j (List.mem_cons_of_mem i hj))

/-- The composition over a list of pairwise commuting Hilbert–Schmidt projections fixes `X` iff each of them does. -/
theorem listComp_eq_self_iff {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (hE : ∀ i ∈ l, IsHSProjection (E i)) (h : ∀ i ∈ l, ∀ j ∈ l, ∀ X, E i (E j X) = E j (E i X))
    (X : Matrix ι ι ℂ) : listComp E l X = X ↔ ∀ i ∈ l, E i X = X := by
  induction l with
  | nil => exact ⟨fun _ i hi => absurd hi List.not_mem_nil, fun _ => rfl⟩
  | cons i l ih =>
    have hE' : ∀ j ∈ l, IsHSProjection (E j) := fun j hj => hE j (List.mem_cons_of_mem i hj)
    have h' : ∀ j ∈ l, ∀ k ∈ l, ∀ X, E j (E k X) = E k (E j X) := fun j hj k hk =>
      h j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk)
    rw [listComp_cons, comp_eq_self_iff_of_comm (hE i List.mem_cons_self) (isHSProjection_listComp hE' h')
      (comm_listComp fun j hj => h i List.mem_cons_self j (List.mem_cons_of_mem i hj)), ih hE' h',
      List.forall_mem_cons]

/-- The composition of commuting projections over a list depends only on the set of members of the list. -/
theorem listComp_eq_of_mem_iff {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l l' : List κ}
    (hE : ∀ i ∈ l, IsHSProjection (E i)) (hc : ∀ i ∈ l, ∀ k ∈ l, ∀ X, E i (E k X) = E k (E i X))
    (h : ∀ i, i ∈ l ↔ i ∈ l') : listComp E l = listComp E l' := by
  have hE' : ∀ i ∈ l', IsHSProjection (E i) := fun i hi => hE i ((h i).2 hi)
  have hc' : ∀ i ∈ l', ∀ k ∈ l', ∀ X, E i (E k X) = E k (E i X) := fun i hi k hk => hc i ((h i).2 hi) k ((h k).2 hk)
  have h1 := isHSProjection_listComp hE hc
  have h2 := isHSProjection_listComp hE' hc'
  -- the two projections have the same fixed points
  have hfix : ∀ X, listComp E l X = X ↔ listComp E l' X = X := fun X => by
    rw [listComp_eq_self_iff hE hc, listComp_eq_self_iff hE' hc']
    exact forall_congr' fun i => imp_congr_left (h i)
  refine LinearMap.ext fun X => ?_
  rw [← h2.comp_eq_of_comp_eq h1 (fun Y => (hfix _).1 (h1.idem Y)) X]
  exact (hfix _).2 (h2.idem X)

omit [Fintype ι] in
/-- For commuting maps the composition along a list does not depend on the order of the list. -/
theorem foldl_eq_listComp {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (h : ∀ i ∈ l, ∀ j ∈ l, ∀ X, E i (E j X) = E j (E i X)) (X : Matrix ι ι ℂ) :
    l.foldl (fun Y i => E i Y) X = listComp E l X := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih fun a ha b hb => h a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb),
      listComp_cons, comm_listComp fun j hj => h i List.mem_cons_self j (List.mem_cons_of_mem i hj)]

end Matrix

end Rqc

end
