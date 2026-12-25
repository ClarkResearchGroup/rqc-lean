import RqcLean.Matrix.Projections.Chain

/-!
# A gap from the norm of a product of two layers

Let `P i` be finitely many symmetric projections on a finite-dimensional complex inner product space, split into two
classes such that projections of the same class commute. Let `A` and `B` be symmetric projections that fix the common
fixed vectors of the first and of the second class, and let `F` be a symmetric projection whose range is fixed by `A`
and by `B`. A bound on `‖A B − F‖` gives a lower bound on `Σᵢ (1 − Pᵢ)`.

## Main results

* `symProj_sum_ge_of_comm`: `Σᵢ (1 − Pᵢ) ≥ 1 − A` if the `Pᵢ` commute and `A` fixes their common fixed vectors;
* `symProj_two_layer_gap`: `(1 − A) + (1 − B) ≥ (1 − c) (1 − F)` if `‖A B − F‖ ≤ c`;
* **`gap_of_layer_norm`**: `Σᵢ (1 − Pᵢ) ≥ (1 − c) (1 − F)` if `‖A B − F‖ ≤ c`;
* **`hsGap_of_layer_norm`**: the same for Hilbert–Schmidt projections on matrices.
-/

noncomputable section

namespace Rqc

section Projections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- If the symmetric projections `Pᵢ` commute and the symmetric projection `A` fixes every common fixed vector, then
`Σᵢ (1 − Pᵢ) ≥ 1 − A`. -/
theorem symProj_sum_ge_of_comm [FiniteDimensional ℂ V] {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V} {A : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hA : A.IsSymmetricProjection)
    (hfix : ∀ x, (∀ i, P i x = x) → A x = x) (hcomm : ∀ i j, ∀ x, P i (P j x) = P j (P i x)) (x : V) :
    (inner ℂ x (x - A x)).re ≤ ∑ i, (inner ℂ x (x - P i x)).re := by
  classical
  have h := gap_of_sq_ge (c := 1) (complSum_isPositive hP) hA
    (fun x hx => hfix x (fixed_of_complSum_eq_zero hP hx)) (fun x => ?_) x
  · rwa [one_mul, re_inner_complSum] at h
  have hsq : ‖complSum P x‖ ^ 2 = ∑ i, ∑ j, (inner ℂ (x - P i x) (x - P j x)).re := by
    have h : (inner ℂ (complSum P x) (complSum P x)).re = ‖complSum P x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← h, complSum_apply, sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_sum, Complex.re_sum]
  rw [one_mul, re_inner_complSum, hsq]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : (inner ℂ (x - P i x) (x - P i x)).re = ‖x - P i x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [symProj_re_inner_sub (hP i), ← e]
  exact Finset.single_le_sum (f := fun j => (inner ℂ (x - P i x) (x - P j x)).re)
    (fun j _ => symProj_inner_sub_nonneg_of_comm (hP i) (hP j) (hcomm i j) x) (Finset.mem_univ i)

/-- If `A` fixes the range of `F`, then also `F A = F`: take adjoints. -/
theorem symProj_comp_eq_of_fixed {A F : V →ₗ[ℂ] V} (hA : A.IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (h : ∀ x, F x = x → A x = x) (x : V) : F (A x) = F x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [hF.isSymmetric, hA.isSymmetric, h _ (symProj_idem hF y), hF.isSymmetric]

/-- Let `A`, `B`, `F` be symmetric projections such that `A` and `B` fix the range of `F`. If `‖A B − F‖ ≤ c`, then
`(1 − A) + (1 − B) ≥ (1 − c) (1 − F)`. -/
theorem symProj_two_layer_gap {A B F : V →ₗ[ℂ] V} (hA : A.IsSymmetricProjection) (hB : B.IsSymmetricProjection)
    (hF : F.IsSymmetricProjection) (hFfix : ∀ x, F x = x → A x = x ∧ B x = x) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ x, ‖A (B x) - F x‖ ≤ c * ‖x‖) (x : V) :
    (1 - c) * (inner ℂ x (x - F x)).re ≤ (inner ℂ x (x - A x)).re + (inner ℂ x (x - B x)).re := by
  obtain ⟨hAF, hBF⟩ := hFfix (F x) (symProj_idem hF x)
  obtain ⟨y, hy⟩ : ∃ y, y = x - F x := ⟨_, rfl⟩
  have hFy : F y = 0 := by rw [hy, map_sub, symProj_idem hF, sub_self]
  have eA : x - A x = y - A y := by rw [hy, map_sub, hAF]; abel
  have eB : x - B x = y - B y := by rw [hy, map_sub, hBF]; abel
  rw [symProj_re_inner_sub hF, symProj_re_inner_sub hA, symProj_re_inner_sub hB, eA, eB, ← hy,
    symProj_norm_sq_sub hA, symProj_norm_sq_sub hB]
  -- the cross term: `⟨A y, B y⟩ = ⟨A y, A B (B y)⟩` and `F (B y) = 0`
  have hcross : (inner ℂ (A y) (B y)).re ≤ c * (‖A y‖ * ‖B y‖) := by
    have e : inner ℂ (A y) (B y) = inner ℂ (A y) (A (B (B y))) := by
      rw [← hA.isSymmetric, symProj_idem hA, symProj_idem hB]
    have h1 := hnorm (B y)
    rw [symProj_comp_eq_of_fixed hB hF (fun z hz => (hFfix z hz).2), hFy, sub_zero] at h1
    rw [e]
    calc (inner ℂ (A y) (A (B (B y)))).re ≤ ‖A y‖ * ‖A (B (B y))‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖A y‖ * (c * ‖B y‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = c * (‖A y‖ * ‖B y‖) := by ring
  have hadd : ‖A y + B y‖ ^ 2 = ‖A y‖ ^ 2 + 2 * (inner ℂ (A y) (B y)).re + ‖B y‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) (A y) (B y)
  have hS : ‖A y‖ ^ 2 + ‖B y‖ ^ 2 ≤ ‖y‖ * ‖A y + B y‖ := by
    rw [← symProj_re_inner hA, ← symProj_re_inner hB, ← Complex.add_re, ← inner_add_right]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  obtain ⟨S, hSdef⟩ : ∃ S, S = ‖A y‖ ^ 2 + ‖B y‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have h2 : ‖A y + B y‖ ^ 2 ≤ (1 + c) * S := by
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖A y‖ ‖B y‖) hc
    rw [hadd, hSdef]
    linarith only [this, hcross]
  have h3 : S ^ 2 ≤ ‖y‖ ^ 2 * ((1 + c) * S) := by
    rw [← hSdef] at hS
    refine (pow_le_pow_left₀ hS0 hS 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h4 : S ≤ (1 + c) * ‖y‖ ^ 2 := by
    rcases hS0.eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_of_mul_le_mul_left ?_ h
      linarith only [h3]
  linarith only [h4, hSdef]

/-- **Gap from the norm of a product of two layers.** Let `Pᵢ` be symmetric projections that commute within `{i | e i}`
and within `{i | ¬ e i}`. Let the symmetric projection `A` fix the common fixed vectors of the first class and `B` those
of the second class, and let `A` and `B` fix the range of the symmetric projection `F`. If `‖A B − F‖ ≤ c`, then
`Σᵢ (1 − Pᵢ) ≥ (1 − c) (1 − F)`. -/
theorem gap_of_layer_norm [FiniteDimensional ℂ V] {κ : Type*} [Fintype κ] {e : κ → Prop} [DecidablePred e]
    {P : κ → V →ₗ[ℂ] V} {A B F : V →ₗ[ℂ] V} (hP : ∀ i, (P i).IsSymmetricProjection) (hA : A.IsSymmetricProjection)
    (hB : B.IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hcommA : ∀ i j, e i → e j → ∀ x, P i (P j x) = P j (P i x))
    (hcommB : ∀ i j, ¬ e i → ¬ e j → ∀ x, P i (P j x) = P j (P i x))
    (hAfix : ∀ x, (∀ i, e i → P i x = x) → A x = x) (hBfix : ∀ x, (∀ i, ¬ e i → P i x = x) → B x = x)
    (hFfix : ∀ x, F x = x → A x = x ∧ B x = x) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ x, ‖A (B x) - F x‖ ≤ c * ‖x‖) (x : V) :
    (1 - c) * (inner ℂ x (x - F x)).re ≤ ∑ i, (inner ℂ x (x - P i x)).re := by
  refine (symProj_two_layer_gap hA hB hF hFfix hc hnorm x).trans ?_
  rw [← Fintype.sum_subtype_add_sum_subtype e]
  exact add_le_add
    (symProj_sum_ge_of_comm (P := fun i : {i // e i} => P i) (fun i => hP i) hA
      (fun y hy => hAfix y fun i hi => hy ⟨i, hi⟩) (fun i j => hcommA i j i.2 j.2) x)
    (symProj_sum_ge_of_comm (P := fun i : {i // ¬ e i} => P i) (fun i => hP i) hB
      (fun y hy => hBfix y fun i hi => hy ⟨i, hi⟩) (fun i j => hcommB i j i.2 j.2) x)

end Projections

/-! ### Hilbert–Schmidt projections on matrices -/

/-- **Gap from the norm of a product of two layers, for matrices.** Let `Eᵢ` be Hilbert–Schmidt projections that commute
within `{i | e i}` and within `{i | ¬ e i}`. Let the projection `A` fix the common fixed points of the first class and
`B` those of the second class, and let `A` and `B` fix the range of the projection `F`. If
`‖(A B − F) X‖ ≤ c ‖X‖` for every `X`, then `Σᵢ (1 − Eᵢ) ≥ (1 − c) (1 − F)` for the pairing `re tr(Xᴴ Y)`. -/
theorem hsGap_of_layer_norm {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] {e : κ → Prop} [DecidablePred e]
    {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {A B F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : ∀ i, IsHSProjection (E i)) (hA : IsHSProjection A) (hB : IsHSProjection B) (hF : IsHSProjection F)
    (hcommA : ∀ i j, e i → e j → ∀ X, E i (E j X) = E j (E i X))
    (hcommB : ∀ i j, ¬ e i → ¬ e j → ∀ X, E i (E j X) = E j (E i X))
    (hAfix : ∀ X, (∀ i, e i → E i X = X) → A X = X) (hBfix : ∀ X, (∀ i, ¬ e i → E i X = X) → B X = X)
    (hFfix : ∀ X, F X = X → A X = X ∧ B X = X) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ X, hsRe (A (B X) - F X) (A (B X) - F X) ≤ c ^ 2 * hsRe X X) (X : Matrix ι ι ℂ) :
    (1 - c) * hsRe X (X - F X) ≤ ∑ i, hsRe X (X - E i X) := by
  have h := gap_of_layer_norm (e := e) (P := fun i => hsOp (E i)) (A := hsOp A) (B := hsOp B) (F := hsOp F)
    (fun i => (hE i).isSymmetricProjection_hsOp) hA.isSymmetricProjection_hsOp hB.isSymmetricProjection_hsOp
    hF.isSymmetricProjection_hsOp ?_ ?_ ?_ ?_ ?_ hc ?_ (vecE X)
  · simpa only [re_inner_vecE_sub_hsOp] using h
  · intro i j hi hj x
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, hcommA i j hi hj]
  · intro i j hi hj x
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, hcommB i j hi hj]
  · intro x hx
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] at hx ⊢
    exact hAfix Y hx
  · intro x hx
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] at hx ⊢
    exact hBfix Y hx
  · intro x hx
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] at hx ⊢
    exact hFfix Y hx
  · intro x
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub, norm_sq_vecE, norm_sq_vecE]
    exact hnorm Y

end Rqc

end
