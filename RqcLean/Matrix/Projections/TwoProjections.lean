import RqcLean.Matrix.Projections.TwoLayers

/-!
# Two projections: the gap of the sum of the complements and the norm of the product

Let `A`, `B`, `F` be symmetric projections on a complex inner product space such that `A` and `B` fix the range of `F`.
By `symProj_two_layer_gap`, `‖A B − F‖ ≤ c` implies `(1 − A) + (1 − B) ≥ (1 − c) (1 − F)`. This file proves the
converse, so the two statements are equivalent for every `c ≥ 0`.

## Main results

* **`symProj_norm_le_of_two_layer_gap`**: `(1 − A) + (1 − B) ≥ (1 − c) (1 − F)` with `c ≥ 0` implies `‖A B − F‖ ≤ c`;
* `symProj_two_layer_gap_le_one`: if `(1 − A) + (1 − B) ≥ Δ (1 − F)` and `A ≠ F`, then `Δ ≤ 1`;
* `hs_norm_le_of_two_layer_gap`, `hs_two_layer_gap_le_one`: the same for Hilbert–Schmidt projections on matrices;
* `hsRe_comp_swap_le`: on a subspace that `A` and `B` preserve, a bound on `‖A B Y‖` also holds for `‖B A Y‖`;
* `hsRe_sandwich_le_of_two_layers`: `‖(A B − F) X‖² ≤ C ‖X‖²` implies `⟨X, A B A X⟩ ≤ C ⟨X, X⟩ + (1 − C) ⟨X, F X⟩`.

For the first result let `b = (B − F) x` and `a = A b = (A B − F) x`. The gap inequality for the vector
`‖a‖ b + ‖b‖ a` gives `‖a‖ + ‖b‖ ≤ (1 + c) ‖b‖`.
-/

noncomputable section

namespace Rqc

section Projections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A B F : V →ₗ[ℂ] V}

/-- Let `A` and `B` be symmetric projections and let `y = ‖A b‖ b + ‖b‖ A b` for a vector `b` with `B b = b`. If
`‖A y‖² + ‖B y‖² ≤ (1 + c) ‖y‖²` and `c ≥ 0`, then `‖A b‖ ≤ c ‖b‖`. -/
theorem symProj_norm_le_of_test_vector (hA : A.IsSymmetricProjection) (hB : B.IsSymmetricProjection) {c : ℝ}
    (hc : 0 ≤ c) {b : V} (hb : B b = b)
    (h : ‖A ((‖A b‖ : ℂ) • b + (‖b‖ : ℂ) • A b)‖ ^ 2 + ‖B ((‖A b‖ : ℂ) • b + (‖b‖ : ℂ) • A b)‖ ^ 2 ≤
      (1 + c) * ‖(‖A b‖ : ℂ) • b + (‖b‖ : ℂ) • A b‖ ^ 2) : ‖A b‖ ≤ c * ‖b‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = (‖A b‖ : ℂ) • b + (‖b‖ : ℂ) • A b := ⟨_, rfl⟩
  rw [← hy] at h
  have hbb : (inner ℂ b b).re = ‖b‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) b
  have haa : (inner ℂ (A b) (A b)).re = ‖A b‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (A b)
  have hba : (inner ℂ b (A b)).re = ‖A b‖ ^ 2 := symProj_re_inner hA b
  have hab : (inner ℂ (A b) b).re = ‖A b‖ ^ 2 := by rw [hA.isSymmetric, hba]
  -- the three norms
  have hAy : ‖A y‖ = (‖A b‖ + ‖b‖) * ‖A b‖ := by
    have e : A y = ((‖A b‖ + ‖b‖ : ℝ) : ℂ) • A b := by
      rw [hy, map_add, map_smul, map_smul, symProj_idem hA, ← add_smul, Complex.ofReal_add]
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hyb : (inner ℂ b y).re = ‖A b‖ * ‖b‖ * (‖A b‖ + ‖b‖) := by
    rw [hy, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hbb, hba]
    ring
  have hya : (inner ℂ (A b) y).re = ‖A b‖ ^ 2 * (‖A b‖ + ‖b‖) := by
    rw [hy, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hab, haa]
    ring
  have hyy : ‖y‖ ^ 2 = 2 * ‖A b‖ ^ 2 * ‖b‖ * (‖A b‖ + ‖b‖) := by
    have e : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [← e]
    nth_rewrite 1 [hy]
    rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hyb, hya]
    ring
  have hBy : ‖A b‖ * ‖b‖ * (‖A b‖ + ‖b‖) ≤ ‖b‖ * ‖B y‖ := by
    have e : inner ℂ b y = inner ℂ b (B y) := by rw [← hB.isSymmetric, hb]
    rw [← hyb, e]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  rcases (norm_nonneg (A b)).eq_or_lt with h0 | ha
  · rw [← h0]
    positivity
  have hb0 : 0 < ‖b‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0, map_zero, norm_zero] at ha
    exact lt_irrefl _ ha
  have hBy' : ‖A b‖ * (‖A b‖ + ‖b‖) ≤ ‖B y‖ := le_of_mul_le_mul_left (by linarith only [hBy]) hb0
  have h2 := pow_le_pow_left₀ (by positivity) hBy' 2
  rw [hAy, hyy] at h
  have hp : 0 < 2 * ‖A b‖ ^ 2 * (‖A b‖ + ‖b‖) := by positivity
  have h3 : ‖A b‖ + ‖b‖ ≤ (1 + c) * ‖b‖ := le_of_mul_le_mul_left (by linarith only [h, h2]) hp
  linarith only [h3]

/-- **The norm of the product from the gap.** Let `A`, `B`, `F` be symmetric projections such that `A` and `B` fix the
range of `F`. If `(1 − A) + (1 − B) ≥ (1 − c) (1 − F)` with `c ≥ 0`, then `‖A B − F‖ ≤ c`. -/
theorem symProj_norm_le_of_two_layer_gap (hA : A.IsSymmetricProjection) (hB : B.IsSymmetricProjection)
    (hF : F.IsSymmetricProjection) (hFfix : ∀ x, F x = x → A x = x ∧ B x = x) {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ x, (1 - c) * (inner ℂ x (x - F x)).re ≤ (inner ℂ x (x - A x)).re + (inner ℂ x (x - B x)).re) (x : V) :
    ‖A (B x) - F x‖ ≤ c * ‖x‖ := by
  obtain ⟨hAF, hBF⟩ := hFfix (F x) (symProj_idem hF x)
  obtain ⟨b, hb⟩ : ∃ b, b = B x - F x := ⟨_, rfl⟩
  have hBb : B b = b := by rw [hb, map_sub, symProj_idem hB, hBF]
  have hAb : A b = A (B x) - F x := by rw [hb, map_sub, hAF]
  have hFb : F b = 0 := by
    rw [hb, map_sub, symProj_comp_eq_of_fixed hB hF (fun z hz => (hFfix z hz).2), symProj_idem hF, sub_self]
  have hFA : F (A b) = 0 := by rw [symProj_comp_eq_of_fixed hA hF (fun z hz => (hFfix z hz).1), hFb]
  have hle : ‖b‖ ≤ ‖x‖ := by
    have h1 := symProj_norm_sq_sub hB (x - F x)
    have e : B (x - F x) = b := by rw [map_sub, hBF, hb]
    rw [e] at h1
    have h2 : ‖b‖ ≤ ‖x - F x‖ :=
      le_of_sq_le_sq (by linarith only [h1, sq_nonneg ‖x - F x - b‖]) (norm_nonneg _)
    exact h2.trans (symProj_norm_sub_le hF x)
  rw [← hAb]
  refine (symProj_norm_le_of_test_vector hA hB hc hBb ?_).trans (mul_le_mul_of_nonneg_left hle hc)
  have h := hgap ((‖A b‖ : ℂ) • b + (‖b‖ : ℂ) • A b)
  rw [symProj_re_inner_sub hF, symProj_re_inner_sub hA, symProj_re_inner_sub hB, symProj_norm_sq_sub hA,
    symProj_norm_sq_sub hB, map_add F, map_smul, map_smul, hFb, hFA, smul_zero, smul_zero, add_zero, sub_zero] at h
  linarith only [h]

/-- Let `A`, `B`, `F` be symmetric projections such that `A` fixes the range of `F` and `A ≠ F`. If
`(1 − A) + (1 − B) ≥ Δ (1 − F)`, then `Δ ≤ 1`. -/
theorem symProj_two_layer_gap_le_one (hA : A.IsSymmetricProjection) (hB : B.IsSymmetricProjection)
    (hF : F.IsSymmetricProjection) (hFfix : ∀ x, F x = x → A x = x) {Δ : ℝ}
    (hgap : ∀ x, Δ * (inner ℂ x (x - F x)).re ≤ (inner ℂ x (x - A x)).re + (inner ℂ x (x - B x)).re)
    (hne : ∃ x, A x ≠ F x) : Δ ≤ 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ : ∃ y, y = A x - F x := ⟨_, rfl⟩
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (by rw [hy]; exact sub_ne_zero.2 hx)
  have hAy : A y = y := by rw [hy, map_sub, symProj_idem hA, hFfix _ (symProj_idem hF x)]
  have hFy : F y = 0 := by rw [hy, map_sub, symProj_comp_eq_of_fixed hA hF hFfix, symProj_idem hF, sub_self]
  have h := hgap y
  rw [symProj_re_inner_sub hF, symProj_re_inner_sub hA, symProj_re_inner_sub hB, symProj_norm_sq_sub hB, hAy, hFy,
    sub_self, sub_zero, norm_zero] at h
  refine le_of_mul_le_mul_right ?_ (pow_pos hy0 2)
  linarith only [h, sq_nonneg ‖B y‖]

end Projections

/-! ### Hilbert–Schmidt projections on matrices -/

section Matrices

variable {ι : Type*} [Fintype ι] {A B F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

/-- **The norm of the product from the gap, for matrices.** Let `A`, `B`, `F` be Hilbert–Schmidt projections such that
`A` and `B` fix the range of `F`. If `(1 − A) + (1 − B) ≥ (1 − c) (1 − F)` for the pairing `re tr(Xᴴ Y)`, with `c ≥ 0`,
then `‖(A B − F) X‖ ≤ c ‖X‖` for every `X`. -/
theorem hs_norm_le_of_two_layer_gap (hA : IsHSProjection A) (hB : IsHSProjection B) (hF : IsHSProjection F)
    (hFfix : ∀ X, F X = X → A X = X ∧ B X = X) {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ X, (1 - c) * hsRe X (X - F X) ≤ hsRe X (X - A X) + hsRe X (X - B X)) (X : Matrix ι ι ℂ) :
    hsRe (A (B X) - F X) (A (B X) - F X) ≤ c ^ 2 * hsRe X X := by
  have h := symProj_norm_le_of_two_layer_gap hA.isSymmetricProjection_hsOp hB.isSymmetricProjection_hsOp
    hF.isSymmetricProjection_hsOp (fun x hx => ?_) hc (fun x => ?_) (vecE X)
  · rw [hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub] at h
    rw [← norm_sq_vecE, ← norm_sq_vecE, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] at hx ⊢
    exact hFfix Y hx
  · obtain ⟨Y, rfl⟩ := vecE.surjective x
    simpa only [re_inner_vecE_sub_hsOp] using hgap Y

/-- Let `A`, `B`, `F` be Hilbert–Schmidt projections such that `A` fixes the range of `F` and `A ≠ F`. If
`(1 − A) + (1 − B) ≥ Δ (1 − F)` for the pairing `re tr(Xᴴ Y)`, then `Δ ≤ 1`. -/
theorem hs_two_layer_gap_le_one (hA : IsHSProjection A) (hB : IsHSProjection B) (hF : IsHSProjection F)
    (hFfix : ∀ X, F X = X → A X = X) {Δ : ℝ}
    (hgap : ∀ X, Δ * hsRe X (X - F X) ≤ hsRe X (X - A X) + hsRe X (X - B X)) (hne : ∃ X, A X ≠ F X) : Δ ≤ 1 := by
  obtain ⟨X, hX⟩ := hne
  refine symProj_two_layer_gap_le_one hA.isSymmetricProjection_hsOp hB.isSymmetricProjection_hsOp
    hF.isSymmetricProjection_hsOp (fun x hx => ?_) (fun x => ?_)
    ⟨vecE X, by simpa only [hsOp_vecE, ne_eq, EmbeddingLike.apply_eq_iff_eq] using hX⟩
  · obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] at hx ⊢
    exact hFfix Y hx
  · obtain ⟨Y, rfl⟩ := vecE.surjective x
    simpa only [re_inner_vecE_sub_hsOp] using hgap Y

/-- **Exchange of two projections.** Let the projections `A` and `B` preserve the subspace `S`. If
`‖A B Y‖² ≤ C ‖Y‖²` for all `Y ∈ S`, then `‖B A Y‖² ≤ C ‖Y‖²` for all `Y ∈ S`. -/
theorem hsRe_comp_swap_le {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hA : IsHSProjection A) (hB : IsHSProjection B)
    {S : Submodule ℂ (Matrix ι ι ℂ)} (hSA : ∀ Y ∈ S, A Y ∈ S) (hSB : ∀ Y ∈ S, B Y ∈ S) {C : ℝ}
    (h : ∀ Y ∈ S, hsRe (A (B Y)) (A (B Y)) ≤ C * hsRe Y Y) {Y : Matrix ι ι ℂ} (hY : Y ∈ S) :
    hsRe (B (A Y)) (B (A Y)) ≤ C * hsRe Y Y := by
  have hW := h _ (hSB _ (hSA _ hY))
  rw [hB.idem] at hW
  have h2 := sq_hsRe_le_mul Y (A (B (A Y)))
  rw [hsRe_sandwich_eq hA hB] at h2
  have h0 : 0 ≤ C * hsRe Y Y := (hsRe_self_nonneg _).trans (h Y hY)
  have h4 := hsRe_self_nonneg Y
  rcases (hsRe_self_nonneg (B (A Y))).eq_or_lt with h3 | h3
  · rwa [← h3]
  · refine le_of_mul_le_mul_right ?_ h3
    have h5 := mul_le_mul_of_nonneg_left hW h4
    linarith only [h2, h5]

/-- Let `A`, `B`, `G` be projections such that `A` and `B` fix the range of `G`. If `‖(A B - G) X‖² ≤ C ‖X‖²` for all
`X`, then `⟨X, A B A X⟩ ≤ C ⟨X, X⟩ + (1 - C) ⟨X, G X⟩` for all `X`. -/
theorem hsRe_sandwich_le_of_two_layers {A B G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hA : IsHSProjection A)
    (hB : IsHSProjection B) (hG : IsHSProjection G) (hAG : ∀ X, A (G X) = G X) (hBG : ∀ X, B (G X) = G X) {C : ℝ}
    (h : ∀ X, hsRe (A (B X) - G X) (A (B X) - G X) ≤ C * hsRe X X) (X : Matrix ι ι ℂ) :
    hsRe X (A (B (A X))) ≤ C * hsRe X X + (1 - C) * hsRe X (G X) := by
  have hGA : ∀ Y, G (A Y) = G Y := hA.comp_eq_of_comp_eq hG hAG
  have hGB : ∀ Y, G (B Y) = G Y := hB.comp_eq_of_comp_eq hG hBG
  -- the bound on the kernel of `G`, for the other order of `A` and `B`
  have hY : X - G X ∈ LinearMap.ker G := by rw [LinearMap.mem_ker, map_sub, hG.idem, sub_self]
  have h1 := hsRe_comp_swap_le hA hB (S := LinearMap.ker G) (C := C)
    (fun Y hY => by rw [LinearMap.mem_ker, hGA]; exact hY) (fun Y hY => by rw [LinearMap.mem_ker, hGB]; exact hY)
    (fun Y hY => by
      have h' := h Y
      rwa [LinearMap.mem_ker.1 hY, sub_zero] at h') hY
  rw [map_sub, map_sub, hAG, hBG, ← hsRe_sub_proj hG X, hsRe_sub_right X, hsRe_sub_left, hsRe_sub_right, hsRe_sub_right]
    at h1
  have e1 : hsRe (B (A X)) (G X) = hsRe X (G X) := by
    rw [hsRe_hsProjection_symm hB, hBG, hsRe_hsProjection_symm hA, hAG]
  have e2 : hsRe (G X) (G X) = hsRe X (G X) := hsRe_proj_self hG X
  rw [hsRe_symm (G X) (B (A X)), e1, e2] at h1
  rw [hsRe_sandwich_eq hA hB]
  linarith only [h1]

end Matrices

end Rqc

end
