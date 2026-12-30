import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmoothCaps

/-!
# Small components from light cones

If the cones of the last `s` steps satisfy `ConeLaw`, all components of the output of a smooth operator are small: the ones for
permutations that are through by the light cones, the others because a smooth operator has almost no Bell pairs.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

variable {n : ℕ}

/-- The squared norm of the reference part of the mixed operator. -/
theorem refNorm_mixRef_sq {q p p' : ℕ} (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α] (G : Matrix α α ℂ) :
    hsN G / Fintype.card (PReg n q p p' × Unit) = refNorm (pT (mixRef n q p p' G)) ^ 2 := by
  have hq0 : (0 : ℝ) < (q : ℝ) ^ ((p + p') * n) := pow_pos (Nat.cast_pos.2 (by omega)) _
  have h1 := hsN_traceOut_eq_refNorm hq (mixRef n q p p' G)
  rw [traceOut_mixRef hq] at h1
  have h2 : (Fintype.card (PReg n q p p' × Unit) : ℝ) = (q : ℝ) ^ ((p + p') * n) := by
    rw [Fintype.card_prod, Fintype.card_unit, mul_one, MatchAdd.RelaxAux.natCast_card_PReg]
  rw [h1, h2]
  field_simp

/-- **Small components from the light cones.** -/
theorem Circuit.smallComps_of_cones {𝒞 : Circuit n} {q p p' s J b M : ℕ} {κ x z Λ : ℝ} (hq : 1 ≤ q) (hκ : 0 < κ) (hx0 : 0 < x)
    (hx1 : x ≤ 1 / 2) (hκx : Real.exp 1 * κ ≤ x / 2)
    (h : ∀ B : Finset (Fin n), B.card ≤ J → ConeLaw (𝒞.many s) q p p' B b κ ((q : ℝ) ^ (2 * (p + p')) * x)⁻¹)
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hcM : (Real.log Λ + J * Real.log (1 / x)) / M ≤ x / 2) (hn : b * M + J + b * J ≤ n)
    (hz : 2 * ((q : ℝ) ^ (2 * (p + p')) * √(2 * x)) ≤ z) (hz1 : z ≤ 1)
    (hnt : 4 * Λ ^ 2 * ((q : ℝ) ^ (n - J))⁻¹ ≤ z ^ (2 * J)) : 𝒞.SmallComps q p p' s J z Λ := by
  intro α _ _ G Y hY π B hB
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq1]
  have hlx : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [le_div_iff₀ hx0]; linarith only [hx1])
  have hBJ : (B.card : ℝ) ≤ J := by exact_mod_cast hB
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hN0 : 0 ≤ refNorm (pT (mixRef n q p p' G)) := refNorm_nonneg _
  by_cases hπ : IsThrough p p' π
  · have h1 := compNorm_ch_le (M := M) hq hκ hx0 hx1 hκx (h B hB) (by linarith only [hΛ]) hM
      ((div_le_div_of_nonneg_right (by
        have := mul_le_mul_of_nonneg_right hBJ hlx
        linarith only [this]) (Nat.cast_nonneg M)).trans hcM)
      (by
        have h2 := Nat.mul_le_mul_left b hB
        omega) (le_refl ((q : ℝ) ^ (2 * (p + p')) * √(2 * x))) hY hπ
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hN0)
    have hw0 : 0 ≤ (q : ℝ) ^ (2 * (p + p')) * √(2 * x) := by positivity
    split_ifs with h0
    · rw [h0, pow_zero, mul_one]
    · refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg two_pos.le hw0) hz B.card)
      rw [mul_pow (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two h0) (pow_nonneg hw0 _)
  · rcases p with _ | r
    · exact absurd (fun c : Fin 0 => c.elim0) hπ
    rcases p' with _ | r'
    · exact absurd (fun c : Fin (r + 1) => (π (Fin.castAdd 0 c)).isLt) hπ
    have h1 := (hY.ch (𝒞.many s)).compNorm_notThrough_le hq hΛ hπ B
    rw [refNorm_mixRef_sq hq] at h1
    refine abs_le_of_sq_le_sq' (?_ : _ ≤ (_ : ℝ) ^ 2) ?_ |>.2
    · refine h1.trans ?_
      have h2 : ((q : ℝ) ^ (n - B.card))⁻¹ ≤ ((q : ℝ) ^ (n - J))⁻¹ :=
        inv_anti₀ (pow_pos hq0 _) (pow_le_pow_right₀ hq1 (by omega))
      have h3 : 4 * (Λ ^ 2 * ((q : ℝ) ^ (n - B.card))⁻¹) ≤ (if B.card = 0 then 2 else z ^ B.card) ^ 2 := by
        have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Λ ^ 2 by positivity)
        have h5 : z ^ (2 * J) ≤ (if B.card = 0 then 2 else z ^ B.card) ^ 2 := by
          split_ifs with h0
          · exact (pow_le_one₀ hz0.le hz1).trans (by norm_num)
          · rw [← pow_mul]
            exact pow_le_pow_of_le_one hz0.le hz1 (by omega)
        linarith only [h4, h5, hnt]
      have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (refNorm (pT (mixRef n q (r + 1) (r' + 1) G))))
      rw [mul_pow]
      linarith only [h6]
    · refine mul_nonneg ?_ hN0
      split_ifs
      · norm_num
      · positivity

end StrongKDesign.UnifAdd

end
