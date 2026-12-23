import PathGap.Sector.GramDefs

/-!
# The bound on the overlap for `q ≥ 4`

Main result: `PathGap.SectorGram.le_overlap_of_four_le`. If `q ≥ 4` and `L ≥ 8 q³ − 24`, then the relations
`SectorGram q L z` force `z ≤ q / (q² + 1)`.

Write `T = θ L` and let `P = My − T y`, `D = Mv − T v`, `R = Cv − T v` be the deviations of the images from their means.

* `QuarticBounds.variance_le`: the fourth-order bounds give `‖P‖², ‖D‖², ‖R‖² ≤ 5 T² / (2 q²)`.
* `SectorGram.sq_overlap_le`: the Cauchy–Schwarz inequality for `y − v` and `P − D` gives
  `2 T² z² ≤ (1 − z) ‖P − D‖²`.
* `SectorGram.scalar_ineq`: the cross terms evaluate `⟨P, D⟩`, which gives an inequality in `z`, `q` and `L` alone.
* `le_of_scalar_ineq`: that inequality fails for `q / (q² + 1) < z < 1`.
-/

noncomputable section

namespace PathGap

/-! ### Scalar inequalities -/

/-- The variance bound, relative to the squared mean `(θ L)²`. -/
theorem QuarticBounds.variance_le {Q L tS tA : ℝ} (hQ : 4 ≤ Q) (hL : 8 * Q ^ 3 - 24 ≤ L)
    (h : QuarticBounds Q (Q ^ 2) L tS tA) :
    varConst Q * (tS / (Q ^ 2 + 3) + tA / (Q ^ 2 - 3)) ≤ 5 / (2 * Q ^ 2) * (theta Q * L) ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hQ2 : 16 ≤ Q ^ 2 := by nlinarith
  have hQ3 : 64 ≤ Q ^ 3 := by nlinarith
  have hQ4 : 256 ≤ Q ^ 4 := by nlinarith
  have hL0 : 0 < L := by linarith
  have h1 : 0 < Q ^ 2 - 1 := by linarith
  have h3 : 0 < Q ^ 2 - 3 := by linarith
  have h4 : 0 < Q ^ 4 - 1 := by linarith
  have h9 : 0 < Q ^ 4 - 9 := by linarith
  have hK : 0 ≤ varConst Q := by unfold varConst; positivity
  have e1 : tS / (Q ^ 2 + 3) + tA / (Q ^ 2 - 3) = (Q ^ 2 * (tS + tA) + 3 * (tA - tS)) / (Q ^ 4 - 9) := by
    rw [div_add_div _ _ (by positivity) h3.ne', div_eq_div_iff (by positivity) h9.ne']
    ring
  have e2 : Q ^ 2 * (tS + tA) + 3 * (tA - tS)
      ≤ Q ^ 2 * boundOne Q (Q ^ 2) L + 3 * boundTwo Q (Q ^ 2) L := by
    have := mul_le_mul_of_nonneg_left h.one (by positivity : 0 ≤ Q ^ 2 / 4)
    linarith [h.two]
  have e3 : Q ^ 2 * boundOne Q (Q ^ 2) L + 3 * boundTwo Q (Q ^ 2) L
      = L * (L * (Q ^ 4 * (Q ^ 4 - 2) - 3) + (Q ^ 4 - 1) * (3 / 2 * Q ^ 7 - Q ^ 5 / 2 - 5 * Q ^ 3))
        / (Q ^ 2 * (Q ^ 4 - 1)) := by
    have h4' : (Q ^ 2) ^ 2 - 1 ≠ 0 := by rw [← pow_mul]; exact h4.ne'
    have h4'' := h4.ne'
    unfold boundOne boundTwo kappa gammaC
    field_simp
    ring
  have e4 : L * (Q ^ 4 * (Q ^ 4 - 2) - 3) + (Q ^ 4 - 1) * (3 / 2 * Q ^ 7 - Q ^ 5 / 2 - 5 * Q ^ 3)
      ≤ 5 / 4 * Q ^ 4 * L * (Q ^ 4 - 9) := by
    have hp : (Q ^ 4 - 1) * (6 * Q ^ 3 - 2 * Q) ≤ (8 * Q ^ 3 - 24) * (Q ^ 4 - 37) := by
      obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ Q = t + 4 := ⟨Q - 4, by linarith, by ring⟩
      rw [← sub_nonneg]
      ring_nf
      positivity
    have hp2 := hp.trans (mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ Q ^ 4 - 37))
    have hp3 := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ Q ^ 4 / 4)
    have hp4 : 0 ≤ (Q ^ 4 - 1) * (5 * Q ^ 3) := by positivity
    linarith
  calc varConst Q * (tS / (Q ^ 2 + 3) + tA / (Q ^ 2 - 3))
      ≤ varConst Q * (L * (5 / 4 * Q ^ 4 * L * (Q ^ 4 - 9)) / (Q ^ 2 * (Q ^ 4 - 1)) / (Q ^ 4 - 9)) := by
        rw [e1]
        refine mul_le_mul_of_nonneg_left ?_ hK
        refine div_le_div_of_nonneg_right ((e2.trans e3.le).trans ?_) h9.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hL0.le) (by positivity)
    _ = 5 / (2 * Q ^ 2) * (theta Q * L) ^ 2 := by
        have h4f : Q ^ 4 - 1 = (Q ^ 2 - 1) * (Q ^ 2 + 1) := by ring
        have h1' := h1.ne'
        have h9' := h9.ne'
        unfold varConst theta
        rw [h4f]
        field_simp
        ring

/-- The scalar inequality for the overlap `z` fails above `Q / (Q² + 1)`. -/
theorem le_of_scalar_ineq {Q L z : ℝ} (hQ : 4 ≤ Q) (hL : 8 * Q ^ 3 - 24 ≤ L) (hz1 : z ≤ 1)
    (h : z ≤ (1 - z) * (5 / (2 * Q ^ 2) + 32 * (Q ^ 2 + 1) / (5 * Q ^ 2 * L) + 4 * Q * (Q ^ 2 + 1) / L * z)) :
    z ≤ Q / (Q ^ 2 + 1) := by
  have hQ0 : 0 < Q := by linarith
  have hQ3 : 64 ≤ Q ^ 3 := by nlinarith [sq_nonneg (Q - 4)]
  have hM : 0 < 8 * Q ^ 3 - 24 := by linarith
  by_contra! hlt
  have hr0 : 0 < Q / (Q ^ 2 + 1) := by positivity
  have hz0 : 0 < z := hr0.trans hlt
  set r := Q / (Q ^ 2 + 1) with hr
  set c := 4 * Q * (Q ^ 2 + 1) / (8 * Q ^ 3 - 24) with hc
  set b := 5 / (2 * Q ^ 2) + 32 * (Q ^ 2 + 1) / (5 * Q ^ 2 * (8 * Q ^ 3 - 24)) with hb
  have hc0 : 0 < c := by positivity
  have hb0 : 0 < b := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hM]
    nlinarith [mul_nonneg (sub_nonneg.2 hQ) (sq_nonneg Q)]
  have h2 : z ≤ (1 - z) * (b + c * z) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hb, hc]
    gcongr
  have h3 : (1 - r) * (b + c * r) ≤ r := by
    have e : r - (1 - r) * (b + c * r) = (10 * Q ^ 3 * (8 * Q ^ 3 - 24) * (Q ^ 2 + 1)
        - (Q ^ 2 + 1 - Q) * (25 * (8 * Q ^ 3 - 24) * (Q ^ 2 + 1) + 64 * (Q ^ 2 + 1) ^ 2
          + 40 * Q ^ 4 * (Q ^ 2 + 1))) / (10 * Q ^ 2 * (8 * Q ^ 3 - 24) * (Q ^ 2 + 1) ^ 2) := by
      have := hM.ne'
      rw [hr, hb, hc]
      generalize 8 * Q ^ 3 - 24 = M at *
      field_simp
      ring
    rw [← sub_nonneg, e]
    refine div_nonneg ?_ (by positivity)
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ Q = t + 4 := ⟨Q - 4, by linarith, by ring⟩
    ring_nf
    positivity
  have h4 : 0 < (z - r) * (1 - c + b + c * (z + r)) :=
    mul_pos (by linarith) (by nlinarith [mul_pos hc0 (add_pos hz0 hr0)])
  linarith

/-! ### From the Gram relations to the scalar inequality -/

section Gram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The squared deviation of `X` from `T w` for a unit vector `w` with `Re ⟨w, X⟩ = T`. -/
theorem norm_sub_smul_sq {w X : V} {T : ℝ} (hw : ‖w‖ = 1) (h : (inner ℂ w X).re = T) :
    ‖X - (T : ℂ) • w‖ ^ 2 = ‖X‖ ^ 2 - T ^ 2 := by
  have h' : (inner ℂ X w).re = T := by rw [← h]; exact inner_re_symm (𝕜 := ℂ) X w
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hw]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, h', Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
  ring

variable {q L z : ℝ} {y v My Cy Mv Cv : V} {tS tA tS' tA' : ℝ}

/-- The squared distance of the two unit vectors. -/
theorem SectorGram.norm_sub_sq (h : SectorGram q L z y v My Cy Mv Cv tS tA tS' tA') :
    ‖y - v‖ ^ 2 = 2 * (1 - z) := by
  rw [@_root_.norm_sub_sq ℂ, h.norm_y, h.norm_v, h.inner_y_v]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

/-- The overlap is smaller than one when `L > 0`: otherwise `y = v`, but `Mv` is orthogonal to `y` and not to `v`. -/
theorem SectorGram.lt_one (hL : 0 < L) (h : SectorGram q L z y v My Cy Mv Cv tS tA tS' tA') : z < 1 := by
  have h0 := h.norm_sub_sq
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg ‖y - v‖]) fun hz => ?_
  have hyv : y = v := by
    rw [hz, sub_self, mul_zero] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))
  have h1 := h.inner_v_Mv
  rw [← hyv, h.inner_y_Mv, Complex.zero_re] at h1
  have : 0 < theta q * L := by unfold theta; positivity
  linarith

/-- The Cauchy–Schwarz inequality for `y − v` and the difference of the two deviations. -/
theorem SectorGram.sq_overlap_le (h : SectorGram q L z y v My Cy Mv Cv tS tA tS' tA') :
    2 * (theta q * L) ^ 2 * z ^ 2
      ≤ (1 - z) * ‖(My - ((theta q * L : ℝ) : ℂ) • y) - (Mv - ((theta q * L : ℝ) : ℂ) • v)‖ ^ 2 := by
  set T := theta q * L with hT
  set N := (My - (T : ℂ) • y) - (Mv - (T : ℂ) • v) with hN
  have hvy : inner ℂ v y = (z : ℂ) := by rw [← inner_conj_symm, h.inner_y_v, Complex.conj_ofReal]
  have hvMy : inner ℂ v My = 0 := by rw [← inner_conj_symm, h.inner_My_v, map_zero]
  have hre : (inner ℂ (y - v) N).re = 2 * T * z := by
    rw [hN]
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, h.inner_y_v, hvy, hvMy, h.inner_y_Mv,
      inner_self_eq_norm_sq_to_K, h.norm_y, h.norm_v, Complex.sub_re, h.inner_y_My, h.inner_v_Mv, ← hT]
    simp
    ring
  have hcs : |2 * T * z| ≤ ‖y - v‖ * ‖N‖ := by
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow ‖y - v‖, h.norm_sub_sq] at h2
  linarith

/-- An inequality between `z`, `q` and `L` alone. -/
theorem SectorGram.scalar_ineq (hq : 4 ≤ q) (hL : 8 * q ^ 3 - 24 ≤ L)
    (h : SectorGram q L z y v My Cy Mv Cv tS tA tS' tA') (hz : z ≤ 1) :
    z ≤ (1 - z) * (5 / (2 * q ^ 2) + 32 * (q ^ 2 + 1) / (5 * q ^ 2 * L) + 4 * q * (q ^ 2 + 1) / L * z) := by
  have hq0 : 0 < q := by linarith
  have hq3 : 64 ≤ q ^ 3 := by nlinarith [sq_nonneg (q - 4)]
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < theta q * L := by unfold theta; positivity
  have hcs := h.sq_overlap_le
  have hP := norm_sub_smul_sq h.norm_y h.inner_y_My
  have hD := norm_sub_smul_sq h.norm_v h.inner_v_Mv
  have hR := norm_sub_smul_sq h.norm_v h.inner_v_Cv
  rw [h.norm_My] at hP
  rw [h.norm_Mv] at hD
  rw [h.norm_Cv] at hR
  have hv := h.quartic_v.variance_le hq hL
  have hP' := hP.trans_le (h.quartic_y.variance_le hq hL)
  have hD' := hD.trans_le hv
  have hR' := hR.trans_le hv
  have hTdef : theta q * L = L / (q ^ 2 + 1) := by unfold theta; ring
  set T := theta q * L with hT
  -- the deviation `R` in norm
  have hRn : ‖Cv - (T : ℂ) • v‖ ≤ 8 / (5 * q) * T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine hR'.trans ?_
    rw [mul_pow (8 / (5 * q)) T 2]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg q]
  -- the overlap of `y` with `Cv`
  have hW : T * z - 8 / (5 * q) * T ≤ (inner ℂ y Cv).re := by
    have e : (inner ℂ y (Cv - (T : ℂ) • v)).re = (inner ℂ y Cv).re - T * z := by
      rw [inner_sub_right, inner_smul_right, h.inner_y_v, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1 : |(inner ℂ y (Cv - (T : ℂ) • v)).re| ≤ ‖Cv - (T : ℂ) • v‖ := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [h.norm_y, one_mul]
    rw [e] at h1
    linarith [neg_abs_le ((inner ℂ y Cv).re - T * z)]
  -- the inner product of the deviations `P` and `D`
  have hPD : (inner ℂ (My - (T : ℂ) • y) (Mv - (T : ℂ) • v)).re
      = T ^ 2 * z - 4 / q * (L * z - (inner ℂ y Cv).re) := by
    have hc : (inner ℂ My Mv).re = -(4 / q) * (L * z - (inner ℂ y Cv).re) := by
      have e : (-(4 / q : ℂ) * (L * z - inner ℂ y Cv)) = ((-(4 / q) : ℝ) : ℂ) * (((L * z : ℝ) : ℂ) - inner ℂ y Cv) := by
        push_cast; ring
      rw [h.cross_My_Mv, e, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h.inner_y_v, h.inner_y_Mv,
      h.inner_My_v, Complex.sub_re, hc, Complex.conj_ofReal, mul_zero, Complex.zero_re, Complex.re_ofReal_mul,
      Complex.ofReal_re]
    ring
  rw [@_root_.norm_sub_sq ℂ, RCLike.re_to_complex, hPD] at hcs
  have hW2 := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 4 / q)
  have h1 : 2 * T ^ 2 * z ^ 2 ≤ (1 - z) * (2 * (5 / (2 * q ^ 2) * T ^ 2) - 2 * T ^ 2 * z
      + 2 * (4 / q * (L * z - (T * z - 8 / (5 * q) * T)))) :=
    hcs.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have e : 2 * (5 / (2 * q ^ 2) * T ^ 2) - 2 * T ^ 2 * z + 2 * (4 / q * (L * z - (T * z - 8 / (5 * q) * T)))
      = 2 * T ^ 2 * ((5 / (2 * q ^ 2) + 32 * (q ^ 2 + 1) / (5 * q ^ 2 * L) + 4 * q * (q ^ 2 + 1) / L * z) - z) := by
    rw [hTdef]
    field_simp
    ring
  rw [e, mul_left_comm] at h1
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  linarith

end Gram

/-- For `q ≥ 4` and `L ≥ 8 q³ − 24` the overlap `z` of two unit vectors that satisfy the relations `SectorGram q L z` is
at most `q / (q² + 1)`. The hypothesis `SectorGram` (which contains the fourth-order bounds, the second moments and the
cross terms) is not discharged here. -/
theorem SectorGram.le_overlap_of_four_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {q : ℕ}
    (hq : 4 ≤ q) {L z : ℝ} (hL : 8 * (q : ℝ) ^ 3 - 24 ≤ L) {y v My Cy Mv Cv : V} {tS tA tS' tA' : ℝ}
    (h : SectorGram q L z y v My Cy Mv Cv tS tA tS' tA') : z ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
  have hQ : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hL0 : 0 < L := by nlinarith [sq_nonneg ((q : ℝ) - 4), pow_le_pow_left₀ (by norm_num) hQ 3]
  have hz := (h.lt_one hL0).le
  exact le_of_scalar_ineq hQ hL hz (h.scalar_ineq hQ hL hz)

end PathGap

end
