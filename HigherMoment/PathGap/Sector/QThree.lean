import PathGap.Sector.GramDefs

/-!
# The eigenvalue bound for `q = 3` and large Casimir eigenvalue

Main result: `SectorGram.lt_of_three`. If `q = 3` and `L ≥ 264`, the relations `SectorGram 3 L z` force `z < 3 / 10`.

Proof. Put `p₁ = 10 My / L - y`, `p₂ = 10 Cy / L - y`, `d₁ = 10 Mv / L - v`, `d₂ = 10 Cv / L - v`. The real part `Γ` of
the Gram matrix of `(y, v, p₁, p₂, d₁, d₂)` is positive semidefinite, and its entries are affine in seven unknowns
(`gram_form_nonneg`). Pairing `Γ` with two explicit positive definite rational matrices, written as sums of squares,
gives `certificate_zero` and `certificate_one`. Interpolated linearly in `τ = 264 / L ∈ (0, 1]` and combined with the
fourth-order bounds (`QuarticBounds.scaled`), they contradict `z ≥ 3 / 10` (`certificate_combine`).
-/

noncomputable section

namespace PathGap

/-- The squared norm of a real combination of six vectors, expanded in the real parts of their inner products. -/
theorem re_gram_six_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x₁ x₂ x₃ x₄ x₅ x₆ : V) (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    0 ≤ a₁ ^ 2 * (inner ℂ x₁ x₁).re + a₂ ^ 2 * (inner ℂ x₂ x₂).re + a₃ ^ 2 * (inner ℂ x₃ x₃).re +
      a₄ ^ 2 * (inner ℂ x₄ x₄).re + a₅ ^ 2 * (inner ℂ x₅ x₅).re + a₆ ^ 2 * (inner ℂ x₆ x₆).re +
      2 * a₁ * a₂ * (inner ℂ x₁ x₂).re + 2 * a₁ * a₃ * (inner ℂ x₁ x₃).re +
      2 * a₁ * a₄ * (inner ℂ x₁ x₄).re + 2 * a₁ * a₅ * (inner ℂ x₁ x₅).re +
      2 * a₁ * a₆ * (inner ℂ x₁ x₆).re + 2 * a₂ * a₃ * (inner ℂ x₂ x₃).re +
      2 * a₂ * a₄ * (inner ℂ x₂ x₄).re + 2 * a₂ * a₅ * (inner ℂ x₂ x₅).re +
      2 * a₂ * a₆ * (inner ℂ x₂ x₆).re + 2 * a₃ * a₄ * (inner ℂ x₃ x₄).re +
      2 * a₃ * a₅ * (inner ℂ x₃ x₅).re + 2 * a₃ * a₆ * (inner ℂ x₃ x₆).re +
      2 * a₄ * a₅ * (inner ℂ x₄ x₅).re + 2 * a₄ * a₆ * (inner ℂ x₄ x₆).re +
      2 * a₅ * a₆ * (inner ℂ x₅ x₆).re := by
  have S : ∀ x x' : V, (inner ℂ x x').re = (inner ℂ x' x).re := fun x x' => inner_re_symm (𝕜 := ℂ) x x'
  have h : 0 ≤ (inner ℂ
      ((a₁ : ℂ) • x₁ + (a₂ : ℂ) • x₂ + (a₃ : ℂ) • x₃ + (a₄ : ℂ) • x₄ + (a₅ : ℂ) • x₅ + (a₆ : ℂ) • x₆)
      ((a₁ : ℂ) • x₁ + (a₂ : ℂ) • x₂ + (a₃ : ℂ) • x₃ + (a₄ : ℂ) • x₄ + (a₅ : ℂ) • x₅ + (a₆ : ℂ) • x₆)).re :=
    inner_self_nonneg (𝕜 := ℂ)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_re,
    Complex.re_ofReal_mul] at h
  rw [S x₂ x₁, S x₃ x₁, S x₄ x₁, S x₅ x₁, S x₆ x₁, S x₃ x₂, S x₄ x₂, S x₅ x₂, S x₆ x₂, S x₄ x₃, S x₅ x₃, S x₆ x₃,
    S x₅ x₄, S x₆ x₄, S x₆ x₅] at h
  linarith only [h]

/-- The fourth-order bounds for `q = 3`, divided by `L²`, with `s = tS / (12 L²)`, `l = tA / (6 L²)` and `e = 1 / L`. -/
theorem QuarticBounds.scaled {L tS tA : ℝ} (hL : 0 < L) (h : QuarticBounds 3 (3 ^ 2) L tS tA) :
    12 * (tS / (12 * L ^ 2)) + 6 * (tA / (6 * L ^ 2)) ≤ 1 + 81 / 2 * L⁻¹ ∧
      15 * (tS / (12 * L ^ 2)) + 39 / 2 * (tA / (6 * L ^ 2)) ≤ 9 / 4 * (1 + 81 / 2 * L⁻¹) - 3 * L⁻¹ := by
  have h1 := h.one
  have h2 := h.two
  rw [boundOne] at h1 h2
  have hi : 0 ≤ (L⁻¹) ^ 2 := by positivity
  have hLi : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  constructor
  · have k := mul_le_mul_of_nonneg_right h1 hi
    have e1 : 12 * (tS / (12 * L ^ 2)) + 6 * (tA / (6 * L ^ 2)) = (tS + tA) * (L⁻¹) ^ 2 := by
      field_simp
    rw [e1]
    refine k.trans (le_of_eq ?_)
    linear_combination (L * L⁻¹ + 1 + 81 / 2 * L⁻¹) * hLi
  · have k := mul_le_mul_of_nonneg_right h2 hi
    have e1 : 15 * (tS / (12 * L ^ 2)) + 39 / 2 * (tA / (6 * L ^ 2)) =
        (((3 : ℝ) ^ 2 / 4 - 1) * tS + ((3 : ℝ) ^ 2 / 4 + 1) * tA) * (L⁻¹) ^ 2 := by
      field_simp
      ring
    rw [e1]
    refine k.trans (le_of_eq ?_)
    linear_combination (9 / 4 * (L * L⁻¹ + 1 + 81 / 2 * L⁻¹) - 3 * L⁻¹) * hLi

/-- The quadratic form of the real Gram matrix of `y`, `v` and the four normalised images, for `q = 3`, is nonnegative
on every real coefficient vector. Here `e = 1 / L`, `w = Re ⟨y, Cv⟩ / L`, `g = Re ⟨Cy, Cv⟩ / L²`, and `s, l, s', l'` are
the weights `tS / (12 L²)`, `tA / (6 L²)` for `v` and for `y`. -/
def FormNonneg (e z w g s l s' l' : ℝ) : Prop :=
  ∀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ,
    0 ≤ c₁ ^ 2 + c₂ ^ 2 + 2 * c₁ * c₂ * z - 2 * c₁ * c₅ * z - 2 * c₂ * c₃ * z +
        2 * (c₁ * c₆ + c₂ * c₄) * (10 * w - z) +
        (c₃ ^ 2 + c₄ ^ 2) * (160 / 81 * (s' + l')) + 2 * c₃ * c₄ * (160 / 81 * (s' - l')) +
        (c₅ ^ 2 + c₆ ^ 2) * (160 / 81 * (s + l)) + 2 * c₅ * c₆ * (160 / 81 * (s - l)) +
        2 * c₃ * c₅ * (z - 400 / 3 * e * (z - w)) +
        2 * (c₃ * c₆ + c₄ * c₅) * (100 * e * (32 / 3 * w - 4 / 3 * (z - w)) - 10 * w + z) +
        2 * c₄ * c₆ * (100 * g - 20 * w + z)

/-- The relations `SectorGram 3 L z` make the Gram form nonnegative. -/
theorem SectorGram.gram_form_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {L z : ℝ} {y v My Cy Mv Cv : V} {tS tA tS' tA' : ℝ} (hL : 0 < L)
    (h : SectorGram 3 L z y v My Cy Mv Cv tS tA tS' tA') {e w g s l s' l' : ℝ} (he : e = L⁻¹)
    (hw : w = (inner ℂ y Cv).re / L) (hg : g = (inner ℂ Cy Cv).re / L ^ 2)
    (hs : s = tS / (12 * L ^ 2)) (hl : l = tA / (6 * L ^ 2))
    (hs' : s' = tS' / (12 * L ^ 2)) (hl' : l' = tA' / (6 * L ^ 2)) :
    FormNonneg e z w g s l s' l' := by
  intro c₁ c₂ c₃ c₄ c₅ c₆
  have nn : ∀ x : V, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  have sy : ∀ x x' : V, (inner ℂ x x').re = (inner ℂ x' x).re := fun x x' => inner_re_symm (𝕜 := ℂ) x x'
  have m1 : -(4 / ((3 : ℝ) : ℂ)) = ((-4 / 3 : ℝ) : ℂ) := by push_cast; ring
  have m2 : 4 * (((3 : ℝ) : ℂ) ^ 2 - 1) / ((3 : ℝ) : ℂ) = ((32 / 3 : ℝ) : ℂ) := by push_cast; norm_num
  have m3 : 4 / ((3 : ℝ) : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; ring
  have rw' : (inner ℂ y Cv).re = L * w := by rw [hw]; field_simp
  have r₁₁ : (inner ℂ y y).re = 1 := by rw [nn, h.norm_y]; norm_num
  have r₂₂ : (inner ℂ v v).re = 1 := by rw [nn, h.norm_v]; norm_num
  have r₁₂ : (inner ℂ y v).re = z := by rw [h.inner_y_v, Complex.ofReal_re]
  have r₁₃ : (inner ℂ y My).re = L / 10 := by rw [h.inner_y_My, theta]; ring
  have r₁₄ : (inner ℂ y Cy).re = L / 10 := by rw [h.inner_y_Cy, theta]; ring
  have r₁₅ : (inner ℂ y Mv).re = 0 := by rw [h.inner_y_Mv, Complex.zero_re]
  have r₂₃ : (inner ℂ v My).re = 0 := by rw [sy, h.inner_My_v, Complex.zero_re]
  have r₂₄ : (inner ℂ v Cy).re = L * w := by rw [sy, h.inner_Cy_v, rw']
  have r₂₅ : (inner ℂ v Mv).re = L / 10 := by rw [h.inner_v_Mv, theta]; ring
  have r₂₆ : (inner ℂ v Cv).re = L / 10 := by rw [h.inner_v_Cv, theta]; ring
  have tS_eq : tS = 12 * L ^ 2 * s := by rw [hs]; field_simp
  have tA_eq : tA = 6 * L ^ 2 * l := by rw [hl]; field_simp
  have tS'_eq : tS' = 12 * L ^ 2 * s' := by rw [hs']; field_simp
  have tA'_eq : tA' = 6 * L ^ 2 * l' := by rw [hl']; field_simp
  have r₃₃ : (inner ℂ My My).re = L ^ 2 / 100 + 8 / 405 * L ^ 2 * (s' + l') := by
    have k := h.norm_My
    rw [tS'_eq, tA'_eq, theta, varConst] at k
    rw [nn]; linear_combination k
  have r₄₄ : (inner ℂ Cy Cy).re = L ^ 2 / 100 + 8 / 405 * L ^ 2 * (s' + l') := by
    have k := h.norm_Cy
    rw [tS'_eq, tA'_eq, theta, varConst] at k
    rw [nn]; linear_combination k
  have r₃₄ : (inner ℂ My Cy).re = L ^ 2 / 100 + 8 / 405 * L ^ 2 * (s' - l') := by
    have k := h.inner_My_Cy
    rw [tS'_eq, tA'_eq, theta, varConst] at k
    linear_combination k
  have r₅₅ : (inner ℂ Mv Mv).re = L ^ 2 / 100 + 8 / 405 * L ^ 2 * (s + l) := by
    have k := h.norm_Mv
    rw [tS_eq, tA_eq, theta, varConst] at k
    rw [nn]; linear_combination k
  have r₆₆ : (inner ℂ Cv Cv).re = L ^ 2 / 100 + 8 / 405 * L ^ 2 * (s + l) := by
    have k := h.norm_Cv
    rw [tS_eq, tA_eq, theta, varConst] at k
    rw [nn]; linear_combination k
  have r₅₆ : (inner ℂ Mv Cv).re = L ^ 2 / 100 + 8 / 405 * L ^ 2 * (s - l) := by
    have k := h.inner_Mv_Cv
    rw [tS_eq, tA_eq, theta, varConst] at k
    linear_combination k
  have r₃₅ : (inner ℂ My Mv).re = -4 / 3 * (L * z - L * w) := by
    rw [h.cross_My_Mv, m1, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, rw']
  have r₃₆ : (inner ℂ My Cv).re = 32 / 3 * (L * w) - 4 / 3 * (L * z - L * w) := by
    rw [h.cross_My_Cv, m2, m3, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, rw']
  have r₄₅ : (inner ℂ Cy Mv).re = 32 / 3 * (L * w) - 4 / 3 * (L * z - L * w) := by
    rw [h.cross_Cy_Mv, m2, m3, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, rw']
  have r₄₆ : (inner ℂ Cy Cv).re = L ^ 2 * g := by rw [hg]; field_simp
  have key := re_gram_six_nonneg y v My Cy Mv Cv (c₁ - c₃ - c₄) (c₂ - c₅ - c₆) (10 * c₃ / L) (10 * c₄ / L)
    (10 * c₅ / L) (10 * c₆ / L)
  rw [r₁₁, r₂₂, r₃₃, r₄₄, r₅₅, r₆₆, r₁₂, r₁₃, r₁₄, r₁₅, rw', r₂₃, r₂₄, r₂₅, r₂₆, r₃₄, r₃₅, r₃₆, r₄₅, r₄₆, r₅₆] at key
  refine key.trans (le_of_eq ?_)
  rw [he]
  field_simp
  ring

/-- The pairing of the Gram matrix with the first positive definite matrix. -/
theorem certificate_zero {e z w g s l s' l' : ℝ} (H : FormNonneg e z w g s l s' l') :
    0 ≤ 117 + 117 + (-172) * z + (486) * (-z) + (486) * (-z) +
        (-104) * (10 * w - z) +
        882 * (160 / 81 * (s' + l')) + (42) * (160 / 81 * (s' - l')) +
        882 * (160 / 81 * (s + l)) + (42) * (160 / 81 * (s - l)) +
        (-1540) * (z - 400 / 3 * e * (z - w)) +
        (-104) * (100 * e * (32 / 3 * w - 4 / 3 * (z - w)) - 10 * w + z) := by
  linear_combination 2000 * ((1/124000 : ℝ) * H 31 31 6 (-26) 6 (-26) +
    (1/141608000 : ℝ) * H 0 0 1142 1 1142 1 +
    (11921/913600 : ℝ) * H 0 0 0 1 0 1 +
    (1/812000 : ℝ) * H 203 (-203) (-480) 26 480 (-26) +
    (1/73026408000 : ℝ) * H 0 0 89934 22021 (-89934) (-22021) +
    (3966841/359736000 : ℝ) * H 0 0 0 1 0 (-1))

/-- The pairing of the Gram matrix with the second positive definite matrix. -/
theorem certificate_one {e z w g s l s' l' : ℝ} (H : FormNonneg e z w g s l s' l') :
    0 ≤ 14751 + 14751 + (-28908) * z + (69498) * (-z) + (69498) * (-z) +
        (3668) * (10 * w - z) +
        84150 * (160 / 81 * (s' + l')) + (4356) * (160 / 81 * (s' - l')) +
        84150 * (160 / 81 * (s + l)) + (4356) * (160 / 81 * (s - l)) +
        (-166716) * (z - 400 / 3 * e * (z - w)) +
        (-8712) * (100 * e * (32 / 3 * w - 4 / 3 * (z - w)) - 10 * w + z) := by
  linear_combination 198000 * ((1/117612000 : ℝ) * H 297 297 0 26 0 26 +
    (1/1000 : ℝ) * H 0 0 1 0 1 0 +
    (14617/14701500 : ℝ) * H 0 0 0 1 0 1 +
    (1/11565180000 : ℝ) * H 29205 (-29205) (-69498) (-1808) 69498 1808 +
    (1/46010855000 : ℝ) * H 0 0 14179 439 (-14179) (-439) +
    (4504877/6316744500 : ℝ) * H 0 0 0 1 0 (-1))

/-- The two certificates, interpolated in `τ = 264 e`, and the fourth-order bounds exclude `z ≥ 3 / 10`: the combination
of the hypotheses with the multipliers in the last step reads `0 ≤ -1`. -/
theorem certificate_combine {e z w g s l s' l' : ℝ} (H : FormNonneg e z w g s l s' l') (he : 0 ≤ e)
    (he' : 264 * e ≤ 1) (h₁ : 12 * s + 6 * l ≤ 1 + 81 / 2 * e)
    (h₂ : 15 * s + 39 / 2 * l ≤ 9 / 4 * (1 + 81 / 2 * e) - 3 * e)
    (h₁' : 12 * s' + 6 * l' ≤ 1 + 81 / 2 * e)
    (h₂' : 15 * s' + 39 / 2 * l' ≤ 9 / 4 * (1 + 81 / 2 * e) - 3 * e) : z < 3 / 10 := by
  by_contra! hz
  obtain ⟨t, rfl⟩ : ∃ t, e = t / 264 := ⟨264 * e, by ring⟩
  have ht : 0 ≤ t := by linarith only [he]
  have ht' : 0 ≤ 1 - t := by linarith only [he']
  have Z := sub_nonneg.2 hz
  have T₀ := mul_nonneg ht' (certificate_zero H)
  have T₁ := mul_nonneg ht (certificate_one H)
  have C₁ := add_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₁')
  have C₂ := add_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₂')
  have B₀ := mul_nonneg ht' ht'
  have B₁ := mul_nonneg ht ht'
  have B₂ := mul_nonneg ht ht
  have key : (0 : ℝ) ≤ -1 := by
    linear_combination T₀ + (1/99 : ℝ) * T₁ +
      (6020/81 : ℝ) * mul_nonneg ht' C₁ + (17810/243 : ℝ) * mul_nonneg ht C₁ +
      (560/9 : ℝ) * mul_nonneg ht' C₂ + (14360/243 : ℝ) * mul_nonneg ht C₂ +
      (57331/405 : ℝ) * B₀ + (2247038/13365 : ℝ) * B₁ + (776/81 : ℝ) * B₂ +
      (2684 : ℝ) * mul_nonneg B₀ Z + (530516/99 : ℝ) * mul_nonneg B₁ Z + (258400/99 : ℝ) * mul_nonneg B₂ Z
  linarith only [key]

/-- **The bound for `q = 3`.** If two unit vectors with overlap `z` satisfy the relations `SectorGram 3 L z` and
`L ≥ 264`, then `z < 3 / 10 = q / (q² + 1)`. -/
theorem SectorGram.lt_of_three {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {L z : ℝ} {y v My Cy Mv Cv : V} {tS tA tS' tA' : ℝ} (hL : 264 ≤ L)
    (h : SectorGram 3 L z y v My Cy Mv Cv tS tA tS' tA') : z < 3 / 10 := by
  have hL0 : 0 < L := by linarith only [hL]
  obtain ⟨p₁, p₂⟩ := h.quartic_v.scaled hL0
  obtain ⟨p₁', p₂'⟩ := h.quartic_y.scaled hL0
  have he : 264 * L⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv, div_le_one hL0]
  exact certificate_combine (h.gram_form_nonneg hL0 rfl rfl rfl rfl rfl rfl rfl) (inv_nonneg.2 hL0.le) he
    p₁ p₂ p₁' p₂'

end PathGap

end
