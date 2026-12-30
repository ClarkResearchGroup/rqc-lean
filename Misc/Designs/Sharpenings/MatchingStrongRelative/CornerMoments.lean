import Misc.Designs.Sharpenings.MatchingStrongRelative.GateField

/-!
# The moments of the one-qubit corner of a random two-qubit gate

`cornerMean κ` (`GateField.lean`) is the average of `(adj3 g)^{⊗κ}` over a Haar random gate `g`.

## Main results

* **`cornerMean_leading`**: let `x` be invariant under gates on one qubit, and let `w` be a word such that `x` and
  `cornerMean κ x` vanish at every other word `w' ≥ w`. Then `cornerMean κ x w = cornerRatio α β γ · x w`, where
  `α, β, γ` are halves of the numbers of letters of two kinds in `w`.
* **`re_sum_cornerMean_le`**: the norm of `cornerMean κ` is at most `siteMax |κ|`.
* **`integral_adj3_pow`**: `E (adj3 g 2 2)^(2K) = evenMax K / (2 K + 1)`.

## Proof of `cornerMean_leading`

Average `gateField κ x G` over a Gaussian matrix `G` in two ways. Since `G R(g)` has the law of `G`, the average is that of
`(wedge G₁)^{⊗κ} x` for the first three columns `G₁` of `G`. Write `G₁ = L R` with `L` lower triangular and `R` a rotation
of `ℝ³`, which fixes `x`; the entry at `w` is the product of the diagonal entries of `wedge L` times `x w`. On the other
hand `G = L R` with a rotation `R` of `ℝ⁶`, and `gateField κ x (topRows R) = cornerMean κ x`. Hence
`E_3 · x w = E_6 · cornerMean κ x w` with the moments of `integral_prod_diag`.
-/

open Matrix MeasureTheory
open scoped Kronecker ENNReal ComplexOrder

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open Rqc (firstQubit haarU haarι)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The number of letters `a` of `w`. -/
def letters (w : κ → Fin 3) (a : Fin 3) : ℕ := (Finset.univ.filter fun c => w c = a).card

omit [DecidableEq κ] in
theorem prod_letters (w : κ → Fin 3) (d : Fin 3 → ℝ) : ∏ c, d (w c) = ∏ a, d a ^ letters w a :=
  (Finset.prod_fiberwise' Finset.univ w d).symm.trans (Finset.prod_congr rfl fun a _ => Finset.prod_const (d a))

omit [DecidableEq κ] in
theorem letters_add (w : κ → Fin 3) : letters w 0 + letters w 1 + letters w 2 = Fintype.card κ := by
  have h := Finset.sum_fiberwise' Finset.univ w (fun _ : Fin 3 => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fin.sum_univ_three] at h
  exact h

/-! ## Minors of triangular and of orthogonal matrices -/

section Lower

variable {L : Matrix (Fin 3) (Fin 3) ℝ}

/-- The minors of a lower triangular matrix form an upper triangular matrix. -/
theorem wedge_lower_zero (hL : IsLower L) {a b : Fin 3} (hab : b < a) : wedge L a b = 0 := by
  have h1 : L 0 1 = 0 := hL 0 1 (by decide)
  have h2 : L 0 2 = 0 := hL 0 2 (by decide)
  have h3 : L 1 2 = 0 := hL 1 2 (by decide)
  have key : ∀ a b : Fin 3, b < a → (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
  rcases key a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change L 2 1 * L 0 2 - L 2 2 * L 0 1 = 0
    rw [h1, h2]
    ring
  · change L 0 1 * L 1 2 - L 0 2 * L 1 1 = 0
    rw [h1, h2]
    ring
  · change L 0 2 * L 1 0 - L 0 0 * L 1 2 = 0
    rw [h2, h3]
    ring

theorem wedge_lower_diag_zero (hL : IsLower L) : wedge L 0 0 = L 1 1 * L 2 2 := by
  have h3 : L 1 2 = 0 := hL 1 2 (by decide)
  change L 1 1 * L 2 2 - L 1 2 * L 2 1 = L 1 1 * L 2 2
  rw [h3]
  ring

theorem wedge_lower_diag_one (hL : IsLower L) : wedge L 1 1 = L 2 2 * L 0 0 := by
  have h2 : L 0 2 = 0 := hL 0 2 (by decide)
  change L 2 2 * L 0 0 - L 2 0 * L 0 2 = L 2 2 * L 0 0
  rw [h2]
  ring

theorem wedge_lower_diag_two (hL : IsLower L) : wedge L 2 2 = L 0 0 * L 1 1 := by
  have h1 : L 0 1 = 0 := hL 0 1 (by decide)
  change L 0 0 * L 1 1 - L 0 1 * L 1 0 = L 0 0 * L 1 1
  rw [h1]
  ring

end Lower

/-- For a lower triangular `L` the entry at `w` of `(wedge L)^{⊗κ} y` is a product of diagonal entries of `L`, if `y`
vanishes at all other words `w' ≥ w`. -/
theorem tensAct_wedge_lower {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsLower L) {y : (κ → Fin 3) → ℂ} {w : κ → Fin 3}
    (h : ∀ w', w ≤ w' → w' ≠ w → y w' = 0) : tensAct κ (wedge L) y w =
      ((L 0 0 ^ (letters w 1 + letters w 2) * L 1 1 ^ (letters w 0 + letters w 2) *
        L 2 2 ^ (letters w 0 + letters w 1) : ℝ) : ℂ) * y w := by
  have hsum : tensAct κ (wedge L) y w = ((∏ c, wedge L (w c) (w c) : ℝ) : ℂ) * y w := by
    unfold tensAct
    refine Finset.sum_eq_single w (fun w' _ hne => ?_) fun h0 => absurd (Finset.mem_univ w) h0
    by_cases hle : w ≤ w'
    · rw [h w' hle hne, mul_zero]
    · rw [Pi.le_def, not_forall] at hle
      obtain ⟨c, hc⟩ := hle
      have h1 : ∏ c, wedge L (w c) (w' c) = 0 :=
        Finset.prod_eq_zero (f := fun c => wedge L (w c) (w' c)) (Finset.mem_univ c) (wedge_lower_zero hL (not_le.1 hc))
      rw [h1, Complex.ofReal_zero, zero_mul]
  have hprod : ∏ c, wedge L (w c) (w c) = L 0 0 ^ (letters w 1 + letters w 2) * L 1 1 ^ (letters w 0 + letters w 2) *
      L 2 2 ^ (letters w 0 + letters w 1) := by
    refine (prod_letters w fun a => wedge L a a).trans ?_
    rw [Fin.prod_univ_three, wedge_lower_diag_zero hL, wedge_lower_diag_one hL, wedge_lower_diag_two hL]
    ring
  rw [hsum, hprod]

theorem wedge_one : wedge (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  have key : ∀ a b : Fin 3, (if a + 1 = b + 1 then (1 : ℤ) else 0) * (if a + 2 = b + 2 then (1 : ℤ) else 0) -
      (if a + 1 = b + 2 then (1 : ℤ) else 0) * (if a + 2 = b + 1 then (1 : ℤ) else 0) =
        if a = b then (1 : ℤ) else 0 := by decide
  ext a b
  have h := congrArg (Int.cast : ℤ → ℝ) (key a b)
  push_cast at h
  change (1 : Matrix (Fin 3) (Fin 3) ℝ) (a + 1) (b + 1) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (a + 2) (b + 2) -
    (1 : Matrix (Fin 3) (Fin 3) ℝ) (a + 1) (b + 2) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (a + 2) (b + 1) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
  simp only [Matrix.one_apply]
  exact h

theorem wedge_transpose (R : Matrix (Fin 3) (Fin 3) ℝ) : wedge Rᵀ = (wedge R)ᵀ := by
  ext a b
  change R (b + 1) (a + 1) * R (b + 2) (a + 2) - R (b + 2) (a + 1) * R (b + 1) (a + 2) =
    R (b + 1) (a + 1) * R (b + 2) (a + 2) - R (b + 1) (a + 2) * R (b + 2) (a + 1)
  ring

theorem det_wedge (R : Matrix (Fin 3) (Fin 3) ℝ) : (wedge R).det = R.det ^ 2 := by
  have e00 : wedge R 0 0 = R 1 1 * R 2 2 - R 1 2 * R 2 1 := rfl
  have e01 : wedge R 0 1 = R 1 2 * R 2 0 - R 1 0 * R 2 2 := rfl
  have e02 : wedge R 0 2 = R 1 0 * R 2 1 - R 1 1 * R 2 0 := rfl
  have e10 : wedge R 1 0 = R 2 1 * R 0 2 - R 2 2 * R 0 1 := rfl
  have e11 : wedge R 1 1 = R 2 2 * R 0 0 - R 2 0 * R 0 2 := rfl
  have e12 : wedge R 1 2 = R 2 0 * R 0 1 - R 2 1 * R 0 0 := rfl
  have e20 : wedge R 2 0 = R 0 1 * R 1 2 - R 0 2 * R 1 1 := rfl
  have e21 : wedge R 2 1 = R 0 2 * R 1 0 - R 0 0 * R 1 2 := rfl
  have e22 : wedge R 2 2 = R 0 0 * R 1 1 - R 0 1 * R 1 0 := rfl
  rw [Matrix.det_fin_three, Matrix.det_fin_three, e00, e01, e02, e10, e11, e12, e20, e21, e22]
  ring

/-- An invariant tensor is fixed by the minors of a rotation. -/
theorem tensAct_wedge_rotation {x : (κ → Fin 3) → ℂ} (hx : QubitInvariant κ x) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R * Rᵀ = 1) (hdet : R.det = 1) : tensAct κ (wedge R) x = x := by
  have h1 : wedge R * (wedge R)ᵀ = 1 := by rw [← wedge_transpose, ← wedge_mul, hR, wedge_one]
  have h2 : (wedge R).det = 1 := by rw [det_wedge, hdet, one_pow]
  obtain ⟨V, hV⟩ := exists_firstQubit h1 h2
  rw [← hV]
  exact hx V

theorem topRows_self (R : Matrix (Fin 3) (Fin 3) ℝ) : topRows le_rfl R = R := by
  ext i j
  rfl

/-! ## The leading entry -/

/-- **The leading entry.** -/
theorem cornerMean_leading {x : (κ → Fin 3) → ℂ} (hx : QubitInvariant κ x) {w : κ → Fin 3} {α β γ : ℕ}
    (hα : letters w 1 + letters w 2 = 2 * α) (hβ : letters w 0 + letters w 2 = 2 * β)
    (hγ : letters w 0 + letters w 1 = 2 * γ) (h : ∀ w', w ≤ w' → w' ≠ w → x w' = 0)
    (h' : ∀ w', w ≤ w' → w' ≠ w → cornerMean κ x w' = 0) :
    cornerMean κ x w = (cornerRatio α β γ : ℂ) * x w := by
  have h6 : ∫ M, gateField κ x (Matrix.of M) w ∂gaussMat 6 =
      ((rise 6 α * rise 5 β * rise 4 γ : ℝ) : ℂ) * cornerMean κ x w := by
    refine integral_eq_rise_mul (N := 6) (by norm_num) α β γ (F := fun M => gateField κ x M w)
      (c := cornerMean κ x w) fun L R hL hR hdet _ _ => ?_
    rw [gateField_mul_left, gateField_topRows κ x hR hdet, tensAct_wedge_lower hL h', hα, hβ, hγ]
  have h3 : ∫ M, tensAct κ (wedge (Matrix.of M)) x w ∂gaussMat 3 =
      ((rise 3 α * rise 2 β * rise 1 γ : ℝ) : ℂ) * x w := by
    refine integral_eq_rise_mul (N := 3) le_rfl α β γ (F := fun M => tensAct κ (wedge M) x w)
      (c := x w) fun L R hL hR hdet _ _ => ?_
    rw [topRows_self, wedge_mul, tensAct_mul, tensAct_wedge_rotation hx hR hdet, tensAct_wedge_lower hL h, hα, hβ, hγ]
  have heq : ((rise 6 α * rise 5 β * rise 4 γ : ℝ) : ℂ) * cornerMean κ x w =
      ((rise 3 α * rise 2 β * rise 1 γ : ℝ) : ℂ) * x w := by
    rw [← h6, ← h3]
    exact integral_gateField κ x w
  have p6 : rise 6 α ≠ 0 := (rise_pos (by norm_num) α).ne'
  have p5 : rise 5 β ≠ 0 := (rise_pos (by norm_num) β).ne'
  have p4 : rise 4 γ ≠ 0 := (rise_pos (by norm_num) γ).ne'
  have hratio : rise 6 α * rise 5 β * rise 4 γ * cornerRatio α β γ = rise 3 α * rise 2 β * rise 1 γ := by
    unfold cornerRatio
    field_simp
  have hne : ((rise 6 α * rise 5 β * rise 4 γ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero p6 p5) p4)
  refine mul_left_cancel₀ hne ?_
  rw [heq, ← mul_assoc, ← Complex.ofReal_mul, hratio]

/-! ## Parity -/

theorem tensAct_diagonal (s : Fin 3 → ℝ) (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) :
    tensAct κ (diagonal s) x w = ((∏ a, s a ^ letters w a : ℝ) : ℂ) * x w := by
  have hsum : tensAct κ (diagonal s) x w = ((∏ c, (diagonal s : Matrix (Fin 3) (Fin 3) ℝ) (w c) (w c) : ℝ) : ℂ) * x w := by
    unfold tensAct
    refine Finset.sum_eq_single w (fun w' _ hne => ?_) fun h0 => absurd (Finset.mem_univ w) h0
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
    have h1 : ∏ c, (diagonal s : Matrix (Fin 3) (Fin 3) ℝ) (w c) (w' c) = 0 :=
      Finset.prod_eq_zero (f := fun c => (diagonal s : Matrix (Fin 3) (Fin 3) ℝ) (w c) (w' c)) (Finset.mem_univ c)
        (diagonal_apply_ne s (Ne.symm hc))
    rw [h1, Complex.ofReal_zero, zero_mul]
  have hprod : ∏ c, (diagonal s : Matrix (Fin 3) (Fin 3) ℝ) (w c) (w c) = ∏ a, s a ^ letters w a :=
    (Finset.prod_congr rfl fun c _ => diagonal_apply_eq s (w c)).trans (prod_letters w s)
  rw [hsum, hprod]

theorem prod_sign_letters {x : (κ → Fin 3) → ℂ} (hx : QubitInvariant κ x) {w : κ → Fin 3} (hw : x w ≠ 0) {a b c : ℝ}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (habc : a * b * c = 1) :
    a ^ letters w 0 * b ^ letters w 1 * c ^ letters w 2 = 1 := by
  let s : Fin 3 → ℝ := ![a, b, c]
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hs : (fun i => s i * s i) = fun _ => (1 : ℝ) := by
    funext i
    rcases cases3 i with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hR : diagonal s * (diagonal s)ᵀ = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal, hs, diagonal_one]
  have hdet : (diagonal s).det = 1 := by
    rw [det_diagonal, Fin.prod_univ_three]
    exact habc
  obtain ⟨V, hV⟩ := exists_firstQubit hR hdet
  have h1 := congrFun (hx V) w
  rw [hV, tensAct_diagonal, Fin.prod_univ_three] at h1
  have h2 : ((a ^ letters w 0 * b ^ letters w 1 * c ^ letters w 2 : ℝ) : ℂ) * x w = 1 * x w := by
    rw [one_mul]
    exact h1
  exact Complex.ofReal_injective ((mul_right_cancel₀ hw h2).trans Complex.ofReal_one.symm)

/-- The rotations by `π` about the axes: an invariant tensor vanishes at `w` unless the three numbers of letters have the
same parity. -/
theorem even_letters_of_ne_zero {x : (κ → Fin 3) → ℂ} (hx : QubitInvariant κ x) {w : κ → Fin 3} (hw : x w ≠ 0) :
    Even (letters w 1 + letters w 2) ∧ Even (letters w 0 + letters w 2) ∧ Even (letters w 0 + letters w 1) := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  have h1 := prod_sign_letters hx hw (a := 1) (b := -1) (c := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := prod_sign_letters hx hw (a := -1) (b := 1) (c := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := prod_sign_letters hx hw (a := -1) (b := -1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [one_pow, one_mul, ← pow_add] at h1
  rw [one_pow, mul_one, ← pow_add] at h2
  rw [one_pow, mul_one, ← pow_add] at h3
  exact ⟨(neg_one_pow_eq_one_iff_even hne).1 h1, (neg_one_pow_eq_one_iff_even hne).1 h2,
    (neg_one_pow_eq_one_iff_even hne).1 h3⟩

/-! ## The norm -/

/-- The matrix entries of `cornerMean κ`. -/
def cornerKernel (w w' : κ → Fin 3) : ℝ := ∫ g, ∏ c, adj3 g (w c) (w' c) ∂haarι Two

omit [DecidableEq κ] in
theorem cornerKernel_comm (w w' : κ → Fin 3) : cornerKernel w w' = cornerKernel w' w := by
  have h1 : ∫ g, ∏ c, adj3 g⁻¹ (w c) (w' c) ∂haarι Two = ∫ g, ∏ c, adj3 g (w c) (w' c) ∂haarι Two :=
    integral_inv_eq_self (fun g : Rqc.UGι Two => ∏ c, adj3 g (w c) (w' c)) (haarι Two)
  refine h1.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
  change ∏ c, adj3 g⁻¹ (w c) (w' c) = ∏ c, adj3 g (w' c) (w c)
  rw [adj3_inv]
  rfl

theorem cornerMean_eq_sum (y : (κ → Fin 3) → ℂ) (w : κ → Fin 3) :
    cornerMean κ y w = ∑ w', (cornerKernel w w' : ℂ) * y w' := by
  have hi : ∀ w' : κ → Fin 3,
      Integrable (fun g : Rqc.UGι Two => ((∏ c, adj3 g (w c) (w' c) : ℝ) : ℂ) * y w') (haarι Two) := fun w' =>
    Rqc.integrable_of_continuous _ ((Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun c _ => continuous_adj3 (w c) (w' c))).mul continuous_const)
  have h1 : ∫ g : Rqc.UGι Two, ∑ w' : κ → Fin 3, ((∏ c, adj3 g (w c) (w' c) : ℝ) : ℂ) * y w' ∂haarι Two =
      ∑ w' : κ → Fin 3, ∫ g : Rqc.UGι Two, ((∏ c, adj3 g (w c) (w' c) : ℝ) : ℂ) * y w' ∂haarι Two :=
    integral_finsetSum _ fun w' _ => hi w'
  refine Eq.trans h1 (Finset.sum_congr rfl fun w' _ => ?_)
  rw [integral_mul_const, integral_complex_ofReal]
  rfl

theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

/-- `cornerMean κ` is self-adjoint and nonnegative. -/
theorem sum_star_mul_cornerMean (x y : (κ → Fin 3) → ℂ) :
    ∑ w, star (x w) * cornerMean κ y w = ∑ w, star (cornerMean κ x w) * y w := by
  have h1 : ∀ w, star (x w) * cornerMean κ y w = ∑ w', star (x w) * ((cornerKernel w w' : ℂ) * y w') := by
    intro w
    rw [cornerMean_eq_sum, Finset.mul_sum]
  have h2 : ∀ w, star (cornerMean κ x w) * y w = ∑ w', (star (x w') * (cornerKernel w w' : ℂ)) * y w := by
    intro w
    rw [cornerMean_eq_sum, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [star_mul, star_ofReal]
  rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_congr rfl fun w _ => h2 w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  rw [cornerKernel_comm w' w, mul_assoc]

/-- An eigenvalue is at most `siteMax |κ|`. -/
theorem eigenvalue_le_siteMax {v : (κ → Fin 3) → ℂ} (hv : v ≠ 0) {l : ℝ} (h : ∀ w, cornerMean κ v w = (l : ℂ) * v w) :
    l ≤ siteMax (Fintype.card κ) := by
  classical
  rcases le_or_gt l 0 with hl | hl
  · exact hl.trans (siteMax_pos _).le
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  -- `v` is invariant, as a multiple of an average
  have hinv : QubitInvariant κ v := by
    intro V
    funext w
    have h1 := congrFun (qubitInvariant_cornerMean κ v V) w
    have h2 : tensAct κ (adj3 (firstQubit V)) (cornerMean κ v) w = (l : ℂ) * tensAct κ (adj3 (firstQubit V)) v w := by
      unfold tensAct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [h w']
      ring
    rw [h2, h w] at h1
    exact mul_left_cancel₀ hl' h1
  -- a word of the support with the largest sum of its letters
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.1 hv
  obtain ⟨w, hwS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun w => v w ≠ 0)
    (fun w : κ → Fin 3 => ∑ c, (w c).val) ⟨w₀, Finset.mem_filter.2 ⟨Finset.mem_univ w₀, hw₀⟩⟩
  have hw : v w ≠ 0 := (Finset.mem_filter.1 hwS).2
  have hvan : ∀ w', w ≤ w' → w' ≠ w → v w' = 0 := by
    intro w' hle hne
    by_contra hw'
    have h1 : ∑ c, (w' c).val ≤ ∑ c, (w c).val := hmax w' (Finset.mem_filter.2 ⟨Finset.mem_univ w', hw'⟩)
    have h2 : ∃ c ∈ Finset.univ, (w c).val < (w' c).val := by
      by_contra hcon
      refine hne (funext fun c => le_antisymm (not_lt.1 fun hc => ?_) (hle c))
      exact hcon ⟨c, Finset.mem_univ c, Fin.lt_def.1 hc⟩
    have h3 : ∑ c, (w c).val < ∑ c, (w' c).val :=
      Finset.sum_lt_sum (fun c _ => Fin.le_def.1 (hle c)) h2
    exact absurd h1 (not_le.2 h3)
  have hvan' : ∀ w', w ≤ w' → w' ≠ w → cornerMean κ v w' = 0 := by
    intro w' hle hne
    rw [h w', hvan w' hle hne, mul_zero]
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩ := even_letters_of_ne_zero hinv hw
  have hlead := cornerMean_leading hinv (α := α) (β := β) (γ := γ) (by omega) (by omega) (by omega) hvan hvan'
  rw [h w] at hlead
  have hval : l = cornerRatio α β γ := Complex.ofReal_injective (mul_right_cancel₀ hw hlead)
  have hcard := letters_add w
  rw [hval]
  exact cornerRatio_le (by omega) (by omega) (by omega) (by omega)

/-- **The norm of the averaged corner.** An eigenvector with a nonzero eigenvalue is invariant. Take a word of its support
with the largest sum of its letters `0, 1, 2`; it satisfies the condition of `cornerMean_leading`. -/
theorem re_sum_cornerMean_le (x : (κ → Fin 3) → ℂ) :
    (∑ w, star (x w) * cornerMean κ x w).re ≤ siteMax (Fintype.card κ) * ∑ w, ‖x w‖ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = siteMax (Fintype.card κ) := ⟨_, rfl⟩
  rw [← hs]
  let A : Matrix (κ → Fin 3) (κ → Fin 3) ℂ :=
    Matrix.of fun w w' => (if w = w' then (s : ℂ) else 0) - (cornerKernel w w' : ℂ)
  have hmul : ∀ (y : (κ → Fin 3) → ℂ) (w : κ → Fin 3), (A *ᵥ y) w = (s : ℂ) * y w - cornerMean κ y w := by
    intro y w
    have h1 : ∑ w', (if w = w' then (s : ℂ) else 0) * y w' = (s : ℂ) * y w := by
      rw [Finset.sum_eq_single w (fun w' _ hne => by rw [ite_eq_right (Ne.symm hne), zero_mul])
        (fun h0 => absurd (Finset.mem_univ w) h0), ite_eq_left rfl]
    rw [cornerMean_eq_sum, ← h1, ← Finset.sum_sub_distrib]
    change ∑ w', ((if w = w' then (s : ℂ) else 0) - (cornerKernel w w' : ℂ)) * y w' = _
    exact Finset.sum_congr rfl fun w' _ => sub_mul _ _ _
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun w w' => ?_
    change star ((if w' = w then (s : ℂ) else 0) - (cornerKernel w' w : ℂ)) =
      (if w = w' then (s : ℂ) else 0) - (cornerKernel w w' : ℂ)
    rw [star_sub, star_ofReal, cornerKernel_comm w' w]
    by_cases hww : w = w'
    · rw [ite_eq_left hww, ite_eq_left hww.symm, star_ofReal]
    · rw [ite_eq_right hww, ite_eq_right (Ne.symm hww), star_zero]
  have hpos : A.PosSemidef := by
    refine hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
    change 0 ≤ hA.eigenvalues i
    have hv : (⇑(hA.eigenvectorBasis i) : (κ → Fin 3) → ℂ) ≠ 0 := by
      intro h0
      refine hA.eigenvectorBasis.orthonormal.ne_zero i ?_
      ext w
      exact congrFun h0 w
    have he : ∀ w, cornerMean κ (⇑(hA.eigenvectorBasis i)) w =
        ((s - hA.eigenvalues i : ℝ) : ℂ) * (hA.eigenvectorBasis i) w := by
      intro w
      have h1 := congrFun (hA.mulVec_eigenvectorBasis i) w
      rw [hmul, Pi.smul_apply, Complex.real_smul] at h1
      rw [Complex.ofReal_sub]
      linear_combination (-1 : ℂ) * h1
    have hle : s - hA.eigenvalues i ≤ s := (eigenvalue_le_siteMax hv he).trans_eq hs.symm
    linarith only [hle]
  have hval : star x ⬝ᵥ (A *ᵥ x) = ((s * ∑ w, ‖x w‖ ^ 2 : ℝ) : ℂ) - ∑ w, star (x w) * cornerMean κ x w := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    change ∑ w, star (x w) * (A *ᵥ x) w = _
    refine Finset.sum_congr rfl fun w _ => ?_
    have hn : ((‖x w‖ ^ 2 : ℝ) : ℂ) = star (x w) * x w := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hmul, hn]
    ring
  have h : 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := hpos.re_dotProduct_nonneg x
  rw [hval, Complex.sub_re, Complex.ofReal_re] at h
  linarith only [h]

/-! ## The moments of one entry -/

theorem adj3_firstQubit_two (V : Rqc.UG 2) : adj3 (firstQubit V) 2 2 = 2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1 := by
  have h1 : Rqc.halfPauli 2 * (firstQubit V : Matrix Two Two ℂ) * Rqc.halfPauli 2 * (firstQubit V : Matrix Two Two ℂ)ᴴ =
      (1 / 4 : ℂ) • ((Rqc.pauliMat 2 * ((V : Matrix (Fin 2) (Fin 2) ℂ) * Rqc.pauliMat 2 *
        (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change ((1 / 2 : ℂ) • (Rqc.pauliMat 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
      ((V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 / 2 : ℂ) • (Rqc.pauliMat 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
      ((V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = _
    have h4 : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
    rw [conjTranspose_kronecker, conjTranspose_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h2 : (Rqc.pauliMat 2 * ((V : Matrix (Fin 2) (Fin 2) ℂ) * Rqc.pauliMat 2 *
      (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)).trace = ((2 * (2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1) : ℝ) : ℂ) := by
    have h := Rqc.sum_signTwo_normSq 1 V
    simp only [one_mul] at h
    rw [Rqc.pauliMat_two, Rqc.trace_diagonal_mul_conj_diagonal, h]
  have h3 : (1 / 4 : ℂ) * (((2 * (2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1) : ℝ) : ℂ) * ((2 : ℕ) : ℂ)) =
      ((2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  change (Rqc.halfPauli 2 * (firstQubit V : Matrix Two Two ℂ) * Rqc.halfPauli 2 *
    (firstQubit V : Matrix Two Two ℂ)ᴴ).trace.re = _
  rw [h1, Matrix.trace_smul, Matrix.trace_kronecker, h2, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, h3, Complex.ofReal_re]

theorem lintegral_rowNormSq_pow (K : ℕ) :
    ∫⁻ V : Rqc.UG 2, ENNReal.ofReal (((2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1) ^ 2) ^ K) ∂haarU =
      ENNReal.ofReal (1 / (2 * K + 1)) := by
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (y ^ K) := (measurable_id.pow_const K).ennreal_ofReal
  have hg : Measurable fun w : Fin 2 → ℝ => ENNReal.ofReal (((2 * w 0 - 1) ^ 2) ^ K) :=
    hm.comp ((((measurable_pi_apply 0).const_mul 2).sub_const 1).pow_const 2)
  have h1 := Rqc.HC.lintegral_rowNormSq_haar 1 (fun w => ENNReal.ofReal (((2 * w 0 - 1) ^ 2) ^ K)) hg
  have h2 := Rqc.lintegral_simplexSet_one (fun a => ENNReal.ofReal (((2 * a - 1) ^ 2) ^ K))
  have h3 := Rqc.lintegral_two_mul_sub_one hm
  have h4 : ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((y ^ 2) ^ K) = ENNReal.ofReal (1 / (2 * K + 1)) := by
    have h5 := Rqc.lintegral_ofReal_rpow (a := ((2 * K : ℕ) : ℝ))
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
    have h6 : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    have h7 : ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((y ^ 2) ^ K) =
        ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (y ^ ((2 * K : ℕ) : ℝ)) := by
      refine lintegral_congr fun y => ?_
      rw [Real.rpow_natCast, pow_mul]
    rw [h7, h5, h6]
  refine h1.trans ?_
  rw [Nat.factorial_one, Nat.cast_one, one_mul]
  exact h2.trans (h3.trans h4)

/-- The third coordinate of a uniformly random unit vector in `ℝ³`: `adj3 V 2 2 = 2 |V 0 0|² - 1`, and `|V 0 0|²` is
uniform on `[0, 1]`. -/
theorem integral_adj3_firstQubit_pow (K : ℕ) :
    ∫ V, adj3 (firstQubit V) 2 2 ^ (2 * K) ∂haarU (d := 2) = 1 / (2 * K + 1) := by
  have hcont : Continuous fun V : Rqc.UG 2 => ((2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1) ^ 2) ^ K :=
    (((continuous_const.mul ((continuous_apply 0).comp (Rqc.HC.continuous_rowNormSq (k := 1)))).sub
      continuous_const).pow 2).pow K
  have h1 : ∫ V, adj3 (firstQubit V) 2 2 ^ (2 * K) ∂haarU (d := 2) =
      ∫ V : Rqc.UG 2, ((2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1) ^ 2) ^ K ∂haarU := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    change adj3 (firstQubit V) 2 2 ^ (2 * K) = ((2 * Rqc.HC.rowNormSq (k := 1) V 0 - 1) ^ 2) ^ K
    rw [adj3_firstQubit_two, pow_mul]
  have h0 : (0 : ℝ) ≤ 1 / (2 * K + 1) := by positivity
  rw [h1, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun V => pow_nonneg (sq_nonneg _) K)
    hcont.aestronglyMeasurable, lintegral_rowNormSq_pow, ENNReal.toReal_ofReal h0]

theorem firstQubit_mul_eq (U V : Rqc.UG 2) : firstQubit (U * V) = firstQubit U * firstQubit V := by
  refine Subtype.ext ?_
  change ((U : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    ((U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  rw [← mul_kronecker_mul, Matrix.mul_one]

/-- The tensor that is `1` at the constant word `2` and zero elsewhere. -/
def lastVec (κ : Type*) [Fintype κ] [DecidableEq κ] (w : κ → Fin 3) : ℂ := if w = fun _ => 2 then 1 else 0

theorem tensAct_lastVec (A : Matrix (Fin 3) (Fin 3) ℝ) (w : κ → Fin 3) :
    tensAct κ A (lastVec κ) w = ((∏ c, A (w c) 2 : ℝ) : ℂ) := by
  have h1 : tensAct κ A (lastVec κ) w = ((∏ c, A (w c) 2 : ℝ) : ℂ) * lastVec κ (fun _ => 2) := by
    unfold tensAct
    refine Finset.sum_eq_single (fun _ => 2) (fun w' _ hne => ?_) fun h0 => absurd (Finset.mem_univ _) h0
    have h2 : lastVec κ w' = 0 := ite_eq_right hne
    rw [h2, mul_zero]
  have h3 : lastVec κ (fun _ => 2) = 1 := ite_eq_left rfl
  rw [h1, h3, mul_one]

/-- The average of `(adj3 V)^{⊗κ}` over gates `V` on one qubit, applied to `lastVec κ`. -/
def qubitMean (κ : Type*) [Fintype κ] [DecidableEq κ] (w : κ → Fin 3) : ℂ :=
  ∫ V, tensAct κ (adj3 (firstQubit V)) (lastVec κ) w ∂haarU (d := 2)

theorem integrable_tensAct_firstQubit (w : κ → Fin 3) :
    Integrable (fun V : Rqc.UG 2 => tensAct κ (adj3 (firstQubit V)) (lastVec κ) w) (haarU (d := 2)) :=
  Rqc.integrable_of_continuous _ ((continuous_tensAct_adj3 κ (lastVec κ) w).comp Rqc.continuous_firstQubit)

theorem qubitInvariant_qubitMean : QubitInvariant κ (qubitMean κ) := by
  intro U
  funext w
  have h1 : tensAct κ (adj3 (firstQubit U)) (qubitMean κ) w =
      ∫ V, tensAct κ (adj3 (firstQubit U)) (tensAct κ (adj3 (firstQubit V)) (lastVec κ)) w ∂haarU (d := 2) :=
    tensAct_integral κ (adj3 (firstQubit U)) (fun w' => integrable_tensAct_firstQubit w') w
  have h2 : ∫ V, tensAct κ (adj3 (firstQubit U)) (tensAct κ (adj3 (firstQubit V)) (lastVec κ)) w ∂haarU (d := 2) =
      ∫ V, tensAct κ (adj3 (firstQubit (U * V))) (lastVec κ) w ∂haarU (d := 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    change tensAct κ (adj3 (firstQubit U)) (tensAct κ (adj3 (firstQubit V)) (lastVec κ)) w =
      tensAct κ (adj3 (firstQubit (U * V))) (lastVec κ) w
    rw [firstQubit_mul_eq, adj3_firstQubit_mul, tensAct_mul]
  rw [h1, h2]
  exact integral_mul_left_eq_self (fun V : Rqc.UG 2 => tensAct κ (adj3 (firstQubit V)) (lastVec κ) w) U

/-- The average over the gate absorbs the average over gates on one qubit. -/
theorem cornerMean_qubitMean (w : κ → Fin 3) : cornerMean κ (qubitMean κ) w = cornerMean κ (lastVec κ) w := by
  have h1 : ∀ g : Rqc.UGι Two, tensAct κ (adj3 g) (qubitMean κ) w =
      ∫ V, tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w ∂haarU (d := 2) := by
    intro g
    have h2 : tensAct κ (adj3 g) (qubitMean κ) w =
        ∫ V, tensAct κ (adj3 g) (tensAct κ (adj3 (firstQubit V)) (lastVec κ)) w ∂haarU (d := 2) :=
      tensAct_integral κ (adj3 g) (fun w' => integrable_tensAct_firstQubit w') w
    refine h2.trans (integral_congr_ae (Filter.Eventually.of_forall fun V => ?_))
    change tensAct κ (adj3 g) (tensAct κ (adj3 (firstQubit V)) (lastVec κ)) w =
      tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w
    rw [adj3_mul_firstQubit, tensAct_mul]
  have hc : Continuous (Function.uncurry fun (g : Rqc.UGι Two) (V : Rqc.UG 2) =>
      tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w) :=
    (continuous_tensAct_adj3 κ (lastVec κ) w).comp
      (continuous_fst.mul (Rqc.continuous_firstQubit.comp continuous_snd))
  have h3 : ∫ g, ∫ V, tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w ∂haarU (d := 2) ∂haarι Two =
      ∫ V, ∫ g, tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w ∂haarι Two ∂haarU (d := 2) :=
    integral_integral_swap (Rqc.integrable_of_continuous _ hc)
  have h4 : ∀ V : Rqc.UG 2, ∫ g, tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w ∂haarι Two =
      cornerMean κ (lastVec κ) w := fun V =>
    integral_mul_right_eq_self (fun g : Rqc.UGι Two => tensAct κ (adj3 g) (lastVec κ) w) (firstQubit V)
  have h5 : ∫ V, ∫ g, tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w ∂haarι Two ∂haarU (d := 2) =
      ∫ _V : Rqc.UG 2, cornerMean κ (lastVec κ) w ∂haarU (d := 2) :=
    integral_congr_ae (Filter.Eventually.of_forall h4)
  have h6 : cornerMean κ (qubitMean κ) w =
      ∫ g, ∫ V, tensAct κ (adj3 (g * firstQubit V)) (lastVec κ) w ∂haarU (d := 2) ∂haarι Two :=
    integral_congr_ae (Filter.Eventually.of_forall h1)
  rw [h6, h3, h5, integral_const, probReal_univ, one_smul]

theorem tensAct_lastVec_two (K : ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tensAct (Fin (2 * K)) A (lastVec (Fin (2 * K))) (fun _ => 2) = ((A 2 2 ^ (2 * K) : ℝ) : ℂ) := by
  rw [tensAct_lastVec, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The even moments of one entry.** Apply `cornerMean_leading` to the average `x` of `(adj3 V)^{⊗2K}` at the constant
word `2`. -/
theorem integral_adj3_pow (K : ℕ) : ∫ g, adj3 g 2 2 ^ (2 * K) ∂haarι Two = evenMax K / (2 * K + 1) := by
  have l0 : letters (fun _ : Fin (2 * K) => (2 : Fin 3)) 0 = 0 := by simp [letters]
  have l1 : letters (fun _ : Fin (2 * K) => (2 : Fin 3)) 1 = 0 := by simp [letters]
  have l2 : letters (fun _ : Fin (2 * K) => (2 : Fin 3)) 2 = 2 * K := by simp [letters]
  have hlast : ∀ a : Fin 3, 2 ≤ a → a = 2 := by decide
  have hvac : ∀ w' : Fin (2 * K) → Fin 3, (fun _ => 2) ≤ w' → w' = fun _ => 2 := fun w' hle =>
    funext fun c => hlast (w' c) (hle c)
  have hlead := cornerMean_leading (κ := Fin (2 * K)) qubitInvariant_qubitMean (w := fun _ => 2) (α := K) (β := K)
    (γ := 0) (by rw [l1, l2, zero_add]) (by rw [l0, l2, zero_add]) (by rw [l0, l1])
    (fun w' hle hne => absurd (hvac w' hle) hne) (fun w' hle hne => absurd (hvac w' hle) hne)
  have hA : cornerMean (Fin (2 * K)) (lastVec (Fin (2 * K))) (fun _ => 2) =
      ((∫ g, adj3 g 2 2 ^ (2 * K) ∂haarι Two : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => tensAct_lastVec_two K (adj3 g))
  have hB : qubitMean (Fin (2 * K)) (fun _ => 2) = ((1 / (2 * K + 1) : ℝ) : ℂ) := by
    rw [← integral_adj3_firstQubit_pow K, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => tensAct_lastVec_two K (adj3 (firstQubit V)))
  rw [cornerMean_qubitMean, hA, hB, cornerRatio_even, ← Complex.ofReal_mul] at hlead
  rw [Complex.ofReal_injective hlead, mul_one_div]

end StrongKDesign.MatchingStrongRelative

end
