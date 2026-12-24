import PathGap.Qubit.TraceBound

/-!
# The bound for the Haar layers from two statements about functions of labels

Let `S : PauliSystem n V` with `n ≥ 4`, and suppose that the projections onto the vectors fixed by the Clifford layers
satisfy `‖P₁ P₀ - Π‖ ≤ c`. If the averages over the Clifford layers on functions of labels satisfy the same bound
(`LabelGap n c`) and the quadratic form `LayerForm n c` is nonnegative, then the projections onto the vectors fixed by
the Haar layers satisfy `‖Q₁ Q₀ - G‖ ≤ c`. This is the argument of Section 6 of Z. Dong and X. Fan, arXiv:2609.40164,
in the form of one quadratic inequality.

Let `y` be a vector of the completed Haar layer `0` orthogonal to `haarAll`, and `t = ‖Π y‖ ≠ 0`. There is a vector
`u ∈ cliffAll` with `H u = Π y / t`. The function `X p = ⟨F p u, y⟩` vanishes on the labels of the blocks of the layer
`0` and has the sum `t`. Put `ρ = certConst n / N²`. The Clifford bound for `y - Π y - ρ⁻¹ T u (centered X)` and the
bound `ρ` for the nonconstant eigenvalues of the Gram matrix of the vectors `F p u` give `‖P₁ y‖ ≤ c ‖y‖`.

## Main results

* `labelForm c f = c² ⟨f, f⟩ - ⟨p₁ f, p₁ f⟩`, where `p₁ = layerAvg 1`;
* `layerAvg_fourier`: the Fourier transform on functions of labels commutes with the averages over the layers;
* `PauliSystem.norm_sq_T`: `‖T u f‖²` in terms of `⟨f, f⟩` and `⟨f, F f⟩`, for `f` with sum zero;
* `PauliSystem.form_T_le`: `c² ‖T u f‖² - ‖T u (p₁ f)‖² ≤ (certConst n / N²) labelForm c f`;
* **`haarBound_of_layerForm`**: `LabelGap n c` and `LayerForm n c` give the bound `c` for the Haar layers;
* **`layerForm_of_certificate`**: a `LabelCertificate n c` implies `LayerForm n c`;
* `haarBound_of_certificate`: the combination of the two.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## The Fourier transform on functions of labels -/

theorem fourier_add (f g : PauliLabel n → ℝ) : fourier (f + g) = fourier f + fourier g := by
  funext p
  simp only [fourier, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

theorem fourier_dot (f g : PauliLabel n → ℝ) : fourier f ⬝ᵥ g = f ⬝ᵥ fourier g := by
  simp only [dotProduct, fourier, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [sympl_comm]
  ring

theorem fourier_apply_zero (f : PauliLabel n → ℝ) : fourier f 0 = (∑ p, f p) / 2 ^ n := by
  simp [fourier]

/-- The Fourier transform is an involution. -/
theorem fourier_fourier (f : PauliLabel n → ℝ) : fourier (fourier f) = f := by
  funext p
  have h : ∀ r, ∑ q, sgn (sympl p q) * sgn (sympl q r) = if p = r then ((2 : ℝ) ^ n) ^ 2 else 0 := fun r => by
    rw [← if_congr (add_eq_zero_iff_eq p r) rfl rfl, ← sum_sgn]
    exact Finset.sum_congr rfl fun q _ => by rw [sympl_add_left, sgn_add, sympl_comm q r]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [fourier, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ r, ∑ q, sgn (sympl p q) * (sgn (sympl q r) * f r / 2 ^ n) / 2 ^ n = if p = r then f r else 0 := by
    intro r
    have e : ∀ q, sgn (sympl p q) * (sgn (sympl q r) * f r / 2 ^ n) / 2 ^ n
        = sgn (sympl p q) * sgn (sympl q r) * (f r / (2 ^ n) ^ 2) := fun q => by field_simp
    rw [Finset.sum_congr rfl fun q _ => e q, ← Finset.sum_mul, h r]
    split_ifs
    · field_simp
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_ite_eq]
  simp

theorem sum_fourier (f : PauliLabel n → ℝ) : ∑ p, fourier f p = 2 ^ n * f 0 := by
  have h := fourier_apply_zero (fourier f)
  rw [fourier_fourier] at h
  rw [h]
  field_simp

theorem fourier_transvection {f : PauliLabel n → ℝ} {r : PauliLabel n} (h : ∀ p, f (transvection r p) = f p)
    (p : PauliLabel n) : fourier f (transvection r p) = fourier f p := by
  simp only [fourier]
  rw [← Equiv.sum_comp (transvectionPerm r)]
  simp only [transvectionPerm_apply, sympl_transvection, h]

/-- The Fourier transform commutes with the average over a layer. -/
theorem layerAvg_fourier (ℓ : ℕ) (f : PauliLabel n → ℝ) : layerAvg ℓ (fourier f) = fourier (layerAvg ℓ f) := by
  have key : ∀ g : PauliLabel n → ℝ, layerAvg ℓ (fourier (layerAvg ℓ g)) = fourier (layerAvg ℓ g) := fun g =>
    layerAvg_eq_self_iff.2 fun r hr =>
      fourier_transvection (layerAvg_eq_self_iff.1 (layerAvg_idem ℓ g) r hr)
  refine dotProduct_eq _ _ fun g => ?_
  rw [layerAvg_dot, fourier_dot, ← key g, ← layerAvg_dot, ← fourier_dot, ← layerAvg_dot, key f]

/-- The sum over the anticommuting pairs is a multiple of `⟨f, F g⟩` for `f` with sum zero. -/
theorem sum_anticomm_eq_fourier {f : PauliLabel n → ℝ} (hf : ∑ p, f p = 0) (g : PauliLabel n → ℝ) :
    (∑ p, ∑ q, if sympl p q = 1 then f p * g q else 0) = -(2 ^ n / 2 * (f ⬝ᵥ fourier g)) := by
  have h : ∀ p, (∑ q, if sympl p q = 1 then f p * g q else 0)
      = f p * ((∑ q, g q) / 2) - 2 ^ n / 2 * (f p * fourier g p) := by
    intro p
    have e : ∀ q, (if sympl p q = 1 then f p * g q else 0)
        = f p / 2 * g q - f p / 2 * (sgn (sympl p q) * g q) := fun q => by
      rcases zmod_two_cases (sympl p q) with h | h
      · simp [h]
      · simp only [h, ite_true, sgn_one]
        ring
    rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, fourier]
    field_simp
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_sub_distrib, ← Finset.sum_mul, hf, ← Finset.mul_sum, zero_mul,
    zero_sub]
  rfl

/-! ## The quadratic form of the label gap -/

/-- The quadratic form `c² ⟨f, f⟩ - ⟨p₁ f, p₁ f⟩` on functions of labels, where `p₁ = layerAvg 1`. -/
def labelForm (c : ℝ) (f : PauliLabel n → ℝ) : ℝ := c ^ 2 * (f ⬝ᵥ f) - layerAvg 1 f ⬝ᵥ layerAvg 1 f

theorem labelForm_eq_sum (c : ℝ) (f : PauliLabel n → ℝ) :
    labelForm c f = c ^ 2 * ∑ p, f p ^ 2 - ∑ p, layerAvg 1 f p ^ 2 := by
  simp only [labelForm, dotProduct, sq]

theorem LabelGap.nonneg {c : ℝ} (hL : LabelGap n c) {f : PauliLabel n → ℝ} (h0 : f 0 = 0) (hs : ∑ p, f p = 0)
    (hf : layerAvg 0 f = f) : 0 ≤ labelForm c f := by
  rw [labelForm_eq_sum, sub_nonneg]
  exact hL f h0 hs hf

theorem labelForm_add_smul (c a : ℝ) (f g : PauliLabel n → ℝ) : labelForm c (f + a • g) =
    labelForm c f + 2 * a * (c ^ 2 * (f ⬝ᵥ g) - layerAvg 1 f ⬝ᵥ layerAvg 1 g) + a ^ 2 * labelForm c g := by
  simp only [labelForm, layerAvg_add, layerAvg_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm g f, dotProduct_comm (layerAvg 1 g) (layerAvg 1 f)]
  ring

theorem labelForm_fourier (c : ℝ) (f : PauliLabel n → ℝ) : labelForm c (fourier f) = labelForm c f := by
  simp only [labelForm, layerAvg_fourier, fourier_dot, fourier_fourier]

/-- The form `c² ⟨f, F f⟩ - ⟨p₁ f, F p₁ f⟩` is bounded by `labelForm c f`. -/
theorem LabelGap.abs_fourier_le {c : ℝ} (hL : LabelGap n c) {f : PauliLabel n → ℝ} (h0 : f 0 = 0)
    (hs : ∑ p, f p = 0) (hf : layerAvg 0 f = f) :
    |c ^ 2 * (f ⬝ᵥ fourier f) - layerAvg 1 f ⬝ᵥ fourier (layerAvg 1 f)| ≤ labelForm c f := by
  have h : ∀ a : ℝ, 0 ≤ labelForm c (f + a • fourier f) := fun a => by
    refine hL.nonneg ?_ ?_ ?_
    · rw [Pi.add_apply, Pi.smul_apply, fourier_apply_zero, hs, h0, zero_div, smul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs, sum_fourier, h0]
      ring
    · rw [layerAvg_add, layerAvg_smul, layerAvg_fourier, hf]
  have h1 := h 1
  have h2 := h (-1)
  rw [labelForm_add_smul, labelForm_fourier, layerAvg_fourier] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem certConst_pos (hn : 4 ≤ n) : 0 < certConst n := by
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [certConst]
  generalize (2 : ℝ) ^ n = d at *
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-! ## The dual form of `LayerForm` -/

/-- A certificate for `LabelCertificate n c` proves `LayerForm n c`. -/
theorem layerForm_of_certificate {c : ℝ} (hn : 4 ≤ n) (hL : LabelGap n c) (h : LabelCertificate n c) :
    LayerForm n c := by
  obtain ⟨x, z, hx0, hxs, hx1, hz0, hzs, hz, hB, hv⟩ := h
  intro X hX0 hX hXb
  have hn1 : 1 ≤ n := by omega
  have hN := numLabels_pos hn1
  have hZ0 := centered_apply_zero X
  have hZs := sum_centered hn1 hX0
  have hZ : layerAvg 0 (centered X) = centered X := by rw [layerAvg_centered 0 hX0, hX]
  -- the pairing of a function `f` with `(c² - p₀ p₁) z`
  have key : ∀ f : PauliLabel n → ℝ, f 0 = 0 → ∑ p, f p = 0 → layerAvg 0 f = f →
      c ^ 2 * (f ⬝ᵥ z) - layerAvg 1 f ⬝ᵥ layerAvg 1 z = f ⬝ᵥ x := by
    intro f hf0 hfs hf
    have e1 : layerAvg 1 f ⬝ᵥ layerAvg 1 z = f ⬝ᵥ layerAvg 0 (layerAvg 1 z) := by
      rw [layerAvg_dot, layerAvg_idem, ← layerAvg_dot 0, hf]
    have e2 : ∑ p, f p * (numLabels n)⁻¹ = 0 := by rw [← Finset.sum_mul, hfs, zero_mul]
    rw [e1, ← sub_zero (f ⬝ᵥ x), ← e2]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases eq_or_ne p 0 with rfl | hp
    · simp [hf0]
    · linear_combination f p * hB p hp
  have hXx : X ⬝ᵥ x = 0 := Finset.sum_eq_zero fun p _ => by
    by_cases hp : x p = 0
    · rw [hp, mul_zero]
    · rw [hXb p (Or.inl (hxs p hp)), zero_mul]
  have hZx : centered X ⬝ᵥ x = -((∑ p, X p) / numLabels n) := by
    rw [centered_dot hX0 hx0, hXx, hx1, mul_one, zero_sub]
  have h1 := key _ hZ0 hZs hZ
  have h2 : labelForm c z = ∑ p, z p * x p := key z hz0 hzs hz
  have hq := hL.nonneg hZ0 hZs hZ
  rw [← labelForm_eq_sum]
  rw [hZx] at h1
  have h3 : ∀ a : ℝ, 0 ≤ labelForm c (centered X + a • z) := fun a => by
    refine hL.nonneg ?_ ?_ ?_
    · rw [Pi.add_apply, Pi.smul_apply, hZ0, hz0, smul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hZs, hzs, mul_zero, add_zero]
    · rw [layerAvg_add, layerAvg_smul, hZ, hz]
  obtain ⟨K, hK⟩ : ∃ K, K = (1 - c ^ 2) * certConst n := ⟨_, rfl⟩
  rw [← hK, ← h2] at hv
  rw [← hK]
  rcases le_or_gt K 0 with hK0 | hK0
  · exact (mul_nonpos_of_nonpos_of_nonneg hK0 (sq_nonneg _)).trans (mul_nonneg (sq_nonneg _) hq)
  have h4 := h3 (K * ((∑ p, X p) / numLabels n))
  rw [labelForm_add_smul, h1] at h4
  have h5 : ∑ p, X p = numLabels n * ((∑ p, X p) / numLabels n) := by field_simp
  rw [h5]
  generalize (∑ p, X p) / numLabels n = b at h4 ⊢
  have h6 : K * b ^ 2 * (K * labelForm c z) ≤ K * b ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hv (mul_nonneg hK0.le (sq_nonneg _))
  have h7 : K * b ^ 2 ≤ labelForm c (centered X) := by linarith only [h4, h6]
  calc K * (numLabels n * b) ^ 2 = numLabels n ^ 2 * (K * b ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)

/-! ## The map `T u` -/

section System

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem norm_sub_real_smul_sq (a b : V) (l : ℝ) :
    ‖a - (l : ℂ) • b‖ ^ 2 = ‖a‖ ^ 2 - 2 * l * (inner ℂ b a).re + l ^ 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) a ((l : ℂ) • b)
  rw [inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, norm_smul, Complex.norm_real, mul_pow,
    Real.norm_eq_abs, sq_abs] at h
  have h1 : (inner ℂ a b).re = (inner ℂ b a).re := by rw [← inner_conj_symm, Complex.conj_re]
  rw [h, h1]
  ring

/-- `‖a + i b‖² = ‖a‖² + ‖b‖²` if `⟨a, b⟩` is real. -/
theorem norm_add_I_smul_sq {a b : V} (h : (inner ℂ a b).im = 0) :
    ‖a + Complex.I • b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h1 := norm_add_sq (𝕜 := ℂ) a (Complex.I • b)
  rw [inner_smul_right, RCLike.re_to_complex, Complex.I_mul_re, h, norm_smul, Complex.norm_I, one_mul] at h1
  rw [h1]
  ring

namespace PauliSystem

variable {S : PauliSystem n V} {u : V} {m₀ m₁ m₂ : ℝ}

theorem re_inner_T (S : PauliSystem n V) (u y : V) (f : PauliLabel n → ℝ) :
    (inner ℂ (S.T u f) y).re = f ⬝ᵥ fun p => (inner ℂ (S.F p u) y).re := by
  rw [S.inner_T_left, Complex.re_sum]
  exact Finset.sum_congr rfl fun p _ => Complex.re_ofReal_mul _ _

theorem re_inner_I_smul_T (S : PauliSystem n V) (u y : V) (f : PauliLabel n → ℝ) :
    (inner ℂ (Complex.I • S.T u f) y).re = f ⬝ᵥ fun p => (inner ℂ (S.F p u) y).im := by
  rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, S.inner_T_left,
    Complex.im_sum]
  exact Finset.sum_congr rfl fun p _ => Complex.im_ofReal_mul _ _

/-- `‖T u f‖²` for a function `f` with sum zero. -/
theorem norm_sq_T (hm : S.OrbitValues u m₀ m₁ m₂) {f : PauliLabel n → ℝ} (h0 : f 0 = 0) (hs : ∑ p, f p = 0) :
    ‖S.T u f‖ ^ 2 = (m₀ - m₂) * (f ⬝ᵥ f) - 2 ^ n / 2 * (m₁ - m₂) * (f ⬝ᵥ fourier f) := by
  have h1 : (inner ℂ (S.T u f) (S.T u f)).re = ‖S.T u f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h1, inner_T_T hm h0 h0, Complex.ofReal_re, sum_anticomm_eq_fourier hs, hs,
    show ∑ p, f p * f p = f ⬝ᵥ f from rfl]
  ring

/-- The form `c² ‖T u f‖² - ‖T u (p₁ f)‖²` is at most `(certConst n / N²) labelForm c f`. -/
theorem form_T_le {c : ℝ} (hn : 4 ≤ n) (hL : LabelGap n c) (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1)
    {f : PauliLabel n → ℝ} (h0 : f 0 = 0) (hs : ∑ p, f p = 0) (hf : layerAvg 0 f = f) :
    c ^ 2 * ‖S.T u f‖ ^ 2 - ‖S.T u (layerAvg 1 f)‖ ^ 2 ≤ certConst n / numLabels n ^ 2 * labelForm c f := by
  have hE := abs_le.1 (hL.abs_fourier_le h0 hs hf)
  have hr := r_le hn hm hv
  have hs' := s_le hn hm hv
  rw [norm_sq_T hm h0 hs, norm_sq_T hm (by rw [layerAvg_apply_zero, h0]) (by rw [sum_layerAvg, hs])]
  rw [gramPlus] at hr
  rw [gramMinus] at hs'
  have h1 := mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hE.2)
  have h2 := mul_nonneg (sub_nonneg.2 hs') (sub_nonneg.2 hE.1)
  rw [labelForm] at h1 h2 ⊢
  linarith only [h1, h2]

/-! ## The bound for the Haar layers -/

variable [FiniteDimensional ℂ V]

/-- The main step: the bound for one vector of the completed Haar layer `0`. -/
theorem norm_cliffFix_le_of_layerForm (S : PauliSystem n V) {c : ℝ} (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : S.CliffordBound c) (hL : LabelGap n c) (hF : LayerForm n c) {y : V}
    (hy : y ∈ S.haarFixOn {p | OnBlock 0 p}) (hG : fixProj S.haarAll y = 0) :
    ‖fixProj (S.cliffFix 1) y‖ ≤ c * ‖y‖ := by
  have hn2 : 2 ≤ n := by omega
  have hy0 : y ∈ S.cliffFix 0 := S.haarFix_le_cliffFix 0 (S.haarFixOn_onBlock_le 0 hy)
  rcases eq_or_ne (fixProj S.cliffAll y) 0 with hP | hP
  · exact CliffordBound.norm_le hC hy0 hP
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = fixProj S.cliffAll y := ⟨_, rfl⟩
  rw [← hv₀] at hP
  have hv₀m : v₀ ∈ S.cliffAll := hv₀ ▸ fixProj_mem _ y
  obtain ⟨t, ht⟩ : ∃ t, t = ‖v₀‖ := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ norm_pos_iff.2 hP
  -- the vector `u`
  obtain ⟨u, hu, hHu⟩ := S.exists_preimage (v := ((t⁻¹ : ℝ) : ℂ) • v₀) (S.cliffAll.smul_mem _ hv₀m) fun w hw => by
    rw [inner_smul_right, hv₀, inner_fixProj_right (S.haarAll_le_cliffAll hw), fixProj_eq_zero_iff.1 hG w hw, mul_zero]
  have hHn : ‖S.H u‖ = 1 := by
    rw [hHu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), ← ht, inv_mul_cancel₀ ht0.ne']
  obtain ⟨m₀, m₁, m₂, hm⟩ := S.exists_orbitValues hn2 hu
  -- the function `X`, its real and its imaginary part
  obtain ⟨A, hA⟩ : ∃ A : PauliLabel n → ℝ, A = fun p => (inner ℂ (S.F p u) y).re := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : PauliLabel n → ℝ, B = fun p => (inner ℂ (S.F p u) y).im := ⟨_, rfl⟩
  have hinv := S.blockInvariant_inner_F hn2 (ℓ := 0) (by omega) hu (S.haarFixOn_le_cliffFixOn _ hy)
  have hAl : layerAvg 0 A = A := hA ▸ hinv.1.layerAvg_eq
  have hBl : layerAvg 0 B = B := hB ▸ hinv.2.layerAvg_eq
  have hA0 : A 0 = 0 := by simp [hA, S.F_zero_apply]
  have hB0 : B 0 = 0 := by simp [hB, S.F_zero_apply]
  have hAb : ∀ p, OnBlock 0 p → A p = 0 := fun p hp => by
    simp only [hA]; rw [S.inner_F_eq_zero hy hp, Complex.zero_re]
  have hBb : ∀ p, OnBlock 0 p → B p = 0 := fun p hp => by
    simp only [hB]; rw [S.inner_F_eq_zero hy hp, Complex.zero_im]
  have hAs : ∑ p, A p = t := by
    have h1 : ∑ p, A p = (inner ℂ (S.H u) y).re := by rw [H_apply, sum_inner, Complex.re_sum, hA]
    have h2 : (inner ℂ v₀ v₀).re = ‖v₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h1, hHu, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, ← inner_fixProj_right hv₀m y, ← hv₀, h2,
      ← ht]
    field_simp
  have hN := numLabels_pos (n := n) (by omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = certConst n / numLabels n ^ 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ div_pos (certConst_pos hn) (by positivity)
  -- the centred functions
  obtain ⟨R, hR⟩ : ∃ R, R = centered A := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = centered B := ⟨_, rfl⟩
  have hR0 : R 0 = 0 := hR ▸ centered_apply_zero A
  have hJ0 : J 0 = 0 := hJ ▸ centered_apply_zero B
  have hRs : ∑ p, R p = 0 := hR ▸ sum_centered (by omega) hA0
  have hJs : ∑ p, J p = 0 := hJ ▸ sum_centered (by omega) hB0
  have hRl : layerAvg 0 R = R := by rw [hR, layerAvg_centered 0 hA0, hAl]
  have hJl : layerAvg 0 J = J := by rw [hJ, layerAvg_centered 0 hB0, hBl]
  have hR1 : layerAvg 1 R 0 = 0 := by rw [layerAvg_apply_zero, hR0]
  have hJ1 : layerAvg 1 J 0 = 0 := by rw [layerAvg_apply_zero, hJ0]
  have hR1s : ∑ p, layerAvg 1 R p = 0 := by rw [sum_layerAvg, hRs]
  have hJ1s : ∑ p, layerAvg 1 J p = 0 := by rw [sum_layerAvg, hJs]
  have dotA : ∀ f : PauliLabel n → ℝ, f 0 = 0 → ∑ p, f p = 0 → f ⬝ᵥ A = f ⬝ᵥ R := fun f h0 hs => by
    rw [hR, dotProduct_comm f (centered A), centered_dot hA0 h0, hs, mul_zero, zero_div, sub_zero, dotProduct_comm]
  have dotB : ∀ f : PauliLabel n → ℝ, f 0 = 0 → ∑ p, f p = 0 → f ⬝ᵥ B = f ⬝ᵥ J := fun f h0 hs => by
    rw [hJ, dotProduct_comm f (centered B), centered_dot hB0 h0, hs, mul_zero, zero_div, sub_zero, dotProduct_comm]
  have dot1 : ∀ f : PauliLabel n → ℝ, layerAvg 1 f ⬝ᵥ f = layerAvg 1 f ⬝ᵥ layerAvg 1 f := fun f => by
    rw [← layerAvg_dot, layerAvg_idem]
  -- the vector `ζ` and its projection onto the layer `1`
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = S.T u R + Complex.I • S.T u J := ⟨_, rfl⟩
  have hu0 := S.cliffAll_le_cliffFix (ℓ := 0) (by omega) hu
  have hu1 := S.cliffAll_le_cliffFix (ℓ := 1) (by omega) hu
  have hζ1 : fixProj (S.cliffFix 1) ζ = S.T u (layerAvg 1 R) + Complex.I • S.T u (layerAvg 1 J) := by
    rw [hζ, map_add, map_smul, ← S.T_layerAvg hu1, ← S.T_layerAvg hu1]
  have hζ0 : ζ ∈ S.cliffFix 0 := by
    rw [← fixProj_eq_self_iff, hζ, map_add, map_smul, ← S.T_layerAvg hu0, ← S.T_layerAvg hu0, hRl, hJl]
  have hζP : fixProj S.cliffAll ζ = 0 := by
    rw [hζ, map_add, map_smul, S.fixProj_cliffAll_T_eq_zero hn2 hu hR0 hRs,
      S.fixProj_cliffAll_T_eq_zero hn2 hu hJ0 hJs, smul_zero, add_zero]
  have hζn : ‖ζ‖ ^ 2 = ‖S.T u R‖ ^ 2 + ‖S.T u J‖ ^ 2 := by
    rw [hζ, norm_add_I_smul_sq]
    rw [inner_T_T hm hR0 hJ0, Complex.ofReal_im]
  have hζ1n : ‖fixProj (S.cliffFix 1) ζ‖ ^ 2 = ‖S.T u (layerAvg 1 R)‖ ^ 2 + ‖S.T u (layerAvg 1 J)‖ ^ 2 := by
    rw [hζ1, norm_add_I_smul_sq]
    rw [inner_T_T hm hR1 hJ1, Complex.ofReal_im]
  -- the vector `y' = y - Π y`
  obtain ⟨y', hy'⟩ : ∃ y', y' = y - v₀ := ⟨_, rfl⟩
  have hy'0 : y' ∈ S.cliffFix 0 := hy' ▸ sub_mem hy0 (S.cliffAll_le_cliffFix (by omega) hv₀m)
  have hy'P : fixProj S.cliffAll y' = 0 := by rw [hy', map_sub, ← hv₀, fixProj_eq_self_iff.2 hv₀m, sub_self]
  have hin : (inner ℂ ζ y').re = R ⬝ᵥ R + J ⬝ᵥ J := by
    rw [hy', inner_sub_right, ← inner_fixProj_left hv₀m ζ, hζP, inner_zero_left, sub_zero, hζ, inner_add_left,
      Complex.add_re, S.re_inner_T, S.re_inner_I_smul_T, ← hA, ← hB, dotA R hR0 hRs, dotB J hJ0 hJs]
  have hin1 : (inner ℂ (fixProj (S.cliffFix 1) ζ) (fixProj (S.cliffFix 1) y')).re
      = layerAvg 1 R ⬝ᵥ layerAvg 1 R + layerAvg 1 J ⬝ᵥ layerAvg 1 J := by
    have h1 : inner ℂ (fixProj (S.cliffFix 1) ζ) v₀ = 0 := by
      rw [inner_fixProj_left (S.cliffAll_le_cliffFix (by omega) hv₀m), ← inner_fixProj_left hv₀m ζ, hζP,
        inner_zero_left]
    rw [inner_fixProj_right (fixProj_mem _ ζ), hy', inner_sub_right, h1, sub_zero, hζ1, inner_add_left,
      Complex.add_re, S.re_inner_T, S.re_inner_I_smul_T, ← hA, ← hB, dotA _ hR1 hR1s, dotB _ hJ1 hJ1s, dot1, dot1]
  -- the Clifford bound for `y' - ρ⁻¹ ζ`
  obtain ⟨w, hw⟩ : ∃ w, w = y' - ((ρ⁻¹ : ℝ) : ℂ) • ζ := ⟨_, rfl⟩
  have hw0 : w ∈ S.cliffFix 0 := hw ▸ sub_mem hy'0 (Submodule.smul_mem _ _ hζ0)
  have hwP : fixProj S.cliffAll w = 0 := by rw [hw, map_sub, map_smul, hy'P, hζP, smul_zero, sub_zero]
  have hCw := pow_le_pow_left₀ (norm_nonneg _) (CliffordBound.norm_le hC hw0 hwP) 2
  rw [mul_pow, hw, map_sub, map_smul, norm_sub_real_smul_sq, norm_sub_real_smul_sq, hin, hin1, hζn, hζ1n] at hCw
  have hTR := form_T_le hn hL hm hHn hR0 hRs hRl
  have hTJ := form_T_le hn hL hm hHn hJ0 hJs hJl
  rw [← hρ] at hTR hTJ
  have hT := mul_le_mul_of_nonneg_left (add_le_add hTR hTJ) (sq_nonneg ρ⁻¹)
  have eT : ρ⁻¹ ^ 2 * (ρ * labelForm c R + ρ * labelForm c J) = ρ⁻¹ * (labelForm c R + labelForm c J) := by
    field_simp
  rw [eT] at hT
  have hβ : ρ⁻¹ * (labelForm c R + labelForm c J) ≤ c ^ 2 * ‖y'‖ ^ 2 - ‖fixProj (S.cliffFix 1) y'‖ ^ 2 := by
    simp only [labelForm] at hT ⊢
    linarith only [hCw, hT]
  -- the quadratic form for the real and the imaginary part
  have hFA := hF A hA0 hAl hAb
  have hJn := hL.nonneg hJ0 hJs hJl
  rw [← labelForm_eq_sum, ← hR, hAs] at hFA
  have hq : (1 - c ^ 2) * t ^ 2 ≤ ρ⁻¹ * (labelForm c R + labelForm c J) := by
    have h1 : (1 - c ^ 2) * t ^ 2 ≤ ρ⁻¹ * labelForm c R := by
      rw [hρ, inv_div, div_mul_eq_mul_div, le_div_iff₀ (certConst_pos hn)]
      linarith only [hFA]
    have h2 := mul_nonneg (inv_nonneg.2 hρ0.le) hJn
    linarith only [h1, h2]
  -- the two orthogonal decompositions
  have e1 : ‖y'‖ ^ 2 = ‖y‖ ^ 2 - t ^ 2 := by
    rw [hy', ht, hv₀]
    exact symProj_norm_sq_sub (fixProj_isSymmetricProjection _) y
  have e2 : ‖fixProj (S.cliffFix 1) y'‖ ^ 2 = ‖fixProj (S.cliffFix 1) y‖ ^ 2 - t ^ 2 := by
    have h := symProj_norm_sq_sub (fixProj_isSymmetricProjection S.cliffAll) (fixProj (S.cliffFix 1) y)
    rw [fixProj_comp_of_le (S.cliffAll_le_cliffFix (ℓ := 1) (by omega)), ← hv₀, ← ht] at h
    rw [← h, hy', map_sub, fixProj_eq_self_iff.2 (S.cliffAll_le_cliffFix (ℓ := 1) (by omega) hv₀m)]
  rw [e1, e2] at hβ
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  linarith only [hβ, hq]

end PauliSystem

variable [FiniteDimensional ℂ V]

/-- The bound for the Haar layers follows from the bound for the Clifford layers, the bound for the averages on
functions of labels, and the quadratic form `LayerForm n c`. -/
theorem haarBound_of_layerForm (S : PauliSystem n V) {c : ℝ} (hn : 4 ≤ n) (hc : 0 ≤ c) (hC : S.CliffordBound c)
    (hL : LabelGap n c) (hF : LayerForm n c) : S.HaarBound c :=
  S.haarBound_of_cliffFix_range (by omega) hc fun _ hy hG =>
    S.norm_cliffFix_le_of_layerForm hn hc hC hL hF hy hG

/-- The bound for the Haar layers from a certificate on functions of labels. -/
theorem haarBound_of_certificate (S : PauliSystem n V) {c : ℝ} (hn : 4 ≤ n) (hc : 0 ≤ c) (hC : S.CliffordBound c)
    (hL : LabelGap n c) (h : LabelCertificate n c) : S.HaarBound c :=
  haarBound_of_layerForm S hn hc hC hL (layerForm_of_certificate hn hL h)

end System

end PathGap.Qubit

end
