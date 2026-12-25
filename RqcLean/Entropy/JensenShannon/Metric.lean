import RqcLean.Entropy.JensenShannon.Basic
import RqcLean.Matrix.Functions.NegativePart
import RqcLean.Entropy.JensenShannon.SDivergence

/-!
# Virosztek's reduction: the triangle inequality for `√qjs` from that for `√sdiv`

Virosztek (arXiv 1910.10447) writes the quantum Jensen–Shannon divergence as an integral of S-divergences of shifted
matrices, `qjs ρ σ = ∫₀^∞ sdiv (ρ + t) (σ + t) dt`, and deduces the triangle inequality for `√qjs` from that for
`√sdiv` (Sra) by Minkowski's inequality in `L²(0, ∞)`. All statements are for positive definite matrices
`Matrix ι ι ℂ` over any finite index type; there is no trace condition.

## Main results

* `mul_log_add_sub_bounds`: `0 ≤ (x+t) log(x+t) − (x+t) log t − x ≤ x²/t` for `x ≥ 0`, `t > 0`.
* `integral_sum_log_shift_eq` (scalar form of the representation): for positive `a, b, c` with
  `Σ a + Σ b = 2 Σ c`, `∫₀^∞ Σᵢ (log(cᵢ+t) − ½ log(aᵢ+t) − ½ log(bᵢ+t)) dt = Σᵢ (½ η(aᵢ) + ½ η(bᵢ) − η(cᵢ))`,
  `η(x) = x log x`, provided the integrand is nonnegative.
* `sqrt_le_sqrt_add_sqrt_of_forall_pos`: `H ≤ (1+l) F + (1+l⁻¹) G` for all `l > 0` gives `√H ≤ √F + √G`.
* `re_det_add_smul_one`: `re det(X + t) = Πᵢ (λᵢ(X) + t)` for Hermitian `X`.
* `qjs_eq_trace`: `qjs ρ σ = ½ tr η(ρ) + ½ tr η(σ) − tr η(m)`, `m = ½(ρ + σ)`; `qjs_eq_sum_eigenvalues`.
* `sdiv_add_smul_one_eq_sum`: `sdiv (ρ + t) (σ + t) = Σᵢ (log(cᵢ+t) − ½ log(aᵢ+t) − ½ log(bᵢ+t))` (eigenvalues).
* `qjs_eq_integral_sdiv`: `qjs ρ σ = ∫ t in Ioi 0, sdiv (ρ + t • 1) (σ + t • 1)`, with integrability, given
  `sdiv ≥ 0` on positive definite pairs.
* `sqrt_qjs_triangle_of_sdiv`: if `√sdiv` satisfies the triangle inequality and `sdiv ≥ 0` on positive definite
  matrices, then `√(qjs ρ τ) ≤ √(qjs ρ σ) + √(qjs σ τ)` for positive definite `ρ, σ, τ`.
* `sqrt_qjs_triangle` (Virosztek's theorem): `√(qjs ρ τ) ≤ √(qjs ρ σ) + √(qjs σ τ)` for positive definite
  `ρ, σ, τ`, from Sra's theorem `sqrt_sdiv_triangle` and `sdiv_nonneg`
  (`RqcLean/Entropy/JensenShannon/SDivergence.lean`).
-/

namespace Rqc

open Matrix MeasureTheory Filter Topology Set
open scoped ComplexOrder

/-! ## Scalar lemmas -/

/-- `0 ≤ (x+t) log(x+t) − (x+t) log t − x ≤ x²/t` for `x ≥ 0`, `t > 0`. -/
theorem mul_log_add_sub_bounds {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    0 ≤ (x + t) * Real.log (x + t) - (x + t) * Real.log t - x ∧
      (x + t) * Real.log (x + t) - (x + t) * Real.log t - x ≤ x ^ 2 / t := by
  have hxt : 0 < x + t := by linarith
  have hq : 0 < (x + t) / t := div_pos hxt ht
  have e : (x + t) * Real.log (x + t) - (x + t) * Real.log t - x = (x + t) * Real.log ((x + t) / t) - x := by
    rw [Real.log_div hxt.ne' ht.ne']; ring
  rw [e]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hq
    have h1 : 1 - ((x + t) / t)⁻¹ = x / (x + t) := by field_simp; ring
    rw [h1] at h
    have h2 := mul_le_mul_of_nonneg_left h hxt.le
    rw [mul_div_cancel₀ _ hxt.ne'] at h2
    linarith
  · have h := Real.log_le_sub_one_of_pos hq
    have h1 : (x + t) / t - 1 = x / t := by field_simp; ring
    rw [h1] at h
    have h2 := mul_le_mul_of_nonneg_left h hxt.le
    have h3 : (x + t) * (x / t) - x = x ^ 2 / t := by field_simp; ring
    linarith

/-- Scalar form of Virosztek's integral representation: for positive `a, b, c` with `Σ a + Σ b = 2 Σ c`,
`∫₀^∞ Σᵢ (log(cᵢ+t) − ½(log(aᵢ+t) + log(bᵢ+t))) dt = Σᵢ (½(η(aᵢ) + η(bᵢ)) − η(cᵢ))`, `η(x) = x log x`,
provided the integrand is nonnegative on `(0, ∞)`. -/
theorem integral_sum_log_shift_eq {κ : Type*} [Fintype κ] (a b c : κ → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (hsum : ∑ i, a i + ∑ i, b i = 2 * ∑ i, c i)
    (hpos : ∀ t : ℝ, 0 < t →
      0 ≤ ∑ i, (Real.log (c i + t) - (Real.log (a i + t) + Real.log (b i + t)) / 2)) :
    IntegrableOn (fun t : ℝ => ∑ i, (Real.log (c i + t) - (Real.log (a i + t) + Real.log (b i + t)) / 2))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ∑ i, (Real.log (c i + t) - (Real.log (a i + t) + Real.log (b i + t)) / 2) =
        ∑ i, ((a i * Real.log (a i) + b i * Real.log (b i)) / 2 - c i * Real.log (c i)) := by
  set η : ℝ → ℝ := fun x => x * Real.log x with hη
  set G : ℝ → ℝ := fun t => -∑ i, ((η (a i + t) + η (b i + t)) / 2 - η (c i + t)) with hG
  have hd : ∀ x : ℝ, 0 < x → ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => η (x + s)) (Real.log (x + t) + 1) t :=
    fun x hx t ht => (Real.hasDerivAt_mul_log (by linarith : x + t ≠ 0)).comp_const_add x t
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G
      (∑ i, (Real.log (c i + t) - (Real.log (a i + t) + Real.log (b i + t)) / 2)) t := by
    intro t ht
    have h := (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
      (((hd _ (ha i) t ht).add (hd _ (hb i) t ht)).div_const 2).sub (hd _ (hc i) t ht))).neg
    convert h using 1
    · ext s; simp [hG]
    · rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    set K : ℝ := ∑ i, ((a i ^ 2 + b i ^ 2) / 2 + c i ^ 2)
    have hbound : ∀ t : ℝ, 0 < t → ‖G t‖ ≤ K / t := by
      intro t ht
      set h : ℝ → ℝ := fun x => η (x + t) - (x + t) * Real.log t - x with hh
      have hsplit : ∑ i, ((η (a i + t) + η (b i + t)) / 2 - η (c i + t)) =
          ∑ i, ((h (a i) + h (b i)) / 2 - h (c i)) := by
        have e : ∑ i, ((η (a i + t) + η (b i + t)) / 2 - η (c i + t)) -
            ∑ i, ((h (a i) + h (b i)) / 2 - h (c i)) =
            ((∑ i, a i + ∑ i, b i) / 2 - ∑ i, c i) * (Real.log t + 1) := by
          have hr : ((∑ i, a i + ∑ i, b i) / 2 - ∑ i, c i) * (Real.log t + 1) =
              ∑ i, ((a i + b i) / 2 - c i) * (Real.log t + 1) := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
          rw [hr, ← Finset.sum_sub_distrib]
          congr 1; ext i; simp only [hh]; ring
        rw [hsum] at e
        linarith
      have hb' : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x ∧ h x ≤ x ^ 2 / t := fun x hx => mul_log_add_sub_bounds hx ht
      rw [Real.norm_eq_abs, hG, abs_neg, hsplit]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [show K / t = ∑ i, ((a i ^ 2 / t + b i ^ 2 / t) / 2 + c i ^ 2 / t) by
        rw [Finset.sum_div]; congr 1; ext i; field_simp]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨h1, h2⟩ := hb' _ (ha i).le
      obtain ⟨h3, h4⟩ := hb' _ (hb i).le
      obtain ⟨h5, h6⟩ := hb' _ (hc i).le
      rw [abs_le]; constructor <;> linarith
    have h0 : Tendsto (fun t : ℝ => K / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono hbound) h0
  have hpos' : ∀ t ∈ Ioi (0 : ℝ),
      0 ≤ ∑ i, (Real.log (c i + t) - (Real.log (a i + t) + Real.log (b i + t)) / 2) :=
    fun t ht => hpos t ht
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos' hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos' hlim]
  simp [hG, hη]

/-- If `H ≤ (1 + l) F + (1 + l⁻¹) G` for every `l > 0` (and `F, G ≥ 0`), then `√H ≤ √F + √G`. -/
theorem sqrt_le_sqrt_add_sqrt_of_forall_pos {F G H : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : ∀ l : ℝ, 0 < l → H ≤ (1 + l) * F + (1 + l⁻¹) * G) : √H ≤ √F + √G := by
  set f := √F with hfdef
  set g := √G with hgdef
  have hf : 0 ≤ f := Real.sqrt_nonneg _
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hFf : F = f ^ 2 := (Real.sq_sqrt hF).symm
  have hGg : G = g ^ 2 := (Real.sq_sqrt hG).symm
  rw [← Real.sqrt_sq (add_nonneg hf hg)]
  apply Real.sqrt_le_sqrt
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ := ε / (f + g + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hp : 0 < f + δ := by linarith
  have hq : 0 < g + δ := by linarith
  have key := h ((g + δ) / (f + δ)) (div_pos hq hp)
  rw [inv_div] at key
  have e1 : (g + δ) / (f + δ) * F ≤ (g + δ) * f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, hFf]
    nlinarith [mul_nonneg (mul_nonneg hq.le hf) hδ.le]
  have e2 : (f + δ) / (g + δ) * G ≤ (f + δ) * g := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq, hGg]
    nlinarith [mul_nonneg (mul_nonneg hp.le hg) hδ.le]
  have hδε : δ * (f + g) ≤ ε := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e3 : H ≤ F + G + (g + δ) / (f + δ) * F + (f + δ) / (g + δ) * G := by linarith
  nlinarith

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `re det(X + t) = Πᵢ (λᵢ + t)` for Hermitian `X`. -/
theorem re_det_add_smul_one {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (t : ℝ) :
    (X + t • (1 : Matrix ι ι ℂ)).det.re = ∏ i, (hX.eigenvalues i + t) := by
  have h1 := Matrix.eval_charpoly X (-(t : ℂ))
  rw [hX.charpoly_eq, Polynomial.eval_prod] at h1
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  have h2 : Matrix.scalar ι (-(t : ℂ)) - X = -(X + t • (1 : Matrix ι ι ℂ)) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Complex.coe_smul]
    module
  rw [h2, Matrix.det_neg] at h1
  have h3 : ∏ i, (-(t : ℂ) - (hX.eigenvalues i : ℂ)) =
      (-1) ^ Fintype.card ι * ∏ i, ((hX.eigenvalues i + t : ℝ) : ℂ) := by
    calc _ = ∏ i, ((-1 : ℂ) * ((hX.eigenvalues i + t : ℝ) : ℂ)) := by
          congr 1; ext i; push_cast; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h4 : (X + t • (1 : Matrix ι ι ℂ)).det = ∏ i, ((hX.eigenvalues i + t : ℝ) : ℂ) :=
    mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (h1.symm.trans h3)
  rw [h4, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- `qjs ρ σ = ½ re tr(ρ log ρ) + ½ re tr(σ log σ) − re tr(m log m)`, `m = ½(ρ + σ)` (any matrices). -/
theorem qjs_eq_trace (ρ σ : Matrix ι ι ℂ) :
    qjs ρ σ = ((ρ * mlog ρ).trace.re + (σ * mlog σ).trace.re) / 2 -
      ((1 / 2 : ℂ) • (ρ + σ) * mlog ((1 / 2 : ℂ) • (ρ + σ))).trace.re := by
  unfold qjs Drel
  set m := (1 / 2 : ℂ) • (ρ + σ) with hm
  have hρσ : ρ + σ = (2 : ℂ) • m := by rw [hm, smul_smul]; norm_num
  have key : (ρ * mlog m).trace.re + (σ * mlog m).trace.re = 2 * (m * mlog m).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, hρσ, Matrix.smul_mul, trace_smul, smul_eq_mul]
    simp
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- `qjs ρ σ = Σᵢ (½ η(aᵢ) + ½ η(bᵢ) − η(cᵢ))` in terms of the eigenvalues `a, b, c` of `ρ, σ, ½(ρ + σ)`. -/
theorem qjs_eq_sum_eigenvalues {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hm : ((1 / 2 : ℂ) • (ρ + σ)).IsHermitian) :
    qjs ρ σ = ∑ i, ((hρ.eigenvalues i * Real.log (hρ.eigenvalues i) +
      hσ.eigenvalues i * Real.log (hσ.eigenvalues i)) / 2 - hm.eigenvalues i * Real.log (hm.eigenvalues i)) := by
  rw [qjs_eq_trace, re_trace_self_mul_mlog hρ, re_trace_self_mul_mlog hσ, re_trace_self_mul_mlog hm,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]

/-- `sdiv (ρ + t) (σ + t) = Σᵢ (log(cᵢ+t) − ½ log(aᵢ+t) − ½ log(bᵢ+t))` for `t ≥ 0`, with `a, b, c` the eigenvalues
of `ρ, σ, ½(ρ + σ)`. -/
theorem sdiv_add_smul_one_eq_sum {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hm : ((1 / 2 : ℂ) • (ρ + σ)).PosDef) {t : ℝ} (ht : 0 ≤ t) :
    sdiv (ρ + t • (1 : Matrix ι ι ℂ)) (σ + t • 1) =
      ∑ i, (Real.log (hm.isHermitian.eigenvalues i + t) -
        (Real.log (hρ.isHermitian.eigenvalues i + t) + Real.log (hσ.isHermitian.eigenvalues i + t)) / 2) := by
  unfold sdiv
  have e : (1 / 2 : ℂ) • (ρ + t • (1 : Matrix ι ι ℂ) + (σ + t • 1)) = (1 / 2 : ℂ) • (ρ + σ) + t • 1 := by
    rw [← Complex.coe_smul]; module
  have hne : ∀ {X : Matrix ι ι ℂ} (hX : X.PosDef), ∀ i ∈ Finset.univ, hX.isHermitian.eigenvalues i + t ≠ 0 :=
    fun hX i _ => by have := hX.eigenvalues_pos i; positivity
  rw [e, re_det_add_smul_one hm.isHermitian, re_det_add_smul_one hρ.isHermitian, re_det_add_smul_one hσ.isHermitian,
    Real.log_prod (hne hm), Real.log_prod (hne hρ), Real.log_prod (hne hσ), Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_add_distrib]

/-- **Virosztek's integral representation**: for positive definite `ρ, σ`,
`qjs ρ σ = ∫₀^∞ sdiv (ρ + t) (σ + t) dt`, the integrand being integrable, given `sdiv ≥ 0` on positive definite
pairs. -/
theorem qjs_eq_integral_sdiv (hS0 : ∀ {A B : Matrix ι ι ℂ}, A.PosDef → B.PosDef → 0 ≤ sdiv A B)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    IntegrableOn (fun t : ℝ => sdiv (ρ + t • (1 : Matrix ι ι ℂ)) (σ + t • 1)) (Ioi 0) ∧
      qjs ρ σ = ∫ t in Ioi (0 : ℝ), sdiv (ρ + t • (1 : Matrix ι ι ℂ)) (σ + t • 1) := by
  have hm : ((1 / 2 : ℂ) • (ρ + σ)).PosDef := (hρ.add hσ).smul (by norm_num [Complex.lt_def])
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i + ∑ i, hσ.isHermitian.eigenvalues i =
      2 * ∑ i, hm.isHermitian.eigenvalues i := by
    rw [← re_trace_eq_sum_eigenvalues, ← re_trace_eq_sum_eigenvalues, ← re_trace_eq_sum_eigenvalues,
      trace_smul, trace_add, smul_eq_mul]
    simp
  have heq : EqOn (fun t : ℝ => sdiv (ρ + t • (1 : Matrix ι ι ℂ)) (σ + t • 1))
      (fun t => ∑ i, (Real.log (hm.isHermitian.eigenvalues i + t) -
        (Real.log (hρ.isHermitian.eigenvalues i + t) + Real.log (hσ.isHermitian.eigenvalues i + t)) / 2))
      (Ioi 0) := fun t ht => sdiv_add_smul_one_eq_sum hρ hσ hm (le_of_lt ht)
  obtain ⟨hint, hval⟩ := integral_sum_log_shift_eq _ _ _ hρ.eigenvalues_pos hσ.eigenvalues_pos
    hm.eigenvalues_pos hsum (fun t ht => by
      exact le_of_le_of_eq (hS0 (posDef_add_smul_one hρ ht.le) (posDef_add_smul_one hσ ht.le)) (heq ht))
  refine ⟨hint.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, hval,
    qjs_eq_sum_eigenvalues hρ.isHermitian hσ.isHermitian hm.isHermitian]

end Matrix

/-- If `√z ≤ √x + √y` (`x, y, z ≥ 0`), then `z ≤ (1 + l) x + (1 + l⁻¹) y` for every `l > 0`. -/
theorem le_add_mul_of_sqrt_le {x y z l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hl : 0 < l)
    (h : √z ≤ √x + √y) : z ≤ (1 + l) * x + (1 + l⁻¹) * y := by
  set u := √x
  set v := √y
  have hz' : z ≤ (u + v) ^ 2 := by
    rw [← Real.sq_sqrt hz]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hxu : x = u ^ 2 := (Real.sq_sqrt hx).symm
  have hyv : y = v ^ 2 := (Real.sq_sqrt hy).symm
  have key : l * u ^ 2 + l⁻¹ * v ^ 2 - 2 * u * v = l⁻¹ * (l * u - v) ^ 2 := by field_simp; ring
  have hk : 0 ≤ l⁻¹ * (l * u - v) ^ 2 := by positivity
  rw [hxu, hyv]
  nlinarith

section Triangle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Virosztek's theorem, conditional form**: if `√sdiv` satisfies the triangle inequality and `sdiv ≥ 0` on
positive definite matrices, then `√qjs` satisfies the triangle inequality on positive definite matrices. -/
theorem sqrt_qjs_triangle_of_sdiv
    (hS : ∀ {A B C : Matrix ι ι ℂ}, A.PosDef → B.PosDef → C.PosDef → √(sdiv A C) ≤ √(sdiv A B) + √(sdiv B C))
    (hS0 : ∀ {A B : Matrix ι ι ℂ}, A.PosDef → B.PosDef → 0 ≤ sdiv A B)
    {ρ σ τ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) (hτ : τ.PosDef) :
    √(qjs ρ τ) ≤ √(qjs ρ σ) + √(qjs σ τ) := by
  obtain ⟨i1, e1⟩ := qjs_eq_integral_sdiv hS0 hρ hσ
  obtain ⟨i2, e2⟩ := qjs_eq_integral_sdiv hS0 hσ hτ
  obtain ⟨i3, e3⟩ := qjs_eq_integral_sdiv hS0 hρ hτ
  have hF : 0 ≤ qjs ρ σ := by
    rw [e1]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      hS0 (posDef_add_smul_one hρ (le_of_lt ht)) (posDef_add_smul_one hσ (le_of_lt ht))
  have hG : 0 ≤ qjs σ τ := by
    rw [e2]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      hS0 (posDef_add_smul_one hσ (le_of_lt ht)) (posDef_add_smul_one hτ (le_of_lt ht))
  refine sqrt_le_sqrt_add_sqrt_of_forall_pos hF hG fun l hl => ?_
  rw [e1, e2, e3, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine setIntegral_mono_on i3 ((i1.const_mul _).add (i2.const_mul _)) measurableSet_Ioi fun t ht => ?_
  have hρt := posDef_add_smul_one hρ (le_of_lt ht)
  have hσt := posDef_add_smul_one hσ (le_of_lt ht)
  have hτt := posDef_add_smul_one hτ (le_of_lt ht)
  exact le_add_mul_of_sqrt_le (hS0 hρt hσt) (hS0 hσt hτt) (hS0 hρt hτt) hl (hS hρt hσt hτt)

/-- **Virosztek's theorem**: `√qjs` satisfies the triangle inequality on positive definite matrices,
`√(qjs ρ τ) ≤ √(qjs ρ σ) + √(qjs σ τ)`. -/
theorem sqrt_qjs_triangle {ρ σ τ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) (hτ : τ.PosDef) :
    √(qjs ρ τ) ≤ √(qjs ρ σ) + √(qjs σ τ) :=
  sqrt_qjs_triangle_of_sdiv (fun hA hB hC => sqrt_sdiv_triangle hA hB hC) (fun hA hB => sdiv_nonneg hA hB) hρ hσ hτ

end Triangle

end Rqc
