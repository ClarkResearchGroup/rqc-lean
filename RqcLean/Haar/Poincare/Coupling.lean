import RqcLean.Haar.Basic
import RqcLean.Haar.Poincare.Path
import RqcLean.Haar.Poincare.ShortLog
import RqcLean.Haar.Twirl2Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The coupling bound: `Var f ≤ Bd d / (2(d²−1)) · ∫ tr Φ²` for a path-gradient `Φ` of `f`

`U, Q, W` independent Haar; `H` a short Hermitian logarithm of `W` (chosen pointwise in `W`);
the path `θ ↦ U exp(iθ QHQ†)` runs from `U` to `U Q W Q†`.  The average over `Q` is done with the real
degree-two twirl `Rqc.integral_trace_conj_sq_real` (`RqcLean.Haar.Twirl2Real`).  `PathGrad f Φ` says that `Φ` is a continuous
Hermitian traceless gradient of `f` along all paths `θ ↦ U exp(iθK)`; the main result is
`Rqc.Poincare.var_le_of_pathGrad`.

`varU f` is the Haar variance of `f`.  All declarations are in the namespace `Rqc.Poincare`.
-/

open MeasureTheory Matrix Set Filter Topology
open scoped ComplexOrder

namespace Rqc.Poincare

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `Φ` is a (Hermitian, traceless) gradient of `f` along the paths `θ ↦ U exp(iθK)`. -/
structure PathGrad (f : UG d → ℝ) (Φ : UG d → 𝕄) : Prop where
  cont : Continuous f
  contΦ : Continuous Φ
  herm : ∀ U, (Φ U).IsHermitian
  trace0 : ∀ U, (Φ U).trace = 0
  deriv : ∀ (U : UG d) (K : 𝕄) (hK : K.IsHermitian),
    HasDerivAt (fun θ => f (pathUG U hK θ)) ((Φ U * K).trace.re) 0

/-! ## Generalities -/

/-- `Var f = ∫ (f − ∫ f)²` with respect to `haarU` -/
noncomputable def varU (f : UG d → ℝ) : ℝ := ∫ U, (f U - ∫ V, f V ∂haarU) ^ 2 ∂haarU

theorem exists_bound {g : UG d → ℝ} (hg : Continuous g) : ∃ M, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨|C|, abs_nonneg _, fun x => by
    have := hC x (mem_univ x); rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self C)⟩

theorem cont_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {F : X → UG d → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun x => ∫ y, F x y ∂haarU := by
  have h := continuous_parametric_integral_of_continuous (μ := haarU (d := d)) hF isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

theorem triple_swap (G : UG d → UG d → UG d → ℝ)
    (hG : Continuous fun p : UG d × UG d × UG d => G p.1 p.2.1 p.2.2) :
    ∫ a, ∫ b, ∫ c, G a b c ∂haarU ∂haarU ∂haarU
      = ∫ c, ∫ b, ∫ a, G a b c ∂haarU ∂haarU ∂haarU := by
  have h1 : ∀ a, ∫ b, ∫ c, G a b c ∂haarU ∂haarU = ∫ c, ∫ b, G a b c ∂haarU ∂haarU := by
    intro a
    have hc : Continuous fun p : UG d × UG d => G a p.1 p.2 :=
      hG.comp (continuous_const.prodMk continuous_id)
    exact integral_integral_swap (integrable_of_continuous _ hc)
  have hc2 : Continuous fun p : UG d × UG d => ∫ b, G p.1 b p.2 ∂haarU := by
    refine cont_param (F := fun (p : UG d × UG d) b => G p.1 b p.2) ?_
    exact hG.comp (by fun_prop : Continuous fun q : (UG d × UG d) × UG d => (q.1.1, q.2, q.1.2))
  have h2 : ∫ a, ∫ c, ∫ b, G a b c ∂haarU ∂haarU ∂haarU
      = ∫ c, ∫ a, ∫ b, G a b c ∂haarU ∂haarU ∂haarU :=
    integral_integral_swap (integrable_of_continuous _ hc2)
  have h3 : ∀ c, ∫ a, ∫ b, G a b c ∂haarU ∂haarU = ∫ b, ∫ a, G a b c ∂haarU ∂haarU := by
    intro c
    have hc : Continuous fun p : UG d × UG d => G p.1 p.2 c :=
      hG.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    exact integral_integral_swap (integrable_of_continuous _ hc)
  rw [integral_congr_ae (Eventually.of_forall h1), h2, integral_congr_ae (Eventually.of_forall h3)]

/-- `(∫ h)² ≤ ∫ h²` for a probability measure. -/
theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ} (hi : Integrable h μ) (hi2 : Integrable (fun x => h x ^ 2) μ) :
    (∫ x, h x ∂μ) ^ 2 ≤ ∫ x, h x ^ 2 ∂μ := by
  set a := ∫ x, h x ∂μ with ha
  have hnn : 0 ≤ ∫ x, (h x - a) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : (fun x => (h x - a) ^ 2) = fun x => (h x ^ 2 - 2 * a * h x) + a ^ 2 := by
    funext x; ring
  have i1 : Integrable (fun x => h x ^ 2 - 2 * a * h x) μ := hi2.sub (hi.const_mul _)
  have i2 : Integrable (fun x => 2 * a * h x) μ := hi.const_mul _
  rw [e, integral_add i1 (integrable_const _), integral_sub hi2 i2, integral_const_mul,
    integral_const] at hnn
  simp only [probReal_univ, one_smul, ← ha] at hnn
  nlinarith

theorem probIcc : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-! ## Step 1: `∬ (f U − f V)² = 2 Var f` -/

theorem double_eq_two_var {f : UG d → ℝ} (hf : Continuous f) :
    ∫ U, ∫ V, (f U - f V) ^ 2 ∂haarU ∂haarU = 2 * varU f := by
  set m := ∫ V, f V ∂haarU with hm
  have hc : Continuous fun V => f V - m := hf.sub continuous_const
  have hz : ∫ V, (f V - m) ∂haarU = 0 := by
    rw [integral_sub (integrable_haarU_of_continuous _ hf) (integrable_const m), integral_const]
    simp [← hm]
  have inner : ∀ U, ∫ V, (f U - f V) ^ 2 ∂haarU = (f U - m) ^ 2 + varU f := by
    intro U
    have e : (fun V => (f U - f V) ^ 2)
        = fun V => ((f U - m) ^ 2 - 2 * (f U - m) * (f V - m)) + (f V - m) ^ 2 := by
      funext V; ring
    have i2 : Integrable (fun V => 2 * (f U - m) * (f V - m)) haarU := (integrable_haarU_of_continuous _ hc).const_mul _
    have i1 : Integrable (fun V => (f U - m) ^ 2 - 2 * (f U - m) * (f V - m)) haarU :=
      (integrable_const _).sub i2
    have i3 : Integrable (fun V => (f V - m) ^ 2) haarU := integrable_haarU_of_continuous _ (hc.pow 2)
    rw [e, integral_add i1 i3, integral_sub (integrable_const _) i2,
      integral_const_mul, hz, integral_const]
    simp [varU, ← hm]
  have i3 : Integrable (fun V => (f V - m) ^ 2) haarU := integrable_haarU_of_continuous _ (hc.pow 2)
  rw [integral_congr_ae (Eventually.of_forall inner),
    integral_add i3 (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  simp only [varU, ← hm]
  ring

/-! ## Step 4: the bound along one path, integrated over `U` -/

theorem deriv_along {f : UG d → ℝ} {Φ : UG d → 𝕄} (h : PathGrad f Φ) (U : UG d) {K : 𝕄}
    (hK : K.IsHermitian) (θ : ℝ) :
    HasDerivAt (fun t => f (pathUG U hK t)) ((Φ (pathUG U hK θ) * K).trace.re) θ := by
  have h0 := h.deriv (pathUG U hK θ) K hK
  have h1 := HasDerivAt.comp_sub_const θ θ (by rw [sub_self]; exact h0)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show f (pathUG U hK t) = f (pathUG (pathUG U hK θ) hK (t - θ))
  congr 1
  apply Subtype.ext
  show pathU (U : 𝕄) K t = pathU (pathU (U : 𝕄) K θ) K (t - θ)
  rw [pathU_add, add_sub_cancel]

theorem path_bound {f : UG d → ℝ} {Φ : UG d → 𝕄} (h : PathGrad f Φ) {K : 𝕄}
    (hK : K.IsHermitian) :
    ∫ U, (f (pathUG U hK 1) - f U) ^ 2 ∂haarU ≤ ∫ U, ((Φ U * K).trace.re) ^ 2 ∂haarU := by
  have := probIcc
  set μ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  set ψ : UG d → ℝ := fun V => ((Φ V * K).trace.re) ^ 2 with hψ
  have hΦc := h.contΦ
  have hlin : Continuous fun V : UG d => (Φ V * K).trace.re := by fun_prop
  have hψc : Continuous ψ := hlin.pow 2
  set G : UG d × ℝ → ℝ := fun p => ψ (pathUG p.1 hK p.2) with hG
  have hGc : Continuous G := hψc.comp ((continuous_pathUG hK).comp continuous_swap)
  obtain ⟨M, -, hM⟩ := exists_bound hψc
  have hGi : Integrable G ((haarU (d := d)).prod μ) :=
    Integrable.of_bound hGc.aestronglyMeasurable M
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _)
  have hpt : ∀ U, (f (pathUG U hK 1) - f U) ^ 2 ≤ ∫ θ, G (U, θ) ∂μ := by
    intro U
    set g' : ℝ → ℝ := fun θ => (Φ (pathUG U hK θ) * K).trace.re with hg'
    have hg'c : Continuous g' :=
      hlin.comp ((continuous_pathUG hK).comp (continuous_id.prodMk continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => deriv_along h U hK θ) (hg'c.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hftc
    have h0 : f (pathUG U hK 0) = f U := by
      congr 1; exact Subtype.ext (pathU_zero _ _)
    rw [h0] at hftc
    rw [← hftc]
    exact sq_integral_le hg'c.integrableOn_Icc (hg'c.pow 2).integrableOn_Icc
  have hc : ∀ θ, ∫ U, G (U, θ) ∂haarU = ∫ U, ψ U ∂haarU := fun θ =>
    integral_mul_right_eq_self (μ := haarU) ψ ⟨_, exp_smul_I_mem_unitary hK θ⟩
  calc ∫ U, (f (pathUG U hK 1) - f U) ^ 2 ∂haarU
      ≤ ∫ U, ∫ θ, G (U, θ) ∂μ ∂haarU :=
        integral_mono_of_nonneg (Eventually.of_forall fun U => sq_nonneg _)
          hGi.integral_prod_left (Eventually.of_forall hpt)
    _ = ∫ θ, ∫ U, G (U, θ) ∂haarU ∂μ := integral_integral_swap hGi
    _ = ∫ θ, ∫ U, ψ U ∂haarU ∂μ := integral_congr_ae (Eventually.of_forall hc)
    _ = ∫ U, ψ U ∂haarU := by rw [integral_const]; simp

/-! ## Steps 3–4: the pointwise-in-`W` bound -/

theorem inner_bound (hd : 2 ≤ d) {f : UG d → ℝ} {Φ : UG d → 𝕄} (h : PathGrad f Φ) (W : UG d) :
    ∫ Q, ∫ U, (f U - f (U * (Q * W * Q⁻¹))) ^ 2 ∂haarU ∂haarU
      ≤ Bd d / ((d : ℝ) ^ 2 - 1) * ∫ U, ((Φ U * Φ U).trace.re) ∂haarU := by
  obtain ⟨H, hH, hexp, hB⟩ := exists_short_log W hd
  have hKQ : ∀ Q : UG d, ((Q : 𝕄) * H * (Q : 𝕄)ᴴ).IsHermitian := by
    intro Q
    unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have hpath : ∀ Q U : UG d, U * (Q * W * Q⁻¹) = pathUG U (hKQ Q) 1 := by
    intro Q U
    apply Subtype.ext
    rw [coe_pathUG, pathU]
    simp only [UnitaryGroup.mul_val, Rqc.coe_inv_unitaryGroup, Complex.ofReal_one, one_smul]
    rw [← hexp, exp_conj_unitary_I Q.2]
  have step : ∀ Q : UG d, ∫ U, (f U - f (U * (Q * W * Q⁻¹))) ^ 2 ∂haarU ≤
      ∫ U, ((Φ U * ((Q : 𝕄) * H * (Q : 𝕄)ᴴ)).trace.re) ^ 2 ∂haarU := by
    intro Q
    refine le_of_eq_of_le ?_ (path_bound h (hKQ Q))
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show (f U - f (U * (Q * W * Q⁻¹))) ^ 2 = (f (pathUG U (hKQ Q) 1) - f U) ^ 2
    rw [hpath]; ring
  have hΦc := h.contΦ
  have hcoe := continuous_coe (d := d)
  have hcont : Continuous fun p : UG d × UG d =>
      ((Φ p.2 * ((p.1 : 𝕄) * H * (p.1 : 𝕄)ᴴ)).trace.re) ^ 2 := by fun_prop
  have hdpos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have ha : 0 ≤ ∫ U, ((Φ U * Φ U).trace.re) ∂haarU :=
    integral_nonneg fun U => trace_herm_sq_re_nonneg _ (h.herm U)
  set T : UG d → UG d → ℝ := fun Q U => ((Φ U * ((Q : 𝕄) * H * (Q : 𝕄)ᴴ)).trace.re) ^ 2
    with hT
  set c : ℝ := (H * H).trace.re - H.trace.re ^ 2 / d with hc
  have s1 : ∫ Q, ∫ U, (f U - f (U * (Q * W * Q⁻¹))) ^ 2 ∂haarU ∂haarU
      ≤ ∫ Q, ∫ U, T Q U ∂haarU ∂haarU := by
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun Q => integral_nonneg fun U => sq_nonneg _) ?_
      (Eventually.of_forall step)
    exact integrable_haarU_of_continuous _ (cont_param (F := T) hcont)
  have s2 : ∫ Q, ∫ U, T Q U ∂haarU ∂haarU = ∫ U, ∫ Q, T Q U ∂haarU ∂haarU :=
    integral_integral_swap (f := T) (integrable_of_continuous _ hcont)
  have s3 : ∀ U, ∫ Q, T Q U ∂haarU = (Φ U * Φ U).trace.re * c / ((d : ℝ) ^ 2 - 1) := fun U =>
    integral_trace_conj_sq_real _ _ (h.herm U) hH (h.trace0 U) hd
  have s4 : ∫ U, (Φ U * Φ U).trace.re * c / ((d : ℝ) ^ 2 - 1) ∂haarU
      = (∫ U, ((Φ U * Φ U).trace.re) ∂haarU) * c / ((d : ℝ) ^ 2 - 1) := by
    rw [integral_div, integral_mul_const]
  rw [s2, integral_congr_ae (Eventually.of_forall s3), s4] at s1
  refine s1.trans ?_
  rw [div_mul_eq_mul_div, mul_comm (Bd d)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB ha) hdpos.le

/-! ## The coupling theorem -/

theorem var_le_of_pathGrad (hd : 2 ≤ d) {f : UG d → ℝ} {Φ : UG d → 𝕄} (h : PathGrad f Φ) :
    varU f ≤ Bd d / (2 * ((d : ℝ) ^ 2 - 1)) * ∫ U, ((Φ U * Φ U).trace.re) ∂haarU := by
  have hf := h.cont
  set C := Bd d / ((d : ℝ) ^ 2 - 1) * ∫ U, ((Φ U * Φ U).trace.re) ∂haarU with hC
  have hF : Continuous fun p : UG d × UG d × UG d =>
      (f p.1 - f (p.1 * (p.2.1 * p.2.2 * p.2.1⁻¹))) ^ 2 := by fun_prop
  have hinv : ∀ U : UG d, ∫ V, (f U - f V) ^ 2 ∂haarU
      = ∫ Q, ∫ W, (f U - f (U * (Q * W * Q⁻¹))) ^ 2 ∂haarU ∂haarU := by
    intro U
    have hQ : ∀ Q : UG d, ∫ W, (f U - f (U * (Q * W * Q⁻¹))) ^ 2 ∂haarU
        = ∫ V, (f U - f V) ^ 2 ∂haarU := by
      intro Q
      have e1 := integral_mul_left_eq_self (μ := haarU)
        (fun x : UG d => (f U - f (U * (x * Q⁻¹))) ^ 2) Q
      have e2 := integral_mul_right_eq_self (μ := haarU)
        (fun x : UG d => (f U - f (U * x)) ^ 2) Q⁻¹
      have e3 := integral_mul_left_eq_self (μ := haarU) (fun x : UG d => (f U - f x) ^ 2) U
      rw [e1, e2, e3]
    rw [integral_congr_ae (Eventually.of_forall hQ), integral_const]
    simp
  have hsw := triple_swap (fun U Q W => (f U - f (U * (Q * W * Q⁻¹))) ^ 2) hF
  have h2 : 2 * varU f ≤ C := by
    rw [← double_eq_two_var hf, integral_congr_ae (Eventually.of_forall hinv), hsw]
    calc _ ≤ ∫ _W : UG d, C ∂haarU :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun W =>
              integral_nonneg fun Q => integral_nonneg fun U => sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun W => inner_bound hd h W)
      _ = C := by rw [integral_const]; simp
  have : Bd d / (2 * ((d : ℝ) ^ 2 - 1)) * ∫ U, ((Φ U * Φ U).trace.re) ∂haarU = C / 2 := by
    rw [hC, show Bd d / (2 * ((d : ℝ) ^ 2 - 1)) = Bd d / ((d : ℝ) ^ 2 - 1) / 2 by
      rw [div_div, mul_comm]]
    ring
  linarith

end Rqc.Poincare
