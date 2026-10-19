import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import ExactEntropy.Rate4.Pointwise

/-!
# Rate note 4, §3: Hölder assembly of the cubic remainder (Prop. 3.5, bound part, l. 282–285)

Abstract probability space; integrability is supplied by a hypothesis `hint` ("every continuous function is
integrable"), which on the path space is `Walk.integrable_of_continuous_path`.
* `holder34`: `E[|f|³g] ≤ (Ef⁴)^{3/4}(Eg⁴)^{1/4}` for `g ≥ 0` (written `√A·√√A·√√B`); e.g. Cauchy–Schwarz twice
  (`E[f²·|f|g] ≤ √(Ef⁴)√(E f²g²)`, `E f²g² ≤ √(Ef⁴)√(Eg⁴)`), template `Rate2.cub_cs` (private: copy it);
* `abs_cube_le`: `E|f|³ ≤ (Ef⁴)^{3/4}` (`holder34` with `g = 1`);
* `cubic_abstract` (**Prop. 3.5**, abstract form): with `r₃ = log Z − ζ + ζ²/2`, `E ζ = 0`,
  `|E log Z + Eζ²/2 + E[Gζ³]| ≤ U^{3/4}(1 + 3Λ^{1/4} + log(m + e³))` given `Eζ⁴ ≤ U`, `E(log Z)⁴ ≤ Λ`, `E m̂₂ ≤ m`,
  `log Z ≤ G ≤ log m̂₂ − log Z` pointwise (Lemma 3.4(a)), via `cubic_pointwise`, `holder34` (three times, no
  Minkowski needed: the three summands are bounded separately) and `jensen_logpow4` (in `Rate4/Renyi.lean`; to
  avoid a dependency cycle the Jensen step enters here as the hypothesis `hJ`).
-/

open MeasureTheory Real

noncomputable section

namespace Rate4

section cs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy–Schwarz for nonnegative functions with square-integrable squares (copied, prefixed
`hd_`, from the private `Rate2.cub_cs`: `private` declarations of other files are not
accessible). -/
private theorem hd_cs (f g : Ω → ℝ) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) (hg2 : Integrable (fun ω => g ω ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ
      ∧ ∫ ω, f ω * g ω ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm).2 hf2
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).2 hg2
  refine ⟨hf.integrable_mul hg, ?_⟩
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by rw [h2]; exact hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by rw [h2]; exact hg
  have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hf' hg'
  have e1 : ∫ ω, f ω ^ (2 : ℝ) ∂μ = ∫ ω, f ω ^ 2 ∂μ := by
    congr 1; funext ω; rw [Real.rpow_two]
  have e2 : ∫ ω, g ω ^ (2 : ℝ) ∂μ = ∫ ω, g ω ^ 2 ∂μ := by
    congr 1; funext ω; rw [Real.rpow_two]
  rw [e1, e2] at hHold
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

end cs

section abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hölder with exponents `(4/3, 4)`: `E[|f|³g] ≤ (Ef⁴)^{3/4}(Eg⁴)^{1/4}` -/
theorem holder34 (f g : Ω → ℝ) (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hg0 : ∀ ω, 0 ≤ g ω) (hf4 : Integrable (fun ω => f ω ^ 4) μ)
    (hg4 : Integrable (fun ω => g ω ^ 4) μ) :
    ∫ ω, |f ω| ^ 3 * g ω ∂μ
      ≤ √(∫ ω, f ω ^ 4 ∂μ) * √(√(∫ ω, f ω ^ 4 ∂μ)) * √(√(∫ ω, g ω ^ 4 ∂μ)) := by
  -- Step 2 first: `∫ f²g² ≤ √∫f⁴ · √∫g⁴`
  have hf2m : AEStronglyMeasurable (fun ω => f ω ^ 2) μ := by fun_prop
  have hg2m : AEStronglyMeasurable (fun ω => g ω ^ 2) μ := by fun_prop
  have hf2sq : Integrable (fun ω => (f ω ^ 2) ^ 2) μ := by
    have : (fun ω => (f ω ^ 2) ^ 2) = (fun ω => f ω ^ 4) := by funext ω; ring
    rw [this]; exact hf4
  have hg2sq : Integrable (fun ω => (g ω ^ 2) ^ 2) μ := by
    have : (fun ω => (g ω ^ 2) ^ 2) = (fun ω => g ω ^ 4) := by funext ω; ring
    rw [this]; exact hg4
  obtain ⟨hfg2int, hfg2le⟩ := hd_cs (fun ω => f ω ^ 2) (fun ω => g ω ^ 2) hf2m hg2m
    (fun ω => sq_nonneg _) (fun ω => sq_nonneg _) hf2sq hg2sq
  have hfg2eq : (fun ω => f ω ^ 2 * g ω ^ 2) = (fun ω => f ω ^ 2 * g ω ^ 2) := rfl
  have hf2sqeq : ∫ ω, (f ω ^ 2) ^ 2 ∂μ = ∫ ω, f ω ^ 4 ∂μ := by
    congr 1; funext ω; ring
  have hg2sqeq : ∫ ω, (g ω ^ 2) ^ 2 ∂μ = ∫ ω, g ω ^ 4 ∂μ := by
    congr 1; funext ω; ring
  rw [hf2sqeq, hg2sqeq] at hfg2le
  -- Step 1: `∫ f²·(|f|g) ≤ √∫f⁴ · √∫f²g²`
  have hfabsm : AEStronglyMeasurable (fun ω => |f ω| * g ω) μ := by fun_prop
  have habsg2 : Integrable (fun ω => (|f ω| * g ω) ^ 2) μ := by
    have heq : (fun ω => (|f ω| * g ω) ^ 2) = (fun ω => f ω ^ 2 * g ω ^ 2) := by
      funext ω; rw [mul_pow, sq_abs]
    rw [heq]; exact hfg2int
  obtain ⟨_, hstep1⟩ := hd_cs (fun ω => f ω ^ 2) (fun ω => |f ω| * g ω) hf2m hfabsm
    (fun ω => sq_nonneg _) (fun ω => mul_nonneg (abs_nonneg _) (hg0 ω)) hf2sq habsg2
  have hstep1eq : ∫ ω, f ω ^ 2 * (|f ω| * g ω) ∂μ = ∫ ω, |f ω| ^ 3 * g ω ∂μ := by
    congr 1; funext ω
    rw [show f ω ^ 2 * (|f ω| * g ω) = |f ω| ^ 3 * g ω by
      rw [show f ω ^ 2 = |f ω| ^ 2 by rw [sq_abs]]; ring]
  have habsg2eq : ∫ ω, (|f ω| * g ω) ^ 2 ∂μ = ∫ ω, f ω ^ 2 * g ω ^ 2 ∂μ := by
    congr 1; funext ω; rw [mul_pow, sq_abs]
  rw [hstep1eq, hf2sqeq, habsg2eq] at hstep1
  -- combine
  have hchain : ∫ ω, |f ω| ^ 3 * g ω ∂μ
      ≤ √(∫ ω, f ω ^ 4 ∂μ) * √(∫ ω, f ω ^ 2 * g ω ^ 2 ∂μ) := hstep1
  have hmono : √(∫ ω, f ω ^ 2 * g ω ^ 2 ∂μ)
      ≤ √(√(∫ ω, f ω ^ 4 ∂μ) * √(∫ ω, g ω ^ 4 ∂μ)) :=
    Real.sqrt_le_sqrt hfg2le
  have hfsqrt0 : 0 ≤ √(∫ ω, f ω ^ 4 ∂μ) := Real.sqrt_nonneg _
  have hfinal : √(∫ ω, f ω ^ 4 ∂μ) * √(∫ ω, f ω ^ 2 * g ω ^ 2 ∂μ)
      ≤ √(∫ ω, f ω ^ 4 ∂μ) * √(√(∫ ω, f ω ^ 4 ∂μ) * √(∫ ω, g ω ^ 4 ∂μ)) :=
    mul_le_mul_of_nonneg_left hmono hfsqrt0
  rw [Real.sqrt_mul (Real.sqrt_nonneg _)] at hfinal
  linarith [hchain.trans hfinal]

/-- `E|f|³ ≤ (Ef⁴)^{3/4}` -/
theorem abs_cube_le (f : Ω → ℝ) (hfm : AEStronglyMeasurable f μ)
    (hf4 : Integrable (fun ω => f ω ^ 4) μ) :
    ∫ ω, |f ω| ^ 3 ∂μ ≤ √(∫ ω, f ω ^ 4 ∂μ) * √(√(∫ ω, f ω ^ 4 ∂μ)) := by
  have h1i : Integrable (fun _ : Ω => (1 : ℝ) ^ 4) μ := by simpa using integrable_const (1 : ℝ)
  have h1m : AEStronglyMeasurable (fun _ : Ω => (1 : ℝ)) μ := aestronglyMeasurable_const
  have := holder34 f (fun _ => (1 : ℝ)) hfm h1m (fun _ => zero_le_one) hf4 h1i
  simpa using this

end abstract

section cubic

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **Proposition 3.5**, abstract form -/
theorem cubic_abstract (hint : ∀ f : Ω → ℝ, Continuous f → Integrable f μ)
    (Z G m2 : Ω → ℝ) (hZc : Continuous Z) (hGc : Continuous G) (hm2c : Continuous m2)
    (hZ : ∀ ω, 0 < Z ω) (hm2 : ∀ ω, 0 ≤ m2 ω)
    (hGlo : ∀ ω, Real.log (Z ω) ≤ G ω) (hGhi : ∀ ω, G ω ≤ Real.log (m2 ω) - Real.log (Z ω))
    (hmean : ∫ ω, Z ω ∂μ = 1)
    (hJ : ∫ ω, Real.log (m2 ω + exp 3) ^ 4 ∂μ ≤ Real.log (∫ ω, m2 ω ∂μ + exp 3) ^ 4)
    (U Λ m : ℝ) (hU : ∫ ω, (Z ω - 1) ^ 4 ∂μ ≤ U) (hΛ : ∫ ω, Real.log (Z ω) ^ 4 ∂μ ≤ Λ)
    (hm : ∫ ω, m2 ω ∂μ ≤ m) :
    |∫ ω, Real.log (Z ω) ∂μ + (∫ ω, (Z ω - 1) ^ 2 ∂μ) / 2 + ∫ ω, G ω * (Z ω - 1) ^ 3 ∂μ|
      ≤ √U * √(√U) * (1 + 3 * √(√Λ) + Real.log (m + exp 3)) := by
  -- continuity of the basic building blocks
  have hlogZc : Continuous fun ω => Real.log (Z ω) := hZc.log fun ω => (hZ ω).ne'
  have hZm1c : Continuous fun ω => Z ω - 1 := hZc.sub continuous_const
  have hZm1sqc : Continuous fun ω => (Z ω - 1) ^ 2 := hZm1c.pow 2
  have hZm1cubec : Continuous fun ω => (Z ω - 1) ^ 3 := hZm1c.pow 3
  have hr3c : Continuous fun ω => Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2 :=
    (hlogZc.sub hZm1c).add (hZm1sqc.div_const 2)
  have hGZ3c : Continuous fun ω => G ω * (Z ω - 1) ^ 3 := hGc.mul hZm1cubec
  have hphic : Continuous fun ω =>
      (Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) + G ω * (Z ω - 1) ^ 3 :=
    hr3c.add hGZ3c
  have hm2e3pos : ∀ ω, (0 : ℝ) < m2 ω + exp 3 := fun ω => by
    have := hm2 ω; have := Real.exp_pos (3 : ℝ); linarith
  have hlogm2c : Continuous fun ω => Real.log (m2 ω + exp 3) :=
    (hm2c.add continuous_const).log fun ω => (hm2e3pos ω).ne'
  have hAc : Continuous fun ω => |Z ω - 1| ^ 3 := hZm1c.abs.pow 3
  have hBc : Continuous fun ω => |Z ω - 1| ^ 3 * |Real.log (Z ω)| :=
    hAc.mul hlogZc.abs
  have hCc : Continuous fun ω => |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) :=
    hAc.mul hlogm2c
  have h3logc : Continuous fun ω => 3 * |Real.log (Z ω)| := hlogZc.abs.const_mul 3
  have hsumc : Continuous fun ω => 1 + 3 * |Real.log (Z ω)| + Real.log (m2 ω + exp 3) :=
    (continuous_const.add h3logc).add hlogm2c
  have hψc : Continuous fun ω =>
      |Z ω - 1| ^ 3 * (1 + 3 * |Real.log (Z ω)| + Real.log (m2 ω + exp 3)) :=
    hAc.mul hsumc
  -- integrability
  have hZi := hint Z hZc
  have hZm1i := hint _ hZm1c
  have hZm1sqi := hint _ hZm1sqc
  have hlogZi := hint _ hlogZc
  have hr3i := hint _ hr3c
  have hGZ3i := hint _ hGZ3c
  have hphii := hint _ hphic
  have hAi := hint _ hAc
  have hBi := hint _ hBc
  have hCi := hint _ hCc
  have hψi := hint _ hψc
  -- `E ζ = 0`
  have hZm1int : ∫ ω, (Z ω - 1) ∂μ = 0 := by
    rw [integral_sub hZi (integrable_const (1 : ℝ))]
    simp [hmean]
  -- `∫ r₃(Z) = ∫ log Z - ∫ ζ + (∫ ζ²)/2`
  have hlogZm1i : Integrable (fun ω => Real.log (Z ω) - (Z ω - 1)) μ := hlogZi.sub' hZm1i
  have hZm1sqdiv2i : Integrable (fun ω => (Z ω - 1) ^ 2 / 2) μ := hZm1sqi.div_const 2
  have hr3eq : ∫ ω, (Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) ∂μ
      = (∫ ω, Real.log (Z ω) ∂μ) - (∫ ω, (Z ω - 1) ∂μ) + (∫ ω, (Z ω - 1) ^ 2 ∂μ) / 2 := by
    rw [integral_add hlogZm1i hZm1sqdiv2i, integral_sub hlogZi hZm1i, integral_div]
  -- `S = ∫ φ` where `φ = r₃(Z) + G ζ³`
  have hSeq : (∫ ω, Real.log (Z ω) ∂μ) + (∫ ω, (Z ω - 1) ^ 2 ∂μ) / 2
      + ∫ ω, G ω * (Z ω - 1) ^ 3 ∂μ
      = ∫ ω, (Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) + G ω * (Z ω - 1) ^ 3 ∂μ := by
    rw [integral_add hr3i hGZ3i]
    linarith [hr3eq, hZm1int]
  -- `|S| ≤ ∫ |φ| ≤ ∫ ψ`
  have hpt : ∀ ω, |(Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) + G ω * (Z ω - 1) ^ 3|
      ≤ |Z ω - 1| ^ 3 * (1 + 3 * |Real.log (Z ω)| + Real.log (m2 ω + exp 3)) := by
    intro ω
    have hcp := cubic_pointwise (Z ω) (m2 ω) (G ω - Real.log (Z ω)) (hZ ω) (hm2 ω)
      (by linarith [hGlo ω]) (by linarith [hGhi ω])
    have heq : (Z ω - 1) ^ 3 * (G ω - Real.log (Z ω) + Real.log (Z ω))
        = G ω * (Z ω - 1) ^ 3 := by ring
    rwa [heq] at hcp
  have hstep1 : |∫ ω, (Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) + G ω * (Z ω - 1) ^ 3
      ∂μ| ≤ ∫ ω, |(Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) + G ω * (Z ω - 1) ^ 3| ∂μ :=
    abs_integral_le_integral_abs
  have hstep2 := integral_mono hphii.abs hψi hpt
  -- split `∫ ψ`
  have hψsplit : ∀ ω, |Z ω - 1| ^ 3 * (1 + 3 * |Real.log (Z ω)| + Real.log (m2 ω + exp 3))
      = |Z ω - 1| ^ 3 + 3 * (|Z ω - 1| ^ 3 * |Real.log (Z ω)|)
        + |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) := by
    intro ω; ring
  have hABi : Integrable (fun ω => |Z ω - 1| ^ 3 + 3 * (|Z ω - 1| ^ 3 * |Real.log (Z ω)|)) μ :=
    hAi.fun_add (hBi.const_mul 3)
  have hψeq : ∫ ω, |Z ω - 1| ^ 3 * (1 + 3 * |Real.log (Z ω)| + Real.log (m2 ω + exp 3)) ∂μ
      = (∫ ω, |Z ω - 1| ^ 3 ∂μ) + 3 * (∫ ω, |Z ω - 1| ^ 3 * |Real.log (Z ω)| ∂μ)
        + ∫ ω, |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) ∂μ := by
    have heq : (fun ω => |Z ω - 1| ^ 3 * (1 + 3 * |Real.log (Z ω)| + Real.log (m2 ω + exp 3)))
        = fun ω => (|Z ω - 1| ^ 3 + 3 * (|Z ω - 1| ^ 3 * |Real.log (Z ω)|))
          + |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) := by
      funext ω; rw [hψsplit ω]
    calc ∫ ω, |Z ω - 1| ^ 3 * (1 + 3 * |Real.log (Z ω)| + Real.log (m2 ω + exp 3)) ∂μ
        = ∫ ω, (|Z ω - 1| ^ 3 + 3 * (|Z ω - 1| ^ 3 * |Real.log (Z ω)|))
            + |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) ∂μ := by rw [heq]
      _ = (∫ ω, |Z ω - 1| ^ 3 + 3 * (|Z ω - 1| ^ 3 * |Real.log (Z ω)|) ∂μ)
            + ∫ ω, |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) ∂μ := integral_add hABi hCi
      _ = ((∫ ω, |Z ω - 1| ^ 3 ∂μ) + 3 * ∫ ω, |Z ω - 1| ^ 3 * |Real.log (Z ω)| ∂μ)
            + ∫ ω, |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) ∂μ := by
          rw [integral_add hAi (hBi.const_mul 3), integral_const_mul]
  -- bound the three pieces
  have hZ4m : AEStronglyMeasurable (fun ω => Z ω - 1) μ := hZm1i.aestronglyMeasurable
  have hZ4i : Integrable (fun ω => (Z ω - 1) ^ 4) μ := hint _ (hZm1c.pow 4)
  set M := √(∫ ω, (Z ω - 1) ^ 4 ∂μ) * √(√(∫ ω, (Z ω - 1) ^ 4 ∂μ)) with hMdef
  have hM_le : M ≤ √U * √(√U) := by
    have h1 : √(∫ ω, (Z ω - 1) ^ 4 ∂μ) ≤ √U := Real.sqrt_le_sqrt hU
    have h2 : √(√(∫ ω, (Z ω - 1) ^ 4 ∂μ)) ≤ √(√U) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hU)
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hUM0 : 0 ≤ √U * √(√U) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- term A
  have hA_le : ∫ ω, |Z ω - 1| ^ 3 ∂μ ≤ M := abs_cube_le (fun ω => Z ω - 1) hZ4m hZ4i
  have hA_final : ∫ ω, |Z ω - 1| ^ 3 ∂μ ≤ √U * √(√U) := hA_le.trans hM_le
  -- term B
  have hlogZ4i : Integrable (fun ω => Real.log (Z ω) ^ 4) μ := hint _ (hlogZc.pow 4)
  have habs4eq : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    have h := sq_abs x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [h]
      _ = x ^ 4 := by ring
  have hlogZabs4i : Integrable (fun ω => |Real.log (Z ω)| ^ 4) μ := by
    have heq : (fun ω => |Real.log (Z ω)| ^ 4) = fun ω => Real.log (Z ω) ^ 4 := by
      funext ω; rw [habs4eq]
    rw [heq]; exact hlogZ4i
  have hB_le := holder34 (fun ω => Z ω - 1) (fun ω => |Real.log (Z ω)|) hZ4m
    (continuous_abs.comp_aestronglyMeasurable hlogZi.aestronglyMeasurable)
    (fun ω => abs_nonneg _) hZ4i hlogZabs4i
  have hB_eq1 : ∫ ω, |Z ω - 1| ^ 3 * |Real.log (Z ω)| ∂μ ≤ M * √(√(∫ ω, |Real.log (Z ω)| ^ 4 ∂μ)) :=
    hB_le
  have hΛ4eq : ∫ ω, |Real.log (Z ω)| ^ 4 ∂μ = ∫ ω, Real.log (Z ω) ^ 4 ∂μ := by
    congr 1; funext ω; rw [habs4eq]
  have hB_final : ∫ ω, |Z ω - 1| ^ 3 * |Real.log (Z ω)| ∂μ ≤ √U * √(√U) * √(√Λ) := by
    rw [hΛ4eq] at hB_eq1
    have h3 : √(√(∫ ω, Real.log (Z ω) ^ 4 ∂μ)) ≤ √(√Λ) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hΛ)
    have h4 : M * √(√(∫ ω, Real.log (Z ω) ^ 4 ∂μ)) ≤ √U * √(√U) * √(√Λ) :=
      le_trans (mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left h3 hUM0)
    exact hB_eq1.trans h4
  -- term C
  have hLpos : (3 : ℝ) ≤ Real.log (m + exp 3) := by
    have hm3 : 0 ≤ m := le_trans (integral_nonneg hm2) hm
    have : Real.log (exp 3) ≤ Real.log (m + exp 3) :=
      Real.log_le_log (Real.exp_pos 3) (by linarith)
    rwa [Real.log_exp] at this
  have hL0 : (0 : ℝ) ≤ Real.log (m + exp 3) := by linarith
  have hm2int4i : Integrable (fun ω => Real.log (m2 ω + exp 3) ^ 4) μ := hint _ (hlogm2c.pow 4)
  have hlogm2_nonneg : ∀ ω, 0 ≤ Real.log (m2 ω + exp 3) := fun ω => by
    have h1 : (1 : ℝ) ≤ exp 3 := Real.one_le_exp (by norm_num)
    exact Real.log_nonneg (by linarith [hm2 ω])
  have hlogm2i := hint _ hlogm2c
  have hC_le := holder34 (fun ω => Z ω - 1) (fun ω => Real.log (m2 ω + exp 3)) hZ4m
    hlogm2i.aestronglyMeasurable hlogm2_nonneg hZ4i hm2int4i
  have hmnonneg : (0 : ℝ) ≤ ∫ ω, m2 ω ∂μ := integral_nonneg hm2
  have hJm : Real.log (∫ ω, m2 ω ∂μ + exp 3) ≤ Real.log (m + exp 3) :=
    Real.log_le_log (by linarith [Real.exp_pos (3 : ℝ)]) (by linarith)
  have hJmpos : (0 : ℝ) ≤ Real.log (∫ ω, m2 ω ∂μ + exp 3) := by
    have h1 : (1 : ℝ) ≤ exp 3 := Real.one_le_exp (by norm_num)
    exact Real.log_nonneg (by linarith)
  have hJ4le : Real.log (∫ ω, m2 ω ∂μ + exp 3) ^ 4 ≤ Real.log (m + exp 3) ^ 4 :=
    pow_le_pow_left₀ hJmpos hJm 4
  have hg4bound : ∫ ω, Real.log (m2 ω + exp 3) ^ 4 ∂μ ≤ Real.log (m + exp 3) ^ 4 :=
    hJ.trans hJ4le
  have hsqrtsqrt : √(√(Real.log (m + exp 3) ^ 4)) = Real.log (m + exp 3) := by
    rw [show Real.log (m + exp 3) ^ 4 = (Real.log (m + exp 3) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hL0]
  have hC_eq1 : ∫ ω, |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) ∂μ
      ≤ M * √(√(∫ ω, Real.log (m2 ω + exp 3) ^ 4 ∂μ)) := hC_le
  have hC_final : ∫ ω, |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) ∂μ
      ≤ √U * √(√U) * Real.log (m + exp 3) := by
    have h5 : √(√(∫ ω, Real.log (m2 ω + exp 3) ^ 4 ∂μ)) ≤ Real.log (m + exp 3) := by
      have := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hg4bound)
      rwa [hsqrtsqrt] at this
    have h6 : M * √(√(∫ ω, Real.log (m2 ω + exp 3) ^ 4 ∂μ)) ≤ √U * √(√U) * Real.log (m + exp 3) :=
      le_trans (mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left h5 hUM0)
    exact hC_eq1.trans h6
  -- assemble
  rw [hSeq]
  refine hstep1.trans (hstep2.trans ?_)
  rw [hψeq]
  have hfinal : (∫ ω, |Z ω - 1| ^ 3 ∂μ) + 3 * (∫ ω, |Z ω - 1| ^ 3 * |Real.log (Z ω)| ∂μ)
      + ∫ ω, |Z ω - 1| ^ 3 * Real.log (m2 ω + exp 3) ∂μ
      ≤ √U * √(√U) * (1 + 3 * √(√Λ) + Real.log (m + exp 3)) := by
    nlinarith [hA_final, hB_final, hC_final]
  exact hfinal

end cubic

end Rate4
