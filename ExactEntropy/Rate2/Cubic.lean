import ExactEntropy.Rate2.ExactT2
import ExactEntropy.Rate.Decomp
import ExactEntropy.Rate.Zeta4Moment
import Mathlib.Analysis.Complex.ExponentialBounds
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.PowerSums

/-!
# Rate note 2, §2: the exact decomposition and the moment errors (l. 145–193)

* `decomp2` (**Lemma 2.1**): `E S_t − log d = E log Z − (T₂ − 3Cov(D̂,Z)) + E[Gζ³]`, `G = D̂/Z`
  (pointwise `1/Z = 1 − ζ + ζ² − ζ³/Z` and `1 − ζ + ζ² = 3 − 3Z + Z²`; `Cov = Rate.covDZ`, whose
  definition `E[D̂Z] − E D̂` makes the identity hold without `E Z = 1`);
* `G_upper`, `G_good` (**Lemma 2.2**, good event): Jensen `G ≤ log(m̂₂/Z)`, and on `{Z ≥ 1/2}`
  `−2/e ≤ G ≤ 2√2 m̂₂^{1/2}`; the bad-event bound `|G| ≤ d(1+Λ₀)` is `Rate.abs_G_le_of_small`;
* `mom_abstract` (**Prop. 2.3**, abstract probability space): with `r₃ = log(1+ζ) − ζ + ζ²/2`,
  `|E log Z + Eζ²/2| + |E[Gζ³]| ≤ (2/3 + 2/e)√(𝒱𝒰) + 2√2 ℳ^{1/4}𝒰^{3/4} + 16(L + Λ₀ + 3/2)𝒰`
  (`ℳ^{1/4} = √√ℳ`, `𝒰^{3/4} = √𝒰 √√𝒰`); Cauchy–Schwarz, Hölder `(4, 4/3)`, Markov `P(𝒜) ≤ 16𝒰`;
* `Mb_le_MT` (`ℳ ≤ M_τ = e^{3/4}(1+1.19τ)²`), `mom_scalar` (the polynomial form `≤ R_m(τ)/d³`),
  `intZsq_le` (`E(Z−1)² ≤ 𝒱`), and `mom_bound` (process form, **proved** from the parts).

Note: `Mb_le_MT` is the private `bracket_le` of `Rate/Fluct.lean` plus `e^{6τ/d} ≤ e^{3/4}`
(`FluctSimple.Mb_le` has the rounded `2.1171 > e^{3/4} = 2.11700`, too weak for `M_τ`).
-/

open MeasureTheory ProbabilityTheory Matrix Real

noncomputable section

namespace Rate2

/-! ## Lemma 2.1 -/

section process

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- **Lemma 2.1** (decomposition) -/
theorem decomp2 (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) :
    ∫ U, Fluct.S B t U ∂Walk.P t - Real.log d
      = ∫ U, Real.log (Walk.Z B t U) ∂Walk.P t - (T2 B t - 3 * Rate.covDZ B t)
        + ∫ U, Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3 ∂Walk.P t := by
  have hZpos : ∀ U, 0 < Walk.Z B t U := fun U =>
    lt_of_lt_of_le (Real.exp_pos _) (Fluct.det_floor B hd hB t U)
  have hZne : ∀ U, Walk.Z B t U ≠ 0 := fun U => (hZpos U).ne'
  have hZc := Walk.continuous_Z B hB t
  have hDc := Walk.continuous_Dhat B hB t
  have hlogi : Integrable (fun U => Real.log (Walk.Z B t U)) (Walk.P t) :=
    Walk.integrable_of_continuous_path (hZc.log hZne)
  have hdivi : Integrable (fun U => Walk.Dhat B t U / Walk.Z B t U) (Walk.P t) :=
    Walk.integrable_of_continuous_path (hDc.div hZc hZne)
  have hDi : Integrable (fun U => Walk.Dhat B t U) (Walk.P t) := Walk.integrable_Dhat B hB t
  have hDZi : Integrable (fun U => Walk.Dhat B t U * Walk.Z B t U) (Walk.P t) :=
    Walk.integrable_of_continuous_path (hDc.mul hZc)
  have hDZ2i : Integrable (fun U => Walk.Dhat B t U * Walk.Z B t U ^ 2) (Walk.P t) :=
    Walk.integrable_of_continuous_path (hDc.mul (hZc.pow 2))
  have hGi : Integrable (fun U => Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3)
      (Walk.P t) := Walk.integrable_of_continuous_path
    ((hDc.div hZc hZne).mul ((hZc.sub continuous_const).pow 3))
  have hS : ∫ U, Fluct.S B t U ∂Walk.P t
      = ∫ U, ((Real.log d + Real.log (Walk.Z B t U)) - Walk.Dhat B t U / Walk.Z B t U)
          ∂Walk.P t :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => Fluct.entropy_identity B hd hB t U)
  have hci : Integrable (fun U => Real.log d + Real.log (Walk.Z B t U)) (Walk.P t) :=
    (integrable_const _).add hlogi
  rw [integral_sub hci hdivi, integral_add (integrable_const _) hlogi, integral_const] at hS
  simp only [probReal_univ, one_smul] at hS
  have hpt : ∀ U, Walk.Dhat B t U / Walk.Z B t U
      = 3 * Walk.Dhat B t U - 3 * (Walk.Dhat B t U * Walk.Z B t U)
        + Walk.Dhat B t U * Walk.Z B t U ^ 2
        - Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3 := by
    intro U
    have hz := hZne U
    field_simp
    ring
  have hdiv : ∫ U, Walk.Dhat B t U / Walk.Z B t U ∂Walk.P t
      = 3 * ∫ U, Walk.Dhat B t U ∂Walk.P t - 3 * ∫ U, Walk.Dhat B t U * Walk.Z B t U ∂Walk.P t
        + T2 B t - ∫ U, Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3 ∂Walk.P t := by
    have h3 : Integrable (fun U => 3 * Walk.Dhat B t U) (Walk.P t) := hDi.const_mul 3
    have h3' : Integrable (fun U => 3 * (Walk.Dhat B t U * Walk.Z B t U)) (Walk.P t) :=
      hDZi.const_mul 3
    have h33 : Integrable (fun U => 3 * Walk.Dhat B t U - 3 * (Walk.Dhat B t U * Walk.Z B t U))
      (Walk.P t) := h3.sub h3'
    have h332 : Integrable (fun U => 3 * Walk.Dhat B t U - 3 * (Walk.Dhat B t U * Walk.Z B t U)
      + Walk.Dhat B t U * Walk.Z B t U ^ 2) (Walk.P t) := h33.add hDZ2i
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub h332 hGi,
      integral_add h33 hDZ2i, integral_sub h3 h3', integral_const_mul, integral_const_mul]
    rfl
  rw [hS, hdiv]
  unfold Rate.covDZ
  ring

/-! ## Lemma 2.2 -/

/-- Jensen: `G = Σρᵢ log λᵢ ≤ log Σρᵢλᵢ = log(m̂₂/Z)` (`ρᵢ = λᵢ/Σλⱼ`) -/
theorem G_upper (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Walk.Dhat B t U / Walk.Z B t U ≤ Real.log (Walk.m2 B t U / Walk.Z B t U) := by
  have hpos := fun j => Fluct.eig_pos B hB t U j
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set S := ∑ j, Fluct.eig B t U j with hSdef
  have hS : 0 < S := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hG : Walk.Dhat B t U / Walk.Z B t U
      = ∑ i, (Fluct.eig B t U i / S) * Real.log (Fluct.eig B t U i) := by
    rw [Fluct.Dhat_eq, Fluct.Z_eq, ← hSdef, div_div_div_cancel_right₀ hd0, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hM : Walk.m2 B t U / Walk.Z B t U
      = ∑ i, (Fluct.eig B t U i / S) * Fluct.eig B t U i := by
    rw [Fluct.m2_eq, Fluct.Z_eq, ← hSdef, div_div_div_cancel_right₀ hd0, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hG, hM]
  have hw1 : ∑ i, Fluct.eig B t U i / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
  have := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ)
    (w := fun i => Fluct.eig B t U i / S) (p := fun i => Fluct.eig B t U i)
    (fun i _ => div_nonneg (hpos i).le hS.le) hw1 (fun i _ => Set.mem_Ioi.2 (hpos i))
  simpa only [smul_eq_mul] using this

/-- **Lemma 2.2** on `{Z ≥ 1/2}`: `−2/e ≤ G ≤ 2√2 √m̂₂` (`log(2m̂₂) ≤ 2(√(2m̂₂) − 1)`;
`λ log λ ≥ −1/e`) -/
theorem G_good (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d)
    (hZ : 1 / 2 ≤ Walk.Z B t U) :
    -(2 / exp 1) ≤ Walk.Dhat B t U / Walk.Z B t U
      ∧ Walk.Dhat B t U / Walk.Z B t U ≤ 2 * √2 * √(Walk.m2 B t U) := by
  have hpos := fun j => Fluct.eig_pos B hB t U j
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hZ0 : 0 < Walk.Z B t U := by linarith
  constructor
  · -- `λ log λ ≥ −1/e`, so `D̂ ≥ −1/e`
    have hml : ∀ x : ℝ, 0 < x → -exp (-1) ≤ x * Real.log x := by
      intro x hx
      have hu : 0 < exp 1 * x := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos hu
      rw [Real.log_mul (exp_pos 1).ne' hx.ne', Real.log_exp] at h1
      have h2 : -(exp 1 * x)⁻¹ ≤ Real.log x := by linarith
      have h3 : x * (-(exp 1 * x)⁻¹) = -exp (-1) := by
        rw [Real.exp_neg]
        field_simp
      rw [← h3]
      exact mul_le_mul_of_nonneg_left h2 hx.le
    have hD : -exp (-1) ≤ Walk.Dhat B t U := by
      rw [Fluct.Dhat_eq, le_div_iff₀ hdR]
      have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hml _ (hpos i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have he : exp (-1) = 1 / exp 1 := by rw [Real.exp_neg, one_div]
    rw [le_div_iff₀ hZ0]
    have he0 : 0 < exp (-1) := exp_pos _
    have : -(2 / exp 1) * Walk.Z B t U ≤ -exp (-1) := by
      rw [he]
      have : 1 / exp 1 ≤ 2 / exp 1 * Walk.Z B t U := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (exp_pos 1)]; linarith
      linarith
    linarith
  · have hm0 : 0 < Walk.m2 B t U := by
      rw [Fluct.m2_eq]
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact div_pos (Finset.sum_pos (fun i _ => pow_pos (hpos i) 2) Finset.univ_nonempty) hdR
    have hv0 : 0 < Walk.m2 B t U / Walk.Z B t U := div_pos hm0 hZ0
    have hv : Walk.m2 B t U / Walk.Z B t U ≤ 2 * Walk.m2 B t U := by
      rw [div_le_iff₀ hZ0]; nlinarith
    -- `log v = 2 log √v ≤ 2(√v − 1)`
    have hlog : Real.log (Walk.m2 B t U / Walk.Z B t U)
        ≤ 2 * (√(Walk.m2 B t U / Walk.Z B t U) - 1) := by
      have hs := Real.sqrt_pos.2 hv0
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (Walk.m2 B t U / Walk.Z B t U)
          = 2 * Real.log √(Walk.m2 B t U / Walk.Z B t U) := by
        conv_lhs => rw [← Real.sq_sqrt hv0.le]
        rw [Real.log_pow]; push_cast; ring
      linarith
    have hsq : √(Walk.m2 B t U / Walk.Z B t U) ≤ √2 * √(Walk.m2 B t U) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hv
    have := G_upper B hd hB t U
    nlinarith

/-- `E(Z − 1)² ≤ 𝒱 = FluctSimple.Vb d τ` (`Walk.EZ`, `Walk.EZsq`, `Fluct.varZ_le`) -/
theorem intZsq_le (hd : 2 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1) (t : ℕ) :
    ∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t ≤ FluctSimple.Vb d (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hd0 : 0 < k + 2 := by omega
  have hZi := Walk.integrable_Z B hB t
  have hZ2i : Integrable (fun U => Walk.Z B t U ^ 2) (Walk.P t) := Walk.integrable_Z_sq B hB t
  have hmean : ∫ U, Walk.Z B t U ∂Walk.P t = 1 := Walk.EZ B hd0 hB htr t
  have hexp : ∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t = ∫ U, Walk.Z B t U ^ 2 ∂Walk.P t - 1 := by
    have e : ∀ U, (Walk.Z B t U - 1) ^ 2 = (Walk.Z B t U ^ 2 - 2 * Walk.Z B t U) + 1 := fun U => by
      ring
    have h2 : Integrable (fun U => Walk.Z B t U ^ 2 - 2 * Walk.Z B t U) (Walk.P t) :=
      hZ2i.sub (hZi.const_mul 2)
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add h2 (integrable_const _),
      integral_sub hZ2i (hZi.const_mul 2), integral_const_mul, hmean, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have hVle := Fluct.varZ_le B (Rqc.HC.harishChandra (k + 2)) hd hB htr hε t
  rw [hexp, Walk.EZsq B (Rqc.HC.harishChandra (k + 2)) hB t]
  refine le_trans (le_of_eq ?_) hVle
  push_cast
  ring

end process

/-! ## Prop. 2.3 -/

/-! ### Scalar helpers: the cubic Taylor remainder of `log` -/

private theorem cub_nonneg_Ici {f f' : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (h' : ∀ x, 0 < x → 0 ≤ f' x) (h0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := f')
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    · intro y hy; rw [interior_Ici] at hy; exact (hf y (le_of_lt hy)).hasDerivWithinAt
    · intro y hy; rw [interior_Ici] at hy; exact h' y hy
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  linarith

private theorem cub_nonneg_Icc {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → x ≤ 0 → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → x < 0 → f' x ≤ 0)
    (h0 : f 0 = 0) {x : ℝ} (hx : a ≤ x) (hx0 : x ≤ 0) : 0 ≤ f x := by
  have ha : a ≤ 0 := hx.trans hx0
  have hm : AntitoneOn f (Set.Icc a 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a 0) (f' := f')
      (fun y hy => (hf y hy.1 hy.2).continuousAt.continuousWithinAt)
    · intro y hy; rw [interior_Icc] at hy; exact (hf y hy.1.le hy.2.le).hasDerivWithinAt
    · intro y hy; rw [interior_Icc] at hy; exact h' y hy.1 hy.2
  have := hm ⟨hx, hx0⟩ ⟨ha, le_refl 0⟩ hx0
  linarith

private theorem cub_hasDerivAt_r3 {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => Real.log (1 + y) - y + y ^ 2 / 2) (x ^ 2 / (1 + x)) x := by
  have hl : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
    have := ((hasDerivAt_id x).const_add 1).log hx.ne'
    simpa using this
  have := (hl.sub (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).div_const 2)
  convert this using 1
  have h1 : (1 : ℝ) + x ≠ 0 := hx.ne'
  rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x by norm_num]
  field_simp
  ring

/-- `|r₃(ζ)| ≤ (2/3)|ζ|³` for `ζ ≥ −1/2`, `r₃(ζ) = log(1+ζ) − ζ + ζ²/2` -/
private theorem cub_r3_le (z : ℝ) (hz : -1 / 2 ≤ z) :
    |Real.log (1 + z) - z + z ^ 2 / 2| ≤ 2 / 3 * |z| ^ 3 := by
  rcases le_total 0 z with h | h
  · have hlo : 0 ≤ Real.log (1 + z) - z + z ^ 2 / 2 := by
      refine cub_nonneg_Ici (f := fun y => Real.log (1 + y) - y + y ^ 2 / 2)
        (f' := fun x => x ^ 2 / (1 + x)) (fun x hx => cub_hasDerivAt_r3 (by linarith))
        (fun x hx => by positivity) (by simp) h
    have hhi : 0 ≤ z ^ 3 / 3 - (Real.log (1 + z) - z + z ^ 2 / 2) := by
      refine cub_nonneg_Ici (f := fun y => y ^ 3 / 3 - (Real.log (1 + y) - y + y ^ 2 / 2))
        (f' := fun x => x ^ 2 - x ^ 2 / (1 + x)) (fun x hx => ?_) (fun x hx => ?_) (by simp) h
      · have := ((hasDerivAt_pow 3 x).div_const 3).sub (cub_hasDerivAt_r3 (by linarith))
        convert this using 1
        push_cast; ring
      · have : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
        linarith
    rw [abs_of_nonneg hlo, abs_of_nonneg h]
    nlinarith [pow_nonneg h 3]
  · have hup : 0 ≤ -(Real.log (1 + z) - z + z ^ 2 / 2) := by
      refine cub_nonneg_Icc (a := -1 / 2) (f := fun y => -(Real.log (1 + y) - y + y ^ 2 / 2))
        (f' := fun x => -(x ^ 2 / (1 + x))) (fun x hx _ => (cub_hasDerivAt_r3 (by linarith)).neg)
        (fun x hx _ => ?_) (by simp) hz h
      have : 0 ≤ x ^ 2 / (1 + x) := div_nonneg (sq_nonneg x) (by linarith)
      linarith
    have hlo : 0 ≤ (Real.log (1 + z) - z + z ^ 2 / 2) - 2 / 3 * z ^ 3 := by
      refine cub_nonneg_Icc (a := -1 / 2)
        (f := fun y => (Real.log (1 + y) - y + y ^ 2 / 2) - 2 / 3 * y ^ 3)
        (f' := fun x => x ^ 2 / (1 + x) - 2 * x ^ 2) (fun x hx _ => ?_) (fun x hx hx0 => ?_)
        (by simp) hz h
      · have := (cub_hasDerivAt_r3 (by linarith)).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3))
        convert this using 1
        push_cast; ring
      · have h1 : 0 < 1 + x := by linarith
        have : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
          rw [div_le_iff₀ h1]; nlinarith [sq_nonneg x]
        linarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos h]
    nlinarith [pow_nonneg (neg_nonneg.2 h) 3]

section cs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy–Schwarz for nonnegative functions with square-integrable squares -/
private theorem cub_cs (f g : Ω → ℝ) (hfm : AEStronglyMeasurable f μ)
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

/-- **Proposition 2.3**, abstract form (l. 180–188). On `𝒜ᶜ = {Z ≥ 1/2}`: `|r₃(ζ)| ≤ (2/3)|ζ|³`; on
`𝒜`: `z₀ ≤ Z < 1/2`, `|log Z| ≤ Λ₀`, `|r₃| ≤ Λ₀ + 3/2`, `|Gζ³| ≤ L`; `E|ζ|³ ≤ √(Eζ² Eζ⁴)`,
`E[√m̂₂|ζ|³] ≤ (Em̂₂²)^{1/4}(Eζ⁴)^{3/4}` (Hölder; e.g. Cauchy–Schwarz twice), `P(𝒜) ≤ 16Eζ⁴`. -/
theorem mom_abstract (Z G m2 : Ω → ℝ) (hZm : Measurable Z) (hGm : Measurable G)
    (hm2m : Measurable m2) {z0 Λ0 : ℝ} (hz0 : 0 < z0) (hZb : ∀ ω, z0 ≤ Z ω)
    (hΛ : -Real.log z0 ≤ Λ0) (hΛ0 : 0 ≤ Λ0) (hmean : ∫ ω, Z ω ∂μ = 1) (hZi : Integrable Z μ)
    (hlog : Integrable (fun ω => Real.log (Z ω)) μ)
    (hZ2 : Integrable (fun ω => (Z ω - 1) ^ 2) μ) (hZ4 : Integrable (fun ω => (Z ω - 1) ^ 4) μ)
    (hG3 : Integrable (fun ω => G ω * (Z ω - 1) ^ 3) μ)
    (hm2sq : Integrable (fun ω => m2 ω ^ 2) μ) (hm2 : ∀ ω, 0 ≤ m2 ω)
    (hgood : ∀ ω, 1 / 2 ≤ Z ω → -(2 / exp 1) ≤ G ω ∧ G ω ≤ 2 * √2 * √(m2 ω))
    (L : ℝ) (hL0 : 0 ≤ L) (hbad : ∀ ω, Z ω < 1 / 2 → |G ω| ≤ L)
    (V U ℳ : ℝ) (hV : ∫ ω, (Z ω - 1) ^ 2 ∂μ ≤ V) (hU : ∫ ω, (Z ω - 1) ^ 4 ∂μ ≤ U)
    (hℳ : ∫ ω, m2 ω ^ 2 ∂μ ≤ ℳ) :
    |∫ ω, Real.log (Z ω) ∂μ + (∫ ω, (Z ω - 1) ^ 2 ∂μ) / 2| + |∫ ω, G ω * (Z ω - 1) ^ 3 ∂μ|
      ≤ (2 / 3 + 2 / exp 1) * √(V * U) + 2 * √2 * √(√ℳ) * (√U * √(√U))
        + 16 * (L + Λ0 + 3 / 2) * U := by
  have hZpos : ∀ ω, 0 < Z ω := fun ω => lt_of_lt_of_le hz0 (hZb ω)
  have hζm : Measurable fun ω => Z ω - 1 := hZm.sub measurable_const
  have hZ1i : Integrable (fun ω => Z ω - 1) μ := hZi.sub (integrable_const 1)
  -- the remainder `r₃`
  have hr3i : Integrable (fun ω => Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) μ :=
    (hlog.sub hZ1i).add (hZ2.div_const 2)
  have hEζ : ∫ ω, (Z ω - 1) ∂μ = 0 := by
    rw [integral_sub hZi (integrable_const 1), hmean]; simp
  have hr3eq : ∫ ω, Real.log (Z ω) ∂μ + (∫ ω, (Z ω - 1) ^ 2 ∂μ) / 2
      = ∫ ω, (Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2) ∂μ := by
    have ha : Integrable (fun ω => Real.log (Z ω) - (Z ω - 1)) μ := hlog.sub hZ1i
    have hb : Integrable (fun ω => (Z ω - 1) ^ 2 / 2) μ := hZ2.div_const 2
    rw [integral_add ha hb, integral_sub hlog hZ1i, hEζ, integral_div]
    ring
  -- constants
  set c1 : ℝ := 2 / 3 + 2 / exp 1 with hc1
  set c2 : ℝ := 2 * √2 with hc2
  set c3 : ℝ := 16 * (L + Λ0 + 3 / 2) with hc3
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  -- pointwise domination
  have hpt : ∀ ω, |Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2| + |G ω * (Z ω - 1) ^ 3|
      ≤ c1 * (|Z ω - 1| * (Z ω - 1) ^ 2) + c2 * (√(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2)
        + c3 * (Z ω - 1) ^ 4 := by
    intro ω
    have e3 : |Z ω - 1| ^ 3 = |Z ω - 1| * (Z ω - 1) ^ 2 := by rw [← sq_abs]; ring
    have hGabs : |G ω * (Z ω - 1) ^ 3| = |G ω| * (|Z ω - 1| * (Z ω - 1) ^ 2) := by
      rw [abs_mul, abs_pow, e3]
    have hA0 : 0 ≤ |Z ω - 1| * (Z ω - 1) ^ 2 := by positivity
    have hsm : 0 ≤ √(m2 ω) := Real.sqrt_nonneg _
    have h4 : 0 ≤ (Z ω - 1) ^ 4 := by positivity
    by_cases hω : 1 / 2 ≤ Z ω
    · have hr := cub_r3_le (Z ω - 1) (by linarith)
      rw [show 1 + (Z ω - 1) = Z ω by ring, e3] at hr
      obtain ⟨hg1, hg2⟩ := hgood ω hω
      have he : 0 ≤ 2 / exp 1 := by positivity
      have hG : |G ω| ≤ 2 / exp 1 + 2 * √2 * √(m2 ω) := by
        have : 0 ≤ 2 * √2 * √(m2 ω) := by positivity
        rw [abs_le]; constructor <;> linarith
      have hGζ : |G ω| * (|Z ω - 1| * (Z ω - 1) ^ 2)
          ≤ (2 / exp 1 + 2 * √2 * √(m2 ω)) * (|Z ω - 1| * (Z ω - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hG hA0
      rw [hGabs]
      have hc3' : 0 ≤ c3 * (Z ω - 1) ^ 4 := mul_nonneg hc30 h4
      have : c1 * (|Z ω - 1| * (Z ω - 1) ^ 2) + c2 * (√(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2)
          = 2 / 3 * (|Z ω - 1| * (Z ω - 1) ^ 2)
            + (2 / exp 1 + 2 * √2 * √(m2 ω)) * (|Z ω - 1| * (Z ω - 1) ^ 2) := by
        rw [hc1, hc2]; ring
      linarith
    · push Not at hω
      have hZ0 := hZpos ω
      have hlz : Real.log z0 ≤ Real.log (Z ω) := Real.log_le_log hz0 (hZb ω)
      have hl0 : Real.log (Z ω) ≤ 0 := Real.log_nonpos hZ0.le (by linarith)
      have hζ1 : Z ω - 1 < -1 / 2 := by linarith
      have hζ2 : -1 < Z ω - 1 := by linarith
      have hsq1 : (Z ω - 1) ^ 2 ≤ 1 := by nlinarith
      have hsq2 : 1 / 4 ≤ (Z ω - 1) ^ 2 := by nlinarith
      have h16 : 1 ≤ 16 * (Z ω - 1) ^ 4 := by nlinarith
      have hr : |Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2| ≤ Λ0 + 3 / 2 := by
        have hsq0 := sq_nonneg (Z ω - 1)
        rw [abs_le]; constructor <;> linarith
      have habs1 : |Z ω - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hA1 : |Z ω - 1| * (Z ω - 1) ^ 2 ≤ 1 := by
        calc |Z ω - 1| * (Z ω - 1) ^ 2 ≤ 1 * 1 :=
              mul_le_mul habs1 hsq1 (sq_nonneg _) zero_le_one
          _ = 1 := by ring
      have hGζ : |G ω| * (|Z ω - 1| * (Z ω - 1) ^ 2) ≤ L := by
        calc |G ω| * (|Z ω - 1| * (Z ω - 1) ^ 2) ≤ L * 1 :=
              mul_le_mul (hbad ω hω) hA1 hA0 hL0
          _ = L := by ring
      rw [hGabs]
      have hc3' : L + Λ0 + 3 / 2 ≤ c3 * (Z ω - 1) ^ 4 := by
        rw [hc3]; nlinarith
      have hB1 : 0 ≤ c1 * (|Z ω - 1| * (Z ω - 1) ^ 2) := mul_nonneg hc10 hA0
      have hB2 : 0 ≤ c2 * (√(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2) := by positivity
      linarith
  -- Cauchy–Schwarz steps
  have hζ2i' : Integrable (fun ω => |Z ω - 1| ^ 2) μ :=
    hZ2.congr (Filter.Eventually.of_forall fun ω => (sq_abs _).symm)
  have hζ4i' : Integrable (fun ω => ((Z ω - 1) ^ 2) ^ 2) μ :=
    hZ4.congr (Filter.Eventually.of_forall fun ω => by ring)
  have hsqm : AEStronglyMeasurable (fun ω => (Z ω - 1) ^ 2) μ :=
    (hζm.pow_const 2).aestronglyMeasurable
  obtain ⟨hI1, hCS1⟩ := cub_cs (μ := μ) (fun ω => |Z ω - 1|) (fun ω => (Z ω - 1) ^ 2)
    (continuous_abs.measurable.comp hζm).aestronglyMeasurable hsqm (fun ω => abs_nonneg _) (fun ω => sq_nonneg _) hζ2i' hζ4i'
  obtain ⟨hI2, hCS2⟩ := cub_cs (μ := μ) m2 (fun ω => (Z ω - 1) ^ 2)
    hm2m.aestronglyMeasurable hsqm hm2 (fun ω => sq_nonneg _) hm2sq hζ4i'
  have hf3sq : Integrable (fun ω => (√(m2 ω) * |Z ω - 1|) ^ 2) μ :=
    hI2.congr (Filter.Eventually.of_forall fun ω => by
      simp only
      rw [mul_pow, Real.sq_sqrt (hm2 ω), sq_abs])
  obtain ⟨hI3, hCS3⟩ := cub_cs (μ := μ) (fun ω => √(m2 ω) * |Z ω - 1|) (fun ω => (Z ω - 1) ^ 2)
    ((hm2m.sqrt.mul (continuous_abs.measurable.comp hζm)).aestronglyMeasurable) hsqm (fun ω => by positivity)
    (fun ω => sq_nonneg _) hf3sq hζ4i'
  have e1 : ∫ ω, |Z ω - 1| ^ 2 ∂μ = ∫ ω, (Z ω - 1) ^ 2 ∂μ := by
    congr 1; funext ω; exact sq_abs _
  have e2 : ∫ ω, ((Z ω - 1) ^ 2) ^ 2 ∂μ = ∫ ω, (Z ω - 1) ^ 4 ∂μ := by
    congr 1; funext ω; ring
  have e3 : ∫ ω, (√(m2 ω) * |Z ω - 1|) ^ 2 ∂μ = ∫ ω, m2 ω * (Z ω - 1) ^ 2 ∂μ := by
    congr 1; funext ω; rw [mul_pow, Real.sq_sqrt (hm2 ω), sq_abs]
  rw [e1, e2] at hCS1
  rw [e2] at hCS2
  rw [e3, e2] at hCS3
  have hV0 : 0 ≤ V := le_trans (integral_nonneg fun ω => sq_nonneg _) hV
  have hU0 : 0 ≤ U := le_trans (integral_nonneg fun ω => by positivity) hU
  have hsU : √(∫ ω, (Z ω - 1) ^ 4 ∂μ) ≤ √U := Real.sqrt_le_sqrt hU
  have hK1 : ∫ ω, |Z ω - 1| * (Z ω - 1) ^ 2 ∂μ ≤ √(V * U) := by
    rw [Real.sqrt_mul hV0]
    exact hCS1.trans (mul_le_mul (Real.sqrt_le_sqrt hV) hsU (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  have hK2 : ∫ ω, m2 ω * (Z ω - 1) ^ 2 ∂μ ≤ √ℳ * √U :=
    hCS2.trans (mul_le_mul (Real.sqrt_le_sqrt hℳ) hsU (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hK3 : ∫ ω, √(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2 ∂μ ≤ √(√ℳ) * (√U * √(√U)) := by
    have h1 : √(∫ ω, m2 ω * (Z ω - 1) ^ 2 ∂μ) ≤ √(√ℳ) * √(√U) := by
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt hK2
    calc ∫ ω, √(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2 ∂μ
        ≤ √(∫ ω, m2 ω * (Z ω - 1) ^ 2 ∂μ) * √(∫ ω, (Z ω - 1) ^ 4 ∂μ) := hCS3
      _ ≤ (√(√ℳ) * √(√U)) * √U :=
          mul_le_mul h1 hsU (Real.sqrt_nonneg _) (by positivity)
      _ = √(√ℳ) * (√U * √(√U)) := by ring
  -- assemble
  have hGi : Integrable (fun ω => |G ω * (Z ω - 1) ^ 3|) μ := hG3.abs
  have hA : Integrable (fun ω => c1 * (|Z ω - 1| * (Z ω - 1) ^ 2)) μ := hI1.const_mul c1
  have hB : Integrable (fun ω => c2 * (√(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2)) μ :=
    hI3.const_mul c2
  have hAB : Integrable (fun ω => c1 * (|Z ω - 1| * (Z ω - 1) ^ 2)
      + c2 * (√(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2)) μ := hA.add hB
  have hC : Integrable (fun ω => c3 * (Z ω - 1) ^ 4) μ := hZ4.const_mul c3
  have hdomi : Integrable (fun ω => c1 * (|Z ω - 1| * (Z ω - 1) ^ 2)
      + c2 * (√(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2) + c3 * (Z ω - 1) ^ 4) μ := hAB.add hC
  have hr : Integrable (fun ω => |Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2|) μ := hr3i.abs
  have hsum : ∫ ω, |Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2| ∂μ
      + ∫ ω, |G ω * (Z ω - 1) ^ 3| ∂μ
      ≤ c1 * ∫ ω, |Z ω - 1| * (Z ω - 1) ^ 2 ∂μ
        + c2 * ∫ ω, √(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2 ∂μ + c3 * ∫ ω, (Z ω - 1) ^ 4 ∂μ := by
    calc ∫ ω, |Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2| ∂μ
          + ∫ ω, |G ω * (Z ω - 1) ^ 3| ∂μ
        = ∫ ω, (|Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2| + |G ω * (Z ω - 1) ^ 3|) ∂μ :=
          (integral_add hr hGi).symm
      _ ≤ ∫ ω, (c1 * (|Z ω - 1| * (Z ω - 1) ^ 2)
            + c2 * (√(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2) + c3 * (Z ω - 1) ^ 4) ∂μ :=
          integral_mono (hr.add hGi) hdomi hpt
      _ = _ := by
          rw [integral_add hAB hC, integral_add hA hB, integral_const_mul, integral_const_mul,
            integral_const_mul]
  rw [hr3eq]
  have hab1 := abs_integral_le_integral_abs (μ := μ)
    (f := fun ω => Real.log (Z ω) - (Z ω - 1) + (Z ω - 1) ^ 2 / 2)
  have hab2 := abs_integral_le_integral_abs (μ := μ) (f := fun ω => G ω * (Z ω - 1) ^ 3)
  have hfin : c1 * ∫ ω, |Z ω - 1| * (Z ω - 1) ^ 2 ∂μ
        + c2 * ∫ ω, √(m2 ω) * |Z ω - 1| * (Z ω - 1) ^ 2 ∂μ + c3 * ∫ ω, (Z ω - 1) ^ 4 ∂μ
      ≤ c1 * √(V * U) + c2 * (√(√ℳ) * (√U * √(√U))) + c3 * U := by
    gcongr
  have hR : (2 / 3 + 2 / exp 1) * √(V * U) + 2 * √2 * √(√ℳ) * (√U * √(√U))
        + 16 * (L + Λ0 + 3 / 2) * U
      = c1 * √(V * U) + c2 * (√(√ℳ) * (√U * √(√U))) + c3 * U := by
    rw [hc1, hc2, hc3]; ring
  rw [hR]
  linarith

end abstract

/-- the algebraic bracket bound `(1+τ)² + 8τ³/(3d) + 4τ⁴/d² + (33/5)τε e^{13τε/d²} ≤ (1+1.19τ)²` -/
private theorem cub_bracket_le (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) :
    (1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2
        + 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2)
      ≤ (1 + 1.19 * τ) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  have hexp2 : Real.exp (13 * τ * ε / d ^ 2) ≤ 1.02 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) FluctSimple.exp_small
    rw [div_le_iff₀ hd2]
    have : τ * ε ≤ d / 8 * (1 / 33) := mul_le_mul hτd hε hε0 (by linarith)
    nlinarith
  have hA : 8 * τ ^ 3 / (3 * d) ≤ τ ^ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg τ, mul_nonneg hτ (sq_nonneg τ)]
  have hB : 4 * τ ^ 4 / d ^ 2 ≤ τ ^ 2 / 16 := by
    rw [div_le_div_iff₀ hd2 (by norm_num)]
    have : τ ^ 2 ≤ d ^ 2 / 64 := by nlinarith
    nlinarith [sq_nonneg τ]
  have hC : 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2) ≤ 0.21 * τ := by
    have h1 : 33 / 5 * τ * ε ≤ 0.2 * τ := by nlinarith
    have h2 : 0 ≤ 33 / 5 * τ * ε := by positivity
    calc 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2) ≤ 33 / 5 * τ * ε * 1.02 := by gcongr
      _ ≤ 0.2 * τ * 1.02 := by gcongr
      _ ≤ 0.21 * τ := by linarith
  nlinarith [sq_nonneg τ, hA, hB, hC]

/-- `ℳ ≤ M_τ` (v2, proof of Cor. 53): `e^{6τ/d} ≤ e^{3/4}` and the bracket `≤ (1+1.19τ)²`
(`cub_bracket_le`) -/
theorem Mb_le_MT (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) : FluctSimple.Mb d τ ε ≤ MT τ := by
  have hd0 : 0 < d := by linarith
  have hexp : Real.exp (6 * τ / d) ≤ Real.exp (3 / 4) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hd0]
    nlinarith
  unfold FluctSimple.Mb MT
  have hbr := cub_bracket_le d τ ε hd hτ hτd hε0 hε
  have hbr0 : 0 ≤ (1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2
      + 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2) := by positivity
  exact mul_le_mul hexp hbr hbr0 (exp_pos _).le

set_option maxHeartbeats 1000000 in
/-- Prop. 2.3, polynomial form (l. 189–192): `𝒱 ≤ 0.5666τ²/d²`, `ℳ ≤ M_τ`, `12.3ε ≤ 0.373`, so
`𝒰 ≤ s_τ²M_τ/d⁴`; `√(𝒱𝒰) ≤ 0.7528τs_τ√M_τ/d³`, `ℳ^{1/4}𝒰^{3/4} ≤ s_τ^{3/2}M_τ/d³`,
`16(Λ₀ + 3/2)𝒰 ≤ (Λ₀ + 3/2)s_τ²M_τ/d³` (`16 ≤ d`), `16(1+Λ₀) + Λ₀ + 1.5 ≤ 17.5 + 8.7τ`,
`(2/3 + 2/e)·0.7528 ≤ 1.06`, `2√2 ≤ 2.83` -/
theorem mom_scalar (d τ ε Λ0 : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) (hΛ0 : 0 ≤ Λ0) (hΛ : Λ0 ≤ 0.511 * τ) :
    (2 / 3 + 2 / exp 1) * √(FluctSimple.Vb d τ * Rate.Ub d τ ε)
        + 2 * √2 * √(√(FluctSimple.Mb d τ ε)) * (√(Rate.Ub d τ ε) * √(√(Rate.Ub d τ ε)))
        + 16 * (d * (1 + Λ0) + Λ0 + 3 / 2) * Rate.Ub d τ ε
      ≤ Rm τ / d ^ 3 := by
  have hd0 : 0 < d := by linarith
  have hd3 : 0 < d ^ 3 := by positivity
  have hsτ : 0 ≤ √τ := Real.sqrt_nonneg _
  set a := 3.25 * τ + 12.3 * ε * √τ with ha
  set s := sT τ with hs
  set M := FluctSimple.Mb d τ ε with hM
  set T := MT τ with hT
  have hsdef : s = 3.25 * τ + 0.373 * √τ := rfl
  have ha0 : 0 ≤ a := by positivity
  have has : a ≤ s := by rw [hsdef]; nlinarith [mul_le_mul_of_nonneg_right hε hsτ]
  have hs0 : 0 ≤ s := ha0.trans has
  have hM0 : 0 ≤ M := by rw [hM]; unfold FluctSimple.Mb; positivity
  have hMT : M ≤ T := Mb_le_MT d τ ε hd hτ hτd hε0 hε
  have hT0 : 0 ≤ T := hM0.trans hMT
  have hUb : Rate.Ub d τ ε = a ^ 2 * M / d ^ 4 := rfl
  have hU0 : 0 ≤ Rate.Ub d τ ε := by rw [hUb]; positivity
  set U' := s ^ 2 * T / d ^ 4 with hU'
  have hUU' : Rate.Ub d τ ε ≤ U' := by
    rw [hUb, hU']
    gcongr
  -- `𝒱`
  have hV := FluctSimple.Vb_le d τ hd hτ hτd
  have hV0 : 0 ≤ FluctSimple.Vb d τ := by
    unfold FluctSimple.Vb
    have hd2 : 0 < d ^ 2 := by positivity
    have h1' : 0 ≤ 1 - 1 / d ^ 2 := by rw [sub_nonneg, div_le_one hd2]; nlinarith
    have : 0 ≤ τ ^ 2 / (2 * d ^ 2) := by positivity
    exact mul_nonneg (mul_nonneg this h1') (Real.exp_pos _).le
  -- term 1
  have hT1a : √(FluctSimple.Vb d τ * Rate.Ub d τ ε) ≤ 0.7528 * τ * s * √T / d ^ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e1 : (0.7528 * τ * s * √T / d ^ 3) ^ 2 = 0.7528 ^ 2 * (τ ^ 2 * s ^ 2 * T / d ^ 6) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hT0]; ring
    have e2 : FluctSimple.Vb d τ * Rate.Ub d τ ε ≤ 0.5667 * (τ ^ 2 * s ^ 2 * T / d ^ 6) := by
      calc FluctSimple.Vb d τ * Rate.Ub d τ ε ≤ (0.5667 * τ ^ 2 / d ^ 2) * U' :=
            mul_le_mul hV hUU' hU0 (by positivity)
        _ = 0.5667 * (τ ^ 2 * s ^ 2 * T / d ^ 6) := by
            rw [hU']; field_simp
    have hX : 0 ≤ τ ^ 2 * s ^ 2 * T / d ^ 6 := by positivity
    rw [e1]; nlinarith
  have he : (2 : ℝ) / exp 1 ≤ 0.7358 := by
    rw [div_le_iff₀ (exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have hc0 : 0 ≤ 2 / 3 + 2 / exp 1 := by positivity
  have hT1 : (2 / 3 + 2 / exp 1) * √(FluctSimple.Vb d τ * Rate.Ub d τ ε)
      ≤ 1.06 * τ * s * √T / d ^ 3 := by
    have hX : 0 ≤ τ * s * √T / d ^ 3 := by positivity
    calc (2 / 3 + 2 / exp 1) * √(FluctSimple.Vb d τ * Rate.Ub d τ ε)
        ≤ (2 / 3 + 2 / exp 1) * (0.7528 * τ * s * √T / d ^ 3) :=
          mul_le_mul_of_nonneg_left hT1a hc0
      _ = ((2 / 3 + 2 / exp 1) * 0.7528) * (τ * s * √T / d ^ 3) := by ring
      _ ≤ 1.06 * (τ * s * √T / d ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ hX; nlinarith
      _ = 1.06 * τ * s * √T / d ^ 3 := by ring
  -- term 2
  have hT2a : √(√M) * (√(Rate.Ub d τ ε) * √(√(Rate.Ub d τ ε))) ≤ √(√T) * (√U' * √(√U')) := by
    gcongr
  have hT2b : √(√T) * (√U' * √(√U')) = s * √s * T / d ^ 3 := by
    set m := √(√T) with hm
    have hm0 : 0 ≤ m := Real.sqrt_nonneg _
    have hm2 : m ^ 2 = √T := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hT4 : T = m ^ 4 := by
      rw [show m ^ 4 = (m ^ 2) ^ 2 by ring, hm2, Real.sq_sqrt hT0]
    have h1 : √U' = s * m ^ 2 / d ^ 2 := by
      rw [hU', hT4, show s ^ 2 * m ^ 4 / d ^ 4 = (s * m ^ 2 / d ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have h2 : √(s * m ^ 2 / d ^ 2) = √s * m / d := by
      have hss := Real.sq_sqrt hs0
      rw [show s * m ^ 2 / d ^ 2 = (√s * m / d) ^ 2 by rw [div_pow, mul_pow, hss],
        Real.sqrt_sq (by positivity)]
    rw [h1, h2, hT4]
    field_simp
  have h2s : 2 * √2 ≤ 2.83 := by
    have : √2 ≤ 1.415 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hT2 : 2 * √2 * √(√M) * (√(Rate.Ub d τ ε) * √(√(Rate.Ub d τ ε)))
      ≤ 2.83 * (s * √s) * T / d ^ 3 := by
    have hX : 0 ≤ √(√M) * (√(Rate.Ub d τ ε) * √(√(Rate.Ub d τ ε))) := by positivity
    calc 2 * √2 * √(√M) * (√(Rate.Ub d τ ε) * √(√(Rate.Ub d τ ε)))
        = 2 * √2 * (√(√M) * (√(Rate.Ub d τ ε) * √(√(Rate.Ub d τ ε)))) := by ring
      _ ≤ 2.83 * (s * √s * T / d ^ 3) := by
          apply mul_le_mul h2s (hT2a.trans hT2b.le) hX (by norm_num)
      _ = 2.83 * (s * √s) * T / d ^ 3 := by ring
  -- term 3
  have hT3 : 16 * (d * (1 + Λ0) + Λ0 + 3 / 2) * Rate.Ub d τ ε
      ≤ (17.5 + 8.7 * τ) * s ^ 2 * T / d ^ 3 := by
    have hc : 0 ≤ 16 * (d * (1 + Λ0) + Λ0 + 3 / 2) := by positivity
    have hk : 16 * (d * (1 + Λ0) + Λ0 + 3 / 2) ≤ (17.5 + 8.7 * τ) * d := by
      nlinarith [mul_le_mul_of_nonneg_left hΛ hd0.le, mul_nonneg (by linarith : 0 ≤ d - 16)
        (by linarith : 0 ≤ Λ0 + 3 / 2)]
    calc 16 * (d * (1 + Λ0) + Λ0 + 3 / 2) * Rate.Ub d τ ε
        ≤ 16 * (d * (1 + Λ0) + Λ0 + 3 / 2) * U' := mul_le_mul_of_nonneg_left hUU' hc
      _ = 16 * (d * (1 + Λ0) + Λ0 + 3 / 2) * (s ^ 2 * T) / d ^ 4 := by rw [hU']; ring
      _ ≤ (17.5 + 8.7 * τ) * d * (s ^ 2 * T) / d ^ 4 := by
          gcongr
      _ = (17.5 + 8.7 * τ) * s ^ 2 * T / d ^ 3 := by field_simp
  have hR : Rm τ / d ^ 3 = 1.06 * τ * s * √T / d ^ 3 + (17.5 + 8.7 * τ) * s ^ 2 * T / d ^ 3
      + 2.83 * (s * √s) * T / d ^ 3 := by
    unfold Rm; ring
  rw [hR]
  linarith [hT1, hT2, hT3]

/-- **Proposition 2.3** on the process (glue): `|E log Z + Var Z/2| + |E[Gζ³]| ≤ R_m(τ)/d³` -/
theorem mom_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (_ht : 1 ≤ t) (hτd : Rqc.PowerSums.κ d (Setting.stepC B) * t ≤ (d : ℝ) / 8) :
    |∫ U, Real.log (Walk.Z B t U) ∂Walk.P t + (∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t) / 2|
        + |∫ U, Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3 ∂Walk.P t|
      ≤ Rm (Rqc.PowerSums.κ d (Setting.stepC B) * t) / (d : ℝ) ^ 3 := by
  have hd0 : 0 < d := by omega
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  set ε := Rqc.PowerSums.ε (Setting.stepC B)
  set Λ0 := -((t : ℝ) / d * Real.log (Setting.stepMat B).det.re) with hΛ0def
  have hκ := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hτ0 : 0 ≤ τ := mul_nonneg hκ.le (Nat.cast_nonneg t)
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hZpos : ∀ U, 0 < Walk.Z B t U := fun U =>
    lt_of_lt_of_le (Real.exp_pos _) (Fluct.det_floor B hd0 hB t U)
  have hZc := Walk.continuous_Z B hB t
  have hDc := Walk.continuous_Dhat B hB t
  have hmc := Walk.continuous_m2 B hB t
  have hGc : Continuous fun U => Walk.Dhat B t U / Walk.Z B t U :=
    hDc.div hZc fun U => (hZpos U).ne'
  have hΛ0nn : 0 ≤ Λ0 := Fluct.Λ0_nonneg B hd0 hB htr t
  have hΛ0le : Λ0 ≤ 0.511 * τ := Fluct.Λ0_le_process B (by omega) hB htr hε t
  have hm2nn : ∀ U, 0 ≤ Walk.m2 B t U := fun U => by
    rw [Fluct.m2_eq]
    exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg d)
  have habs := mom_abstract (μ := Walk.P t) (Walk.Z B t) (fun U => Walk.Dhat B t U / Walk.Z B t U)
    (Walk.m2 B t) hZc.measurable hGc.measurable hmc.measurable (Real.exp_pos _)
    (Fluct.det_floor B hd0 hB t) (by rw [Real.log_exp]) hΛ0nn (Walk.EZ B hd0 hB htr t)
    (Walk.integrable_Z B hB t)
    (Walk.integrable_of_continuous_path (hZc.log fun U => (hZpos U).ne'))
    (Walk.integrable_of_continuous_path ((hZc.sub continuous_const).pow 2))
    (Walk.integrable_of_continuous_path ((hZc.sub continuous_const).pow 4))
    (Walk.integrable_of_continuous_path (hGc.mul ((hZc.sub continuous_const).pow 3)))
    (Walk.integrable_of_continuous_path (hmc.pow 2)) hm2nn
    (fun U hU => G_good B hd0 hB t U hU) _ (mul_nonneg (Nat.cast_nonneg d) (by linarith))
    (fun U hU => Rate.abs_G_le_of_small B hd0 hB t U hU)
    _ _ _ (intZsq_le B (by omega) hB htr (hε.trans (by norm_num)) t)
    (Rate.zeta4 B hd hB htr hε t)
    (Fluct.Em2sq_le_process B (Rqc.HC.harishChandra d) (CChannel.zeta4Facts d) (by omega) hB htr hε t)
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hsc := mom_scalar d τ ε Λ0 hdR hτ0 hτd hε0 hε hΛ0nn hΛ0le
  exact habs.trans hsc

end Rate2
