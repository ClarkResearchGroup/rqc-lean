import Designs.Strong.Additive.SecondMoments.Trees.Local.Semigroup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Resolvents of the restricted voter process

`res q r A μ f V = ∫_0^∞ e^{−μt} semi q r A t f V dt` solves `μ φ − gen φ = f`. Lower bounds on resolvents come
from a maximum principle (`le_of_comparison`), and a large sum of products of resolvents gives two times at
which the corresponding sum of products of probabilities is large (`exists_times`).
-/

open Finset MeasureTheory

noncomputable section

namespace StrongDesign.Local

variable {n q : ℕ} {r : Edge n → ℝ} {A : Finset (Fin n)} {f g φ ψ : Fn n} {μ : ℝ}

/-- The resolvent. -/
def res (q : ℕ) (r : Edge n → ℝ) (A : Finset (Fin n)) (μ : ℝ) (f : Fn n) : Fn n := fun V =>
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(μ * t)) * semi q r A t f V

/-- A trajectory of the semigroup is continuous in time. -/
theorem continuous_semi_apply (q : ℕ) (r : Edge n → ℝ) (A : Finset (Fin n)) (f : Fn n) (V : Finset (Fin n)) :
    Continuous fun t => semi q r A t f V :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_semi t f V).continuousAt

/-- The semigroup is bounded, uniformly in nonnegative times. -/
theorem abs_semi_le (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht : 0 ≤ t) (f : Fn n) (V : Finset (Fin n)) :
    |semi q r A t f V| ≤ ∑ W, |f W| := by
  have hb : ∀ W, |f W| ≤ ∑ W, |f W| := fun W =>
    Finset.single_le_sum (f := fun W => |f W|) (fun _ _ => abs_nonneg _) (Finset.mem_univ W)
  have h1 := semi_le_semi (q := q) (A := A) (f := f) (g := fun _ => ∑ W, |f W|) hr ht
    (fun W => (le_abs_self _).trans (hb W))
  have h2 := semi_le_semi (q := q) (A := A) (f := fun _ => -∑ W, |f W|) (g := f) hr ht
    (fun W => (neg_le_neg (hb W)).trans (neg_abs_le _))
  rw [semi_const] at h1 h2
  exact abs_le.2 ⟨h2 V, h1 V⟩

/-- `e^{−μt}` is integrable on the half line. -/
theorem integrableOn_exp_neg_mul (hμ : 0 < μ) (c : ℝ) :
    IntegrableOn (fun t => Real.exp (-(μ * t))) (Set.Ioi c) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi c hμ

/-- The integral of `e^{−μt}` over a half line. -/
theorem integral_exp_neg_mul (hμ : 0 < μ) (c : ℝ) :
    ∫ t in Set.Ioi c, Real.exp (-(μ * t)) = Real.exp (-(μ * c)) / μ := by
  have h := integral_exp_mul_Ioi (a := -μ) (by linarith only [hμ]) c
  simp only [neg_mul] at h
  rw [h, neg_div_neg_eq]

/-- The integrand of the resolvent is integrable. -/
theorem integrableOn_res (hr : ∀ e, 0 ≤ r e) (hμ : 0 < μ) (f : Fn n) (V : Finset (Fin n)) :
    IntegrableOn (fun t => Real.exp (-(μ * t)) * semi q r A t f V) (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_mul hμ 0).mul_const (∑ W, |f W|)) ?_ ?_
  · have h := continuous_semi_apply q r A f V
    exact (by fun_prop : Continuous fun t => Real.exp (-(μ * t)) * semi q r A t f V).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (abs_semi_le hr (le_of_lt ht) f V) (Real.exp_pos _).le

/-- The generator passes through the resolvent integral. -/
theorem gen_res_eq_integral (hr : ∀ e, 0 ≤ r e) (hμ : 0 < μ) (f : Fn n) (V : Finset (Fin n)) :
    gen q r A (res q r A μ f) V
      = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(μ * t)) * semi q r A t (gen q r A f) V := by
  set F : ℝ → Fn n := fun t => Real.exp (-(μ * t)) • semi q r A t f with hF
  have hFi : Integrable F (volume.restrict (Set.Ioi 0)) :=
    Integrable.of_eval fun W => integrableOn_res hr hμ f W
  have h1 : res q r A μ f = ∫ t in Set.Ioi (0 : ℝ), F t := by
    funext W
    rw [eval_integral fun W => hFi.eval W]
    rfl
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) V).comp
    (gen q r A)).integral_comp_comm hFi
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h2
  rw [h1, ← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [hF, map_smul, Pi.smul_apply, smul_eq_mul, gen_semi]

theorem gen_res (hr : ∀ e, 0 ≤ r e) (hμ : 0 < μ) (f : Fn n) (V : Finset (Fin n)) :
    gen q r A (res q r A μ f) V = μ * res q r A μ f V - f V := by
  rw [gen_res_eq_integral hr hμ]
  have hi := integrableOn_res (q := q) (A := A) hr hμ f V
  have hi' := integrableOn_res (q := q) (A := A) hr hμ (gen q r A f) V
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-(μ * t)) * semi q r A t f V)
      (Real.exp (-(μ * t)) * semi q r A t (gen q r A f) V
        - μ * (Real.exp (-(μ * t)) * semi q r A t f V)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(μ * t))) (Real.exp (-(μ * t)) * -(μ * 1)) t :=
      ((hasDerivAt_id t).const_mul μ).neg.exp
    exact (h1.mul (hasDerivAt_semi t f V)).congr_deriv (by ring)
  have hlim : Filter.Tendsto (fun t => Real.exp (-(μ * t)) * semi q r A t f V) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t => Real.exp (-(μ * t)) * ∑ W, |f W|) Filter.atTop (nhds 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop hμ)).mul_const (∑ W, |f W|)
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (abs_semi_le hr ht f V) (Real.exp_pos _).le
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t)
    (hi'.sub (hi.const_mul μ)) hlim
  rw [integral_sub hi' (hi.const_mul μ), integral_const_mul] at hint
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, semi_zero, one_apply_eq_self,
    zero_sub] at hint
  unfold res
  linarith only [hint]

theorem res_nonneg (hr : ∀ e, 0 ≤ r e) (hf : 0 ≤ f) : 0 ≤ res q r A μ f := by
  intro V
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact mul_nonneg (Real.exp_pos _).le (semi_nonneg hr (le_of_lt ht) hf V)

theorem res_monotone (hr : ∀ e, 0 ≤ r e) (hμ : 0 < μ) (hf : Monotone f) : Monotone (res q r A μ f) := by
  intro V W h
  refine setIntegral_mono_on (integrableOn_res hr hμ f V) (integrableOn_res hr hμ f W)
    measurableSet_Ioi fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (semi_monotone hr (le_of_lt ht) hf h) (Real.exp_pos _).le

theorem ind_le_res (hr : ∀ e, 0 ≤ r e) (hμ : 0 < μ) {u : Fin n} (hu : u ∈ A) (V : Finset (Fin n)) :
    ind u V / (μ + siteRate r u) ≤ res q r A μ (ind u) V := by
  have hρ : 0 ≤ siteRate r u := Finset.sum_nonneg fun e _ => by
    split_ifs
    exacts [hr e, le_rfl]
  have hs : 0 < μ + siteRate r u := by linarith only [hμ, hρ]
  have h1 : ind u V / (μ + siteRate r u)
      = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((μ + siteRate r u) * t)) * ind u V := by
    rw [integral_mul_const, integral_exp_neg_mul hs, mul_zero, neg_zero, Real.exp_zero]
    ring
  rw [h1]
  refine setIntegral_mono_on ((integrableOn_exp_neg_mul hs 0).mul_const _)
    (integrableOn_res hr hμ (ind u) V) measurableSet_Ioi fun t ht => ?_
  have h2 := mul_le_mul_of_nonneg_left (exp_mul_ind_le_semi (q := q) hr (le_of_lt ht) hu V)
    (Real.exp_pos (-(μ * t))).le
  rwa [← mul_assoc, ← Real.exp_add, ← neg_add, ← add_mul] at h2

/-- At a global minimum the generator is nonnegative. -/
theorem gen_nonneg_of_min (hr : ∀ e, 0 ≤ r e) {h : Fn n} {V : Finset (Fin n)} (hmin : ∀ W, h V ≤ h W) :
    0 ≤ gen q r A h V := by
  have hp0 := Coins.coefP_nonneg q
  have hp1 : 0 ≤ 1 - coefP q := sub_nonneg.2 (Coins.coefP_le_one q)
  have hgate : ∀ e : Edge n, 0 ≤ (gateOp q e - LinearMap.id : Fn n →ₗ[ℝ] Fn n) h V := by
    intro e
    have h1 := mul_le_mul_of_nonneg_left (hmin (Coins.step V e true)) hp0
    have h2 := mul_le_mul_of_nonneg_left (hmin (Coins.step V e false)) hp1
    change 0 ≤ coefP q * h (Coins.step V e true) + (1 - coefP q) * h (Coins.step V e false) - h V
    linarith only [h1, h2]
  have hkill : ∀ u : Fin n, 0 ≤ (killOp q u - LinearMap.id : Fn n →ₗ[ℝ] Fn n) h V := by
    intro u
    have h2 := mul_le_mul_of_nonneg_left (hmin (V.erase u)) hp1
    change 0 ≤ coefP q * h V + (1 - coefP q) * h (V.erase u) - h V
    linarith only [h2]
  rw [gen_apply]
  refine Finset.sum_nonneg fun e _ => mul_nonneg (hr e) ?_
  unfold edgeGen
  split_ifs
  exacts [hgate e, hkill _, hkill _, le_rfl]

/-- **Maximum principle.** -/
theorem le_of_comparison (hr : ∀ e, 0 ≤ r e) (hμ : 0 < μ) (S : Finset (Fin n) → Prop)
    (hS : ∀ V, S V → ψ V ≤ φ V) (hφ : ∀ V, ¬ S V → gen q r A φ V ≤ μ * φ V)
    (hψ : ∀ V, ¬ S V → μ * ψ V ≤ gen q r A ψ V) : ψ ≤ φ := by
  obtain ⟨V, -, hV⟩ := Finset.exists_min_image Finset.univ (φ - ψ) Finset.univ_nonempty
  have hmin : ∀ W, (φ - ψ) V ≤ (φ - ψ) W := fun W => hV W (Finset.mem_univ W)
  have h0 : 0 ≤ (φ - ψ) V := by
    by_cases h : S V
    · exact sub_nonneg.2 (hS V h)
    · have h1 := gen_nonneg_of_min (q := q) (A := A) hr hmin
      rw [map_sub, Pi.sub_apply] at h1
      have h2 : 0 ≤ μ * (φ V - ψ V) := by
        rw [mul_sub]
        linarith only [h1, hφ V h, hψ V h]
      exact nonneg_of_mul_nonneg_right h2 hμ
  intro W
  exact sub_nonneg.1 (h0.trans (hmin W))

/-- Laplace transform of a function that is at most `c` up to time `T` and at most `d` afterwards. -/
theorem integral_exp_neg_mul_le (hμ : 0 < μ) {h : ℝ → ℝ} {c d T : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hi : IntegrableOn (fun t => Real.exp (-(μ * t)) * h t) (Set.Ioi 0))
    (h1 : ∀ t ∈ Set.Ioc 0 T, h t ≤ c) (h2 : ∀ t, 0 < t → h t ≤ d) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(μ * t)) * h t ≤ c / μ + d * Real.exp (-(μ * T)) / μ := by
  have hA : IntegrableOn (fun t => Real.exp (-(μ * t)) * c) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul hμ 0).mul_const c
  have hB : IntegrableOn ((Set.Ioi T).indicator fun t => Real.exp (-(μ * t)) * d) (Set.Ioi 0) :=
    ((integrableOn_exp_neg_mul hμ 0).mul_const d).indicator measurableSet_Ioi
  have hle : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(μ * t)) * h t
      ≤ ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(μ * t)) * c
          + (Set.Ioi T).indicator (fun t => Real.exp (-(μ * t)) * d) t) := by
    refine setIntegral_mono_on hi (hA.add hB) measurableSet_Ioi fun t ht => ?_
    by_cases htT : t ∈ Set.Ioi T
    · rw [Set.indicator_of_mem htT, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [h2 t ht, hc]) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem htT, add_zero]
      exact mul_le_mul_of_nonneg_left (h1 t ⟨ht, not_lt.1 htT⟩) (Real.exp_pos _).le
  rw [integral_add hA hB, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hT), integral_mul_const, integral_mul_const,
    integral_exp_neg_mul hμ, integral_exp_neg_mul hμ, mul_zero, neg_zero, Real.exp_zero] at hle
  exact hle.trans_eq (by ring)

/-- Two good times. -/
theorem exists_times {ι : Type*} (hr : ∀ e, 0 ≤ r e) (hμ : 0 < μ) (U : Finset ι) (f g : ι → Fn n)
    (V W : ι → Finset (Fin n)) (hf0 : ∀ i ∈ U, 0 ≤ f i) (hf1 : ∀ i ∈ U, f i ≤ 1) (hg0 : ∀ i ∈ U, 0 ≤ g i)
    (hg1 : ∀ i ∈ U, g i ≤ 1) {M T : ℝ} (hT0 : 0 ≤ T)
    (hM : M ≤ ∑ i ∈ U, res q r A μ (f i) (V i) * res q r A μ (g i) (W i))
    (hT : 4 * U.card * Real.exp (-(μ * T)) ≤ μ ^ 2 * M) :
    ∃ t₁ ∈ Set.Icc 0 T, ∃ t₂ ∈ Set.Icc 0 T,
      μ ^ 2 * M / 2 ≤ ∑ i ∈ U, semi q r A t₁ (f i) (V i) * semi q r A t₂ (g i) (W i) := by
  set F : ℝ × ℝ → ℝ := fun x => ∑ i ∈ U, semi q r A x.1 (f i) (V i) * semi q r A x.2 (g i) (W i) with hF
  have hFc : Continuous F := by
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · exact (continuous_semi_apply q r A (f i) (V i)).comp continuous_fst
    · exact (continuous_semi_apply q r A (g i) (W i)).comp continuous_snd
  have h01 : ∀ (h : Fn n), 0 ≤ h → h ≤ 1 → ∀ t, 0 ≤ t → ∀ X,
      0 ≤ semi q r A t h X ∧ semi q r A t h X ≤ 1 := by
    intro h h0 h1 t ht X
    refine ⟨semi_nonneg hr ht h0 X, ?_⟩
    have := semi_le_semi (q := q) (A := A) (g := fun _ => (1 : ℝ)) hr ht h1
    rw [semi_const] at this
    exact this X
  have hF0 : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ F (t₁, t₂) := fun t₁ t₂ h₁ h₂ =>
    Finset.sum_nonneg fun i hi => mul_nonneg (h01 _ (hf0 i hi) (hf1 i hi) _ h₁ _).1
      (h01 _ (hg0 i hi) (hg1 i hi) _ h₂ _).1
  have hFU : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → F (t₁, t₂) ≤ U.card := by
    intro t₁ t₂ h₁ h₂
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i hi => ?_).trans_eq (by simp)
    have a := h01 _ (hf0 i hi) (hf1 i hi) _ h₁ (V i)
    have b := h01 _ (hg0 i hi) (hg1 i hi) _ h₂ (W i)
    exact (mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul 1)
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T)
    ⟨(0, 0), ⟨le_rfl, hT0⟩, ⟨le_rfl, hT0⟩⟩ hFc.continuousOn
  refine ⟨x.1, hx.1, x.2, hx.2, ?_⟩
  change μ ^ 2 * M / 2 ≤ F x
  have hs : 0 ≤ F x := hF0 x.1 x.2 hx.1.1 hx.2.1
  set G : ℝ → ℝ := fun t₂ => ∑ i ∈ U, res q r A μ (f i) (V i) * semi q r A t₂ (g i) (W i) with hG
  have hGF : ∀ t₂, IntegrableOn (fun t₁ => Real.exp (-(μ * t₁)) * F (t₁, t₂)) (Set.Ioi 0) ∧
      G t₂ = ∫ t₁ in Set.Ioi (0 : ℝ), Real.exp (-(μ * t₁)) * F (t₁, t₂) := by
    intro t₂
    have hi : ∀ i ∈ U, Integrable (fun t₁ => Real.exp (-(μ * t₁)) * semi q r A t₁ (f i) (V i)
        * semi q r A t₂ (g i) (W i)) (volume.restrict (Set.Ioi 0)) := fun i _ =>
      (integrableOn_res hr hμ (f i) (V i)).mul_const _
    have he : (fun t₁ => Real.exp (-(μ * t₁)) * F (t₁, t₂)) = fun t₁ => ∑ i ∈ U,
        Real.exp (-(μ * t₁)) * semi q r A t₁ (f i) (V i) * semi q r A t₂ (g i) (W i) := by
      funext t₁
      simp only [hF, Finset.mul_sum, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [he]
      exact integrable_finsetSum U hi
    · rw [he, integral_finsetSum U hi]
      exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm
  have hG1 : ∀ t₂ ∈ Set.Ioc 0 T, G t₂ ≤ F x / μ + U.card * Real.exp (-(μ * T)) / μ := by
    intro t₂ ht₂
    rw [(hGF t₂).2]
    refine integral_exp_neg_mul_le hμ hT0 hs (hGF t₂).1 (fun t₁ ht₁ => ?_)
      (fun t₁ ht₁ => hFU t₁ t₂ ht₁.le ht₂.1.le)
    exact hmax (show (t₁, t₂) ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T from
      ⟨⟨ht₁.1.le, ht₁.2⟩, ⟨ht₂.1.le, ht₂.2⟩⟩)
  have hG2 : ∀ t₂, 0 < t₂ → G t₂ ≤ U.card / μ := by
    intro t₂ ht₂
    rw [(hGF t₂).2]
    have := integral_exp_neg_mul_le hμ (c := 0) (d := U.card) (T := 0) le_rfl le_rfl (hGF t₂).1
      (fun t₁ ht₁ => absurd (ht₁.1.trans_le ht₁.2) (lt_irrefl _))
      (fun t₁ ht₁ => hFU t₁ t₂ ht₁.le ht₂.le)
    simpa using this
  have hGi : ∀ i ∈ U, Integrable (fun t₂ => res q r A μ (f i) (V i)
      * (Real.exp (-(μ * t₂)) * semi q r A t₂ (g i) (W i))) (volume.restrict (Set.Ioi 0)) := fun i _ =>
    (integrableOn_res hr hμ (g i) (W i)).const_mul _
  have heG : (fun t₂ => Real.exp (-(μ * t₂)) * G t₂) = fun t₂ => ∑ i ∈ U, res q r A μ (f i) (V i)
      * (Real.exp (-(μ * t₂)) * semi q r A t₂ (g i) (W i)) := by
    funext t₂
    simp only [hG, Finset.mul_sum, mul_left_comm]
  have hsum : ∑ i ∈ U, res q r A μ (f i) (V i) * res q r A μ (g i) (W i)
      = ∫ t₂ in Set.Ioi (0 : ℝ), Real.exp (-(μ * t₂)) * G t₂ := by
    rw [heG, integral_finsetSum U hGi]
    exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  have hc : 0 ≤ F x / μ + U.card * Real.exp (-(μ * T)) / μ :=
    add_nonneg (div_nonneg hs hμ.le) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hμ.le)
  have hfin := integral_exp_neg_mul_le hμ (h := G) hT0 hc
    (by rw [heG]; exact integrable_finsetSum U hGi) hG1 hG2
  have hle := (hM.trans_eq hsum).trans hfin
  have heq : (F x / μ + U.card * Real.exp (-(μ * T)) / μ) / μ + U.card / μ * Real.exp (-(μ * T)) / μ
      = (F x + 2 * U.card * Real.exp (-(μ * T))) / μ ^ 2 := by
    field_simp
    ring
  rw [heq, le_div_iff₀ (pow_pos hμ 2)] at hle
  linarith only [hle, hT]

end StrongDesign.Local

end
