import ExactEntropy.Variance.Klein2
import ExactEntropy.Variance.OneStep1
import ExactEntropy.Variance.Poincare

/-!
# The upper gradient of `g u = P^s S (step B u Y)` (Tier 2, plan §0(c))

With `F = Pk B Sm s` (`F N = E Sm(N_s)`, the entropy after `s` further steps started at `N`) and
`GammaF B s = Pk B (√∘Gm) s` (`E √G(N_s)`), both obtained by applying the same Markov operator `P^s`:

* `KG F H` : the *Klein gradient property*
  `N, N' ≻ 0, c > 0, N' ⪰ c N ⇒ F N' − F N ≤ H N · √(affSq N (N' − N)) / c`.
  It holds for `(Sm, √Gm)` (`klein2` plus the trace ratio `tr N / tr N' ≤ 1/c`) and is preserved by
  `P1` (congruence invariance of `affSq` and of `⪰` inside the average), hence holds for
  `(Pk Sm s, GammaF s)`.
* `WinReg F` : continuity and boundedness on every spectral window `specIn a b` (`0 < a`);
  preserved by `P1` (dominated convergence), true for `Sm` and `√Gm`.
* `two_sided` : `|g v − g u| ≤ max(Γ_F(N_u), Γ_F(N_v)) · (2ε/(1−ε)) hs(u−v) / (1 − η)`,
  `η = min(2ε hs(u−v), 2ε)/(1−ε)` (via `step_swap`, `step_loewner`, `affSq_congr`, `affSq_step_uv`).
* `g_upperGrad` : the `∀ᶠ` clause of `PoincareU` with `Γ_g u = (2ε/(1−ε)) · GammaF B s (step B u Y)`;
  `continuous_Gamma_g`, `continuous_g`.
-/

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Congruence form of the step and spectral windows -/

theorem step_eq_K (B : Mat) (u : HaarTwirl.UG d) (N : Mat) :
    HaarTwirl.step B u N = (Bᴴ * star (u : Mat)) * N * (Bᴴ * star (u : Mat))ᴴ := by
  rw [step_eq]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc]

theorem isUnit_K {B : Mat} (hB : IsUnit B.det) (u : HaarTwirl.UG d) :
    IsUnit (Bᴴ * star (u : Mat)).det := by
  rw [det_mul, det_conjTranspose]
  exact hB.star.mul (isUnit_det_of_right_inverse (mem_unitaryGroup_iff'.mp u.2))

theorem re_dot_self (x : Fin d → ℂ) : (star x ⬝ᵥ x).re = nsq x := by
  rw [← re_quad_one, one_mulVec]

theorem step_mem_specIn {B : Mat} (hB : IsUnit B.det) {a b : ℝ} (ha : 0 < a) {N : Mat}
    (hN : N ∈ Spectral.specIn a b) (u : HaarTwirl.UG d) :
    HaarTwirl.step B u N ∈
      Spectral.specIn (a / (Walk.frobSq B⁻¹ + 1)) (max b 0 * Walk.frobSq B) := by
  have hK : HaarTwirl.step B u N = ((u : Mat) * B)ᴴ * N * ((u : Mat) * B) := by
    rw [step_eq]
    simp only [conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  refine ⟨?_, fun x => ?_⟩
  · rw [hK]; exact isHermitian_conjTranspose_mul_mul _ hN.1
  rw [hK, quad_congr, re_dot_self]
  set y := ((u : Mat) * B) *ᵥ x
  obtain ⟨h1, h2⟩ := hN.2 y
  rw [re_dot_self] at h1 h2
  have hu : (u : Mat)ᴴ * (u : Mat) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp u.2
  have hy : nsq y = nsq (B *ᵥ x) := by
    simp only [y, ← mulVec_mulVec]; exact nsq_unitary hu _
  have hup : nsq (B *ᵥ x) ≤ Walk.frobSq B * nsq x := Walk.normSq_mulVec_le B x
  have hlo : nsq x ≤ Walk.frobSq B⁻¹ * nsq (B *ᵥ x) := by
    have h := Walk.normSq_mulVec_le B⁻¹ (B *ᵥ x)
    rwa [mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec] at h
  have hf := Walk.frobSq_nonneg B⁻¹
  have hfB := Walk.frobSq_nonneg B
  have hx0 := nsq_nonneg x
  have hBx0 := nsq_nonneg (B *ᵥ x)
  rw [hy] at h1 h2
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : nsq x ≤ (Walk.frobSq B⁻¹ + 1) * nsq (B *ᵥ x) := by nlinarith
    nlinarith
  · have hb : b * nsq (B *ᵥ x) ≤ max b 0 * nsq (B *ᵥ x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hBx0
    have := mul_le_mul_of_nonneg_left hup (le_max_right b 0)
    nlinarith

theorem posDef_mem_specIn {X : Mat} (hX : X.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ X ∈ Spectral.specIn a b := by
  obtain ⟨V, hV, x, hx, rfl⟩ := exists_diag_pd hX
  set a : ℝ := (1 + ∑ i, (x i)⁻¹)⁻¹
  set b : ℝ := ∑ i, x i
  have hs0 : 0 ≤ ∑ i, (x i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hx i)).le
  have ha : 0 < a := inv_pos.2 (by linarith)
  have hai : ∀ i, a ≤ x i := by
    intro i
    have h1 : (x i)⁻¹ ≤ 1 + ∑ j, (x j)⁻¹ := by
      have := Finset.single_le_sum (f := fun j => (x j)⁻¹)
        (fun j _ => (inv_pos.2 (hx j)).le) (Finset.mem_univ i)
      linarith
    have := inv_anti₀ (inv_pos.2 (hx i)) h1
    rwa [inv_inv] at this
  have hbi : ∀ i, x i ≤ b := fun i =>
    Finset.single_le_sum (f := x) (fun j _ => (hx j).le) (Finset.mem_univ i)
  have hVs : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  have hdiag : ∀ c : ℝ, V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V - c • (1 : Mat)
      = V * diagonal (fun i => (((x i - c) : ℝ) : ℂ)) * star V := by
    intro c
    have : diagonal (fun i => (((x i - c) : ℝ) : ℂ)) =
        diagonal (fun i => ((x i : ℝ) : ℂ)) - c • (1 : Mat) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVs]
  have hdiag' : ∀ c : ℝ, c • (1 : Mat) - V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V
      = V * diagonal (fun i => (((c - x i) : ℝ) : ℂ)) * star V := by
    intro c
    have : diagonal (fun i => (((c - x i) : ℝ) : ℂ)) =
        c • (1 : Mat) - diagonal (fun i => ((x i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVs]
  have psd : ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i) →
      (V * diagonal (fun i => ((y i : ℝ) : ℂ)) * star V).PosSemidef := by
    intro y hy
    have hD : (diagonal (fun i => ((y i : ℝ) : ℂ))).PosSemidef := by
      refine PosSemidef.diagonal ?_
      intro i; exact Complex.zero_le_real.mpr (hy i)
    simpa [Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same V
  have hlo := psd _ (fun i => sub_nonneg.2 (hai i))
  have hhi := psd _ (fun i => sub_nonneg.2 (hbi i))
  rw [← hdiag] at hlo
  rw [← hdiag'] at hhi
  refine ⟨a, b, ha, hX.1, fun y => ?_⟩
  have h1 := re_quad_nonneg hlo y
  have h2 := re_quad_nonneg hhi y
  rw [re_quad_sub, re_quad_smul, re_quad_one] at h1
  rw [re_quad_sub, re_quad_smul, re_quad_one] at h2
  rw [re_dot_self]
  constructor <;> linarith

theorem continuous_step_left (B N : Mat) :
    Continuous fun u : HaarTwirl.UG d => HaarTwirl.step B u N := by
  have hu : Continuous fun u : HaarTwirl.UG d => (u : Mat) := HaarTwirl.continuous_coe
  simp only [step_eq]
  exact (((continuous_const.matrix_mul hu.star).matrix_mul continuous_const).matrix_mul
    hu).matrix_mul continuous_const

theorem continuous_step_right (B : Mat) (u : HaarTwirl.UG d) :
    Continuous fun N : Mat => HaarTwirl.step B u N := by
  simp only [step_eq]
  exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
    continuous_const

/-! ## Regularity on spectral windows -/

/-- continuity and boundedness on every spectral window `specIn a b`, `0 < a` -/
def WinReg (F : Mat → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a →
    ContinuousOn F (Spectral.specIn a b) ∧ ∃ M : ℝ, ∀ X ∈ Spectral.specIn a b, |F X| ≤ M

theorem WinReg.continuous_comp {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det)
    {a b : ℝ} (ha : 0 < a) {N : Mat} (hN : N ∈ Spectral.specIn a b) :
    Continuous fun u : HaarTwirl.UG d => F (HaarTwirl.step B u N) :=
  (hF _ (max b 0 * Walk.frobSq B) (div_pos ha (by linarith [Walk.frobSq_nonneg B⁻¹]))).1.comp_continuous
    (continuous_step_left B N) (fun u => step_mem_specIn hB ha hN u)

theorem WinReg.continuous_comp_posDef {F : Mat → ℝ} (hF : WinReg F) {B : Mat}
    (hB : IsUnit B.det) {N : Mat} (hN : N.PosDef) :
    Continuous fun u : HaarTwirl.UG d => F (HaarTwirl.step B u N) := by
  obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hN
  exact hF.continuous_comp hB ha hab

theorem WinReg.P1step {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det) :
    WinReg (P1 B F) := by
  intro a b ha
  have ha' : 0 < a / (Walk.frobSq B⁻¹ + 1) := div_pos ha (by linarith [Walk.frobSq_nonneg B⁻¹])
  obtain ⟨hc, M, hM⟩ := hF _ (max b 0 * Walk.frobSq B) ha'
  have hmem := fun {N : Mat} (hN : N ∈ Spectral.specIn a b) (u : HaarTwirl.UG d) =>
    step_mem_specIn hB ha hN u
  refine ⟨?_, M, fun X hX => ?_⟩
  · refine continuousOn_of_dominated (bound := fun _ => M) (fun X hX => ?_) (fun X hX => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
    · exact (hF.continuous_comp hB ha hX).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact hM _ (hmem hX u)
    · exact hc.comp (continuous_step_right B u).continuousOn fun N hN => hmem hN u
  · have h := norm_integral_le_of_norm_le_const (μ := HaarTwirl.haarU (d := d))
      (f := fun u => F (HaarTwirl.step B u X)) (C := M)
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hM _ (hmem hX u))
    simpa [Variance.P1, probReal_univ] using h

theorem WinReg.Pkstep {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det) (k : ℕ) :
    WinReg (Pk B F k) := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih => exact ih (hF.P1step hB)

/-- `Sm` through unnormalised spectral sums, for `X ≻ 0`, `d > 0` -/
theorem Sm_eq_log {X : Mat} (hX : X.PosDef) (hd : 0 < d) :
    Sm X = Real.log (Spectral.specSum id X)
      - Spectral.specSum (fun x => x * Real.log x) X / Spectral.specSum id X := by
  rw [Sm_of_isHermitian hX.1]
  simp only [Spectral.specSum_of_isHermitian hX.1, id, entVec]
  have hp := hX.eigenvalues_pos
  set c := ∑ j, hX.1.eigenvalues j
  have hc : 0 < c := Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have e : ∀ i, hX.1.eigenvalues i / c * Real.log (hX.1.eigenvalues i / c)
      = hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i) / c
        - Real.log c * (hX.1.eigenvalues i / c) := by
    intro i
    rw [Real.log_div (hp i).ne' hc.ne']
    field_simp
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, div_self hc.ne']
  ring

theorem Sm_dim_zero (hd : d = 0) (X : Mat) : Sm X = 0 := by
  subst hd
  unfold Sm; split_ifs <;> simp [entVec]

theorem Gm_dim_zero (hd : d = 0) (X : Mat) : Gm X = 0 := by
  subst hd
  unfold Gm; split_ifs <;> simp [Pointwise.G]

theorem WinReg_Sm : WinReg (Sm (d := d)) := by
  intro a b ha
  rcases Nat.eq_zero_or_pos d with hd | hd
  · refine ⟨continuousOn_const (c := (0 : ℝ)) |>.congr fun X _ => Sm_dim_zero hd X, 0,
      fun X _ => by rw [Sm_dim_zero hd X]; simp⟩
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx => lt_of_lt_of_le ha hx.1
  have clog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => (hsub hx).ne'
  have c2 := Spectral.continuousOn_specSum (d := d) (fun x => x * Real.log x)
    (continuousOn_id.mul clog)
  have c5 := Spectral.continuousOn_specSum (d := d) (a := a) (b := b) id continuousOn_id
  have hpos : ∀ X ∈ (Spectral.specIn a b : Set Mat), 0 < Spectral.specSum id X := by
    intro X hX
    have hP := specIn_posDef ha hX
    rw [Spectral.specSum_of_isHermitian hP.1]
    exact Finset.sum_pos (fun j _ => hP.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨?_, Real.log d, fun X hX => ?_⟩
  · refine ((c5.log fun X hX => (hpos X hX).ne').sub (c2.div c5 fun X hX => (hpos X hX).ne'))
      |>.congr fun X hX => ?_
    exact Sm_eq_log (specIn_posDef ha hX) hd
  · have hP := specIn_posDef ha hX
    rw [Sm_eq_Sent hP.1]
    have h0 := Pointwise.Sent_nonneg (normEig_pos hP) (normEig_sum hP hd)
    have h1 := Pointwise.Sent_le_log (normEig_pos hP) (normEig_sum hP hd)
    rw [abs_of_nonneg h0]; exact h1

theorem WinReg_sqrtGm : WinReg (fun X : Mat => Real.sqrt (Gm X)) := by
  intro a b ha
  refine ⟨(continuousOn_Gm ha).sqrt, Real.sqrt (4 * Real.exp (-2) + Real.log d ^ 2),
    fun X hX => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [Gm_dim_zero hd X]; positivity
  have hP := specIn_posDef ha hX
  have hpos := normEig_pos hP
  have hsum := normEig_sum hP hd
  rw [Gm_of_isHermitian hP.1]
  have h := Pointwise.G_le_aux hpos hsum 1 (Pointwise.l_le_one hpos hsum)
  have h0 := Pointwise.Sent_nonneg hpos hsum
  have h1 := Pointwise.Sent_le_log hpos hsum
  have : Pointwise.Sent (normEig hP.1) ^ 2 ≤ Real.log d ^ 2 := pow_le_pow_left₀ h0 h1 2
  linarith

/-! ## The Klein gradient property and its propagation by `P1` -/

/-- `F` has "Klein gradient" `H`: for `N, N' ≻ 0` and `N' ⪰ c N` (`c > 0`),
`F N' − F N ≤ H N · √(affSq N (N' − N)) / c`. -/
def KG (F H : Mat → ℝ) : Prop :=
  ∀ N N' : Mat, N.PosDef → N'.PosDef → ∀ c : ℝ, 0 < c → (N' - c • N).PosSemidef →
    F N' - F N ≤ H N * Real.sqrt (affSq N (N' - N)) / c

theorem KG_Sm : KG (Sm (d := d)) (fun X => Real.sqrt (Gm X)) := by
  intro N N' hN hN' c hc hpsd
  have hP : 0 ≤ Real.sqrt (Gm N) * Real.sqrt (affSq N (N' - N)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [Sm_dim_zero hd, Sm_dim_zero hd, sub_zero]; positivity
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have ht : 0 < N.trace.re := (Complex.pos_iff.mp hN.trace_pos).1
  have htr : c * N.trace.re ≤ N'.trace.re := by
    have h := hpsd.trace_nonneg
    rw [trace_sub, trace_smul] at h
    have h' := (Complex.le_def.mp h).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h'
    linarith
  have ht' : 0 < N'.trace.re := lt_of_lt_of_le (mul_pos hc ht) htr
  have h := klein2 hN hN'
  rw [Real.sqrt_mul (Gm_nonneg N)] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ ht' hc]
  nlinarith [mul_le_mul_of_nonneg_left htr hP]

theorem step_posDef {B : Mat} (hB : IsUnit B.det) {N : Mat} (hN : N.PosDef)
    (u : HaarTwirl.UG d) : (HaarTwirl.step B u N).PosDef := by
  obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hN
  exact specIn_posDef (div_pos ha (by linarith [Walk.frobSq_nonneg B⁻¹])) (step_mem_specIn hB ha hab u)

theorem congr_sub (K N N' : Mat) (c : ℝ) :
    K * N' * Kᴴ - c • (K * N * Kᴴ) = K * (N' - c • N) * Kᴴ := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem congr_sub' (K N N' : Mat) : K * N' * Kᴴ - K * N * Kᴴ = K * (N' - N) * Kᴴ := by
  simp only [Matrix.mul_sub, Matrix.sub_mul]

theorem integrable_comp_step {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det)
    {N : Mat} (hN : N.PosDef) :
    Integrable (fun u : HaarTwirl.UG d => F (HaarTwirl.step B u N)) HaarTwirl.haarU :=
  Walk.gs_integrable_of_continuous _ (hF.continuous_comp_posDef hB hN)

theorem KG.P1step {F H : Mat → ℝ} (hKG : KG F H) (hF : WinReg F) (hH : WinReg H) {B : Mat}
    (hB : IsUnit B.det) : KG (Variance.P1 B F) (Variance.P1 B H) := by
  intro N N' hN hN' c hc hpsd
  unfold Variance.P1
  rw [← integral_sub (integrable_comp_step hF hB hN') (integrable_comp_step hF hB hN),
    ← integral_mul_const, ← integral_div]
  refine integral_mono ((integrable_comp_step hF hB hN').sub (integrable_comp_step hF hB hN))
    (((integrable_comp_step hH hB hN).mul_const _).div_const _) fun u => ?_
  have hps : (HaarTwirl.step B u N' - c • HaarTwirl.step B u N).PosSemidef := by
    rw [step_eq_K, step_eq_K, congr_sub]
    exact hpsd.mul_mul_conjTranspose_same _
  have h := hKG _ _ (step_posDef hB hN u) (step_posDef hB hN' u) c hc hps
  have ha : affSq (HaarTwirl.step B u N) (HaarTwirl.step B u N' - HaarTwirl.step B u N)
      = affSq N (N' - N) := by
    rw [step_eq_K, step_eq_K, congr_sub']
    exact affSq_congr (isUnit_K hB u) N (N' - N)
  rw [ha] at h
  exact h

theorem KG.Pkstep {F H : Mat → ℝ} (hKG : KG F H) (hF : WinReg F) (hH : WinReg H) {B : Mat}
    (hB : IsUnit B.det) (k : ℕ) : KG (Pk B F k) (Pk B H k) := by
  induction k generalizing F H with
  | zero => exact hKG
  | succ k ih => exact ih (hKG.P1step hF hH hB) (hF.P1step hB) (hH.P1step hB)

theorem IsSpectral.Pk {f : Mat → ℝ} (hf : IsSpectral f) (B : Mat) (k : ℕ) :
    IsSpectral (Variance.Pk B f k) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (isSpectral_P1_step f B)

theorem Pk_nonneg {f : Mat → ℝ} (hf : ∀ X, 0 ≤ f X) (B : Mat) (k : ℕ) (X : Mat) :
    0 ≤ Variance.Pk B f k X := by
  induction k generalizing f with
  | zero => exact hf X
  | succ k ih => exact ih (fun Y => integral_nonneg fun u => hf _)

/-! ## `Γ_F` and the upper-gradient clause -/

/-- `Γ_F (N) = E √G(N_s)`: the Markov operator `P^s` applied to `√Gm` -/
def GammaF (B : Mat) (s : ℕ) : Mat → ℝ := Pk B (fun X => Real.sqrt (Gm X)) s

theorem GammaF_spectral (B : Mat) (s : ℕ) : IsSpectral (GammaF B s) := by
  refine IsSpectral.Pk (fun Q hQ X => ?_) B s
  simp only [Gm_spectral Q hQ X]

theorem GammaF_nonneg (B : Mat) (s : ℕ) (X : Mat) : 0 ≤ GammaF B s X :=
  Pk_nonneg (fun _ => Real.sqrt_nonneg _) B s X

theorem WinReg_GammaF {B : Mat} (hB : IsUnit B.det) (s : ℕ) : WinReg (GammaF B s) :=
  WinReg_sqrtGm.Pkstep hB s

theorem KG_Pk_Sm {B : Mat} (hB : IsUnit B.det) (s : ℕ) : KG (Pk B Sm s) (GammaF B s) :=
  KG_Sm.Pkstep WinReg_Sm WinReg_sqrtGm hB s

theorem continuous_hs : Continuous (hs (d := d)) := by
  unfold hs Walk.frobSq
  refine Real.continuous_sqrt.comp ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))).pow 2

theorem hs_zero : hs (0 : Mat) = 0 := by simp [hs, Walk.frobSq]

section main

variable {B C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

theorem isUnit_det_of_BB (hε1 : ε < 1) (hBB : B * Bᴴ = 1 + C)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) : IsUnit B.det := by
  have h1ε : 0 < 1 - ε := by linarith
  have hApd : (1 + C).PosDef := by
    have e : 1 + C = (1 - ε) • (1 : Mat) + (ε • (1 : Mat) + C) := by
      rw [sub_smul, one_smul]; abel
    rw [e]
    exact (PosDef.one.smul h1ε).add_posSemidef hlo
  have hdet := hApd.det_pos
  rw [← hBB, det_mul, det_conjTranspose] at hdet
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, zero_mul] at hdet
  exact lt_irrefl _ hdet

variable (hε0 : 0 ≤ ε) (hε3 : 3 * ε < 1) (hC : Cᴴ = C) (hBB : B * Bᴴ = 1 + C)
    (hup : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) - C).PosSemidef)
    (hlo : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef)
include hε0 hε3 hC hBB hup hlo

/-- **Two-sided one-step bound**: with `N_w = step B w Y`, `Γ_F = GammaF B s`,
`|F N_v − F N_u| ≤ max(Γ_F N_u, Γ_F N_v) · (2ε/(1−ε)) hs(u−v) / (1 − η)`. -/
theorem two_sided {Y : Mat} (hY : Y.PosDef) (s : ℕ) (u v : HaarTwirl.UG d) :
    |Pk B Sm s (HaarTwirl.step B v Y) - Pk B Sm s (HaarTwirl.step B u Y)| ≤
      max (GammaF B s (HaarTwirl.step B u Y)) (GammaF B s (HaarTwirl.step B v Y)) *
        (2 * ε / (1 - ε) * hs ((u : Mat) - (v : Mat))) /
        (1 - min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε)) := by
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hB := isUnit_det_of_BB hε1 hBB hlo
  have hFs : IsSpectral (Pk B Sm s) := IsSpectral.Pk Sm_spectral B s
  have hHs := GammaF_spectral B s
  have hKG := KG_Pk_Sm hB s
  obtain ⟨G, rfl, hG⟩ := exists_factor_of_posDef hY
  rw [step_swap hFs, step_swap hFs, step_swap hHs, step_swap hHs, hBB]
  set m := min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) with hm
  set η := m / (1 - ε) with hη
  have hm0 : 0 ≤ m := le_min (mul_nonneg (by linarith) (hs_nonneg _)) (by linarith)
  have hηm : η ≤ 2 * ε / (1 - ε) := div_le_div_of_nonneg_right (min_le_right _ _) h1ε.le
  have hη1 : 0 < 1 - η := by
    have : η < 1 := lt_of_le_of_lt hηm (by rw [div_lt_one h1ε]; linarith)
    linarith
  -- positive definiteness
  have hMpd : ∀ w : HaarTwirl.UG d,
      (Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G).PosDef := by
    intro w
    have e : Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G =
        (Bᴴ * star (w : Mat) * G)ᴴ * (Bᴴ * star (w : Mat) * G) := by
      rw [← hBB]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc]
    rw [e]
    refine PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ?_)
    rw [isUnit_iff_isUnit_det, det_mul]
    exact (isUnit_K hB w).mul hG
  -- Loewner comparisons
  have hL := step_loewner hε0 hε1 hC hup hlo u.2 v.2 Gᴴ
  rw [conjTranspose_conjTranspose] at hL
  have hL' := step_loewner hε0 hε1 hC hup hlo v.2 u.2 Gᴴ
  rw [conjTranspose_conjTranspose, hs_sub_comm (v : Mat)] at hL'
  -- affSq bounds
  have hGdet : IsUnit Gᴴ.det := by rw [det_conjTranspose]; exact hG.star
  have haff : ∀ w w' : HaarTwirl.UG d,
      Real.sqrt (affSq (Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G)
        (Gᴴ * ((w' : Mat) * (1 + C) * (w' : Mat)ᴴ) * G - Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G))
        ≤ 2 * ε * hs ((w : Mat) - (w' : Mat)) / (1 - ε) := by
    intro w w'
    have hw1 : (w : Mat)ᴴ * (w : Mat) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp w.2
    have hwdet : IsUnit ((w : Mat)ᴴ).det := by
      rw [← Matrix.star_eq_conjTranspose]
      exact isUnit_det_of_right_inverse (mem_unitaryGroup_iff'.mp w.2)
    have e1 := affSq_congr hGdet ((w : Mat) * (1 + C) * (w : Mat)ᴴ)
      ((w' : Mat) * (1 + C) * (w' : Mat)ᴴ - (w : Mat) * (1 + C) * (w : Mat)ᴴ)
    rw [conjTranspose_conjTranspose] at e1
    rw [show ∀ X X' : Mat, Gᴴ * X' * G - Gᴴ * X * G = Gᴴ * (X' - X) * G from
      fun X X' => by simp only [Matrix.mul_sub, Matrix.sub_mul], e1]
    have e2 := affSq_congr hwdet ((w : Mat) * (1 + C) * (w : Mat)ᴴ)
      ((w' : Mat) * (1 + C) * (w' : Mat)ᴴ - (w : Mat) * (1 + C) * (w : Mat)ᴴ)
    have e3 : (w : Mat)ᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * (w : Mat)ᴴᴴ = 1 + C := by
      rw [conjTranspose_conjTranspose]
      calc (w : Mat)ᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * (w : Mat)
          = ((w : Mat)ᴴ * (w : Mat)) * (1 + C) * ((w : Mat)ᴴ * (w : Mat)) := by
            simp only [Matrix.mul_assoc]
        _ = 1 + C := by rw [hw1, Matrix.one_mul, Matrix.mul_one]
    have e4 : (w : Mat)ᴴ * ((w' : Mat) * (1 + C) * (w' : Mat)ᴴ - (w : Mat) * (1 + C) * (w : Mat)ᴴ)
        * (w : Mat)ᴴᴴ = ((w : Mat)ᴴ * (w' : Mat)) * (1 + C) * ((w : Mat)ᴴ * (w' : Mat))ᴴ - (1 + C) := by
      rw [← congr_sub', e3]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e3, e4] at e2
    rw [← e2]
    have hb := affSq_step_uv hε0 hε1 hC hup hlo w.2 w'.2
    calc Real.sqrt _ ≤ Real.sqrt ((2 * ε * hs ((w : Mat) - (w' : Mat)) / (1 - ε)) ^ 2) :=
          Real.sqrt_le_sqrt hb
      _ = _ := Real.sqrt_sq (div_nonneg (mul_nonneg (by linarith) (hs_nonneg _)) h1ε.le)
  have h1 := hKG _ _ (hMpd u) (hMpd v) (1 - η) hη1 hL.1
  have h2 := hKG _ _ (hMpd v) (hMpd u) (1 - η) hη1 hL'.1
  have hmax0 : 0 ≤ max (GammaF B s (Gᴴ * ((u : Mat) * (1 + C) * (u : Mat)ᴴ) * G))
      (GammaF B s (Gᴴ * ((v : Mat) * (1 + C) * (v : Mat)ᴴ) * G)) :=
    le_max_of_le_left (GammaF_nonneg B s _)
  have ek : 2 * ε / (1 - ε) * hs ((u : Mat) - (v : Mat)) = 2 * ε * hs ((u : Mat) - (v : Mat)) / (1 - ε) := by
    ring
  rw [ek]
  have hsa := haff u v
  have hsb := haff v u
  rw [hs_sub_comm (v : Mat)] at hsb
  rw [abs_sub_le_iff]
  constructor
  · refine h1.trans (div_le_div_of_nonneg_right ?_ hη1.le)
    exact mul_le_mul (le_max_left _ _) hsa (Real.sqrt_nonneg _) hmax0
  · refine h2.trans (div_le_div_of_nonneg_right ?_ hη1.le)
    exact mul_le_mul (le_max_right _ _) hsb (Real.sqrt_nonneg _) hmax0

/-- **Upper gradient** (the `∀ᶠ` clause of `PoincareU`) for `g u = P^s S (step B u Y)` with
`Γ_g u = (2ε/(1−ε)) · Γ_F (step B u Y)`. -/
theorem g_upperGrad {Y : Mat} (hY : Y.PosDef) (s : ℕ) :
    ∀ u : HaarTwirl.UG d, ∀ δ > 0, ∀ᶠ v in nhds u,
      |Pk B Sm s (HaarTwirl.step B v Y) - Pk B Sm s (HaarTwirl.step B u Y)| ≤
        (2 * ε / (1 - ε) * GammaF B s (HaarTwirl.step B u Y) + δ) *
          hs ((v : Mat) - (u : Mat)) := by
  intro u δ hδ
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hB := isUnit_det_of_BB hε1 hBB hlo
  set H := GammaF B s
  have hHc : Continuous fun v : HaarTwirl.UG d => H (HaarTwirl.step B v Y) :=
    (WinReg_GammaF hB s).continuous_comp_posDef hB hY
  have hsc : Continuous fun v : HaarTwirl.UG d => hs ((u : Mat) - (v : Mat)) :=
    continuous_hs.comp (continuous_const.sub HaarTwirl.continuous_coe)
  set φ : HaarTwirl.UG d → ℝ := fun v => max (H (HaarTwirl.step B u Y)) (H (HaarTwirl.step B v Y))
      * (2 * ε / (1 - ε)) / (1 - min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε)) with hφ
  have hden : ∀ v : HaarTwirl.UG d,
      0 < 1 - min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε) := by
    intro v
    have : min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε) ≤ 2 * ε / (1 - ε) :=
      div_le_div_of_nonneg_right (min_le_right _ _) h1ε.le
    have : 2 * ε / (1 - ε) < 1 := by rw [div_lt_one h1ε]; linarith
    linarith
  have hφc : Continuous φ := by
    refine Continuous.div ((continuous_const.max hHc).mul continuous_const)
      (continuous_const.sub (((continuous_const.mul hsc).min continuous_const).div_const _))
      fun v => (hden v).ne'
  have hφu : φ u = 2 * ε / (1 - ε) * H (HaarTwirl.step B u Y) := by
    simp only [hφ, sub_self, hs_zero, mul_zero, max_self]
    rw [min_eq_left (by linarith), zero_div, sub_zero, div_one, mul_comm]
  have hev : ∀ᶠ v in nhds u, φ v < 2 * ε / (1 - ε) * H (HaarTwirl.step B u Y) + δ :=
    hφc.continuousAt.eventually (Iio_mem_nhds (by rw [hφu]; linarith))
  filter_upwards [hev] with v hv
  have h := two_sided hε0 hε3 hC hBB hup hlo hY s u v
  have e : max (H (HaarTwirl.step B u Y)) (H (HaarTwirl.step B v Y)) *
        (2 * ε / (1 - ε) * hs ((u : Mat) - (v : Mat))) /
        (1 - min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε))
      = φ v * hs ((u : Mat) - (v : Mat)) := by
    simp only [hφ]; ring
  rw [e, hs_sub_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hv.le (hs_nonneg _))

end main

/-- continuity of `Γ_g u = (2ε/(1−ε)) · Γ_F (step B u Y)` -/
theorem continuous_Gamma_g {B : Mat} (hB : IsUnit B.det) {Y : Mat} (hY : Y.PosDef) (s : ℕ)
    (κ : ℝ) : Continuous fun u : HaarTwirl.UG d => κ * GammaF B s (HaarTwirl.step B u Y) :=
  continuous_const.mul ((WinReg_GammaF hB s).continuous_comp_posDef hB hY)

/-- continuity of `g u = P^s S (step B u Y)` -/
theorem continuous_g {B : Mat} (hB : IsUnit B.det) {Y : Mat} (hY : Y.PosDef) (s : ℕ) :
    Continuous fun u : HaarTwirl.UG d => Pk B Sm s (HaarTwirl.step B u Y) :=
  (WinReg_Sm.Pkstep hB s).continuous_comp_posDef hB hY

end Variance

#print axioms Variance.g_upperGrad
#print axioms Variance.continuous_Gamma_g
#print axioms Variance.continuous_g
