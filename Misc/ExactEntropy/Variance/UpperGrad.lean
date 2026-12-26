import ExactEntropy.Variance.SpectralWindows
import Misc.ExactEntropy.Variance.LipschitzStep
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Probability.Integrable
import RqcLean.Channel.HaarStep
import RqcLean.Analysis.Entropy
import RqcLean.Matrix.Positive.AffineInvariantForm
import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Entropy.Klein
import RqcLean.Matrix.Positive.Loewner
import RqcLean.Matrix.Eigenvalues.UnitaryInvariant

/-!
# The upper gradient of `g u = P^s S (step B u Y)` (moment variance bound)

With `F = Pk B Sm s` (`F N = E Sm(N_s)`, the entropy after `s` further steps started at `N`) and
`GammaF B s = Pk B (√∘Gm) s` (`E √G(N_s)`), both obtained by applying the same Markov operator `P^s`:

* `KG F H` : the *Klein gradient property*
  `N, N' ≻ 0, c > 0, N' ⪰ c N ⇒ F N' − F N ≤ H N · √(affSq N (N' − N)) / c`.
  It holds for `(Sm, √Gm)` (`klein2` plus the trace ratio `tr N / tr N' ≤ 1/c`) and is preserved by
  `P1` (congruence invariance of `affSq` and of `⪰` inside the average), hence holds for
  `(Pk Sm s, GammaF s)`.
* The regularity needed (`WinReg`, continuity and boundedness on spectral windows) is in
  `ExactEntropy/Variance/SpectralWindows.lean`.
* `two_sided` : `|g v − g u| ≤ max(Γ_F(N_u), Γ_F(N_v)) · (2ε/(1−ε)) hs(u−v) / (1 − η)`,
  `η = min(2ε hs(u−v), 2ε)/(1−ε)` (via `step_swap`, `step_loewner`, `affSq_congr`, `affSq_step_uv`).
* `g_upperGrad` : the `∀ᶠ` clause of `PoincareU` with `Γ_g u = (2ε/(1−ε)) · GammaF B s (step B u Y)`;
  `continuous_Gamma_g`, `continuous_g`.
-/

/-! `posDef_mem_specIn`, `vnEntropy_eq_log_specSum` and friends are in `RqcLean.Matrix.{Loewner,Klein}`. -/

open Rqc
open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Congruence form of the step -/

theorem step_eq_K (B : Mat) (u : Rqc.UG d) (N : Mat) :
    HaarStep.step B u N = (Bᴴ * (u : Mat)ᴴ) * N * (Bᴴ * (u : Mat)ᴴ)ᴴ := by
  rw [step_eq]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem isUnit_K {B : Mat} (hB : IsUnit B.det) (u : Rqc.UG d) :
    IsUnit (Bᴴ * (u : Mat)ᴴ).det := by
  rw [det_mul, det_conjTranspose]
  exact hB.star.mul (isUnit_det_of_right_inverse (conjTranspose_mul_self_of_mem_unitaryGroup u.2))

/-! ## The Klein gradient property and its propagation by `P1` -/

/-- `F` has "Klein gradient" `H`: for `N, N' ≻ 0` and `N' ⪰ c N` (`c > 0`),
`F N' − F N ≤ H N · √(affSq N (N' − N)) / c`. -/
def KG (F H : Mat → ℝ) : Prop :=
  ∀ N N' : Mat, N.PosDef → N'.PosDef → ∀ c : ℝ, 0 < c → (N' - c • N).PosSemidef →
    F N' - F N ≤ H N * Real.sqrt (affSq N (N' - N)) / c

theorem KG_Sm : KG (Rqc.vnEntropy (ι := Fin d)) (fun X => Real.sqrt (Rqc.vnGradSq X)) := by
  intro N N' hN hN' c hc hpsd
  have hP : 0 ≤ Real.sqrt (Rqc.vnGradSq N) * Real.sqrt (affSq N (N' - N)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [vnEntropy_dim_zero hd, vnEntropy_dim_zero hd, sub_zero]; positivity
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
  rw [Real.sqrt_mul (vnGradSq_nonneg N)] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ ht' hc]
  nlinarith [mul_le_mul_of_nonneg_left htr hP]

theorem congr_sub (K N N' : Mat) (c : ℝ) :
    K * N' * Kᴴ - c • (K * N * Kᴴ) = K * (N' - c • N) * Kᴴ := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem congr_sub' (K N N' : Mat) : K * N' * Kᴴ - K * N * Kᴴ = K * (N' - N) * Kᴴ := by
  simp only [Matrix.mul_sub, Matrix.sub_mul]

theorem KG.P1step {F H : Mat → ℝ} (hKG : KG F H) (hF : WinReg F) (hH : WinReg H) {B : Mat}
    (hB : IsUnit B.det) : KG (Variance.P1 B F) (Variance.P1 B H) := by
  intro N N' hN hN' c hc hpsd
  unfold Variance.P1
  rw [← integral_sub (integrable_comp_step hF hB hN') (integrable_comp_step hF hB hN),
    ← integral_mul_const, ← integral_div]
  refine integral_mono ((integrable_comp_step hF hB hN').sub (integrable_comp_step hF hB hN))
    (((integrable_comp_step hH hB hN).mul_const _).div_const _) fun u => ?_
  have hps : (HaarStep.step B u N' - c • HaarStep.step B u N).PosSemidef := by
    rw [step_eq_K, step_eq_K, congr_sub]
    exact hpsd.mul_mul_conjTranspose_same _
  have h := hKG _ _ (step_posDef hB hN u) (step_posDef hB hN' u) c hc hps
  have ha : affSq (HaarStep.step B u N) (HaarStep.step B u N' - HaarStep.step B u N)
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

/-! ## `Γ_F` and the upper-gradient clause -/

/-- `Γ_F (N) = E √G(N_s)`: the Markov operator `P^s` applied to `√Gm` -/
def GammaF (B : Mat) (s : ℕ) : Mat → ℝ := Pk B (fun X => Real.sqrt (Rqc.vnGradSq X)) s

theorem GammaF_spectral (B : Mat) (s : ℕ) : IsSpectral (GammaF B s) := by
  refine IsSpectral.Pk (fun Q hQ X => ?_) B s
  simp only [isSpectral_vnGradSq Q hQ X]

theorem GammaF_nonneg (B : Mat) (s : ℕ) (X : Mat) : 0 ≤ GammaF B s X :=
  Pk_nonneg (fun _ => Real.sqrt_nonneg _) B s X

theorem WinReg_GammaF {B : Mat} (hB : IsUnit B.det) (s : ℕ) : WinReg (GammaF B s) :=
  WinReg_sqrtGm.Pkstep hB s

theorem KG_Pk_Sm {B : Mat} (hB : IsUnit B.det) (s : ℕ) : KG (Pk B Rqc.vnEntropy s) (GammaF B s) :=
  KG_Sm.Pkstep WinReg_Sm WinReg_sqrtGm hB s

theorem hs_zero : hs (0 : Mat) = 0 := by simp [hs, Rqc.frobSq]

section main

variable {B C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

variable (hε0 : 0 ≤ ε) (hε3 : 3 * ε < 1) (hC : Cᴴ = C) (hBB : B * Bᴴ = 1 + C)
    (hup : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) - C).PosSemidef)
    (hlo : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef)
include hε0 hε3 hC hBB hup hlo

/-- **Two-sided one-step bound**: with `N_w = step B w Y`, `Γ_F = GammaF B s`,
`|F N_v − F N_u| ≤ max(Γ_F N_u, Γ_F N_v) · (2ε/(1−ε)) hs(u−v) / (1 − η)`. -/
theorem two_sided {Y : Mat} (hY : Y.PosDef) (s : ℕ) (u v : Rqc.UG d) :
    |Pk B Rqc.vnEntropy s (HaarStep.step B v Y) - Pk B Rqc.vnEntropy s (HaarStep.step B u Y)| ≤
      max (GammaF B s (HaarStep.step B u Y)) (GammaF B s (HaarStep.step B v Y)) *
        (2 * ε / (1 - ε) * hs ((u : Mat) - (v : Mat))) /
        (1 - min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε)) := by
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hB := isUnit_det_of_BB hε1 hBB hlo
  have hFs : IsSpectral (Pk B Rqc.vnEntropy s) := IsSpectral.Pk isSpectral_vnEntropy B s
  have hHs := GammaF_spectral B s
  have hKG := KG_Pk_Sm hB s
  obtain ⟨G, rfl, hG⟩ := exists_factor_of_posDef hY
  rw [step_swap hFs, step_swap hFs, step_swap hHs, step_swap hHs, hBB]
  set m := min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) with hm
  set η := m / (1 - ε) with hη
  have hηm : η ≤ 2 * ε / (1 - ε) := div_le_div_of_nonneg_right (min_le_right _ _) h1ε.le
  have hη1 : 0 < 1 - η := by
    have : η < 1 := lt_of_le_of_lt hηm (by rw [div_lt_one h1ε]; linarith)
    linarith
  -- positive definiteness
  have hMpd : ∀ w : Rqc.UG d,
      (Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G).PosDef := by
    intro w
    have e : Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G =
        (Bᴴ * (w : Mat)ᴴ * G)ᴴ * (Bᴴ * (w : Mat)ᴴ * G) := by
      rw [← hBB]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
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
  have haff : ∀ w w' : Rqc.UG d,
      Real.sqrt (affSq (Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G)
        (Gᴴ * ((w' : Mat) * (1 + C) * (w' : Mat)ᴴ) * G - Gᴴ * ((w : Mat) * (1 + C) * (w : Mat)ᴴ) * G))
        ≤ 2 * ε * hs ((w : Mat) - (w' : Mat)) / (1 - ε) := by
    intro w w'
    have hw1 : (w : Mat)ᴴ * (w : Mat) = 1 := conjTranspose_mul_self_of_mem_unitaryGroup w.2
    have hwdet : IsUnit ((w : Mat)ᴴ).det :=
      isUnit_det_of_right_inverse (conjTranspose_mul_self_of_mem_unitaryGroup w.2)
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
    have hb := affSq_step_uv hε1 hC hup hlo w.2 w'.2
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
    ∀ u : Rqc.UG d, ∀ δ > 0, ∀ᶠ v in nhds u,
      |Pk B Rqc.vnEntropy s (HaarStep.step B v Y) - Pk B Rqc.vnEntropy s (HaarStep.step B u Y)| ≤
        (2 * ε / (1 - ε) * GammaF B s (HaarStep.step B u Y) + δ) *
          hs ((v : Mat) - (u : Mat)) := by
  intro u δ hδ
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hB := isUnit_det_of_BB hε1 hBB hlo
  set H := GammaF B s
  have hHc : Continuous fun v : Rqc.UG d => H (HaarStep.step B v Y) :=
    (WinReg_GammaF hB s).continuous_comp_posDef hB hY
  have hsc : Continuous fun v : Rqc.UG d => hs ((u : Mat) - (v : Mat)) :=
    continuous_hs.comp (continuous_const.sub Rqc.continuous_coe)
  set φ : Rqc.UG d → ℝ := fun v => max (H (HaarStep.step B u Y)) (H (HaarStep.step B v Y))
      * (2 * ε / (1 - ε)) / (1 - min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε)) with hφ
  have hden : ∀ v : Rqc.UG d,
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
  have hφu : φ u = 2 * ε / (1 - ε) * H (HaarStep.step B u Y) := by
    simp only [hφ, sub_self, hs_zero, mul_zero, max_self]
    rw [min_eq_left (by linarith), zero_div, sub_zero, div_one, mul_comm]
  have hev : ∀ᶠ v in nhds u, φ v < 2 * ε / (1 - ε) * H (HaarStep.step B u Y) + δ :=
    hφc.continuousAt.eventually (Iio_mem_nhds (by rw [hφu]; linarith))
  filter_upwards [hev] with v hv
  have h := two_sided hε0 hε3 hC hBB hup hlo hY s u v
  have e : max (H (HaarStep.step B u Y)) (H (HaarStep.step B v Y)) *
        (2 * ε / (1 - ε) * hs ((u : Mat) - (v : Mat))) /
        (1 - min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) / (1 - ε))
      = φ v * hs ((u : Mat) - (v : Mat)) := by
    simp only [hφ]; ring
  rw [e, hs_sub_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hv.le (hs_nonneg _))

end main

/-- continuity of `Γ_g u = (2ε/(1−ε)) · Γ_F (step B u Y)` -/
theorem continuous_Gamma_g {B : Mat} (hB : IsUnit B.det) {Y : Mat} (hY : Y.PosDef) (s : ℕ)
    (κ : ℝ) : Continuous fun u : Rqc.UG d => κ * GammaF B s (HaarStep.step B u Y) :=
  continuous_const.mul ((WinReg_GammaF hB s).continuous_comp_posDef hB hY)

/-- continuity of `g u = P^s S (step B u Y)` -/
theorem continuous_g {B : Mat} (hB : IsUnit B.det) {Y : Mat} (hY : Y.PosDef) (s : ℕ) :
    Continuous fun u : Rqc.UG d => Pk B Rqc.vnEntropy s (HaarStep.step B u Y) :=
  (WinReg_Sm.Pkstep hB s).continuous_comp_posDef hB hY

end Variance
