import ExactEntropy.Variance.OneStep1
import ExactEntropy.Variance.UpperGrad
import RqcLean.Haar.Poincare.Statement
import ExactEntropy.Variance.Telescope
import ExactEntropy.Walk.Moments
import RqcLean.Matrix.SpecSum
import RqcLean.Probability.Integrable
import ExactEntropy.HaarStep
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Klein
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.UnitaryInvariant

/-!
# Tier 1 variance bound: `Var S_t ≤ 138 t ε² log² d / d`

Setting: `A = Bᴴ B` with eigenvalues in `[1 − ε, 1 + ε]`, `0 ≤ ε ≤ 1/33`, `2 ≤ d`, `PoincareU d`.

* The entropy `Sm` is not continuous on all matrices (it jumps off the Hermitian matrices and at
  `0`), so the telescope of `Telescope.lean` is applied to observables that are only
  *window-regular* (`WinReg`, `UpperGrad.lean`): continuous and bounded on every Rayleigh window
  `specIn a b`, `a > 0`.  The walk stays surely in such a window (`Walk.X_mem_specIn`) and `WinReg` is
  preserved by `P1` (`WinReg.P1step`).  `WinCont f` is the continuity half of `WinReg f`.
* `Modulus F M` is the Loewner modulus `X ≻ 0, aX ⪯ Y ⪯ bX ⇒ |F X − F Y| ≤ (b/a − a/b)·M`;
  `modulus_P1` (congruence preserves the sandwich, then integrate), `Pk_Sm_props` (the iterates
  `Pk Sm k` are spectral and have the modulus `M = log d`).
* `var_S_tier1`: telescope, then each conditional variance is the Haar variance of
  `g u = Pk Sm s (step B u Y)` (Lipschitz by `g_lipschitz` with `M = log d`, phase invariant by
  `g_phase`), bounded by `PoincareU_lip`; numerics `(2/d) L² ≤ 138 ε² log² d / d`.
* Reconciliation of `Bᴴ B` (walk, `ε`) vs `B Bᴴ` (`g_lipschitz`): the two have the same
  characteristic polynomial, hence the same eigenvalues (`eig_mul_conj_eq`).
-/

open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Eigenvalue bounds ⇒ Loewner / Rayleigh bounds -/

theorem psd_sub_of_eig_ge {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ i, c ≤ hH.eigenvalues i) : (H - c • (1 : Mat)).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  have e : H - c • (1 : Mat) =
      V * diagonal (fun i => (((hH.eigenvalues i - c : ℝ)) : ℂ)) * Vᴴ := by
    have hd : diagonal (fun i => (((hH.eigenvalues i - c : ℝ)) : ℂ)) =
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) - (c : ℂ) • (1 : Mat) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, h1]
    conv_lhs => rw [spec_eq hH]
    simp [Complex.coe_smul, V]
  rw [e]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ V
  rw [posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

theorem psd_sub_of_eig_le {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ i, hH.eigenvalues i ≤ c) : (c • (1 : Mat) - H).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  have e : c • (1 : Mat) - H =
      V * diagonal (fun i => (((c - hH.eigenvalues i : ℝ)) : ℂ)) * Vᴴ := by
    have hd : diagonal (fun i => (((c - hH.eigenvalues i : ℝ)) : ℂ)) =
        (c : ℂ) • (1 : Mat) - diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, h1]
    conv_lhs => rw [spec_eq hH]
    simp [Complex.coe_smul, V]
  rw [e]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ V
  rw [posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

/-- `B Bᴴ` and `Bᴴ B` have the same eigenvalues -/
theorem eig_mul_conj_eq (B : Mat) :
    (isHermitian_mul_conjTranspose_self B).eigenvalues =
      (isHermitian_conjTranspose_mul_self B).eigenvalues :=
  ((isHermitian_mul_conjTranspose_self B).eigenvalues_eq_eigenvalues_iff
    (isHermitian_conjTranspose_mul_self B)).mpr (charpoly_mul_comm _ _)

/-- **Set-up of the per-step bounds.**  If the eigenvalues of `Bᴴ B` lie within `ε < 1` of `1`, then `B`
is invertible and `C = B Bᴴ − 1` is Hermitian with `−ε ⪯ C ⪯ ε`. -/
theorem walk_setup {B : Mat} {ε : ℝ} (hε1 : ε < 1)
    (heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε) :
    IsUnit B.det ∧ (B * Bᴴ - 1)ᴴ = B * Bᴴ - 1 ∧
      (ε • (1 : Mat) - (B * Bᴴ - 1)).PosSemidef ∧ (ε • (1 : Mat) + (B * Bᴴ - 1)).PosSemidef := by
  have heig' : ∀ i, 1 - ε ≤ (isHermitian_conjTranspose_mul_self B).eigenvalues i ∧
      (isHermitian_conjTranspose_mul_self B).eigenvalues i ≤ 1 + ε := fun i => by
    have := abs_le.mp (heig i); constructor <;> linarith
  have hlo : 0 < 1 - ε := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hApd : (Bᴴ * B).PosDef := by
      have e : Bᴴ * B = (1 - ε) • (1 : Mat) + (Bᴴ * B - (1 - ε) • (1 : Mat)) := by abel
      rw [e]
      exact (PosDef.one.smul hlo).add_posSemidef
        (psd_sub_of_eig_ge (isHermitian_conjTranspose_mul_self B) fun i => (heig' i).1)
    have hdet := hApd.det_pos
    rw [det_mul, det_conjTranspose] at hdet
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact lt_irrefl _ hdet
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  · have hH' := isHermitian_mul_conjTranspose_self B
    have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
      rw [eig_mul_conj_eq B]; exact heig' i
    have e : ε • (1 : Mat) - (B * Bᴴ - 1) = (1 + ε) • (1 : Mat) - B * Bᴴ := by
      rw [add_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_le hH' fun i => (heigBB i).2
  · have hH' := isHermitian_mul_conjTranspose_self B
    have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
      rw [eig_mul_conj_eq B]; exact heig' i
    have e : ε • (1 : Mat) + (B * Bᴴ - 1) = B * Bᴴ - (1 - ε) • (1 : Mat) := by
      rw [sub_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_ge hH' fun i => (heigBB i).1

/-! ## One step on windows and on the Loewner order -/

theorem step_conj (B : Mat) (u : UG d) (Z : Mat) :
    HaarTwirl.step B u Z = ((u : Mat) * B)ᴴ * Z * ((u : Mat) * B) := by
  rw [step_eq]
  simp only [conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem step_psd {B Z : Mat} (hZ : Z.PosSemidef) (u : UG d) : (HaarTwirl.step B u Z).PosSemidef := by
  rw [step_conj]; exact hZ.conjTranspose_mul_mul_same _

theorem step_sub_smul (B Y X : Mat) (u : UG d) (a : ℝ) :
    HaarTwirl.step B u (Y - a • X) = HaarTwirl.step B u Y - a • HaarTwirl.step B u X := by
  simp only [step_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem step_smul_sub (B Y X : Mat) (u : UG d) (b : ℝ) :
    HaarTwirl.step B u (b • X - Y) = b • HaarTwirl.step B u X - HaarTwirl.step B u Y := by
  simp only [step_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ## Window continuity of the entropy -/

/-- the entropy `Sm` is window-continuous (for `d > 0`) -/
theorem winCont_Sm (_hd : 0 < d) : WinCont (Rqc.vnEntropy (d := d)) := WinReg_Sm.winCont

/-! ## The Loewner modulus is preserved by `P1` -/

/-- Loewner modulus `X ≻ 0, 0 < a ≤ b, aX ⪯ Y ⪯ bX ⇒ |F X − F Y| ≤ (b/a − a/b)·M` -/
def Modulus (F : Mat → ℝ) (M : ℝ) : Prop :=
  ∀ X Y : Mat, ∀ a b : ℝ, X.PosDef → 0 < a → a ≤ b →
    (Y - a • X).PosSemidef → (b • X - Y).PosSemidef → |F X - F Y| ≤ (b / a - a / b) * M

theorem modulus_P1 {F : Mat → ℝ} {M : ℝ} (hmod : Modulus F M) (hFc : WinReg F) {B : Mat}
    (hB : IsUnit B.det) : Modulus (P1 B F) M := by
  intro X Y a b hX ha hab h1 h2
  have hY : Y.PosDef := by
    have e : Y = a • X + (Y - a • X) := by abel
    rw [e]; exact (hX.smul ha).add_posSemidef h1
  set K := (b / a - a / b) * M
  have hpt : ∀ u : UG d, |F (HaarTwirl.step B u X) - F (HaarTwirl.step B u Y)| ≤ K := by
    intro u
    refine hmod _ _ a b (step_posDef hB hX u) ha hab ?_ ?_
    · rw [← step_sub_smul]; exact step_psd h1 u
    · rw [← step_smul_sub]; exact step_psd h2 u
  have iX : Integrable (fun u : UG d => F (HaarTwirl.step B u X)) haarU :=
    Rqc.integrable_of_continuous _ (hFc.continuous_comp_posDef hB hX)
  have iY : Integrable (fun u : UG d => F (HaarTwirl.step B u Y)) haarU :=
    Rqc.integrable_of_continuous _ (hFc.continuous_comp_posDef hB hY)
  unfold P1
  rw [abs_le]
  constructor
  · have h : ∫ u, F (HaarTwirl.step B u Y) ∂haarU ≤ ∫ u, (F (HaarTwirl.step B u X) + K) ∂haarU :=
      integral_mono iY (iX.add (integrable_const K)) fun u => by
        have := (abs_le.mp (hpt u)).1; linarith
    rw [integral_add iX (integrable_const K), integral_const] at h
    simp only [probReal_univ, one_smul] at h
    linarith
  · have h : ∫ u, F (HaarTwirl.step B u X) ∂haarU ≤ ∫ u, (F (HaarTwirl.step B u Y) + K) ∂haarU :=
      integral_mono iX (iY.add (integrable_const K)) fun u => by
        have := (abs_le.mp (hpt u)).2; linarith
    rw [integral_add iY (integrable_const K), integral_const] at h
    simp only [probReal_univ, one_smul] at h
    linarith

/-- `Pk B Sm k` is spectral and has the Loewner modulus with `M = log d`. -/
theorem Pk_Sm_props (hd : 0 < d) {B : Mat} (hB : IsUnit B.det) (k : ℕ) :
    IsSpectral (Pk B Rqc.vnEntropy k) ∧ Modulus (Pk B Rqc.vnEntropy k) (Real.log d) := by
  induction k with
  | zero =>
    refine ⟨Sm_spectral, ?_⟩
    intro X Y a b hX ha hab h1 h2
    have hY : Y.PosDef := by
      have e : Y = a • X + (Y - a • X) := by abel
      rw [e]; exact (hX.smul ha).add_posSemidef h1
    exact S_loewner_log hd hX hY ha hab h1 h2
  | succ k ih =>
    obtain ⟨hs, hm⟩ := ih
    rw [Pk_succ']
    exact ⟨isSpectral_P1_step _ B, modulus_P1 hm (WinReg_Sm.Pkstep hB k) hB⟩

/-! ## The numerical constant -/

theorem tier1_numeric {ε M : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (_hM : 0 ≤ M) :
    2 * (8 * ε * M / ((1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2))) ^ 2 ≤ 138 * ε ^ 2 * M ^ 2 := by
  have h1ε : 32 / 33 ≤ 1 - ε := by linarith
  have h1εp : 0 < 1 - ε := by linarith
  have hη0 : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) h1εp.le
  have hη : 2 * ε / (1 - ε) ≤ 1 / 16 := by
    rw [div_le_iff₀ h1εp]; linarith
  have hη2 : 255 / 256 ≤ 1 - (2 * ε / (1 - ε)) ^ 2 := by nlinarith
  set D := (1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2)
  have hD : 255 / 264 ≤ D := by
    calc (255 / 264 : ℝ) = 32 / 33 * (255 / 256) := by norm_num
      _ ≤ D := mul_le_mul h1ε hη2 (by norm_num) h1εp.le
  have hDp : 0 < D := lt_of_lt_of_le (by norm_num) hD
  rw [div_pow, mul_div_assoc']
  rw [div_le_iff₀ (by positivity)]
  have hD2 : (255 / 264 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
  have hx : 0 ≤ ε ^ 2 * M ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hD2 hx]

/-! ## The Tier 1 variance bound -/

/-- **Tier 1** (library form): if the eigenvalues of `Bᴴ B` lie in `[1 − ε, 1 + ε]` with
`0 ≤ ε ≤ 1/33`, `2 ≤ d` and `PoincareU d`, then `Var S_t ≤ 138 t ε² log² d / d`. -/
theorem var_S_tier1 (hd : 2 ≤ d) (hP : PoincareU d) (B : Mat) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33)
    (heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤ 138 * t * ε ^ 2 * Real.log d ^ 2 / d := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hε3 : 3 * ε < 1 := by linarith
  obtain ⟨hB, hC, hup, hlw⟩ := walk_setup (by linarith) heig
  -- `B Bᴴ = 1 + C`, `−ε ⪯ C ⪯ ε`
  set C : Mat := B * Bᴴ - 1 with hCdef
  have hBB : B * Bᴴ = 1 + C := by rw [hCdef]; abel
  -- the per-step bound
  set L := 8 * ε * Real.log d / ((1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2)) with hL
  have hcv : ∀ (s : ℕ) (Y : Mat), Y.PosDef →
      0 ≤ cvar B (Pk B Rqc.vnEntropy s) Y ∧ cvar B (Pk B Rqc.vnEntropy s) Y ≤ 2 / (d : ℝ) * L ^ 2 := by
    intro s Y hY
    obtain ⟨hs, hm⟩ := Pk_Sm_props hd0 hB s
    set g : UG d → ℝ := fun u => Pk B Rqc.vnEntropy s (HaarTwirl.step B u Y)
    have hg : Continuous g := (WinReg_Sm.Pkstep hB s).continuous_comp_posDef hB hY
    have he : cvar B (Pk B Rqc.vnEntropy s) Y = ∫ u, (g u - ∫ w, g w ∂haarU) ^ 2 ∂haarU := by
      unfold cvar P1
      rw [Rqc.sq_integral_sub _ (Rqc.integrable_of_continuous _ hg)
        (Rqc.integrable_of_continuous _ (hg.pow 2))]
    rw [he]
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    refine PoincareU_lip hP g L hg (fun u v z hv => ?_) (fun u v => ?_)
    · have hz : star z * z = 1 := star_mul_self_of_smul hd0 hv
      exact g_phase _ B Y hz u v hv
    · exact g_lipschitz hs hlog hm hε0 hε3 hC hBB hup hlw hY u v
  -- assemble
  rw [var_telescope ((winCont_Sm hd0).comp_X B hB) t]
  calc ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V) ∂Walk.P j
      ≤ ∑ _j ∈ Finset.range t, 2 / (d : ℝ) * L ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := integral_mono_of_nonneg (μ := Walk.P j)
          (f := fun V => cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V))
          (Filter.Eventually.of_forall fun V => (hcv _ _ (Walk.X_posDef B hB j V)).1)
          (integrable_const (2 / (d : ℝ) * L ^ 2))
          (Filter.Eventually.of_forall fun V => (hcv _ _ (Walk.X_posDef B hB j V)).2)
        rw [integral_const] at h
        simpa only [probReal_univ, one_smul] using h
    _ = t * (2 * L ^ 2) / d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ t * (138 * ε ^ 2 * Real.log d ^ 2) / d := by
        refine div_le_div_of_nonneg_right ?_ hdR.le
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
        exact tier1_numeric hε0 hε hlog
    _ = 138 * t * ε ^ 2 * Real.log d ^ 2 / d := by ring

end Variance

#print axioms Variance.modulus_P1
#print axioms Variance.var_S_tier1
