import ExactEntropy.Variance.UpperGrad
import RqcLean.Probability.Integrable
import ExactEntropy.HaarStep
import RqcLean.Matrix.Klein
import RqcLean.Haar.Poincare.Statement

/-!
# Proposition A for `f = S`: `Var S_t ≤ 8tε²/((1−ε)²d) · E G(X_t)`

`variance_note` Prop. A (lem:cong, lem:step, Jensen), from `PoincareU d`:
* telescoping (`var_telescope_W`, a version of `Telescope.var_telescope` for observables that are
  only continuous and bounded on spectral windows (`WinReg`), which is the case of `Sm`, `Gm`);
* on the `j`-th term, `cvar (P^s S)(Y) = Var_u g ≤ (2/d) ∫ Γ_g²` (`PoincareU` with
  `g u = P^s S (step B u Y)`, `Γ_g = (2ε/(1−ε)) Γ_F(step B u Y)`, `UpperGrad.g_upperGrad`);
* Jensen `Γ_F² ≤ P^s G` (`Pk_sq_le`), so `∫ Γ_g² ≤ (2ε/(1−ε))² P^{s+1} G (Y)`;
* the tower property collapses `E P^{t−j} G (X_j) = E G(X_t)`.
-/

open Rqc
open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Window-regular observables along the walk -/

theorem WinReg.continuous_X {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun V => f (Walk.X B t V) :=
  (hf _ _ (Walk.winLo_pos B t)).1.comp_continuous (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)

theorem WinReg.sq {f : Mat → ℝ} (hf : WinReg f) : WinReg (fun X => f X ^ 2) := by
  intro a b ha
  obtain ⟨hc, M, hM⟩ := hf a b ha
  refine ⟨hc.pow 2, M ^ 2, fun X hX => ?_⟩
  show |f X ^ 2| ≤ M ^ 2
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM X hX) 2

theorem WinReg.const_mul {f : Mat → ℝ} (hf : WinReg f) (c : ℝ) : WinReg (fun X => c * f X) := by
  intro a b ha
  obtain ⟨hc, M, hM⟩ := hf a b ha
  refine ⟨continuousOn_const.mul hc, |c| * M, fun X hX => ?_⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM X hX) (abs_nonneg c)

theorem WinReg.sub {f g : Mat → ℝ} (hf : WinReg f) (hg : WinReg g) :
    WinReg (fun X => f X - g X) := by
  intro a b ha
  obtain ⟨hc, M, hM⟩ := hf a b ha
  obtain ⟨hc', M', hM'⟩ := hg a b ha
  refine ⟨hc.sub hc', M + M', fun X hX => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hM X hX) (hM' X hX))

theorem WinReg_Gm : WinReg (Rqc.vnGradSq (d := d)) := by
  have h := (WinReg_sqrtGm (d := d)).sq
  have e : (fun X : Mat => Real.sqrt (Rqc.vnGradSq X) ^ 2) = Rqc.vnGradSq := funext fun X => Real.sq_sqrt (Gm_nonneg X)
  rwa [e] at h

theorem integral_X_succ_W {g : Mat → ℝ} (hg : WinReg g) {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    ∫ V, g (Walk.X B (t + 1) V) ∂Walk.P (t + 1)
      = ∫ V, ∫ u, g (HaarTwirl.step B u (Walk.X B t V)) ∂Rqc.haarU ∂Walk.P t := by
  rw [Rate.integral_cons (d := d) t (fun V => g (Walk.X B (t + 1) V)) (hg.continuous_X hB (t + 1))]
  simp_rw [Rate.X_cons]

theorem tower_W {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (s j : ℕ) :
    ∫ V, f (Walk.X B (j + s) V) ∂Walk.P (j + s) = ∫ V, Pk B f s (Walk.X B j V) ∂Walk.P j := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    rw [← add_assoc, integral_X_succ_W hf hB, Pk_succ, ← ih (hf.P1step hB)]
    rfl

theorem var_succ_W {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    pvar (t + 1) (f ∘ Walk.X B (t + 1))
      = ∫ V, cvar B f (Walk.X B t V) ∂Walk.P t + pvar t (P1 B f ∘ Walk.X B t) := by
  have hP := hf.P1step hB
  unfold pvar
  simp only [Function.comp]
  rw [integral_X_succ_W hf.sq hB, integral_X_succ_W hf hB]
  have hin : Integrable (fun V => ∫ u, f (HaarTwirl.step B u (Walk.X B t V)) ^ 2 ∂Rqc.haarU)
      (Walk.P t) := Rqc.integrable_of_continuous _ ((hf.sq.P1step hB).continuous_X hB t)
  have hP2 : Integrable (fun V => P1 B f (Walk.X B t V) ^ 2) (Walk.P t) :=
    Rqc.integrable_of_continuous _ (hP.sq.continuous_X hB t)
  have hc : ∫ V, cvar B f (Walk.X B t V) ∂Walk.P t
      = ∫ V, ∫ u, f (HaarTwirl.step B u (Walk.X B t V)) ^ 2 ∂Rqc.haarU ∂Walk.P t
        - ∫ V, P1 B f (Walk.X B t V) ^ 2 ∂Walk.P t := by
    unfold cvar
    exact integral_sub hin hP2
  rw [hc]
  simp only [P1]
  ring

theorem var_telescope_W {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    pvar t (f ∘ Walk.X B t)
      = ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B f (t - 1 - j)) (Walk.X B j V) ∂Walk.P j := by
  induction t generalizing f with
  | zero => simp [pvar_zero]
  | succ t ih =>
    rw [var_succ_W hf hB, ih (hf.P1step hB), Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < t := Finset.mem_range.mp hj
      have : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
      rw [this, Pk_succ]
    · have : t + 1 - 1 - t = 0 := by omega
      rw [this, Pk_zero]

/-! ## Jensen along `P^k` -/

theorem Pk_succ' (B : Mat) (f : Mat → ℝ) (k : ℕ) : Pk B f (k + 1) = P1 B (Pk B f k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Pk_succ, ih (P1 B f)]; rfl

theorem P1_mono {f g : Mat → ℝ} (hf : WinReg f) (hg : WinReg g) {B : Mat} (hB : IsUnit B.det)
    (h : ∀ X : Mat, X.PosDef → f X ≤ g X) {X : Mat} (hX : X.PosDef) : P1 B f X ≤ P1 B g X :=
  integral_mono (integrable_comp_step hf hB hX) (integrable_comp_step hg hB hX)
    fun u => h _ (step_posDef hB hX u)

theorem Pk_mono {f g : Mat → ℝ} (hf : WinReg f) (hg : WinReg g) {B : Mat} (hB : IsUnit B.det)
    (h : ∀ X : Mat, X.PosDef → f X ≤ g X) (k : ℕ) {X : Mat} (hX : X.PosDef) :
    Pk B f k X ≤ Pk B g k X := by
  induction k generalizing f g with
  | zero => exact h X hX
  | succ k ih =>
    exact ih (hf.P1step hB) (hg.P1step hB) (fun Y hY => P1_mono hf hg hB h hY)

theorem P1_sq_le {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) {X : Mat}
    (hX : X.PosDef) : P1 B f X ^ 2 ≤ P1 B (fun Y => f Y ^ 2) X := by
  have h := Rqc.sq_integral_sub (Rqc.haarU (d := d)) (integrable_comp_step hf hB hX)
    (integrable_comp_step hf.sq hB hX)
  have h0 : 0 ≤ ∫ u, (f (HaarTwirl.step B u X) - ∫ w, f (HaarTwirl.step B w X) ∂Rqc.haarU) ^ 2
      ∂Rqc.haarU := integral_nonneg fun _ => sq_nonneg _
  unfold P1
  linarith

theorem Pk_sq_le {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (k : ℕ) {X : Mat}
    (hX : X.PosDef) : Pk B f k X ^ 2 ≤ Pk B (fun Y => f Y ^ 2) k X := by
  induction k generalizing f X with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Pk_succ, Pk_succ]
    exact (ih (hf.P1step hB) hX).trans
      (Pk_mono (hf.P1step hB).sq (hf.sq.P1step hB) hB (fun Y hY => P1_sq_le hf hB hY) k hX)

theorem GammaF_sq_le {B : Mat} (hB : IsUnit B.det) (s : ℕ) {X : Mat} (hX : X.PosDef) :
    GammaF B s X ^ 2 ≤ Pk B Rqc.vnGradSq s X := by
  have h := Pk_sq_le WinReg_sqrtGm hB s hX
  have e : (fun X : Mat => Real.sqrt (Rqc.vnGradSq X) ^ 2) = Rqc.vnGradSq := funext fun X => Real.sq_sqrt (Gm_nonneg X)
  rwa [e] at h

/-! ## Phase invariance from unitarity -/

theorem star_mul_self_of_smul {u v : Rqc.UG d} {z : ℂ} (hd : 0 < d)
    (h : (v : Mat) = z • (u : Mat)) : star z * z = 1 := by
  have hv : star (v : Mat) * (v : Mat) = 1 := mem_unitaryGroup_iff'.mp v.2
  have hu : star (u : Mat) * (u : Mat) = 1 := mem_unitaryGroup_iff'.mp u.2
  rw [h, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu] at hv
  have := congrFun (congrFun hv ⟨0, hd⟩) ⟨0, hd⟩
  simpa using this

/-! ## One term of the telescope -/

section main

variable {B C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
variable (hε0 : 0 ≤ ε) (hε3 : 3 * ε < 1) (hC : Cᴴ = C) (hBB : B * Bᴴ = 1 + C)
    (hup : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) - C).PosSemidef)
    (hlo : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef)
include hε0 hε3 hC hBB hup hlo

/-- `cvar (P^s S)(Y) ≤ (2/d)(2ε/(1−ε))² P^{s+1} G (Y)` -/
theorem cvar_le (hd : 0 < d) (hP : PoincareU d) {Y : Mat} (hY : Y.PosDef) (s : ℕ) :
    cvar B (Pk B Rqc.vnEntropy s) Y ≤ 2 / (d : ℝ) * (2 * ε / (1 - ε)) ^ 2 * Pk B Rqc.vnGradSq (s + 1) Y := by
  have hε1 : ε < 1 := by linarith
  have hB := isUnit_det_of_BB hε1 hBB hlo
  set κ := 2 * ε / (1 - ε)
  have hg := continuous_g hB hY s
  have hΓ := continuous_Gamma_g hB hY s κ
  have hph : ∀ (u v : Rqc.UG d) (z : ℂ), (v : Mat) = z • (u : Mat) →
      Pk B Rqc.vnEntropy s (HaarTwirl.step B v Y) = Pk B Rqc.vnEntropy s (HaarTwirl.step B u Y) :=
    fun u v z h => g_phase _ B Y (star_mul_self_of_smul hd h) u v h
  have hPo := hP _ _ hg hΓ hph (g_upperGrad hε0 hε3 hC hBB hup hlo hY s)
  have hcv : cvar B (Pk B Rqc.vnEntropy s) Y = ∫ u, (Pk B Rqc.vnEntropy s (HaarTwirl.step B u Y)
      - ∫ w, Pk B Rqc.vnEntropy s (HaarTwirl.step B w Y) ∂Rqc.haarU) ^ 2 ∂Rqc.haarU := by
    unfold cvar P1
    rw [Rqc.sq_integral_sub _ (Rqc.integrable_of_continuous _ hg)
      (Rqc.integrable_of_continuous _ (hg.pow 2))]
  rw [hcv]
  refine hPo.trans ?_
  have hGm := (WinReg_Gm (d := d)).Pkstep hB s
  have hint : ∫ u, (κ * GammaF B s (HaarTwirl.step B u Y)) ^ 2 ∂Rqc.haarU
      ≤ κ ^ 2 * Pk B Rqc.vnGradSq (s + 1) Y := by
    rw [Pk_succ', P1, ← integral_const_mul]
    refine integral_mono (Rqc.integrable_of_continuous _ (hΓ.pow 2))
      ((integrable_comp_step hGm hB hY).const_mul _) fun u => ?_
    simp only
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (GammaF_sq_le hB s (step_posDef hB hY u)) (sq_nonneg _)
  have h2d : 0 ≤ 2 / (d : ℝ) := by positivity
  calc 2 / (d : ℝ) * ∫ u, (κ * GammaF B s (HaarTwirl.step B u Y)) ^ 2 ∂Rqc.haarU
      ≤ 2 / (d : ℝ) * (κ ^ 2 * Pk B Rqc.vnGradSq (s + 1) Y) := mul_le_mul_of_nonneg_left hint h2d
    _ = _ := by ring

/-- **Proposition A** for `f = S`:
`Var S(X_t) ≤ 8tε²/((1−ε)² d) · E G(X_t)`. -/
theorem propA_S (hd : 0 < d) (hP : PoincareU d) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤
      8 * t * ε ^ 2 / ((1 - ε) ^ 2 * d) * ∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t := by
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hB := isUnit_det_of_BB hε1 hBB hlo
  rw [var_telescope_W WinReg_Sm hB t]
  set c := 2 / (d : ℝ) * (2 * ε / (1 - ε)) ^ 2
  have hterm : ∀ j ∈ Finset.range t,
      ∫ V, cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V) ∂Walk.P j
        ≤ c * ∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t := by
    intro j hj
    have hj' : j < t := Finset.mem_range.mp hj
    have hcont1 : Continuous fun V => cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V) := by
      have hw : WinReg (cvar B (Pk B Rqc.vnEntropy (t - 1 - j))) :=
        ((WinReg_Sm.Pkstep hB _).sq.P1step hB).sub ((WinReg_Sm.Pkstep hB _).P1step hB).sq
      exact hw.continuous_X hB j
    have hcont2 : Continuous fun V => c * Pk B Rqc.vnGradSq (t - 1 - j + 1) (Walk.X B j V) :=
      ((WinReg_Gm.Pkstep hB _).const_mul c).continuous_X hB j
    calc ∫ V, cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V) ∂Walk.P j
        ≤ ∫ V, c * Pk B Rqc.vnGradSq (t - 1 - j + 1) (Walk.X B j V) ∂Walk.P j :=
          integral_mono (Rqc.integrable_of_continuous _ hcont1)
            (Rqc.integrable_of_continuous _ hcont2) fun V =>
            cvar_le hε0 hε3 hC hBB hup hlo hd hP (Walk.X_posDef B hB j V) (t - 1 - j)
      _ = c * ∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t := by
          rw [integral_const_mul, ← tower_W WinReg_Gm hB]
          have : j + (t - 1 - j + 1) = t := by omega
          rw [this]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [c]
  field_simp
  ring

end main

end Variance

#print axioms Variance.propA_S
#print axioms Variance.cvar_le
#print axioms Variance.tower_W
#print axioms Variance.var_telescope_W
