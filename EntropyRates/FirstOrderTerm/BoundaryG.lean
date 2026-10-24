import EntropyRates.FirstOrderTerm.BoundaryGAux
import ExactEntropy.Tools.PowerSumBounds
import ExactEntropy.Tools.EulerMaclaurinKernel
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments

/-!
# Rate note 3, §7: the boundary groups `G_A, G_B, G_C` in `q(τ/d²)K + bε²` form (l. 321–352)

Split off from `FirstOrderTerm/Boundary.lean` (which imports this file); helpers in `FirstOrderTerm/BoundaryGAux.lean`.
`d = k + 3`, `D = d`, `τ = tau3 B t = κt`, `q = |p₃|/p₂`. The chains of rate_note2 Prop. 6.2 (A)–(C)
with `τ/d²` kept symbolic:

* powers (`Coefficient.pow_sub_exp_le`): `|ζ^t − e^{τL}| ≤ e^{τL} δ e^δ`, `δ = t(|e| + (|κL| + |e|)²)
  ≤ (τ/d²)(a_q q + a_κ κ)` with `(a_q, a_κ) = (2, 9), (1, 0.036), (2(d+1)/(d−2), 10.2)` for
  `λ = (3), (2,1), (1³)` (`Coefficient.zeta_deg3_err`), and `δ ≤ 0.0007`;
* weights: `|H_• − c_•| ≤ H_{d+2} ≤ 1.125 + log d` (`q`-parts) and `≤ H_{d+2} − 4/3 ≤ 0.1354 d`
  (`ε²`-parts); `n₍₃₎/d³ ≤ 0.1993`, `n₍₂,₁₎/d³ ≤ 1/3`, `n₍₁³₎/d³ ≤ 1/6`, `n₍₁³₎ · 2(d+1)/(d−2) ≤ d³/3`;
* derivative terms: `tζ^{t−1}Φ − τℓe^{τL} = tζ^{t−1}(Φ − κℓ) + τℓ(ζ^{t−1} − e^{τL})`
  (`Coefficient.PhiA_bound … PsiE_bound`, `Coefficient.brackets_le`).

The resulting constants (`q`-part / `ε²`-part) are `1.582 (1.125 + log d) / 0.0738`, `3.667 / 0.3926`,
`0.5008 / 0.2344`, below the stated `1.652 (1.118 + log d) / 0.1164`, `3.727 / 0.3931`, `0.551 / 0.2346`.
-/

open Real

noncomputable section

namespace FirstOrderTerm

section main

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ) (hB : IsUnit B.det)
  (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ)) (hd : 16 ≤ k + 3)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
  (t : ℕ) (ht : 1 ≤ t) (hτd : Coefficient.tau3 B t ≤ ((k + 3 : ℕ) : ℝ) / 8)
include hB htr hd hε hp2 ht hτd

set_option linter.unusedSectionVars false in
theorem GA_q :
    |Coefficient.GA B t| ≤ ((k + 3 : ℕ) : ℝ) ^ 3
      * (Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2
          * (1.652 * (1.118 + Real.log ((k + 3 : ℕ) : ℝ)))
        + 0.1164 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2) := by
  obtain ⟨⟨Δ3, h30, h3a, -, h3X⟩, ⟨Δ21, h210, h21a, -, h21X⟩, ⟨Δ111, h1110, h111a, -, h111X⟩,
    -, -, -, -, -, -, hE3, hE21, hE111⟩ := bg_zetas B htr hd hε hp2 t hτd
  obtain ⟨hw30, hw3q, hw3e, hw210, hw21q, hw21e, hw1110, hw111q, hw111e⟩ := bg_H k hd
  have hD16 : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  obtain ⟨n30, n3, n3q, n210, n21, n21q, n1110, n111, n111q, -, -⟩ := bg_dims hD16
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B) := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hκε : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 :=
    PowerSums.κ_le_eps hd _
  have hq0 : 0 ≤ Coefficient.qq (Setting.stepC B) := div_nonneg (abs_nonneg _) hp2.le
  have hτd' : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t ≤ ((k + 3 : ℕ) : ℝ) / 8 := hτd
  have hτ0 : 0 ≤ Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t := by positivity
  have hL0 : 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) := Real.log_nonneg (by linarith only [hD16])
  have hD1 : (2 : ℝ) < ((k + 3 : ℕ) : ℝ) := by linarith only [hD16]
  unfold Coefficient.GA
  set D := ((k + 3 : ℕ) : ℝ) with hDdef
  set κ := Rqc.PowerSums.κ (k + 3) (Setting.stepC B)
  set q := Coefficient.qq (Setting.stepC B)
  set ε := Rqc.PowerSums.ε (Setting.stepC B)
  set L := Real.log D
  have g3 := bg_GA_scalar (n := Coefficient.nW3 D) (Hw := EulerMaclaurin.H (k + 3 + 2) - 11 / 6)
    (E := exp (κ * t * Coefficient.Lam3 D)) (Δ := Δ3)
    (X := |OneStep.zeta3 B ^ t - exp (κ * t * Coefficient.Lam3 D)|) (τ := κ * t) (D := D) (q := q) (κ := κ)
    (ε := ε) (cn := 0.1993) (cnq := 0.3986) (cE := 1.4557) (aq := 2) (aκ := 9)
    (fe := 1 / (1 - 0.0007)) (Hq := 1.125 + L) (He := 0.1354)
    hD16 hτ0 hτd' hq0 hκ0.le hκε n30 n3 n3q hw30 hw3q hw3e (exp_pos _).le hE3 h30 h3X h3a
    (by norm_num) (by norm_num) (by norm_num)
  have g21 := bg_GA_scalar (n := Coefficient.nW21 D)
    (Hw := (EulerMaclaurin.H (k + 3 - 1) - 3 / 2) + (EulerMaclaurin.H (k + 3 + 1) - 4 / 3))
    (E := exp (κ * t * Coefficient.Lam21 D)) (Δ := Δ21)
    (X := |OneStep.zeta21 B ^ t - exp (κ * t * Coefficient.Lam21 D)|) (τ := κ * t) (D := D) (q := q) (κ := κ)
    (ε := ε) (cn := 1 / 3) (cnq := 1 / 3) (cE := 1) (aq := 1) (aκ := 0.036)
    (fe := 1 / (1 - 0.0007)) (Hq := 2 * (1.125 + L)) (He := 0.2708)
    hD16 hτ0 hτd' hq0 hκ0.le hκε n210 n21 n21q hw210 hw21q hw21e (exp_pos _).le hE21 h210 h21X h21a
    (by norm_num) (by norm_num) (by norm_num)
  have g111 := bg_GA_scalar (n := Coefficient.nW111 D) (Hw := EulerMaclaurin.H (k + 3 - 2) - 5 / 2)
    (E := exp (κ * t * Coefficient.Lam111 D)) (Δ := Δ111)
    (X := |OneStep.zeta111 B ^ t - exp (κ * t * Coefficient.Lam111 D)|) (τ := κ * t) (D := D) (q := q)
    (κ := κ) (ε := ε) (cn := 1 / 6) (cnq := 1 / 3) (cE := 1) (aq := 2 * (D + 1) / (D - 2))
    (aκ := 10.2) (fe := 1 / (1 - 0.0007)) (Hq := 1.125 + L) (He := 0.1354)
    hD16 hτ0 hτd' hq0 hκ0.le hκε n1110 n111 n111q hw1110 hw111q hw111e (exp_pos _).le hE111 h1110
    h111X h111a (by norm_num) (by positivity) (by norm_num)
  have ab : ∀ n w X : ℝ, 0 ≤ n → 0 ≤ w → |n * w * X| = n * w * |X| := fun n w X hn hw => by
    rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hw]
  refine (abs_add_three _ _ _).trans ?_
  rw [← mul_add (Coefficient.nW21 D)]
  rw [ab _ _ _ n30 hw30, ab _ _ _ n210 hw210, ab _ _ _ n1110 hw1110]
  refine bg_sum3 g3 g21 g111 (by positivity) (by positivity) (sq_nonneg _) ?_ ?_
  · norm_num; nlinarith only [hL0]
  · norm_num

set_option linter.unusedSectionVars false in
theorem GB_q :
    |Coefficient.GB B t| ≤ ((k + 3 : ℕ) : ℝ) ^ 3
      * (Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2 * 3.727
        + 0.3931 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2) := by
  obtain ⟨⟨Δ3, h30, h3a, h3s, h3X⟩, ⟨Δ21, h210, h21a, h21s, h21X⟩,
    ⟨Δ111, h1110, h111a, h111s, h111X⟩, hz3, ho3, hz21, ho21, hz111, ho111, hE3, hE21, hE111⟩ :=
    bg_zetas B htr hd hε hp2 t hτd
  have hD16 : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  obtain ⟨n30, n3, n3q, n210, n21, n21q, n1110, n111, n111q, -, -⟩ := bg_dims hD16
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B) := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hκε : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 :=
    PowerSums.κ_le_eps hd _
  have hq0 : 0 ≤ Coefficient.qq (Setting.stepC B) := div_nonneg (abs_nonneg _) hp2.le
  have hτd' : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t ≤ ((k + 3 : ℕ) : ℝ) / 8 := hτd
  have hτ0 : 0 ≤ Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t := by positivity
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hD0 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by linarith only [hD16]
  have hD2 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) - 2 := by linarith only [hD16]
  -- Lemma 5.3 and the brackets
  obtain ⟨hA0, hA1⟩ := Coefficient.PhiA_bound B htr hε
  have hBb := Coefficient.PhiB_bound B htr hε
  have hCb := Coefficient.PhiC_bound B htr hε
  have hDb := Coefficient.PhiD_bound B htr hε
  have hbr := Coefficient.brackets_le (Setting.stepC B) hd hp2
  obtain ⟨b1, b2, b3, b4, -⟩ := hbr
  have hy := Coefficient.d3_yP (Setting.stepC B)
  unfold Rqc.DiagMoments.omg at hBb hCb hDb
  unfold Coefficient.GB
  set D := ((k + 3 : ℕ) : ℝ) with hDdef
  set κ := Rqc.PowerSums.κ (k + 3) (Setting.stepC B)
  set q := Coefficient.qq (Setting.stepC B)
  set ε := Rqc.PowerSums.ε (Setting.stepC B)
  rw [hy] at hA1
  have hε1 : ε ^ 2 / (4 * (1 - ε)) ≤ 0.2579 * ε ^ 2 := by
    rw [div_le_iff₀ (by linarith only [hε])]; nlinarith only [hκ0, hε, hκε, sq_nonneg ε]
  have hyD : κ * (D - 1) / D ^ 2 ≤ κ / D := by
    rw [div_le_div_iff₀ (by positivity) hD0]; nlinarith only [mul_pos hκ0 hD0]
  -- the three `|Φ − κℓ|`
  have P3 : |Coefficient.PhiA B - κ * Coefficient.ellA D| ≤ 3.67 * (q * κ / D ^ 2) + 0.2579 * ε ^ 2 * (κ / D) := by
    have e : Coefficient.PhiA B - κ * Coefficient.ellA D
        = (Coefficient.PhiA B - κ * Coefficient.ellA D - 11 / 6 * Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B))
          + 11 / 6 * Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hA0]
    have h1 : ε ^ 2 / (4 * (1 - ε)) * (κ * (D - 1) / D ^ 2) ≤ 0.2579 * ε ^ 2 * (κ / D) :=
      mul_le_mul hε1 hyD (div_nonneg (mul_nonneg hκ0.le (by linarith only [hD16])) (by positivity)) (by positivity)
    linarith only [b1, hA1, h1]
  have P21 : |Coefficient.PhiB B + Coefficient.PhiC B - κ * (Coefficient.ellB D + Coefficient.ellC D)|
      ≤ 4.47 * (q * κ / D ^ 2) + 3.43 * ε ^ 2 * (κ / D) := by
    have e : Coefficient.PhiB B + Coefficient.PhiC B - κ * (Coefficient.ellB D + Coefficient.ellC D)
        = (Coefficient.PhiB B - κ * Coefficient.ellB D - (-2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)
            + 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 6))
          + (-2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)
            + 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 6)
          + ((Coefficient.PhiC B - κ * Coefficient.ellC D - (Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 3
            + 3 / 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)))
          + (Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 3
            + 3 / 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B))) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_add_le (Coefficient.PhiB B - κ * Coefficient.ellB D - (-2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)
            + 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 6))
          (-2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)
            + 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 6)
    have h2 := abs_add_le (Coefficient.PhiC B - κ * Coefficient.ellC D - (Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 3
            + 3 / 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)))
          (Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 3
            + 3 / 2 * Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B))
    have e2 : ε ^ 2 * (κ / D) = ε ^ 2 * (κ / D) := rfl
    linarith only [b2, b3, hBb, hCb, h1, h2]
  have P111 : |Coefficient.PhiD B - κ * Coefficient.ellD D| ≤ 4.9 * (q * κ / D ^ 2) + 9.9 * ε ^ 2 * (κ / D) := by
    have e : Coefficient.PhiD B - κ * Coefficient.ellD D
        = (Coefficient.PhiD B - κ * Coefficient.ellD D
          - (2 * Rqc.PowerSums.p (Setting.stepC B) 3 / (D * (D - 1) * (D - 2))
            + Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - 2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)
            - Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 6))
          + (2 * Rqc.PowerSums.p (Setting.stepC B) 3 / (D * (D - 1) * (D - 2))
            + Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - 2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)
            - Rqc.DiagMoments.h3 (k + 3) (Setting.stepC B) / 6) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [b4, hDb]
  -- the `τ|ℓ|`
  have L3 : |κ * t * Coefficient.ellA D| ≤ 2.5 * (κ * t / D) := by
    unfold Coefficient.ellA
    rw [abs_of_nonneg (by have : 0 ≤ 5 * (D - 1) / (2 * D ^ 2) := div_nonneg (by linarith only [hD16]) (by positivity)
                          positivity)]
    have e : κ * t * (5 * (D - 1) / (2 * D ^ 2)) = 2.5 * (κ * t / D) * ((D - 1) / D) := by
      field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hD0]; linarith only [])
  have L21 : |κ * t * (Coefficient.ellB D + Coefficient.ellC D)| ≤ 1 * (κ * t / D) := by
    unfold Coefficient.ellB Coefficient.ellC
    have e : κ * t * (-(1 / D) * (1 / 2 + 5 / (2 * D)) + 1 / D * (3 / 2 - 5 / (2 * D)))
        = (κ * t / D) * ((D - 5) / D) := by field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (div_nonneg (by linarith only [hD16]) hD0.le)]
    rw [one_mul]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hD0]; linarith only [])
  have L111 : |κ * t * Coefficient.ellD D| ≤ 1.65625 * (κ * t / D) := by
    unfold Coefficient.ellD
    have e : κ * t * (-(1 / D) * (3 / 2 + 5 / (2 * D))) = -((κ * t / D) * (3 / 2 + 5 / (2 * D))) := by
      ring
    rw [e, abs_neg, abs_of_nonneg (by positivity), mul_comm 1.65625]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 5 / (2 * D) ≤ 5 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hD16])
    linarith only [this]
  -- `E/ζ`
  have M3 : exp (κ * t * Coefficient.Lam3 D) / OneStep.zeta3 B ≤ 1.4557 := by
    have := bg_M (exp_pos _).le hE3 one_pos hz3; simpa using this
  have M21 : exp (κ * t * Coefficient.Lam21 D) / OneStep.zeta21 B ≤ 1.00011 :=
    (bg_M (exp_pos _).le hE21 (by norm_num) hz21).trans (by norm_num)
  have M111 : exp (κ * t * Coefficient.Lam111 D) / OneStep.zeta111 B ≤ 1.00021 :=
    (bg_M (exp_pos _).le hE111 (by norm_num) hz111).trans (by norm_num)
  -- the three groups
  have d3 := bg_deriv (Φ := Coefficient.PhiA B) (κ := κ) (ℓ := Coefficient.ellA D) ht
    (by linarith only [hz3] : (0 : ℝ) < OneStep.zeta3 B) (exp_pos _).le h3X
  have d21 := bg_deriv (Φ := Coefficient.PhiB B + Coefficient.PhiC B) (κ := κ) (ℓ := Coefficient.ellB D + Coefficient.ellC D) ht
    (by linarith only [hz21] : (0 : ℝ) < OneStep.zeta21 B) (exp_pos _).le h21X
  have d111 := bg_deriv (Φ := Coefficient.PhiD B) (κ := κ) (ℓ := Coefficient.ellD D) ht
    (by linarith only [hz111] : (0 : ℝ) < OneStep.zeta111 B) (exp_pos _).le h111X
  have g3 := bg_GB_scalar (n := Coefficient.nW3 D) (τ := κ * t) (D := D) (q := q) (κ := κ) (ε := ε)
    (cn := 0.1993) (cnq := 0.3986) (cM := 1.4557) (c := 3.67) (r := 0.2579) (lb := 2.5) (aq := 2)
    (aκ := 9) (o := 3) (fe := 1 / (1 - 0.0007)) hD16 hτ0 hτd' hq0 hκ0.le hκε n30 n3 n3q
    (by positivity) M3 h30 h3a h3s (by positivity) (bg_P ht0 P3) (abs_nonneg _) L3 (abs_nonneg _)
    ho3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have g21 := bg_GB_scalar (n := Coefficient.nW21 D) (τ := κ * t) (D := D) (q := q) (κ := κ) (ε := ε)
    (cn := 1 / 3) (cnq := 1 / 3) (cM := 1.00011) (c := 4.47) (r := 3.43) (lb := 1) (aq := 1)
    (aκ := 0.036) (o := 0.2) (fe := 1 / (1 - 0.0007)) hD16 hτ0 hτd' hq0 hκ0.le hκε n210 n21 n21q
    (div_nonneg (exp_pos _).le (by linarith only [hz21])) M21 h210 h21a h21s (by positivity) (bg_P ht0 P21)
    (abs_nonneg _) L21 (abs_nonneg _) ho21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g111 := bg_GB_scalar (n := Coefficient.nW111 D) (τ := κ * t) (D := D) (q := q) (κ := κ) (ε := ε)
    (cn := 1 / 6) (cnq := 1 / 3) (cM := 1.00021) (c := 4.9) (r := 9.9) (lb := 1.65625)
    (aq := 2 * (D + 1) / (D - 2)) (aκ := 10.2) (o := 3.2) (fe := 1 / (1 - 0.0007)) hD16 hτ0 hτd'
    hq0 hκ0.le hκε n1110 n111 n111q (div_nonneg (exp_pos _).le (by linarith only [hz111])) M111 h1110 h111a
    h111s (by positivity) (bg_P ht0 P111) (abs_nonneg _) L111 (abs_nonneg _) ho111 (by norm_num)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have ab : ∀ n X Y : ℝ, 0 ≤ n → |X| ≤ Y → |n * X| ≤ n * Y := fun n X Y hn h => by
    rw [abs_mul, abs_of_nonneg hn]; exact mul_le_mul_of_nonneg_left h hn
  refine (abs_add_three _ _ _).trans ?_
  refine bg_sum3 ((ab _ _ _ n30 d3).trans g3) ((ab _ _ _ n210 d21).trans g21)
    ((ab _ _ _ n1110 d111).trans g111) (by positivity) (by positivity) (sq_nonneg _) ?_ ?_
  · norm_num
  · norm_num

set_option linter.unusedSectionVars false in
theorem GC_q :
    |Coefficient.GC B t| ≤ ((k + 3 : ℕ) : ℝ) ^ 3
      * (Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2 * 0.551
        + 0.2346 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2) := by
  have hD16 : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  obtain ⟨-, -, -, -, -, -, -, -, -, n110, n11⟩ := bg_dims hD16
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B) := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hκε : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 :=
    PowerSums.κ_le_eps hd _
  have hq0 : 0 ≤ Coefficient.qq (Setting.stepC B) := div_nonneg (abs_nonneg _) hp2.le
  have hqε : Coefficient.qq (Setting.stepC B) ≤ Rqc.PowerSums.ε (Setting.stepC B) := by
    unfold Coefficient.qq; rw [div_le_iff₀ hp2]; exact Rqc.PowerSums.abs_p3_le _
  have hτd' : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t ≤ ((k + 3 : ℕ) : ℝ) / 8 := hτd
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hD0 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by linarith only [hD16]
  have hE := Coefficient.PsiE_bound B htr hd hε
  obtain ⟨-, -, -, -, b5⟩ := Coefficient.brackets_le (Setting.stepC B) hd hp2
  unfold Rqc.DiagMoments.omg at hE
  unfold Coefficient.GC
  unfold Coefficient.LamE at hE ⊢
  set D := ((k + 3 : ℕ) : ℝ) with hDdef
  set κ := Rqc.PowerSums.κ (k + 3) (Setting.stepC B)
  set q := Coefficient.qq (Setting.stepC B)
  set ε := Rqc.PowerSums.ε (Setting.stepC B)
  have hε2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith only [hq0, hε, hqε]
  have hκs : κ ≤ 0.000922 := by nlinarith only [hκ0, hκε, hε2]
  have hq : q ≤ 1 / 33 := hqε.trans hε
  set Eb := 2 * (q * κ / D ^ 2) + 7.4 * ε ^ 2 * (κ / D) with hEb
  have hEr : |Coefficient.Psi11 B 2 - (1 + κ * (-(D + 3) / D ^ 2))| ≤ Eb := by
    have e : Coefficient.Psi11 B 2 - (1 + κ * (-(D + 3) / D ^ 2))
        = (Coefficient.Psi11 B 2 - (1 + κ * (-(D + 3) / D ^ 2))
            - (Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - 2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)))
          + (Rqc.DiagMoments.k3 (k + 3) (Setting.stepC B) - 2 * Rqc.DiagMoments.g3 (k + 3) (Setting.stepC B)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [hEb]; linarith only [b5, hE]
  have hLE : |κ * (-(D + 3) / D ^ 2)| = κ / D * ((D + 3) / D) := by
    rw [neg_div, mul_neg, abs_neg, abs_of_nonneg (by positivity)]; field_simp
  have hsum : |κ * (-(D + 3) / D ^ 2)| + Eb ≤ κ / D * 1.19883 := by
    rw [hLE, hEb]
    have e : κ / D * ((D + 3) / D) + (2 * (q * κ / D ^ 2) + 7.4 * ε ^ 2 * (κ / D))
        = κ / D * ((D + 3) / D + 2 * q / D + 7.4 * ε ^ 2) := by field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (D + 3) / D ≤ 19 / 16 := by rw [div_le_iff₀ hD0]; linarith only [hD16]
    have h2 : 2 * q / D ≤ 2 * (1 / 33) / 16 := by
      rw [div_le_div_iff₀ hD0 (by norm_num)]; nlinarith only [hD16, hε, hqε]
    nlinarith only [hκ0, hκε, hε2, h1, h2]
  have hκD : κ / D ≤ 0.000922 / 16 := by
    rw [div_le_div_iff₀ hD0 (by norm_num)]; nlinarith only [hD16, hκ0, hκε, hε2]
  set δb := κ * t / D ^ 2 * (2 * q + 1.4372 * κ) + 7.4 * ε ^ 2 * (κ * t / D) with hδb
  have hδ : (t : ℝ) * (Eb + (|κ * (-(D + 3) / D ^ 2)| + Eb) ^ 2) ≤ δb := by
    have h0 : 0 ≤ |κ * (-(D + 3) / D ^ 2)| + Eb := by positivity
    have h1 : (|κ * (-(D + 3) / D ^ 2)| + Eb) ^ 2 ≤ (κ / D * 1.19883) ^ 2 := pow_le_pow_left₀ h0 hsum 2
    have h2 : (t : ℝ) * (κ / D * 1.19883) ^ 2 ≤ κ * t / D ^ 2 * (1.4372 * κ) := by
      have e : (t : ℝ) * (κ / D * 1.19883) ^ 2 = κ * t / D ^ 2 * (1.19883 ^ 2 * κ) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hκ0]) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 ht0
    have e : (t : ℝ) * Eb = κ * t / D ^ 2 * (2 * q) + 7.4 * ε ^ 2 * (κ * t / D) := by
      rw [hEb]; field_simp
    rw [hδb]; nlinarith only [h2, h3, e]
  have hs : |κ * (-(D + 3) / D ^ 2)| + Eb ≤ 1 / 2 := by
    have := mul_le_mul hκD (le_refl (1.19883 : ℝ)) (by norm_num) (by norm_num)
    linarith only [hκ0, hκε, hε2, hsum, hκD]
  have hp := bg_pow (ζ := Coefficient.Psi11 B 2) t hEr hs hδ
  have hu : κ * t / D ^ 2 ≤ 1 / 128 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hτd, hD16]
  have hs8 : κ * t / D ≤ 1 / 8 := by rw [div_le_iff₀ hD0]; linarith only [hτd]
  have hδb0 : 0 ≤ δb := by rw [hδb]; positivity
  have hδs : δb ≤ 0.0014 := by
    rw [hδb]
    have h1 : 2 * q + 1.4372 * κ ≤ 0.0620 := by linarith only [hκ0, hε, hκε, hqε, hε2]
    have h2 := mul_le_mul hu h1 (by positivity) (by norm_num)
    have h3 := mul_le_mul (by linarith only [hε2] : 7.4 * ε ^ 2 ≤ 7.4 / 1089) hs8 (by positivity) (by norm_num)
    linarith only [hκ0, hκε, hε2, h2, h3]
  have hexp : exp δb ≤ 1 / (1 - 0.0014) := bg_exp_le hδb0 hδs (by norm_num)
  have hEL : exp (κ * t * (-(D + 3) / D ^ 2)) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ κ * t * ((D + 3) / D ^ 2) := by positivity
    have e : κ * t * (-(D + 3) / D ^ 2) = -(κ * t * ((D + 3) / D ^ 2)) := by ring
    linarith only [this, e]
  have hX : |Coefficient.Psi11 B 2 ^ t - exp (κ * t * (-(D + 3) / D ^ 2))| ≤ δb * (1 / (1 - 0.0014)) := by
    refine hp.trans ?_
    have h1 : δb * exp δb ≤ δb * (1 / (1 - 0.0014)) := mul_le_mul_of_nonneg_left hexp hδb0
    have h2 : 0 ≤ δb * exp δb := by positivity
    calc exp (κ * t * (-(D + 3) / D ^ 2)) * (δb * exp δb) ≤ 1 * (δb * exp δb) :=
          mul_le_mul_of_nonneg_right hEL h2
      _ ≤ _ := by linarith only [h1]
  rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg n110]
  have h1 := mul_le_mul n11 hX (abs_nonneg _) (by positivity)
  refine h1.trans ?_
  -- arithmetic
  have hA0 : 0 ≤ κ * t * q / D ^ 2 := by positivity
  have hB1 : κ * t / D ^ 2 * (1.4372 * κ) ≤ 1 / 128 * (1.4372 * (1.004 * ε ^ 2)) :=
    mul_le_mul hu (by linarith only [hκε]) (by positivity) (by norm_num)
  have hB2 : 7.4 * ε ^ 2 * (κ * t / D) ≤ 7.4 * ε ^ 2 * (1 / 8) :=
    mul_le_mul_of_nonneg_left hs8 (by positivity)
  have e : 1 / 4 * D ^ 3 * (δb * (1 / (1 - 0.0014)))
      = D ^ 3 * (1 / 4 * (1 / (1 - 0.0014)) * (2 * (κ * t * q / D ^ 2)
        + (κ * t / D ^ 2 * (1.4372 * κ) + 7.4 * ε ^ 2 * (κ * t / D)))) := by
    rw [hδb]; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num
  nlinarith only [hκ0, hκε, hA0, hB1, hB2]

end main

end FirstOrderTerm
