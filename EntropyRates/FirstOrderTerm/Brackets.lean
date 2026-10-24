import EntropyRates.FirstOrderTerm.Defs
import EntropyRates.Coefficient.BrownianClosedForms
import RqcLean.Analysis.ExpLog

/-!
# Rate note 3, Lemma 5.2: the Brownian brackets (l. 226–247)

Under `d ≥ 16`, `0 ≤ τ ≤ d/8`:
* (i) `B0_eq`: `B₀ = (1 − θ_B)² + θ_B²V_B` (`Θ₂ = e^αθ_B²`, `Θ₁₁ = e^{−α′}θ_B²`, `P₂e^α + P₁₁e^{−α′} = 1 + V_B`;
  `field_simp`/`ring` with exponential atoms), and `B0_bounds`: `0 ≤ B₀ ≤ 0.571τ²/d²` (`V_B ≥ 0` by Jensen
  (`P₂α = P₁₁α′`), `V_B ≤ 𝒱 ≤ e^{1/8}τ²/(2d²)` as v2 Cor. 47, `1/256 + e^{1/8}/2 = 0.57048`);
* (ii) `betaB_three`: `β₃^B ∈ [−0.917, −0.743]`; `betaB_bound`: `|β_m^B| ≤ 0.571τ²/d² + 5.93/m²` (`m ≥ 4`;
  `β^B = B₀ + B₁`, `B₁` a difference of nonnegative numbers, `m²a_m`, `m²b_m`, `m²e_m` decreasing, `C₁ = 5.9264`);
* (iii) `gammaB_bound`: `|γ_m^B| ≤ 1/(m(m−2)) + τ/d²` (`m ≥ 3`).
Checked on a grid in `formal_checks/check_rate3.py` (ratios 0.88, 0.996, 0.88, 1.0 (iii is attained as `τ → 0`)).
-/

open Real

noncomputable section

namespace FirstOrderTerm

variable (d : ℕ) (τ : ℝ)

theorem B0_eq :
    B0 d τ = (1 - Covariance.thetaB d τ) ^ 2 + Covariance.thetaB d τ ^ 2 * Coefficient.VBf d (τ / d) := by
  have key1 : Real.exp (-τ / (d:ℝ) ^ 2) ^ 2 * Real.exp (τ / (d:ℝ) * ((d:ℝ) - 1) / (d:ℝ))
      = Real.exp (τ * (((d:ℝ) - 3) / (d:ℝ) ^ 2)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have key2 : Real.exp (-τ / (d:ℝ) ^ 2) ^ 2 * Real.exp (-(τ / (d:ℝ) * ((d:ℝ) + 1) / (d:ℝ)))
      = Real.exp (-(τ * (((d:ℝ) + 3) / (d:ℝ) ^ 2))) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold B0 P2 P11 Coefficient.Theta2B Coefficient.Theta11B Covariance.thetaB Coefficient.VBf
  rw [← key1, ← key2]
  ring

/-- `e^a ≤ 1 + a + a²/2 + (2/9)a³` for `0 ≤ a ≤ 1` (`Real.exp_bound'` at `n = 3`). -/
private lemma exp_le_cubic (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp a ≤ 1 + a + a ^ 2 / 2 + (2 / 9) * a ^ 3 := by
  have h := Real.exp_bound' ha0 ha1 (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `V_B ≤ 0.55 x²` for `D ≥ 16`, `0 ≤ x ≤ 1/8` (v2 Cor. 47's argument: Taylor-expand both
exponentials around the matched linear term `P₂α = P₁₁α′`, which cancels exactly). -/
private lemma VBf_le (D x : ℝ) (hD : 16 ≤ D) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    Coefficient.VBf D x ≤ 0.55 * x ^ 2 := by
  have hD0 : (0:ℝ) < D := by linarith only [hD]
  have ha0 : 0 ≤ x * (D - 1) / D := by apply div_nonneg (by nlinarith only [hD, hx0]) hD0.le
  have ha_le : x * (D - 1) / D ≤ x := by rw [div_le_iff₀ hD0]; nlinarith only [hx0]
  have ha1 : x * (D - 1) / D ≤ 1 := le_trans ha_le (by linarith only [hx1])
  have hb0 : 0 ≤ x * (D + 1) / D := by positivity
  have hexpa : Real.exp (x * (D - 1) / D) ≤
      1 + x * (D - 1) / D + (x * (D - 1) / D) ^ 2 / 2 + (2 / 9) * (x * (D - 1) / D) ^ 3 :=
    exp_le_cubic _ ha0 ha1
  have hexpb : Real.exp (-(x * (D + 1) / D)) ≤ 1 - x * (D + 1) / D + (x * (D + 1) / D) ^ 2 / 2 :=
    Rqc.exp_neg_le_one_sub_add_sq_half hb0
  have hP2_0 : 0 ≤ (D + 1) / (2 * D) := by positivity
  have hP11_0 : 0 ≤ (D - 1) / (2 * D) := by apply div_nonneg (by linarith only [hD]) (by positivity)
  have hP2_1 : (D + 1) / (2 * D) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hD]
  have hcancel1 :
      (D + 1) / (2 * D) * (x * (D - 1) / D) - (D - 1) / (2 * D) * (x * (D + 1) / D) = 0 := by
    field_simp; ring
  have hcancel2 : (D + 1) / (2 * D) + (D - 1) / (2 * D) = 1 := by field_simp; ring
  have step : Coefficient.VBf D x ≤
      (D + 1) / (2 * D) * ((x * (D - 1) / D) ^ 2 / 2 + (2 / 9) * (x * (D - 1) / D) ^ 3)
        + (D - 1) / (2 * D) * ((x * (D + 1) / D) ^ 2 / 2) := by
    unfold Coefficient.VBf
    nlinarith only [hexpa, hexpb, hP2_0, hP11_0, mul_le_mul_of_nonneg_left hexpa hP2_0,
               mul_le_mul_of_nonneg_left hexpb hP11_0, hcancel1, hcancel2]
  have hf : (D + 1) * (D - 1) ^ 2 / (2 * D ^ 3) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hD, sq_nonneg (D - 1), sq_nonneg D]
  have hg : (D - 1) * (D + 1) ^ 2 / (2 * D ^ 3) ≤ 0.53 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hD, mul_nonneg (by linarith : (0:ℝ) ≤ D - 16)
      (by nlinarith : (0:ℝ) ≤ 478 * D ^ 2 - 544 * D - 512)]
  have key1 : (D + 1) / (2 * D) * ((x * (D - 1) / D) ^ 2 / 2)
      = x ^ 2 * ((D + 1) * (D - 1) ^ 2 / (2 * D ^ 3)) / 2 := by field_simp
  have key2 : (D - 1) / (2 * D) * ((x * (D + 1) / D) ^ 2 / 2)
      = x ^ 2 * ((D - 1) * (D + 1) ^ 2 / (2 * D ^ 3)) / 2 := by field_simp
  have key3 : (D + 1) / (2 * D) * ((2 / 9) * (x * (D - 1) / D) ^ 3) ≤ x ^ 2 / 36 := by
    have hcube : (x * (D - 1) / D) ^ 3 ≤ x ^ 2 / 8 := by
      nlinarith only [hx0, hx1, ha0, ha_le, sq_nonneg (x * (D - 1) / D - x), mul_nonneg ha0 ha0]
    nlinarith only [hP2_0, hP2_1, hcube, mul_le_mul_of_nonneg_left hcube hP2_0]
  have hb2 : x ^ 2 * ((D + 1) * (D - 1) ^ 2 / (2 * D ^ 3)) / 2 ≤ x ^ 2 / 4 := by
    nlinarith only [hf, mul_le_mul_of_nonneg_left hf (sq_nonneg x)]
  have hb3 : x ^ 2 * ((D - 1) * (D + 1) ^ 2 / (2 * D ^ 3)) / 2 ≤ x ^ 2 * 0.53 / 2 := by
    nlinarith only [hg, mul_le_mul_of_nonneg_left hg (sq_nonneg x)]
  calc Coefficient.VBf D x ≤
      (D + 1) / (2 * D) * ((x * (D - 1) / D) ^ 2 / 2)
        + (D + 1) / (2 * D) * ((2 / 9) * (x * (D - 1) / D) ^ 3)
        + (D - 1) / (2 * D) * ((x * (D + 1) / D) ^ 2 / 2) := by nlinarith only [step, step]
    _ ≤ x ^ 2 / 4 + x ^ 2 / 36 + x ^ 2 * 0.53 / 2 := by
        rw [key1] at *; rw [key2] at *
        nlinarith only [key3, hb2, hb3, hb2, hb3, key3]
    _ ≤ 0.55 * x ^ 2 := by nlinarith only [sq_nonneg x]

variable (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8)
include hd hτ hτd

theorem B0_bounds : 0 ≤ B0 d τ ∧ B0 d τ ≤ 0.571 * τ ^ 2 / (d : ℝ) ^ 2 := by
  rw [B0_eq d τ]
  have hD0 : (0:ℝ) < (d:ℝ) := by
    calc (0:ℝ) < 16 := by norm_num
      _ ≤ (d:ℝ) := by exact_mod_cast hd
  have hDreal : (16:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hxnn : 0 ≤ τ / (d:ℝ) := by positivity
  have hx18 : τ / (d:ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hD0]; linarith only [hτd]
  have hVB0 : 0 ≤ Coefficient.VBf d (τ / d) := by
    have e1 : Real.exp (τ / (d:ℝ) * ((d:ℝ) - 1) / (d:ℝ)) ≥ 1 + τ / (d:ℝ) * ((d:ℝ) - 1) / (d:ℝ) := by
      have := Real.add_one_le_exp (τ / (d:ℝ) * ((d:ℝ) - 1) / (d:ℝ))
      linarith only [this]
    have e2 :
        Real.exp (-(τ / (d:ℝ) * ((d:ℝ) + 1) / (d:ℝ))) ≥ 1 - τ / (d:ℝ) * ((d:ℝ) + 1) / (d:ℝ) := by
      have := Real.add_one_le_exp (-(τ / (d:ℝ) * ((d:ℝ) + 1) / (d:ℝ)))
      linarith only [this]
    unfold Coefficient.VBf
    have hcancel1 : ((d:ℝ) + 1) / (2 * (d:ℝ)) * (τ / (d:ℝ) * ((d:ℝ) - 1) / (d:ℝ))
        - ((d:ℝ) - 1) / (2 * (d:ℝ)) * (τ / (d:ℝ) * ((d:ℝ) + 1) / (d:ℝ)) = 0 := by
      field_simp; ring
    have hcancel2 : ((d:ℝ) + 1) / (2 * (d:ℝ)) + ((d:ℝ) - 1) / (2 * (d:ℝ)) = 1 := by
      field_simp; ring
    have hP2_0 : 0 ≤ ((d:ℝ) + 1) / (2 * (d:ℝ)) := by positivity
    have hP11_0 : 0 ≤ ((d:ℝ) - 1) / (2 * (d:ℝ)) := by
      apply div_nonneg (by linarith only [hDreal]) (by positivity)
    nlinarith only [e1, e2, hcancel1, hcancel2, hP2_0, hP11_0, mul_le_mul_of_nonneg_left e1 hP2_0, mul_le_mul_of_nonneg_left e2 hP11_0,
               hcancel1, hcancel2]
  have hVBle : Coefficient.VBf d (τ / d) ≤ 0.55 * (τ / (d:ℝ)) ^ 2 :=
    VBf_le (d:ℝ) (τ / d) hDreal hxnn hx18
  have hnegdiv : -τ / (d:ℝ) ^ 2 = -(τ / (d:ℝ) ^ 2) := by ring
  have hthetaB1 : Covariance.thetaB d τ ≤ 1 := by
    unfold Covariance.thetaB
    rw [hnegdiv, show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ τ / (d:ℝ) ^ 2 := by positivity
    linarith only [this]
  have hthetaB0 : 0 < Covariance.thetaB d τ := by unfold Covariance.thetaB; exact Real.exp_pos _
  have hthetaB_ge : 1 - τ / (d:ℝ) ^ 2 ≤ Covariance.thetaB d τ := by
    unfold Covariance.thetaB
    rw [hnegdiv]
    have := Real.add_one_le_exp (-(τ / (d:ℝ) ^ 2))
    linarith only [this]
  refine ⟨?_, ?_⟩
  · nlinarith only [hVB0, sq_nonneg (1 - Covariance.thetaB d τ), sq_nonneg (Covariance.thetaB d τ), hVB0,
               mul_nonneg (sq_nonneg (Covariance.thetaB d τ)) hVB0]
  · have h1 : (1 - Covariance.thetaB d τ) ^ 2 ≤ (τ / (d:ℝ) ^ 2) ^ 2 := by
      nlinarith only [hthetaB1, hthetaB_ge, hthetaB_ge, hthetaB1]
    have h2 : Covariance.thetaB d τ ^ 2 ≤ 1 := by nlinarith only [hthetaB1, hthetaB0, hthetaB1, hthetaB0.le]
    have h3 : Covariance.thetaB d τ ^ 2 * Coefficient.VBf d (τ / d) ≤ 0.55 * (τ / (d:ℝ)) ^ 2 := by
      have hle : Covariance.thetaB d τ ^ 2 * Coefficient.VBf d (τ / d) ≤ 1 * Coefficient.VBf d (τ / d) :=
        mul_le_mul_of_nonneg_right h2 hVB0
      linarith only [hVBle, hle, hVBle]
    have hd2 : (256:ℝ) ≤ (d:ℝ) ^ 2 := by nlinarith only [hDreal, hDreal]
    have h4 : (τ / (d:ℝ) ^ 2) ^ 2 ≤ (1 / 256) * τ ^ 2 / (d:ℝ) ^ 2 := by
      have heq : (τ / (d:ℝ) ^ 2) ^ 2 = τ ^ 2 / (d:ℝ) ^ 4 := by ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hd2, mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hd2)]
    have h5 : 0.55 * (τ / (d:ℝ)) ^ 2 = 0.55 * τ ^ 2 / (d:ℝ) ^ 2 := by ring
    have hnum : (0.55:ℝ) + 1 / 256 ≤ 0.571 := by norm_num
    have hqnn : (0:ℝ) ≤ τ ^ 2 / (d:ℝ) ^ 2 := by positivity
    calc (1 - Covariance.thetaB d τ) ^ 2 + Covariance.thetaB d τ ^ 2 * Coefficient.VBf d (τ / d)
        ≤ (τ / (d:ℝ) ^ 2) ^ 2 + 0.55 * (τ / (d:ℝ)) ^ 2 := by linarith only [h1, h3, h1, h3]
      _ ≤ (1 / 256) * τ ^ 2 / (d:ℝ) ^ 2 + 0.55 * τ ^ 2 / (d:ℝ) ^ 2 := by linarith only [h4, h5, h4, h5]
      _ = (0.55 + 1 / 256) * (τ ^ 2 / (d:ℝ) ^ 2) := by ring
      _ ≤ 0.571 * (τ ^ 2 / (d:ℝ) ^ 2) := mul_le_mul_of_nonneg_right hnum hqnn
      _ = 0.571 * τ ^ 2 / (d:ℝ) ^ 2 := by ring

omit hd hτd in
/-- `θ_B ≤ 1` for `τ ≥ 0`. -/
private lemma thetaB_le_one : Covariance.thetaB d τ ≤ 1 := by
  unfold Covariance.thetaB
  rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
  apply Real.exp_le_exp.mpr
  have heq : -τ / (d:ℝ) ^ 2 = -(τ / (d:ℝ) ^ 2) := by ring
  rw [heq]
  have : (0:ℝ) ≤ τ / (d:ℝ) ^ 2 := by positivity
  linarith

omit hd hτ hτd in
/-- `θ_B > 0`. -/
private lemma thetaB_pos : 0 < Covariance.thetaB d τ := by unfold Covariance.thetaB; exact Real.exp_pos _

omit hd hτ hτd in
/-- `1 - τ/d² ≤ θ_B`. -/
private lemma thetaB_ge : 1 - τ / (d:ℝ) ^ 2 ≤ Covariance.thetaB d τ := by
  unfold Covariance.thetaB
  have heq : -τ / (d:ℝ) ^ 2 = -(τ / (d:ℝ) ^ 2) := by ring
  rw [heq]
  have h := Real.add_one_le_exp (-(τ / (d:ℝ) ^ 2))
  linarith

omit hd hτ hτd in
/-- The purely algebraic fact `(d+1)/(2d)·(1 + δ + δ²) ≤ 17/32` at `δ = 3(d-16)/(128d)`,
`d ≥ 16` (equality at `d = 16`). -/
private lemma betaB_algebra (D : ℝ) (hD : 16 ≤ D) :
    (D + 1) / (2 * D) * (1 + 3 * (D - 16) / (128 * D) + (3 * (D - 16) / (128 * D)) ^ 2) ≤ 17 / 32 := by
  have hD0 : (0:ℝ) < D := by linarith
  have hquad : (0:ℝ) < 631 * D ^ 2 - 249 * D + 144 := by nlinarith [sq_nonneg (1262 * D - 249)]
  have hkey : 0 ≤ (D - 16) * (631 * D ^ 2 - 249 * D + 144) := mul_nonneg (by linarith) hquad.le
  have heq : 17 / 32 - (D + 1) / (2 * D) * (1 + 3 * (D - 16) / (128 * D)
      + (3 * (D - 16) / (128 * D)) ^ 2)
      = (D - 16) * (631 * D ^ 2 - 249 * D + 144) / (32768 * D ^ 3) := by
    field_simp; ring
  nlinarith [heq, div_nonneg hkey (by positivity : (0:ℝ) ≤ 32768 * D ^ 3)]

omit hd hτ hτd in
/-- `(D+1)/(2D)·e^{(D-3)/(8D)} ≤ (17/32)·e^{13/128}` for real `D ≥ 16`: the joint
`P₂·Θ₂`-type bound at `τ = D/8`, obtained by Taylor-expanding `e^δ` at the matched point
`D = 16` rather than bounding `P₂` and the exponential separately (which is too lossy). -/
private lemma P2_exp_le (D : ℝ) (hD : 16 ≤ D) :
    (D + 1) / (2 * D) * Real.exp ((D - 3) / (8 * D)) ≤ (17 / 32) * Real.exp (13 / 128) := by
  have hD0 : (0:ℝ) < D := by linarith
  set δ := 3 * (D - 16) / (128 * D) with hδ_def
  have hδ0 : 0 ≤ δ := by rw [hδ_def]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ_def, div_le_one (by positivity)]; nlinarith
  have hexpδ : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_nonneg hδ0]; exact hδ1)
    have habs : |Real.exp δ - 1 - δ| ≥ Real.exp δ - 1 - δ := le_abs_self _
    linarith [h, habs]
  have hexp_split : (D - 3) / (8 * D) = 13 / 128 + δ := by rw [hδ_def]; field_simp; ring
  have hexp13 : (0:ℝ) < Real.exp (13 / 128) := Real.exp_pos _
  have hP2_0 : (0:ℝ) ≤ (D + 1) / (2 * D) := by positivity
  calc (D + 1) / (2 * D) * Real.exp ((D - 3) / (8 * D))
      = (D + 1) / (2 * D) * (Real.exp (13 / 128) * Real.exp δ) := by rw [hexp_split, Real.exp_add]
    _ = Real.exp (13 / 128) * ((D + 1) / (2 * D) * Real.exp δ) := by ring
    _ ≤ Real.exp (13 / 128) * ((D + 1) / (2 * D) * (1 + δ + δ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpδ hP2_0) hexp13.le
    _ ≤ Real.exp (13 / 128) * (17 / 32) := by
        apply mul_le_mul_of_nonneg_left _ hexp13.le
        rw [hδ_def] at *
        exact betaB_algebra D hD
    _ = (17 / 32) * Real.exp (13 / 128) := by ring

theorem betaB_three : -0.917 ≤ betaB d τ 3 ∧ betaB d τ 3 ≤ -0.743 := by
  have hDreal : (16:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hbetaB3 : betaB d τ 3 = P2 d * (3/2) * Coefficient.Theta2B d τ - 2 * (4/3) * Covariance.thetaB d τ + 1 := by
    unfold betaB rho2 rho1
    norm_num
  rw [hbetaB3]
  have hP2gt : (1/2 : ℝ) < P2 (d:ℝ) := by unfold P2; rw [lt_div_iff₀ (by positivity)]; nlinarith only []
  have hP2le : P2 (d:ℝ) ≤ 17/32 := by unfold P2; rw [div_le_iff₀ (by positivity)]; nlinarith only [hDreal]
  have hTheta2_ge1 : (1:ℝ) ≤ Coefficient.Theta2B d τ := by
    unfold Coefficient.Theta2B
    rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.mpr
    have : (0:ℝ) ≤ τ * (((d:ℝ) - 3) / (d:ℝ)^2) := by
      apply mul_nonneg hτ
      apply div_nonneg (by linarith only [hDreal, hP2gt, hP2le]) (by positivity)
    linarith only [this]
  have hTheta2_leD : Coefficient.Theta2B d τ ≤ Real.exp (((d:ℝ) - 3) / (8 * (d:ℝ))) := by
    unfold Coefficient.Theta2B
    apply Real.exp_le_exp.mpr
    have hdm3 : (0:ℝ) ≤ (d:ℝ) - 3 := by linarith only [hDreal, hP2gt, hP2le]
    have h1 : τ * (((d:ℝ) - 3) / (d:ℝ)^2) ≤ ((d:ℝ)/8) * (((d:ℝ) - 3) / (d:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hτd (by positivity)
    have h2 : ((d:ℝ)/8) * (((d:ℝ) - 3) / (d:ℝ)^2) = ((d:ℝ) - 3) / (8 * (d:ℝ)) := by
      field_simp
    linarith only [h1, h2, h1, h2.le, h2.ge]
  have hthetaB_le1 := thetaB_le_one d τ hτ
  have hthetaB_geD : Real.exp (-(1 / (8 * (d:ℝ)))) ≤ Covariance.thetaB d τ := by
    unfold Covariance.thetaB
    apply Real.exp_le_exp.mpr
    have heq : -τ / (d:ℝ)^2 = -(τ / (d:ℝ)^2) := by ring
    rw [heq]
    apply neg_le_neg
    have : τ / (d:ℝ)^2 ≤ 1 / (8 * (d:ℝ)) := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2) (by positivity : (0:ℝ) < 8 * (d:ℝ))]
      nlinarith only [hτd, hτd]
    linarith only [this]
  refine ⟨?_, ?_⟩
  · nlinarith only [hP2gt, hP2le, hTheta2_ge1, hthetaB_le1,
               mul_le_mul_of_nonneg_left hTheta2_ge1 (by linarith : (0:ℝ) ≤ P2 (d:ℝ) * (3/2)),
               mul_le_mul_of_nonneg_left hthetaB_le1 (by norm_num : (0:ℝ) ≤ 2 * (4/3 : ℝ))]
  · have hjoint : P2 (d:ℝ) * Coefficient.Theta2B d τ ≤ (17/32) * Real.exp (13/128) := by
      calc P2 (d:ℝ) * Coefficient.Theta2B d τ ≤ P2 (d:ℝ) * Real.exp (((d:ℝ) - 3) / (8 * (d:ℝ))) := by
            apply mul_le_mul_of_nonneg_left hTheta2_leD
            unfold P2; positivity
        _ = ((d:ℝ) + 1) / (2 * (d:ℝ)) * Real.exp (((d:ℝ) - 3) / (8 * (d:ℝ))) := rfl
        _ ≤ (17/32) * Real.exp (13/128) := P2_exp_le (d:ℝ) hDreal
    have hnum : (3/2 : ℝ) * ((17/32) * Real.exp (13/128)) - (8/3) * Real.exp (-(1/128:ℝ)) + 1 ≤ -0.743 := by
      have hub : Real.exp (13/128 : ℝ) ≤ 1 + 13/128 + (13/128:ℝ)^2 := by
        have h13 : |(13/128:ℝ)| ≤ 1 := by norm_num
        have h := Real.abs_exp_sub_one_sub_id_le (x := (13/128:ℝ)) h13
        have habs : |Real.exp (13/128:ℝ) - 1 - 13/128| ≥ Real.exp (13/128:ℝ) - 1 - 13/128 := le_abs_self _
        linarith only [h, habs]
      have hlb : (1:ℝ) - 1/128 ≤ Real.exp (-(1/128:ℝ)) := by
        have h := Real.add_one_le_exp (-(1/128:ℝ))
        linarith only [h]
      nlinarith only [hP2gt, hP2le, hub, hlb, hub, hlb]
    have hthetaD_ge128 : Real.exp (-(1/128:ℝ)) ≤ Real.exp (-(1 / (8 * (d:ℝ)))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      have : (1:ℝ) / (8 * (d:ℝ)) ≤ 1 / 128 := by
        rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 8 * (d:ℝ)) (by positivity : (0:ℝ) < 128)]
        nlinarith only [hDreal]
      linarith only [this]
    nlinarith only [hthetaB_geD, hjoint, hnum, hthetaD_ge128, mul_le_mul_of_nonneg_left hjoint (by norm_num : (0:ℝ) ≤ (3/2:ℝ)),
               mul_le_mul_of_nonneg_left hthetaD_ge128 (by norm_num : (0:ℝ) ≤ (8/3:ℝ)),
               mul_le_mul_of_nonneg_left hthetaB_geD (by norm_num : (0:ℝ) ≤ (8/3:ℝ)), hnum]

theorem betaB_bound (m : ℕ) (hm : 4 ≤ m) :
    |betaB d τ m| ≤ 0.571 * τ ^ 2 / (d : ℝ) ^ 2 + 5.93 / (m : ℝ) ^ 2 := by
  have h16 : (16:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith only [hm4]
  have hm2 : (0:ℝ) < (m:ℝ) - 2 := by linarith only [hm4]
  have hm3 : (0:ℝ) < (m:ℝ) - 3 := by linarith only [hm4]
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by linarith only [hm4]
  have hsplit : betaB d τ m = B0 d τ +
      (P2 d * (rho2 m - 1) * Coefficient.Theta2B d τ + P11 d * (rho11 m - 1) * Coefficient.Theta11B d τ
        - 2 * (rho1 m - 1) * Covariance.thetaB d τ) := by
    unfold betaB B0
    rw [ite_eq_left hm]
    ring
  have hB0 := B0_bounds d τ hd hτ hτd
  have ha_eq : rho2 m - 1 = 2 / (((m:ℝ) + 1) * ((m:ℝ) - 2)) := by unfold rho2; field_simp; ring
  have hb_eq : rho11 m - 1 = 2 / ((m:ℝ) * ((m:ℝ) - 3)) := by unfold rho11; field_simp; ring
  have he_eq : rho1 m - 1 = 1 / ((m:ℝ) * ((m:ℝ) - 2)) := by unfold rho1; field_simp; ring
  have ha0 : 0 ≤ rho2 m - 1 := by rw [ha_eq]; positivity
  have hb0 : 0 ≤ rho11 m - 1 := by rw [hb_eq]; positivity
  have hP2_0 : 0 ≤ P2 (d:ℝ) := by unfold P2; positivity
  have hP2_le : P2 (d:ℝ) ≤ 17/32 := by
    unfold P2; rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(d:ℝ))]; nlinarith only [h16]
  have hP11_0 : 0 ≤ P11 (d:ℝ) := by unfold P11; apply div_nonneg (by linarith only [h16]) (by positivity)
  have hP11_le : P11 (d:ℝ) ≤ 1/2 := by
    unfold P11; rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(d:ℝ))]; linarith only []
  have hdm3 : (0:ℝ) ≤ (d:ℝ) - 3 := by linarith only [h16]
  have hfrac0 : (0:ℝ) ≤ ((d:ℝ)-3)/(d:ℝ)^2 := div_nonneg hdm3 (by positivity)
  have hTheta2_le : Coefficient.Theta2B d τ ≤ Real.exp (1/8) := by
    unfold Coefficient.Theta2B
    apply Real.exp_le_exp.mpr
    have step1 : τ * (((d:ℝ)-3)/(d:ℝ)^2) ≤ ((d:ℝ)/8) * (((d:ℝ)-3)/(d:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hτd hfrac0
    have step2 : ((d:ℝ)/8) * (((d:ℝ)-3)/(d:ℝ)^2) ≤ 1/8 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [h16]
    linarith only [step1, step2]
  have hTheta11_0 : 0 ≤ Coefficient.Theta11B d τ := (Real.exp_pos _).le
  have hTheta11_le1 : Coefficient.Theta11B d τ ≤ 1 := by
    unfold Coefficient.Theta11B
    rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.mpr
    have : (0:ℝ) ≤ τ * (((d:ℝ)+3)/(d:ℝ)^2) := by positivity
    linarith only [this]
  have hthetaB_le1 := thetaB_le_one d τ hτ
  have he0 : 0 ≤ rho1 m - 1 := by rw [he_eq]; positivity
  have hma_bound : (m:ℝ)^2 * (2 / (((m:ℝ)+1)*((m:ℝ)-2))) ≤ 16/5 := by
    have heq : (16:ℝ)/5 - (m:ℝ)^2 * (2 / (((m:ℝ)+1)*((m:ℝ)-2)))
        = 2*((m:ℝ)-4)*(3*(m:ℝ)+4) / (5*((m:ℝ)+1)*((m:ℝ)-2)) := by field_simp; ring
    nlinarith only [hm, hm4, hm2, heq, heq, div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : (0:ℝ) ≤ (m:ℝ)-4)) (by linarith : (0:ℝ) ≤ 3*(m:ℝ)+4))
      (by positivity : (0:ℝ) ≤ 5*((m:ℝ)+1)*((m:ℝ)-2))]
  have hmb_bound : (m:ℝ)^2 * (2 / ((m:ℝ)*((m:ℝ)-3))) ≤ 8 := by
    have heq : (8:ℝ) - (m:ℝ)^2 * (2 / ((m:ℝ)*((m:ℝ)-3))) = 6*((m:ℝ)-4) / ((m:ℝ)-3) := by
      field_simp; ring
    have hnn : (0:ℝ) ≤ 6*((m:ℝ)-4) / ((m:ℝ)-3) := div_nonneg (by linarith only [hm4]) (by linarith only [hm4])
    linarith only [heq, hnn, heq, hnn]
  have hme_bound : (m:ℝ)^2 * (1 / ((m:ℝ)*((m:ℝ)-2))) ≤ 2 := by
    have heq : (2:ℝ) - (m:ℝ)^2 * (1 / ((m:ℝ)*((m:ℝ)-2))) = ((m:ℝ)-4) / ((m:ℝ)-2) := by
      field_simp; ring
    have hnn : (0:ℝ) ≤ ((m:ℝ)-4) / ((m:ℝ)-2) := div_nonneg (by linarith only [hm4]) (by linarith only [hm4])
    linarith only [heq, hnn, heq, hnn]
  set B1 := P2 (d:ℝ) * (rho2 m - 1) * Coefficient.Theta2B d τ + P11 (d:ℝ) * (rho11 m - 1) * Coefficient.Theta11B d τ
      - 2 * (rho1 m - 1) * Covariance.thetaB d τ with hB1_def
  have hm2sq : (0:ℝ) < (m:ℝ)^2 := by positivity
  have hB1_upper : B1 ≤ 5.93 / (m:ℝ)^2 := by
    have hexp18 := FluctSimple.exp_eighth
    have hTheta2_0 : 0 ≤ Coefficient.Theta2B d τ := (Real.exp_pos _).le
    have t1 : P2 (d:ℝ) * (rho2 m - 1) * Coefficient.Theta2B d τ ≤ (17/32) * (rho2 m -1) * Real.exp (1/8) := by
      have hh : P2 (d:ℝ) * (rho2 m - 1) ≤ (17/32) * (rho2 m -1) :=
        mul_le_mul_of_nonneg_right hP2_le ha0
      calc P2 (d:ℝ) * (rho2 m - 1) * Coefficient.Theta2B d τ
          ≤ (17/32) * (rho2 m -1) * Coefficient.Theta2B d τ := mul_le_mul_of_nonneg_right hh hTheta2_0
        _ ≤ (17/32) * (rho2 m -1) * Real.exp (1/8) :=
            mul_le_mul_of_nonneg_left hTheta2_le (by positivity)
    have t2 : P11 (d:ℝ) * (rho11 m -1) * Coefficient.Theta11B d τ ≤ (1/2) * (rho11 m - 1) * 1 := by
      have hh : P11 (d:ℝ) * (rho11 m - 1) ≤ (1/2) * (rho11 m -1) :=
        mul_le_mul_of_nonneg_right hP11_le hb0
      calc P11 (d:ℝ) * (rho11 m - 1) * Coefficient.Theta11B d τ
          ≤ (1/2) * (rho11 m -1) * Coefficient.Theta11B d τ := mul_le_mul_of_nonneg_right hh hTheta11_0
        _ ≤ (1/2) * (rho11 m -1) * 1 := mul_le_mul_of_nonneg_left hTheta11_le1 (by positivity)
    have t3 : 0 ≤ 2 * (rho1 m -1) * Covariance.thetaB d τ :=
      mul_nonneg (by linarith only [he0, he0]) (thetaB_pos d τ).le
    have hsum : B1 ≤ (17/32) * (rho2 m -1) * Real.exp (1/8) + (1/2) * (rho11 m -1) * 1 := by
      rw [hB1_def]; linarith only [t1, t2, t3, t1, t2, t3]
    rw [ha_eq, hb_eq] at hsum
    have hscaled : (17/32) * ((m:ℝ)^2 * (2/(((m:ℝ)+1)*((m:ℝ)-2)))) * Real.exp (1/8)
        + (1/2) * ((m:ℝ)^2 * (2/((m:ℝ)*((m:ℝ)-3)))) ≤ 5.93 := by
      have hA_exp : ((m:ℝ)^2 * (2/(((m:ℝ)+1)*((m:ℝ)-2)))) * Real.exp (1/8) ≤ (16/5) * 1.1333 :=
        mul_le_mul hma_bound hexp18 (Real.exp_pos _).le (by norm_num)
      nlinarith only [hmb_bound, hA_exp, hA_exp, hmb_bound]
    have hfinal : (17/32) * (2 / (((m:ℝ)+1)*((m:ℝ)-2))) * Real.exp (1/8)
        + (1/2) * (2 / ((m:ℝ)*((m:ℝ)-3))) * 1 ≤ 5.93 / (m:ℝ)^2 := by
      rw [le_div_iff₀ hm2sq]
      have heq : ((17/32) * (2 / (((m:ℝ)+1)*((m:ℝ)-2))) * Real.exp (1/8)
            + (1/2) * (2 / ((m:ℝ)*((m:ℝ)-3))) * 1) * (m:ℝ)^2
          = (17/32) * ((m:ℝ)^2 * (2/(((m:ℝ)+1)*((m:ℝ)-2)))) * Real.exp (1/8)
            + (1/2) * ((m:ℝ)^2 * (2/((m:ℝ)*((m:ℝ)-3)))) := by ring
      rw [heq]; exact hscaled
    linarith only [hsum, hfinal, hsum, hfinal]
  have hB1_lower : -(5.93 / (m:ℝ)^2) ≤ B1 := by
    have t1 : 0 ≤ P2 (d:ℝ) * (rho2 m - 1) * Coefficient.Theta2B d τ :=
      mul_nonneg (mul_nonneg hP2_0 ha0) (Real.exp_pos _).le
    have t2 : 0 ≤ P11 (d:ℝ) * (rho11 m - 1) * Coefficient.Theta11B d τ :=
      mul_nonneg (mul_nonneg hP11_0 hb0) hTheta11_0
    have t3 : 2 * (rho1 m - 1) * Covariance.thetaB d τ ≤ 2 * (rho1 m -1) * 1 :=
      mul_le_mul_of_nonneg_left hthetaB_le1 (by linarith only [he0, he0])
    rw [he_eq] at t3
    have hfinal : 2 * (1 / ((m:ℝ)*((m:ℝ)-2))) * 1 ≤ 5.93/(m:ℝ)^2 := by
      rw [mul_one, le_div_iff₀ hm2sq]
      have heq2 : 2 * (1/((m:ℝ)*((m:ℝ)-2))) * (m:ℝ)^2 = 2 * ((m:ℝ)^2 * (1/((m:ℝ)*((m:ℝ)-2)))) := by
        ring
      rw [heq2]; linarith only [hme_bound, hme_bound]
    rw [hB1_def, he_eq]; linarith only [t1, t2, t3, hfinal, t1, t2, t3, hfinal]
  have hB1_abs : |B1| ≤ 5.93 / (m:ℝ)^2 := abs_le.mpr ⟨hB1_lower, hB1_upper⟩
  rw [hsplit]
  have hfin : |B0 d τ + B1| ≤ B0 d τ + |B1| :=
    abs_le.mpr ⟨by linarith only [hB0, neg_abs_le B1, hB0.1], by linarith only [le_abs_self B1]⟩
  linarith only [hB0, hB1_abs, hfin, hfin, hB0.2, hB1_abs]

omit hd hτd in
theorem gammaB_bound (m : ℕ) (hm : 3 ≤ m) :
    |gammaB d τ m| ≤ 1 / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2 := by
  have hm3 : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm2pos : (0:ℝ) < (m:ℝ) - 2 := by linarith only [hm3]
  have hmpos : (0:ℝ) < (m:ℝ) := by linarith only [hm3]
  have hrho1 : rho1 m = 1 + 1 / ((m:ℝ) * ((m:ℝ) - 2)) := by
    unfold rho1; field_simp; ring
  have hle1 := thetaB_le_one d τ hτ
  have hge := thetaB_ge d τ
  have hpos := thetaB_pos d τ
  have hem0 : 0 ≤ 1 / ((m:ℝ) * ((m:ℝ) - 2)) := by positivity
  unfold gammaB
  rw [hrho1, abs_le]
  constructor
  · nlinarith only [hge, hpos, hem0, mul_nonneg hem0 hpos.le]
  · nlinarith only [hle1, hge, hem0, mul_le_mul_of_nonneg_left hle1 hem0]

end FirstOrderTerm
