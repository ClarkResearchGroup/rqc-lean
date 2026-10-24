import EntropyRates.Coefficient.ThirdOrder
import Mathlib.Analysis.SumIntegralComparisons
import RqcLean.Analysis.Monotone
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# Rate note 2, Corollary 4.5: the Brownian expansions (l. 413–437)

Under `d ≥ 16`, `0 < τ ≤ d/8` (so `ξ = τ/d ≤ 1/8`, `ι = 1/d ≤ 1/16`):
* `VB_bound`: `|V_B − τ²/(2d²)| ≤ 0.168(1+τ)³/d³`;
* `covB_bound`: `|Cov_B − c(τ)/d²| ≤ ((0.168ℓ_τ + 1.314)(1+τ)³ + τ³/2)/d³`;
* `dz2B_bound`: `|E_B[D̂ζ²] − τ²D(τ)/(2d²)| ≤ ((0.467ℓ_τ + 2.526)(1+τ)³ + τ³/2)/d³`;
* `EDEM_bound`: `|EDEM − D − δD/d²| ≤ K(τ)/(16d³)` (`EulerMaclaurin.EDbound`, `d ≥ 16`).

Closed forms: `D_eq_Ein` (`D = Ein − 1 + (1 − e^{−τ})/τ`), `cfun_div`, `D_div` (`c(τ)/d²` and `τ²D(τ)/(2d²)` in the
variables `ξ = τ/d`, `ι = 1/d`).

Inputs: `ThirdOrder.o3_*` (Lemma 4.4), `Covariance.covB_closed`, `dz2B_closed` (Prop. 4.1), `Covariance.abs_sigmaCov_le`
(`|σ| ≤ ℓ_τ`), and the new `sigma_add_Ein` (`0 ≤ σ + Ein ≤ τ/d`: right Riemann sum of the increasing
`g_τ`, l. 423–424; monotonicity by `Rqc.monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg`). The bridges
`FVB_eq`, `FK_eq`, `FE0c_eq`, `FE1c_eq`, `FK2_eq`, `FE0_eq`, `FE1_eq` identify the `(ξ, ι)` pieces at `(τ/d, 1/d)`.
The four bounds are **proved** here from these (glue).
-/

open Real

noncomputable section

namespace Coefficient

/-! ## `Ein`, `c`, `D` in the variables `(ξ, ι)` -/

/-- `D(τ) = Ein(τ) − 1 + (1 − e^{−τ})/τ` (definitional) -/
theorem D_eq_Ein (τ : ℝ) : EulerMaclaurin.D τ = Ein τ - 1 + (1 - exp (-τ)) / τ := rfl

/-- `c(τ)/d² = (ξ²/2)Ein + ξ²/4 + ξι − ι²/2 + e^{−τ}(ι² − ξι)/2` -/
theorem cfun_div (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) :
    cfun τ / (d : ℝ) ^ 2 = (τ / d) ^ 2 / 2 * Ein τ + (τ / d) ^ 2 / 4 + τ / d * (1 / d)
      - (1 / (d : ℝ)) ^ 2 / 2 + exp (-τ) * ((1 / (d : ℝ)) ^ 2 - τ / d * (1 / d)) / 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold cfun; field_simp; try ring

/-- `τ²D(τ)/(2d²) = (ξ²/2)Ein − ξ²/2 + ξι/2 − e^{−τ}ξι/2` (`τ ≠ 0`) -/
theorem D_div (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : τ ≠ 0) :
    τ ^ 2 * EulerMaclaurin.D τ / (2 * (d : ℝ) ^ 2)
      = (τ / d) ^ 2 / 2 * Ein τ - (τ / d) ^ 2 / 2 + τ / d * (1 / d) / 2
        - exp (-τ) * (τ / d * (1 / d)) / 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [D_eq_Ein]; field_simp; try ring

/-- `0 ≤ σ + Ein(τ) ≤ τ/d`: `σ = (1/d)Σ_{i≤d} g_τ(i/d)` is the right Riemann sum of `g_τ` on `[0,1]`,
`g_τ` is increasing (`g_τ′(v) = v⁻²[1 − e^{−τv}(1+τv)] ≥ 0`), so `0 ≤ σ − ∫₀¹g_τ ≤ (g_τ(1) − g_τ(0))/d
= (e^{−τ} − 1 + τ)/d ≤ τ/d` (l. 423–424). -/
theorem sigma_add_Ein (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < τ) :
    0 ≤ Covariance.sigmaCov d τ + Ein τ ∧ Covariance.sigmaCov d τ + Ein τ ≤ τ / d := by
  have hD0 : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hDne : (d : ℝ) ≠ 0 := hD0.ne'
  -- `g_τ` is monotone (increasing) on `[0,1]`: `g_τ' = g1 τ ≥ 0` there.
  have hgmono : MonotoneOn (EulerMaclaurin.g τ) (Set.Icc (0 : ℝ) 1) := by
    refine Rqc.monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg (f' := EulerMaclaurin.g1 τ)
      (EulerMaclaurin.contDiff_g τ (n := 0)).continuous.continuousOn
      (fun x hx0 _ => EulerMaclaurin.hasDerivAt_g0 τ hx0.ne') fun x hx0 hx1 => ?_
    unfold EulerMaclaurin.g1
    refine div_nonneg ?_ (sq_nonneg x)
    have h1 : 1 + τ * x ≤ exp (τ * x) := by linarith [add_one_le_exp (τ * x)]
    have h2 : exp (-τ * x) * (1 + τ * x) ≤ exp (-τ * x) * exp (τ * x) :=
      mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    have h3 : exp (-τ * x) * exp (τ * x) = 1 := by
      rw [← exp_add]
      have h0 : -τ * x + τ * x = 0 := by ring
      rw [h0, exp_zero]
    linarith
  -- the rescaled function `x ↦ g_τ(x/d)` is monotone on `[0,d]`
  have hFmono : MonotoneOn (fun x : ℝ => EulerMaclaurin.g τ (x / (d : ℝ)))
      (Set.Icc (0 : ℝ) (0 + (d : ℝ))) := by
    intro x hx y hy hxy
    have hxd : x ≤ (d : ℝ) := by simpa using hx.2
    have hyd : y ≤ (d : ℝ) := by simpa using hy.2
    have hx' : x / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx.1 hD0.le, (div_le_one hD0).2 hxd⟩
    have hy' : y / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hy.1 hD0.le, (div_le_one hD0).2 hyd⟩
    exact hgmono hx' hy' (div_le_div_of_nonneg_right hxy hD0.le)
  have hSumLeInt := MonotoneOn.sum_le_integral hFmono
  have hIntLeSum := MonotoneOn.integral_le_sum hFmono
  simp only [zero_add] at hSumLeInt hIntLeSum
  -- the integral of the rescaled function is `−d · Ein(τ)`
  have hint_eq : (∫ x in (0 : ℝ)..(d : ℝ), EulerMaclaurin.g τ (x / (d : ℝ)))
      = -((d : ℝ) * Ein τ) := by
    rw [intervalIntegral.integral_comp_div (EulerMaclaurin.g τ) hDne, zero_div, div_self hDne,
      smul_eq_mul]
    unfold Ein
    ring
  rw [hint_eq] at hSumLeInt hIntLeSum
  set sumL : ℝ := ∑ i ∈ Finset.range d, EulerMaclaurin.g τ ((i : ℝ) / (d : ℝ)) with hsumLdef
  set sumR : ℝ := ∑ i ∈ Finset.range d, EulerMaclaurin.g τ (((i + 1 : ℕ) : ℝ) / (d : ℝ))
    with hsumRdef
  -- telescoping: `sumR − sumL = g_τ(1) − g_τ(0)`
  have htel : sumR - sumL
      = EulerMaclaurin.g τ ((d : ℝ) / (d : ℝ)) - EulerMaclaurin.g τ (((0 : ℕ) : ℝ) / (d : ℝ)) := by
    have h0 := Finset.sum_range_sub (fun i => EulerMaclaurin.g τ ((i : ℝ) / (d : ℝ))) d
    rw [Finset.sum_sub_distrib] at h0
    exact h0
  have hφd : EulerMaclaurin.g τ ((d : ℝ) / (d : ℝ)) = exp (-τ) - 1 := by
    have h1 : -τ * 1 = -τ := by ring
    rw [div_self hDne, EulerMaclaurin.g_of_ne (one_ne_zero : (1 : ℝ) ≠ 0), h1, div_one]
  have hφ0 : EulerMaclaurin.g τ (((0 : ℕ) : ℝ) / (d : ℝ)) = -τ := by
    rw [Nat.cast_zero, zero_div, EulerMaclaurin.g_zero]
  rw [hφd, hφ0] at htel
  -- `sumR = d · σ` (reindex `range d` shifted by one to `Icc 1 d`)
  have hIccIco : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hshift : sumR = (d : ℝ) * Covariance.sigmaCov d τ := by
    rw [hsumRdef]
    have heq : (d : ℝ) * Covariance.sigmaCov d τ
        = ∑ i ∈ Finset.Icc 1 d, EulerMaclaurin.g τ ((i : ℝ) / (d : ℝ)) := by
      unfold Covariance.sigmaCov
      rw [← mul_assoc, mul_one_div_cancel hDne, one_mul]
    rw [heq, hIccIco, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    push_cast
    ring
  rw [hshift] at htel hIntLeSum
  -- assemble the two bounds from `hSumLeInt`, `hIntLeSum`, `htel`
  have hExpand : (d : ℝ) * (Covariance.sigmaCov d τ + Ein τ)
      = (d : ℝ) * Covariance.sigmaCov d τ + (d : ℝ) * Ein τ := by ring
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have hneg : (d : ℝ) * (Covariance.sigmaCov d τ + Ein τ) < 0 := mul_neg_of_pos_of_neg hD0 h
    rw [hExpand] at hneg
    linarith [hIntLeSum]
  · have hexple : exp (-τ) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hfin : (d : ℝ) * (Covariance.sigmaCov d τ + Ein τ) ≤ τ := by
      rw [hExpand]
      linarith [hSumLeInt, htel, hexple]
    rw [le_div_iff₀' hD0]
    exact hfin

/-! ## Bridges to the `(ξ, ι)` pieces -/

section bridges

variable (d : ℕ) (τ : ℝ)

theorem FVB_eq : ThirdOrder.FVB (τ / d) (1 / d) = VBf d (τ / d) := by
  unfold ThirdOrder.FVB; rw [one_div_one_div]

theorem FK_eq : ThirdOrder.FK (τ / d) (1 / d) = Covariance.Kcov d τ / (d : ℝ) ^ 2 := by
  unfold ThirdOrder.FK; rw [one_div_one_div, ← Kcov_eq]; ring

theorem FE0c_eq : ThirdOrder.FE0c (τ / d) (1 / d) = Covariance.E0cov d τ / (d : ℝ) ^ 2 := by
  unfold ThirdOrder.FE0c; rw [one_div_one_div, ← E0cov_eq]; ring

theorem FE1c_eq : ThirdOrder.FE1c (τ / d) (1 / d) = Covariance.E1cov d τ / (d : ℝ) ^ 2 := by
  unfold ThirdOrder.FE1c; rw [one_div_one_div, ← E1cov_eq]; ring

theorem FK2_eq : ThirdOrder.FK2 (τ / d) (1 / d) = K2f d (τ / d) := by
  unfold ThirdOrder.FK2; rw [one_div_one_div]

theorem FE0_eq : ThirdOrder.FE0 (τ / d) (1 / d) = E0f d (τ / d) := by
  unfold ThirdOrder.FE0; rw [one_div_one_div]

theorem FE1_eq : ThirdOrder.FE1 (τ / d) (1 / d) = E1f d (τ / d) := by
  unfold ThirdOrder.FE1; rw [one_div_one_div]

end bridges

/-! ## Corollary 4.5 -/

section cor

variable (d : ℕ) (hd : 16 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτd : τ ≤ d / 8)
include hd hτ hτd

private theorem box : 0 < τ / d ∧ τ / d ≤ 1 / 8 ∧ 0 < 1 / (d : ℝ) ∧ 1 / (d : ℝ) ≤ 1 / 16 := by
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  refine ⟨div_pos hτ hd0, ?_, by positivity, ?_⟩
  · rw [div_le_iff₀ hd0]; linarith
  · rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith

omit hτ hτd in
private theorem cube : (τ / d + 1 / d) ^ 3 = (1 + τ) ^ 3 / (d : ℝ) ^ 3 := by
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp; try ring

theorem VB_bound : |VBf d (τ / d) - τ ^ 2 / (2 * (d : ℝ) ^ 2)| ≤ 0.168 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := box d hd τ hτ hτd
  have h := ThirdOrder.o3_VB h1 h2 h3 h4
  rw [FVB_eq d τ, cube d hd τ] at h
  have e : (τ / d) ^ 2 / 2 = τ ^ 2 / (2 * (d : ℝ) ^ 2) := by ring
  rw [e] at h
  calc _ ≤ _ := h
    _ = _ := by ring

theorem covB_bound :
    |Covariance.covB d τ - cfun τ / (d : ℝ) ^ 2|
      ≤ ((0.168 * ellT τ + 1.314) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := box d hd τ hτ hτd
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hK := ThirdOrder.o3_K h1 h2 h3 h4
  have hE0 := ThirdOrder.o3_E0c h1 h2 h3 h4
  have hE1 := ThirdOrder.o3_E1c h1 h2 h3 h4
  rw [FK_eq d τ, cube d hd τ] at hK
  rw [FE0c_eq d τ, cube d hd τ] at hE0
  rw [FE1c_eq d τ, cube d hd τ] at hE1
  have hc := Covariance.covB_closed d (by omega) τ hτ
  have hσ : |Covariance.sigmaCov d τ| ≤ ellT τ := Covariance.abs_sigmaCov_le d hd τ hτ hτd
  obtain ⟨hSE0, hSE1⟩ := sigma_add_Ein d (by omega) τ hτ
  have hcf := cfun_div d (by omega) τ
  set s := Covariance.sigmaCov d τ
  set E := Ein τ
  set u := exp (-τ) with hu
  have hu0 : 0 < u := exp_pos _
  have hu1 : u ≤ 1 := exp_le_one_iff.2 (by linarith)
  set X := Covariance.Kcov d τ / (d : ℝ) ^ 2
  set Y0 := Covariance.E0cov d τ / (d : ℝ) ^ 2
  set Y1 := Covariance.E1cov d τ / (d : ℝ) ^ 2
  have hcov : Covariance.covB d τ = X * s + Y0 + u * Y1 := by
    have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    have : Covariance.covB d τ = ((d : ℝ) ^ 2 * Covariance.covB d τ) / (d : ℝ) ^ 2 := by field_simp
    rw [this, hc]; simp only [X, Y0, Y1]; field_simp
  have key : Covariance.covB d τ - cfun τ / (d : ℝ) ^ 2
      = (X - -((τ / d) ^ 2 / 2)) * s - (τ / d) ^ 2 / 2 * (s + E)
        + (Y0 - ((τ / d) ^ 2 / 4 + τ / d * (1 / d) - (1 / (d : ℝ)) ^ 2 / 2))
        + u * (Y1 - ((1 / (d : ℝ)) ^ 2 - τ / d * (1 / d)) / 2) := by
    rw [hcov, hcf]; ring
  rw [key]
  have hC0 : 0 ≤ (1 + τ) ^ 3 / (d : ℝ) ^ 3 := by positivity
  have b1 : |(X - -((τ / d) ^ 2 / 2)) * s| ≤ 0.168 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) * ellT τ := by
    rw [abs_mul]; exact mul_le_mul hK hσ (abs_nonneg _) (by positivity)
  have b2 : |(τ / d) ^ 2 / 2 * (s + E)| ≤ τ ^ 3 / 2 / (d : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    calc (τ / d) ^ 2 / 2 * (s + E) ≤ (τ / d) ^ 2 / 2 * (τ / d) :=
          mul_le_mul_of_nonneg_left hSE1 (by positivity)
      _ = τ ^ 3 / 2 / (d : ℝ) ^ 3 := by ring
  have b3 : |u * (Y1 - ((1 / (d : ℝ)) ^ 2 - τ / d * (1 / d)) / 2)| ≤ 0.332 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by
    rw [abs_mul, abs_of_pos hu0]
    calc u * |Y1 - ((1 / (d : ℝ)) ^ 2 - τ / d * (1 / d)) / 2|
        ≤ 1 * |Y1 - ((1 / (d : ℝ)) ^ 2 - τ / d * (1 / d)) / 2| :=
          mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hE1
  have tri : ∀ a b c e : ℝ, |a - b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e => by
    calc |a - b + c + e| ≤ |a - b + c| + |e| := abs_add_le _ _
      _ ≤ |a - b| + |c| + |e| := by gcongr; exact abs_add_le _ _
      _ ≤ |a| + |b| + |c| + |e| := by gcongr; exact abs_sub _ _
  refine (tri _ _ _ _).trans ?_
  have hfin : ((0.168 * ellT τ + 1.314) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
      = 0.168 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) * ellT τ + τ ^ 3 / 2 / (d : ℝ) ^ 3
        + 0.982 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) + 0.332 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by ring
  rw [hfin]
  have hE0' : |Y0 - ((τ / d) ^ 2 / 4 + τ / d * (1 / d) - (1 / (d : ℝ)) ^ 2 / 2)|
      ≤ 0.982 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by
    calc _ ≤ _ := hE0
      _ = _ := by ring
  linarith

theorem dz2B_bound :
    |dz2B d τ - τ ^ 2 * EulerMaclaurin.D τ / (2 * (d : ℝ) ^ 2)|
      ≤ ((0.467 * ellT τ + 2.526) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := box d hd τ hτ hτd
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hK := ThirdOrder.o3_K2 h1 h2 h3 h4
  have hE0 := ThirdOrder.o3_E0 h1 h2 h3 h4
  have hE1 := ThirdOrder.o3_E1 h1 h2 h3 h4
  rw [FK2_eq d τ, cube d hd τ] at hK
  rw [FE0_eq d τ, cube d hd τ] at hE0
  rw [FE1_eq d τ, cube d hd τ] at hE1
  have hc := dz2B_closed d (by omega) τ hτ
  have hσ : |Covariance.sigmaCov d τ| ≤ ellT τ := Covariance.abs_sigmaCov_le d hd τ hτ hτd
  obtain ⟨hSE0, hSE1⟩ := sigma_add_Ein d (by omega) τ hτ
  have hDd := D_div d (by omega) τ hτ.ne'
  set s := Covariance.sigmaCov d τ
  set E := Ein τ
  set u := exp (-τ) with hu
  have hu0 : 0 < u := exp_pos _
  have hu1 : u ≤ 1 := exp_le_one_iff.2 (by linarith)
  set X := K2f d (τ / d)
  set Y0 := E0f d (τ / d)
  set Y1 := E1f d (τ / d)
  have key : dz2B d τ - τ ^ 2 * EulerMaclaurin.D τ / (2 * (d : ℝ) ^ 2)
      = (X - -((τ / d) ^ 2 / 2)) * s - (τ / d) ^ 2 / 2 * (s + E)
        + (Y0 - (τ / d * (1 / d) - (τ / d) ^ 2) / 2) + u * (Y1 - -(τ / d * (1 / d) / 2)) := by
    rw [hc, hDd]; ring
  rw [key]
  have b1 : |(X - -((τ / d) ^ 2 / 2)) * s| ≤ 0.467 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) * ellT τ := by
    rw [abs_mul]; exact mul_le_mul hK hσ (abs_nonneg _) (by positivity)
  have b2 : |(τ / d) ^ 2 / 2 * (s + E)| ≤ τ ^ 3 / 2 / (d : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    calc (τ / d) ^ 2 / 2 * (s + E) ≤ (τ / d) ^ 2 / 2 * (τ / d) :=
          mul_le_mul_of_nonneg_left hSE1 (by positivity)
      _ = τ ^ 3 / 2 / (d : ℝ) ^ 3 := by ring
  have b3 : |u * (Y1 - -(τ / d * (1 / d) / 2))| ≤ 0.670 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by
    rw [abs_mul, abs_of_pos hu0]
    calc u * |Y1 - -(τ / d * (1 / d) / 2)| ≤ 1 * |Y1 - -(τ / d * (1 / d) / 2)| :=
          mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hE1
  have tri : ∀ a b c e : ℝ, |a - b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e => by
    calc |a - b + c + e| ≤ |a - b + c| + |e| := abs_add_le _ _
      _ ≤ |a - b| + |c| + |e| := by gcongr; exact abs_add_le _ _
      _ ≤ |a| + |b| + |c| + |e| := by gcongr; exact abs_sub _ _
  refine (tri _ _ _ _).trans ?_
  have hfin : ((0.467 * ellT τ + 2.526) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
      = 0.467 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) * ellT τ + τ ^ 3 / 2 / (d : ℝ) ^ 3
        + 1.856 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) + 0.670 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by ring
  rw [hfin]
  linarith

omit hτd in
theorem EDEM_bound :
    |EulerMaclaurin.EDEM τ d - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2|
      ≤ EulerMaclaurin.K τ / (16 * (d : ℝ) ^ 3) := by
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h := EulerMaclaurin.EDbound τ hτ d (by omega)
  have hK0 : 0 ≤ EulerMaclaurin.K τ := by
    unfold EulerMaclaurin.K
    have : 0 ≤ 1 - exp (-τ) := by linarith [exp_le_one_iff.2 (by linarith : -τ ≤ 0)]
    positivity
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (16 : ℝ) * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hdR (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3); nlinarith
  exact mul_le_mul_of_nonneg_left this hK0

end cor

end Coefficient
