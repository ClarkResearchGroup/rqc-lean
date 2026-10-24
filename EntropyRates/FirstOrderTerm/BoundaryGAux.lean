import EntropyRates.Coefficient.BrownianComparison
import ExactEntropy.Tools.PowerSumBounds
import EntropyRates.Coefficient.Deriv3
import EntropyRates.FirstOrderTerm.Sums
import ExactEntropy.Tools.EulerMaclaurinKernel
import RqcLean.Spectral.PowerSums

/-!
# Helpers for `FirstOrderTerm/BoundaryG.lean` (rate note 3, §7, groups `G_A, G_B, G_C`)

Scalar lemmas (`bg_pow`: rate_note2 Lemma 6.1 with an error bound; `bg_delta`; `bg_deriv`: the split
`tζ^{t−1}Φ − τℓe^{τL} = tζ^{t−1}(Φ − κℓ) + τℓ(ζ^{t−1} − e^{τL})`; `bg_GA_scalar`, `bg_GB_scalar`: one group
evaluated; `bg_H`: harmonic weights; `bg_dims`: Weyl dimensions) and `bg_zetas` (the three partition values
of `d = k + 3` from `Coefficient.zeta_deg3_err`).
-/

open Real

noncomputable section

namespace FirstOrderTerm

/-! ## Scalar helpers -/

/-- `e^x ≤ 1/(1−a)` for `0 ≤ x ≤ a < 1` -/
theorem bg_exp_le {x a : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) (ha : a < 1) : exp x ≤ 1 / (1 - a) := by
  refine (Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)).trans ?_
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Lemma 6.1 of rate_note2 with an upper bound `Eb` on the error and `δ ≤ δb` -/
theorem bg_pow {ζ κ L Eb δb : ℝ} (t : ℕ) (hE : |ζ - (1 + κ * L)| ≤ Eb) (hs : |κ * L| + Eb ≤ 1 / 2)
    (hδ : (t : ℝ) * (Eb + (|κ * L| + Eb) ^ 2) ≤ δb) :
    |ζ ^ t - exp (κ * t * L)| ≤ exp (κ * t * L) * (δb * exp δb) := by
  set e := ζ - (1 + κ * L) with he
  have hζ : ζ = 1 + κ * L + e := by rw [he]; ring
  have he0 : 0 ≤ |e| := abs_nonneg e
  have h := Coefficient.pow_sub_exp_le (κ := κ) (L := L) (e := e) t (by linarith)
  rw [← hζ] at h
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : (|κ * L| + |e|) ^ 2 ≤ (|κ * L| + Eb) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hδ' : (t : ℝ) * (|e| + (|κ * L| + |e|) ^ 2) ≤ δb :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) ht0) hδ
  have hδ0 : 0 ≤ (t : ℝ) * (|e| + (|κ * L| + |e|) ^ 2) := by positivity
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hδ' (exp_le_exp.2 hδ') (exp_pos _).le (hδ0.trans hδ')) (exp_pos _).le

/-- `t(a_q qκ/D² + (|κL| + a_q qκ/D²)²) ≤ (κt/D²)(a_q q + a_κ κ)` when `D²(|L| + a_q q/D²)² ≤ a_κ` -/
theorem bg_delta {t κ L q D aq aκ : ℝ} (ht : 0 ≤ t) (hκ : 0 ≤ κ) (hD : 0 < D)
    (h : D ^ 2 * (|L| + aq * q / D ^ 2) ^ 2 ≤ aκ) :
    t * (aq * q * κ / D ^ 2 + (|κ * L| + aq * q * κ / D ^ 2) ^ 2)
      ≤ κ * t / D ^ 2 * (aq * q + aκ * κ) := by
  have e1 : |κ * L| + aq * q * κ / D ^ 2 = κ * (|L| + aq * q / D ^ 2) := by
    rw [abs_mul, abs_of_nonneg hκ]; ring
  rw [e1]
  have h2 : (|L| + aq * q / D ^ 2) ^ 2 ≤ aκ / D ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : t * (κ * (|L| + aq * q / D ^ 2)) ^ 2 ≤ t * κ ^ 2 * (aκ / D ^ 2) := by
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : κ * t / D ^ 2 * (aq * q + aκ * κ) = t * (aq * q * κ / D ^ 2) + t * κ ^ 2 * (aκ / D ^ 2) := by
    field_simp
  rw [e2, mul_add]; linarith

/-- the derivative-term split: `tζ^{t−1}Φ − κtℓE = tζ^{t−1}(Φ − κℓ) + κtℓ(ζ^{t−1} − E)`, `E = e^{κtL}` -/
theorem bg_deriv {t : ℕ} (ht : 1 ≤ t) {ζ Φ κ ℓ E Δ : ℝ} (hζ : 0 < ζ) (hE0 : 0 ≤ E)
    (hX : |ζ ^ t - E| ≤ E * Δ) :
    |t * ζ ^ (t - 1) * Φ - κ * t * ℓ * E|
      ≤ E / ζ * ((1 + Δ) * (t * |Φ - κ * ℓ|) + |κ * t * ℓ| * (Δ + |1 - ζ|)) := by
  set P := ζ ^ (t - 1) with hP
  have hPt : ζ ^ t = P * ζ := by rw [hP, ← pow_succ]; congr 1; omega
  rw [hPt] at hX
  have hP0 : 0 ≤ P := by positivity
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hPup : P ≤ E / ζ * (1 + Δ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hζ]
    have := (abs_le.mp hX).2; nlinarith
  have hPE : |P - E| ≤ E / ζ * (Δ + |1 - ζ|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hζ]
    have e : (P - E) * ζ = (P * ζ - E) + E * (1 - ζ) := by ring
    have h1 : |P - E| * ζ = |(P - E) * ζ| := by rw [abs_mul, abs_of_pos hζ]
    rw [h1, e]
    calc |P * ζ - E + E * (1 - ζ)| ≤ |P * ζ - E| + |E * (1 - ζ)| := abs_add_le _ _
      _ ≤ E * Δ + E * |1 - ζ| := by rw [abs_mul, abs_of_nonneg hE0]; linarith
      _ = E * (Δ + |1 - ζ|) := by ring
  have e : (t : ℝ) * P * Φ - κ * t * ℓ * E = t * P * (Φ - κ * ℓ) + κ * t * ℓ * (P - E) := by ring
  rw [e]
  calc |(t : ℝ) * P * (Φ - κ * ℓ) + κ * t * ℓ * (P - E)|
      ≤ |(t : ℝ) * P * (Φ - κ * ℓ)| + |κ * t * ℓ * (P - E)| := abs_add_le _ _
    _ = P * (t * |Φ - κ * ℓ|) + |κ * t * ℓ| * |P - E| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hP0, abs_mul]; ring
    _ ≤ E / ζ * (1 + Δ) * (t * |Φ - κ * ℓ|) + |κ * t * ℓ| * (E / ζ * (Δ + |1 - ζ|)) := by
        gcongr
    _ = E / ζ * ((1 + Δ) * (t * |Φ - κ * ℓ|) + |κ * t * ℓ| * (Δ + |1 - ζ|)) := by ring

/-- one partition group of `G_A`: `|W| |ζ^t − e^{τL}| ≤ n H_w e^{τL} Δ` evaluated -/
theorem bg_GA_scalar {n Hw E Δ X τ D q κ ε cn cnq cE aq aκ fe Hq He : ℝ}
    (hD : 16 ≤ D) (hτ0 : 0 ≤ τ) (hτ : τ ≤ D / 8) (hq0 : 0 ≤ q) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1.004 * ε ^ 2) (hn0 : 0 ≤ n) (hn : n ≤ cn * D ^ 3) (hnq : n * aq ≤ cnq * D ^ 3)
    (hHw0 : 0 ≤ Hw) (hHq : Hw ≤ Hq) (hHe : Hw ≤ He * D) (hE0 : 0 ≤ E) (hE : E ≤ cE)
    (hΔ0 : 0 ≤ Δ) (hX : X ≤ E * Δ) (hΔ : Δ ≤ fe * (τ / D ^ 2 * (aq * q + aκ * κ)))
    (hfe : 0 ≤ fe) (haq : 0 ≤ aq) (haκ : 0 ≤ aκ) :
    n * Hw * X ≤ D ^ 3 * (τ * q / D ^ 2 * (cnq * cE * fe * Hq)
      + ε ^ 2 * (cn * He * cE * fe * aκ * 1.004 / 8)) := by
  have hD0 : 0 < D := by linarith only [hD]
  have hs0 : 0 ≤ τ / D ^ 2 := by positivity
  have hnH : 0 ≤ n * Hw := mul_nonneg hn0 hHw0
  have hcE : 0 ≤ cE := hE0.trans hE
  have h1 : n * Hw * X ≤ n * Hw * (cE * (fe * (τ / D ^ 2 * (aq * q + aκ * κ)))) := by
    apply mul_le_mul_of_nonneg_left _ hnH
    exact hX.trans (mul_le_mul hE hΔ hΔ0 hcE)
  have e1 : n * Hw * (cE * (fe * (τ / D ^ 2 * (aq * q + aκ * κ))))
      = cE * fe * ((n * aq) * Hw * (τ * q / D ^ 2)) + cE * fe * aκ * (n * Hw * (τ / D ^ 2) * κ) := by
    ring
  have hcn0 : 0 ≤ cn := by
    rcases le_or_gt 0 cn with h | h
    · exact h
    · have : cn * D ^ 3 < 0 := mul_neg_of_neg_of_pos h (by positivity)
      linarith only [hn0, hn, this]
  have hHe0 : 0 ≤ He := by
    rcases le_or_gt 0 He with h | h
    · exact h
    · have : He * D < 0 := mul_neg_of_neg_of_pos h hD0
      linarith only [hHw0, hHe, this]
  have hsq : 0 ≤ τ * q / D ^ 2 := by positivity
  have hA : (n * aq) * Hw * (τ * q / D ^ 2) ≤ (cnq * D ^ 3) * Hq * (τ * q / D ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hnq hHq hHw0 ((mul_nonneg hn0 haq).trans hnq)) hsq
  have hDs : D * (τ / D ^ 2) ≤ 1 / 8 := by
    rw [show D * (τ / D ^ 2) = τ / D by field_simp, div_le_iff₀ hD0]; linarith only [hτ]
  have hB : n * Hw * (τ / D ^ 2) * κ ≤ (cn * D ^ 3) * (He * D) * (τ / D ^ 2) * (1.004 * ε ^ 2) := by
    have h1 : n * Hw ≤ (cn * D ^ 3) * (He * D) := mul_le_mul hn hHe hHw0 (hn0.trans hn)
    have h2 : n * Hw * (τ / D ^ 2) ≤ (cn * D ^ 3) * (He * D) * (τ / D ^ 2) :=
      mul_le_mul_of_nonneg_right h1 hs0
    exact mul_le_mul h2 hκ hκ0 (by positivity)
  have hB' : (cn * D ^ 3) * (He * D) * (τ / D ^ 2) * (1.004 * ε ^ 2)
      ≤ D ^ 3 * (ε ^ 2 * (cn * He * 1.004 / 8)) := by
    have e : (cn * D ^ 3) * (He * D) * (τ / D ^ 2) * (1.004 * ε ^ 2)
        = D ^ 3 * (cn * He * 1.004 * ε ^ 2) * (D * (τ / D ^ 2)) := by ring
    rw [e]
    have hc : 0 ≤ D ^ 3 * (cn * He * 1.004 * ε ^ 2) := by positivity
    calc D ^ 3 * (cn * He * 1.004 * ε ^ 2) * (D * (τ / D ^ 2))
        ≤ D ^ 3 * (cn * He * 1.004 * ε ^ 2) * (1 / 8) := mul_le_mul_of_nonneg_left hDs hc
      _ = D ^ 3 * (ε ^ 2 * (cn * He * 1.004 / 8)) := by ring
  have hcf : 0 ≤ cE * fe := mul_nonneg hcE hfe
  have hcfa : 0 ≤ cE * fe * aκ := mul_nonneg hcf haκ
  calc n * Hw * X ≤ _ := h1
    _ = _ := e1
    _ ≤ cE * fe * ((cnq * D ^ 3) * Hq * (τ * q / D ^ 2))
        + cE * fe * aκ * (D ^ 3 * (ε ^ 2 * (cn * He * 1.004 / 8))) := by
        have := mul_le_mul_of_nonneg_left hA hcf
        have := mul_le_mul_of_nonneg_left (hB.trans hB') hcfa
        linarith
    _ = _ := by ring

/-- one derivative group of `G_B` (after `bg_deriv`) evaluated -/
theorem bg_GB_scalar {n M Δ P Lb O τ D q κ ε cn cnq cM c r lb aq aκ o fe : ℝ}
    (hD : 16 ≤ D) (hτ0 : 0 ≤ τ) (hτ : τ ≤ D / 8) (hq0 : 0 ≤ q) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1.004 * ε ^ 2) (hn0 : 0 ≤ n) (hn : n ≤ cn * D ^ 3) (hnq : n * aq ≤ cnq * D ^ 3)
    (hM0 : 0 ≤ M) (hM : M ≤ cM) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ fe * (τ / D ^ 2 * (aq * q + aκ * κ)))
    (hΔs : Δ ≤ 0.0008) (hP0 : 0 ≤ P) (hP : P ≤ c * (τ * q / D ^ 2) + r * ε ^ 2 * (τ / D))
    (hL0 : 0 ≤ Lb) (hL : Lb ≤ lb * (τ / D)) (hO0 : 0 ≤ O) (hO : O ≤ o * κ / D)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hlb : 0 ≤ lb) (haq : 0 ≤ aq) (haκ : 0 ≤ aκ) (ho : 0 ≤ o)
    (hfe : 0 ≤ fe) :
    n * (M * ((1 + Δ) * P + Lb * (Δ + O)))
      ≤ D ^ 3 * (τ * q / D ^ 2 * (cM * (cn * 1.0008 * c + cnq * lb / 8 * fe))
        + ε ^ 2 * (cM * cn * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16)))) := by
  have hD0 : 0 < D := by linarith only [hD]
  have hs0 : 0 ≤ τ / D := by positivity
  have hs : τ / D ≤ 1 / 8 := by rw [div_le_iff₀ hD0]; linarith only [hτ]
  have hu0 : 0 ≤ τ / D ^ 2 := by positivity
  have hu : τ / D ^ 2 ≤ 1 / 128 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hD, hτ]
  have hsq : 0 ≤ τ * q / D ^ 2 := by positivity
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hcn0 : 0 ≤ cn := by
    rcases le_or_gt 0 cn with h | h
    · exact h
    · have : cn * D ^ 3 < 0 := mul_neg_of_neg_of_pos h (by positivity)
      linarith only [hn0, hn, this]
  have hcnq0 : 0 ≤ cnq := by
    rcases le_or_gt 0 cnq with h | h
    · exact h
    · have : cnq * D ^ 3 < 0 := mul_neg_of_neg_of_pos h (by positivity)
      nlinarith only [hn0, hnq, haq, this, mul_nonneg hn0 haq]
  have hcM : 0 ≤ cM := hM0.trans hM
  -- the inner bracket
  have B1 : (1 + Δ) * P ≤ 1.0008 * (c * (τ * q / D ^ 2)) + 1.0008 * r / 8 * ε ^ 2 := by
    have h1 : P ≤ c * (τ * q / D ^ 2) + r * ε ^ 2 * (1 / 8) :=
      hP.trans (by have := mul_le_mul_of_nonneg_left hs (mul_nonneg hr hε2); linarith only [this])
    have h2 := mul_le_mul (by linarith only [hΔs] : 1 + Δ ≤ 1.0008) h1 hP0 (by norm_num)
    linarith only [h2]
  have hLb8 : Lb ≤ lb / 8 := hL.trans (by have := mul_le_mul_of_nonneg_left hs hlb; linarith only [this])
  have B2 : Lb * Δ ≤ lb / 8 * fe * aq * (τ * q / D ^ 2)
      + lb / 8 * fe * aκ * 1.004 / 128 * ε ^ 2 := by
    have h1 : Lb * Δ ≤ lb / 8 * (fe * (τ / D ^ 2 * (aq * q + aκ * κ))) :=
      mul_le_mul hLb8 hΔ hΔ0 (by positivity)
    have h2 : τ / D ^ 2 * κ ≤ 1 / 128 * (1.004 * ε ^ 2) := mul_le_mul hu hκ hκ0 (by norm_num)
    have e : lb / 8 * (fe * (τ / D ^ 2 * (aq * q + aκ * κ)))
        = lb / 8 * fe * aq * (τ * q / D ^ 2) + lb / 8 * fe * aκ * (τ / D ^ 2 * κ) := by ring
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ lb / 8 * fe * aκ)
    linarith only [h1, e, h3]
  have B3 : Lb * O ≤ lb / 8 * o * 1.004 / 16 * ε ^ 2 := by
    have h1 : O ≤ o * (1.004 * ε ^ 2) / 16 := by
      refine hO.trans ?_
      rw [div_le_div_iff₀ hD0 (by norm_num)]
      have := mul_le_mul_of_nonneg_left hκ ho
      nlinarith only [hD, hκ0, ho, this, mul_nonneg ho hκ0]
    have := mul_le_mul hLb8 h1 hO0 (by positivity)
    linarith only [this]
  have hI0 : 0 ≤ (1 + Δ) * P + Lb * (Δ + O) := by positivity
  have hI : (1 + Δ) * P + Lb * (Δ + O)
      ≤ 1.0008 * c * (τ * q / D ^ 2) + lb / 8 * fe * aq * (τ * q / D ^ 2)
        + ε ^ 2 * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16)) := by
    have e : Lb * (Δ + O) = Lb * Δ + Lb * O := by ring
    rw [e]; nlinarith only [B1, B2, B3]
  have hMI : M * ((1 + Δ) * P + Lb * (Δ + O))
      ≤ cM * (1.0008 * c * (τ * q / D ^ 2) + lb / 8 * fe * aq * (τ * q / D ^ 2)
        + ε ^ 2 * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16))) :=
    mul_le_mul hM hI hI0 hcM
  have e : n * (cM * (1.0008 * c * (τ * q / D ^ 2) + lb / 8 * fe * aq * (τ * q / D ^ 2)
        + ε ^ 2 * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16))))
      = cM * (1.0008 * c * (τ * q / D ^ 2)) * n + cM * (lb / 8 * fe * (τ * q / D ^ 2)) * (n * aq)
        + cM * (ε ^ 2 * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16))) * n := by
    ring
  have k1 : 0 ≤ cM * (1.0008 * c * (τ * q / D ^ 2)) := by positivity
  have k2 : 0 ≤ cM * (lb / 8 * fe * (τ * q / D ^ 2)) := by positivity
  have k3 : 0 ≤ cM * (ε ^ 2 * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16))) := by
    positivity
  calc n * (M * ((1 + Δ) * P + Lb * (Δ + O)))
      ≤ n * (cM * (1.0008 * c * (τ * q / D ^ 2) + lb / 8 * fe * aq * (τ * q / D ^ 2)
        + ε ^ 2 * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16)))) :=
        mul_le_mul_of_nonneg_left hMI hn0
    _ = _ := e
    _ ≤ cM * (1.0008 * c * (τ * q / D ^ 2)) * (cn * D ^ 3)
        + cM * (lb / 8 * fe * (τ * q / D ^ 2)) * (cnq * D ^ 3)
        + cM * (ε ^ 2 * (1.0008 * r / 8 + lb / 8 * (fe * aκ * 1.004 / 128 + o * 1.004 / 16)))
          * (cn * D ^ 3) := by
        have := mul_le_mul_of_nonneg_left hn k1
        have := mul_le_mul_of_nonneg_left hnq k2
        have := mul_le_mul_of_nonneg_left hn k3
        linarith
    _ = _ := by ring

/-- the power estimate of one partition group: `|ζ^t − e^{κtL}| ≤ e^{κtL} Δ`,
`Δ ≤ fe (κt/D²)(a_q q + a_κ κ)`, `Δ ≤ 0.0008`, `fe = 1/(1 − 0.0007)` -/
theorem bg_group {ζ κ L q D aq aκ : ℝ} (t : ℕ) (hD : 16 ≤ D) (hκ0 : 0 ≤ κ) (hκt : κ * t ≤ D / 8)
    (hE : |ζ - (1 + κ * L)| ≤ aq * q * κ / D ^ 2) (hs : |κ * L| + aq * q * κ / D ^ 2 ≤ 1 / 2)
    (ha : D ^ 2 * (|L| + aq * q / D ^ 2) ^ 2 ≤ aκ) (hsm : aq * q + aκ * κ ≤ 0.0896)
    (haq : 0 ≤ aq * q) (haκ : 0 ≤ aκ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ ≤ 1 / (1 - 0.0007) * (κ * t / D ^ 2 * (aq * q + aκ * κ)) ∧ Δ ≤ 0.0008
      ∧ |ζ ^ t - exp (κ * t * L)| ≤ exp (κ * t * L) * Δ := by
  have hD0 : 0 < D := by linarith only [hD]
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set δb := κ * t / D ^ 2 * (aq * q + aκ * κ) with hδb
  have hδb0 : 0 ≤ δb := by rw [hδb]; positivity
  have hu : κ * t / D ^ 2 ≤ 1 / 128 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hD, hκt]
  have hδs : δb ≤ 0.0007 := by
    rw [hδb]
    have := mul_le_mul hu hsm (by positivity) (by norm_num)
    linarith only [this]
  have hδ := bg_delta (t := (t : ℝ)) (L := L) (q := q) ht0 hκ0 hD0 ha
  have hp := bg_pow (ζ := ζ) (κ := κ) (L := L) (Eb := aq * q * κ / D ^ 2) (δb := δb) t hE hs hδ
  have hexp : exp δb ≤ 1 / (1 - 0.0007) := bg_exp_le hδb0 hδs (by norm_num)
  refine ⟨δb * exp δb, by positivity, ?_, ?_, hp⟩
  · rw [mul_comm (1 / (1 - 0.0007))]; exact mul_le_mul_of_nonneg_left hexp hδb0
  · have := mul_le_mul hδs hexp (exp_pos _).le (by norm_num)
    norm_num at this ⊢; linarith only [this]

/-- the harmonic weights of `G_A` for `d = k + 3 ≥ 16`: nonnegative, `≤ H_{d+2} ≤ 1.125 + log d`
(`q`-parts) and `≤ H_{d+2} − 4/3 ≤ 0.1354 d` (`ε²`-parts) -/
theorem bg_H (k : ℕ) (hk : 16 ≤ k + 3) :
    0 ≤ EulerMaclaurin.H (k + 3 + 2) - 11 / 6
      ∧ EulerMaclaurin.H (k + 3 + 2) - 11 / 6 ≤ 1.125 + Real.log ((k + 3 : ℕ) : ℝ)
      ∧ EulerMaclaurin.H (k + 3 + 2) - 11 / 6 ≤ 0.1354 * ((k + 3 : ℕ) : ℝ)
      ∧ 0 ≤ (EulerMaclaurin.H (k + 3 - 1) - 3 / 2) + (EulerMaclaurin.H (k + 3 + 1) - 4 / 3)
      ∧ (EulerMaclaurin.H (k + 3 - 1) - 3 / 2) + (EulerMaclaurin.H (k + 3 + 1) - 4 / 3)
          ≤ 2 * (1.125 + Real.log ((k + 3 : ℕ) : ℝ))
      ∧ (EulerMaclaurin.H (k + 3 - 1) - 3 / 2) + (EulerMaclaurin.H (k + 3 + 1) - 4 / 3)
          ≤ 0.2708 * ((k + 3 : ℕ) : ℝ)
      ∧ 0 ≤ EulerMaclaurin.H (k + 3 - 2) - 5 / 2
      ∧ EulerMaclaurin.H (k + 3 - 2) - 5 / 2 ≤ 1.125 + Real.log ((k + 3 : ℕ) : ℝ)
      ∧ EulerMaclaurin.H (k + 3 - 2) - 5 / 2 ≤ 0.1354 * ((k + 3 : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := Covariance.cc_H_bounds (k + 3) (by omega)
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 + 1 = k + 4 by omega]
  rw [show k + 3 + 2 = k + 5 by omega] at hlo hhi ⊢
  have e5 := EulerMaclaurin.H_succ (k + 4)
  have e4 := EulerMaclaurin.H_succ (k + 3)
  have e3 := EulerMaclaurin.H_succ (k + 2)
  have e2 := EulerMaclaurin.H_succ (k + 1)
  rw [show k + 4 + 1 = k + 5 by omega] at e5
  rw [show k + 3 + 1 = k + 4 by omega] at e4
  rw [show k + 2 + 1 = k + 3 by omega] at e3
  rw [show k + 1 + 1 = k + 2 by omega] at e2
  have hk' : (13 : ℝ) ≤ k := by exact_mod_cast (by omega : 13 ≤ k)
  push_cast at e5 e4 e3 e2 hhi ⊢
  have i5 : 1 / ((k : ℝ) + 4 + 1) ≤ 1 / 15 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk']
  have i4 : 1 / ((k : ℝ) + 3 + 1) ≤ 1 / 15 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk']
  have i3 : 1 / ((k : ℝ) + 2 + 1) ≤ 1 / 15 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk']
  have i2 : 1 / ((k : ℝ) + 1 + 1) ≤ 1 / 14 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk']
  have p5 : 0 ≤ 1 / ((k : ℝ) + 4 + 1) := by positivity
  have p4 : 0 ≤ 1 / ((k : ℝ) + 3 + 1) := by positivity
  have p3 : 0 ≤ 1 / ((k : ℝ) + 2 + 1) := by positivity
  have p2 : 0 ≤ 1 / ((k : ℝ) + 1 + 1) := by positivity
  -- `H_{d+2} ≤ 1.125 + log d`
  have hL := EulerMaclaurin.H_le_one_add_log (k + 5)
  have hlog : Real.log ((k + 5 : ℕ) : ℝ) ≤ Real.log ((k : ℝ) + 3) + 1 / 8 := by
    have h1 : Real.log ((k + 5 : ℕ) : ℝ) - Real.log ((k : ℝ) + 3)
        = Real.log (((k : ℝ) + 5) / ((k : ℝ) + 3)) := by
      rw [Real.log_div (by positivity) (by positivity)]; push_cast; ring
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 5) / ((k : ℝ) + 3) by positivity)
    have h3 : ((k : ℝ) + 5) / ((k : ℝ) + 3) - 1 ≤ 1 / 8 := by
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk']
    linarith only [h1, h2, h3]
  refine ⟨by linarith only [hlo], by linarith only [hL, hlog], by linarith only [hk', hhi],
    by linarith only [hlo, e5, e4, e3, i5, i4, i3],
    by linarith only [e5, e4, e3, p5, p4, p3, hL, hlog],
    by linarith only [hk', e5, e4, e3, hhi, p5, p4, p3],
    by linarith only [hlo, e5, e4, e3, e2, i5, i4, i3, i2],
    by linarith only [e5, e4, e3, e2, p5, p4, p3, p2, hL, hlog],
    by linarith only [hk', e5, e4, e3, e2, hhi, p5, p4, p3, p2]⟩

/-- the Weyl dimensions against `d³` (`d ≥ 16`) -/
theorem bg_dims {D : ℝ} (hD : 16 ≤ D) :
    0 ≤ Coefficient.nW3 D ∧ Coefficient.nW3 D ≤ 0.1993 * D ^ 3 ∧ Coefficient.nW3 D * 2 ≤ 0.3986 * D ^ 3
      ∧ 0 ≤ Coefficient.nW21 D ∧ Coefficient.nW21 D ≤ 1 / 3 * D ^ 3 ∧ Coefficient.nW21 D * 1 ≤ 1 / 3 * D ^ 3
      ∧ 0 ≤ Coefficient.nW111 D ∧ Coefficient.nW111 D ≤ 1 / 6 * D ^ 3
      ∧ Coefficient.nW111 D * (2 * (D + 1) / (D - 2)) ≤ 1 / 3 * D ^ 3
      ∧ 0 ≤ Coefficient.nW11 D * (D / 2) ∧ Coefficient.nW11 D * (D / 2) ≤ 1 / 4 * D ^ 3 := by
  unfold Coefficient.nW3 Coefficient.nW21 Coefficient.nW111 Coefficient.nW11
  have hD0 : 0 < D := by linarith only [hD]
  have h3 : Coefficient.nW3 D ≤ 0.1993 * D ^ 3 := by
    unfold Coefficient.nW3
    rw [div_le_iff₀ (by norm_num)]
    have h1 : 0 ≤ 0.1958 * D ^ 2 - 3 * D - 2 := by
      nlinarith only [hD, mul_nonneg (by linarith : (0 : ℝ) ≤ D - 16) (by linarith : (0 : ℝ) ≤ D + 0.6782)]
    nlinarith only [hD0, h1, mul_nonneg hD0.le h1]
  unfold Coefficient.nW3 at h3
  have e : D * (D - 1) * (D - 2) / 6 * (2 * (D + 1) / (D - 2)) = D * (D ^ 2 - 1) / 3 := by
    have : D - 2 ≠ 0 := by intro h; linarith only [hD, h]
    field_simp; ring
  rw [e]
  refine ⟨by positivity, h3, by linarith only [h3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hD0.le (by nlinarith only [hD])) (by norm_num)
  · rw [div_le_iff₀ (by norm_num)]; nlinarith only [hD]
  · rw [mul_one, div_le_iff₀ (by norm_num)]; nlinarith only [hD]
  · exact div_nonneg (mul_nonneg (mul_nonneg hD0.le (by linarith only [hD])) (by linarith only [hD])) (by norm_num)
  · rw [div_le_iff₀ (by norm_num)]; nlinarith only [hD]
  · rw [div_le_iff₀ (by norm_num)]; nlinarith only [hD]
  · exact mul_nonneg (div_nonneg (mul_nonneg hD0.le (by linarith only [hD])) (by norm_num)) (by positivity)
  · have : D * (D - 1) / 2 * (D / 2) = (D ^ 3 - D ^ 2) / 4 := by ring
    rw [this]; nlinarith only []

/-- `|1 − ζ| ≤ |κL| + E` from `|ζ − (1 + κL)| ≤ E` -/
theorem bg_one_sub {ζ κL E : ℝ} (h : |ζ - (1 + κL)| ≤ E) : |1 - ζ| ≤ |κL| + E := by
  have e : 1 - ζ = -κL + -(ζ - (1 + κL)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg]; linarith

/-! ## The process facts for `d = k + 3` -/

section process

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ)
  (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ)) (hd : 16 ≤ k + 3)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
  (t : ℕ) (hτd : Coefficient.tau3 B t ≤ ((k + 3 : ℕ) : ℝ) / 8)
include htr hd hε hp2 hτd

/-- the three partition values: powers, distance to `1`, lower bounds, and the Brownian exponentials -/
theorem bg_zetas :
    (∃ Δ : ℝ, 0 ≤ Δ ∧ Δ ≤ 1 / (1 - 0.0007) * (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t
          / ((k + 3 : ℕ) : ℝ) ^ 2 * (2 * Coefficient.qq (Setting.stepC B)
            + 9 * Rqc.PowerSums.κ (k + 3) (Setting.stepC B))) ∧ Δ ≤ 0.0008
        ∧ |OneStep.zeta3 B ^ t - exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t
            * Coefficient.Lam3 ((k + 3 : ℕ) : ℝ))|
          ≤ exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * Coefficient.Lam3 ((k + 3 : ℕ) : ℝ)) * Δ)
    ∧ (∃ Δ : ℝ, 0 ≤ Δ ∧ Δ ≤ 1 / (1 - 0.0007) * (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t
          / ((k + 3 : ℕ) : ℝ) ^ 2 * (1 * Coefficient.qq (Setting.stepC B)
            + 0.036 * Rqc.PowerSums.κ (k + 3) (Setting.stepC B))) ∧ Δ ≤ 0.0008
        ∧ |OneStep.zeta21 B ^ t - exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t
            * Coefficient.Lam21 ((k + 3 : ℕ) : ℝ))|
          ≤ exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * Coefficient.Lam21 ((k + 3 : ℕ) : ℝ)) * Δ)
    ∧ (∃ Δ : ℝ, 0 ≤ Δ ∧ Δ ≤ 1 / (1 - 0.0007) * (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t
          / ((k + 3 : ℕ) : ℝ) ^ 2 * (2 * (((k + 3 : ℕ) : ℝ) + 1) / (((k + 3 : ℕ) : ℝ) - 2)
            * Coefficient.qq (Setting.stepC B) + 10.2 * Rqc.PowerSums.κ (k + 3) (Setting.stepC B)))
        ∧ Δ ≤ 0.0008
        ∧ |OneStep.zeta111 B ^ t - exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t
            * Coefficient.Lam111 ((k + 3 : ℕ) : ℝ))|
          ≤ exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * Coefficient.Lam111 ((k + 3 : ℕ) : ℝ)) * Δ)
    ∧ 1 ≤ OneStep.zeta3 B ∧ |1 - OneStep.zeta3 B| ≤ 3 * Rqc.PowerSums.κ (k + 3) (Setting.stepC B) / ((k + 3 : ℕ) : ℝ)
    ∧ 0.9999 ≤ OneStep.zeta21 B
    ∧ |1 - OneStep.zeta21 B| ≤ 0.2 * Rqc.PowerSums.κ (k + 3) (Setting.stepC B) / ((k + 3 : ℕ) : ℝ)
    ∧ 0.9998 ≤ OneStep.zeta111 B
    ∧ |1 - OneStep.zeta111 B| ≤ 3.2 * Rqc.PowerSums.κ (k + 3) (Setting.stepC B) / ((k + 3 : ℕ) : ℝ)
    ∧ exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * Coefficient.Lam3 ((k + 3 : ℕ) : ℝ)) ≤ 1.4557
    ∧ exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * Coefficient.Lam21 ((k + 3 : ℕ) : ℝ)) ≤ 1
    ∧ exp (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t * Coefficient.Lam111 ((k + 3 : ℕ) : ℝ)) ≤ 1 := by
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B) := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hκε : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 :=
    PowerSums.κ_le_eps hd _
  have hε0 : 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) := norm_nonneg _
  have hq0 : 0 ≤ Coefficient.qq (Setting.stepC B) := div_nonneg (abs_nonneg _) hp2.le
  have hqε : Coefficient.qq (Setting.stepC B) ≤ Rqc.PowerSums.ε (Setting.stepC B) := by
    unfold Coefficient.qq; rw [div_le_iff₀ hp2]; exact Rqc.PowerSums.abs_p3_le _
  obtain ⟨e3, e21, e111⟩ := Coefficient.zeta_deg3_err B htr (by omega) (by linarith only [hε]) hp2
  have hD16 : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  have hτd' : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t ≤ ((k + 3 : ℕ) : ℝ) / 8 := hτd
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold Coefficient.Lam3 Coefficient.Lam21 Coefficient.Lam111 at *
  generalize OneStep.zeta3 B = z3 at *
  generalize OneStep.zeta21 B = z21 at *
  generalize OneStep.zeta111 B = z111 at *
  generalize Coefficient.qq (Setting.stepC B) = q at *
  generalize Rqc.PowerSums.ε (Setting.stepC B) = ε at *
  generalize Rqc.PowerSums.κ (k + 3) (Setting.stepC B) = κ at *
  generalize ((k + 3 : ℕ) : ℝ) = D at *
  have hD0 : 0 < D := by linarith only [hD16]
  have hε2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith only [hε, hε0]
  have hκs : κ ≤ 0.000922 := by nlinarith only [hκ0, hκε, hε2]
  have hq : q ≤ 1 / 33 := hqε.trans hε
  have hD2 : 0 < D - 2 := by linarith only [hκ0, hκε, hD16, hε2]
  -- (3)
  have hL3 : |3 * (D - 1) / D ^ 2| = 3 * (D - 1) / D ^ 2 :=
    abs_of_nonneg (div_nonneg (by linarith only [hκ0, hκε, hD16, hε2]) (by positivity))
  have hL3' : 3 * (D - 1) / D ^ 2 + 2 * q / D ^ 2 ≤ 3 / D := by
    rw [← add_div, div_le_div_iff₀ (pow_pos hD0 2) hD0]; nlinarith only [hε, hqε, hκ0, hκε, hD16, hε2]
  have hL3'' : 0 ≤ 3 * (D - 1) / D ^ 2 + 2 * q / D ^ 2 :=
    add_nonneg (div_nonneg (by linarith only [hκ0, hκε, hD16, hε2]) (by positivity)) (by positivity)
  have h3D : 3 / D ≤ 3 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD16
  have s3 : |κ * (3 * (D - 1) / D ^ 2)| + 2 * q * κ / D ^ 2 ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hκ0, hL3]
    have e : κ * (3 * (D - 1) / D ^ 2) + 2 * q * κ / D ^ 2
        = κ * (3 * (D - 1) / D ^ 2 + 2 * q / D ^ 2) := by ring
    rw [e]
    have := mul_le_mul hκs (hL3'.trans h3D) hL3'' (by norm_num)
    linarith only [hκ0, hκε, hε2, this]
  have a3 : D ^ 2 * (|3 * (D - 1) / D ^ 2| + 2 * q / D ^ 2) ^ 2 ≤ 9 := by
    rw [hL3]
    have h1 : (3 * (D - 1) / D ^ 2 + 2 * q / D ^ 2) ^ 2 ≤ (3 / D) ^ 2 :=
      pow_le_pow_left₀ hL3'' hL3' 2
    have e : D ^ 2 * (3 / D) ^ 2 = 9 := by field_simp; norm_num
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ D ^ 2)
    linarith only [e, this]
  have g3 := bg_group (ζ := z3) (κ := κ) (L := 3 * (D - 1) / D ^ 2) (q := q) (D := D) (aq := 2)
    (aκ := 9) t hD16 hκ0.le hτd' e3 s3 a3 (by nlinarith only [hε, hqε, hκ0, hκε, hε2]) (by positivity) (by norm_num)
  -- (2,1)
  have hL21 : |-3 / D ^ 2| = 3 / D ^ 2 := by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have hD2' : (256 : ℝ) ≤ D ^ 2 := by nlinarith only [hD16]
  have e21' : |z21 - (1 + κ * (-3 / D ^ 2))| ≤ 1 * q * κ / D ^ 2 := by rw [one_mul]; exact e21
  have hL21' : 3 / D ^ 2 + 1 * q / D ^ 2 ≤ 3.04 / 256 := by
    rw [one_mul, ← add_div, div_le_div_iff₀ (pow_pos hD0 2) (by norm_num)]; nlinarith only [hε, hqε, hκ0, hκε, hε2, hD2']
  have s21 : |κ * (-3 / D ^ 2)| + 1 * q * κ / D ^ 2 ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hκ0, hL21]
    have e : κ * (3 / D ^ 2) + 1 * q * κ / D ^ 2 = κ * (3 / D ^ 2 + 1 * q / D ^ 2) := by ring
    rw [e]
    have := mul_le_mul hκs hL21' (by positivity) (by norm_num)
    linarith only [hκ0, hκε, hε2, this]
  have a21 : D ^ 2 * (|-3 / D ^ 2| + 1 * q / D ^ 2) ^ 2 ≤ 0.036 := by
    rw [hL21]
    have e : D ^ 2 * (3 / D ^ 2 + 1 * q / D ^ 2) ^ 2 = (3 + q) ^ 2 / D ^ 2 := by field_simp
    rw [e, div_le_iff₀ (pow_pos hD0 2)]
    nlinarith only [hq0, hε, hqε, hκ0, hκε, hε2, hD2']
  have g21 := bg_group (ζ := z21) (κ := κ) (L := -3 / D ^ 2) (q := q) (D := D) (aq := 1)
    (aκ := 0.036) t hD16 hκ0.le hτd' e21' s21 a21 (by nlinarith only [hε, hqε, hκ0, hκε, hε2]) (by positivity) (by norm_num)
  -- (1³)
  set aq := 2 * (D + 1) / (D - 2) with haq
  have haq0 : 0 ≤ aq := by positivity
  have haq1 : aq ≤ 17 / 7 := by rw [haq, div_le_iff₀ hD2]; linarith only [hD16]
  have hL111 : |-(3 * (D + 1)) / D ^ 2| = 3 * (D + 1) / D ^ 2 := by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have e111' : |z111 - (1 + κ * (-(3 * (D + 1)) / D ^ 2))| ≤ aq * q * κ / D ^ 2 := by
    refine e111.trans (le_of_eq ?_)
    rw [haq]; field_simp
  have hX : 3 * (D + 1) / D ^ 2 + aq * q / D ^ 2 = (D + 1) / D * ((3 + 2 * q / (D - 2)) / D) := by
    rw [haq]; field_simp
  have hb : 3 + 2 * q / (D - 2) ≤ 3.00434 := by
    have : 2 * q / (D - 2) ≤ 2 * (1 / 33) / 14 := by
      rw [div_le_div_iff₀ hD2 (by norm_num)]; nlinarith only [hε, hqε, hD16]
    linarith only [hκ0, hκε, hε2, this]
  have hb0 : 0 ≤ 3 + 2 * q / (D - 2) := by positivity
  have hr : (D + 1) / D ≤ 17 / 16 := by rw [div_le_iff₀ hD0]; linarith only [hD16]
  have hr0 : 0 ≤ (D + 1) / D := by positivity
  have hX0 : 0 ≤ 3 * (D + 1) / D ^ 2 + aq * q / D ^ 2 := by positivity
  have hXs : 3 * (D + 1) / D ^ 2 + aq * q / D ^ 2 ≤ 17 / 16 * (3.00434 / 16) := by
    rw [hX]
    refine mul_le_mul hr ?_ (by positivity) (by norm_num)
    exact (div_le_div_of_nonneg_right hb hD0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD16)
  have s111 : |κ * (-(3 * (D + 1)) / D ^ 2)| + aq * q * κ / D ^ 2 ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hκ0, hL111]
    have e : κ * (3 * (D + 1) / D ^ 2) + aq * q * κ / D ^ 2
        = κ * (3 * (D + 1) / D ^ 2 + aq * q / D ^ 2) := by ring
    rw [e]
    have := mul_le_mul hκs hXs hX0 (by norm_num)
    linarith only [hκ0, hκε, hε2, this]
  have a111 : D ^ 2 * (|-(3 * (D + 1)) / D ^ 2| + aq * q / D ^ 2) ^ 2 ≤ 10.2 := by
    rw [hL111, hX]
    have e : D ^ 2 * ((D + 1) / D * ((3 + 2 * q / (D - 2)) / D)) ^ 2
        = ((D + 1) / D) ^ 2 * (3 + 2 * q / (D - 2)) ^ 2 := by field_simp
    rw [e]
    have h1 : ((D + 1) / D) ^ 2 ≤ (17 / 16) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have h2 : (3 + 2 * q / (D - 2)) ^ 2 ≤ 3.00434 ^ 2 := pow_le_pow_left₀ hb0 hb 2
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    norm_num at this ⊢; linarith only [hκ0, hκε, hε2, this]
  have g111 := bg_group (ζ := z111) (κ := κ) (L := -(3 * (D + 1)) / D ^ 2) (q := q) (D := D)
    (aq := aq) (aκ := 10.2) t hD16 hκ0.le hτd' e111' s111 a111
    (by nlinarith only [hq0, hκ0, hκε, hε2, hq, haq1, mul_le_mul haq1 hq hq0 (by norm_num)]) (by positivity) (by norm_num)
  -- the scalar facts
  have hκD : 0 ≤ κ / D := by positivity
  refine ⟨g3, g21, g111, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (abs_le.mp e3).1
    have : 2 * q * κ / D ^ 2 ≤ κ * (3 * (D - 1) / D ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]; nlinarith only [hε, hqε, hκ0, hD16]
    linarith only [h, this]
  · have h := abs_sub_abs_le_abs_sub (1 - z3) (-(κ * (3 * (D - 1) / D ^ 2)))
    have e : 1 - z3 - -(κ * (3 * (D - 1) / D ^ 2)) = -(z3 - (1 + κ * (3 * (D - 1) / D ^ 2))) := by ring
    rw [e, abs_neg, abs_neg] at h
    have hh : κ * (3 * (D - 1) / D ^ 2) + 2 * q * κ / D ^ 2 ≤ 3 * κ / D := by
      have e2 : κ * (3 * (D - 1) / D ^ 2) + 2 * q * κ / D ^ 2
          = κ * (3 * (D - 1) / D ^ 2 + 2 * q / D ^ 2) := by ring
      rw [e2, show 3 * κ / D = κ * (3 / D) by ring]
      exact mul_le_mul_of_nonneg_left hL3' hκ0.le
    rw [abs_of_nonneg (mul_nonneg hκ0.le (div_nonneg (by linarith only [hκ0, hκε, hD16, hε2]) (by positivity)) :
      0 ≤ κ * (3 * (D - 1) / D ^ 2))] at h
    linarith only [e3, h, hh]
  · have h := (abs_le.mp e21').1
    have := mul_le_mul hκs hL21' (by positivity) (by norm_num)
    have e : κ * (3 / D ^ 2 + 1 * q / D ^ 2) = κ * (3 / D ^ 2) + 1 * q * κ / D ^ 2 := by ring
    have e2 : κ * (-3 / D ^ 2) = -(κ * (3 / D ^ 2)) := by ring
    linarith only [hκ0, hκε, hε2, h, this, e, e2]
  · have h := bg_one_sub e21'
    rw [abs_mul, abs_of_pos hκ0, hL21] at h
    refine h.trans ?_
    have e : κ * (3 / D ^ 2) + 1 * q * κ / D ^ 2 = κ / D * ((3 + q) / D) := by field_simp
    rw [e, show 0.2 * κ / D = κ / D * 0.2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hκD
    rw [div_le_iff₀ hD0]; linarith only [hε, hqε, hκ0, hκε, hD16, hε2]
  · have h := (abs_le.mp e111').1
    have := mul_le_mul hκs hXs hX0 (by norm_num)
    have e : κ * (3 * (D + 1) / D ^ 2 + aq * q / D ^ 2) = κ * (3 * (D + 1) / D ^ 2) + aq * q * κ / D ^ 2 := by
      ring
    have e2 : κ * (-(3 * (D + 1)) / D ^ 2) = -(κ * (3 * (D + 1) / D ^ 2)) := by ring
    norm_num at this
    linarith only [hκ0, hκε, hε2, h, e, e2, this]
  · have h := bg_one_sub e111'
    rw [abs_mul, abs_of_pos hκ0, hL111] at h
    refine h.trans ?_
    have e : κ * (3 * (D + 1) / D ^ 2) + aq * q * κ / D ^ 2
        = κ * (3 * (D + 1) / D ^ 2 + aq * q / D ^ 2) := by ring
    rw [e, hX, show 3.2 * κ / D = κ * (3.2 / D) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hκ0.le
    have h1 : (3 + 2 * q / (D - 2)) / D ≤ 3.00434 / D := div_le_div_of_nonneg_right hb hD0.le
    have h2 : (D + 1) / D * ((3 + 2 * q / (D - 2)) / D) ≤ 17 / 16 * (3.00434 / D) :=
      mul_le_mul hr h1 (by positivity) (by norm_num)
    have h3 : 17 / 16 * (3.00434 / D) ≤ 3.2 / D := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hD0.le
    linarith only [h2, h3]
  · have h1 : κ * t * (3 * (D - 1) / D ^ 2) ≤ 3 * (1 / 8) := by
      have e : κ * t * (3 * (D - 1) / D ^ 2) = 3 * (κ * t / D) * ((D - 1) / D) := by
        field_simp
      rw [e]
      have ha : κ * t / D ≤ 1 / 8 := by rw [div_le_iff₀ hD0]; linarith only [hτd']
      have hb' : (D - 1) / D ≤ 1 := by rw [div_le_one hD0]; linarith only [hκ0, hκε, hε2]
      have := mul_le_mul ha hb' (div_nonneg (by linarith only [hκ0, hκε, hD16, hε2]) hD0.le) (by norm_num)
      linarith only [this]
    refine (exp_le_exp.2 h1).trans ?_
    rw [show (3 : ℝ) * (1 / 8) = 1 / 8 + 1 / 8 + 1 / 8 by norm_num, exp_add, exp_add]
    have h8 := FluctSimple.exp_eighth
    have h0 := (exp_pos (1 / 8 : ℝ)).le
    have := mul_le_mul (mul_le_mul h8 h8 h0 (by norm_num)) h8 h0 (by norm_num)
    linarith only [hκ0, hκε, hε2, this]
  · rw [exp_le_one_iff]
    have : 0 ≤ κ * t * (3 / D ^ 2) := by positivity
    have e : κ * t * (-3 / D ^ 2) = -(κ * t * (3 / D ^ 2)) := by ring
    linarith only [this, e]
  · rw [exp_le_one_iff]
    have : 0 ≤ κ * t * (3 * (D + 1) / D ^ 2) := by positivity
    have e : κ * t * (-(3 * (D + 1)) / D ^ 2) = -(κ * t * (3 * (D + 1) / D ^ 2)) := by ring
    linarith only [this, e]

end process

/-- summing three group bounds -/
theorem bg_sum3 {X1 X2 X3 D3 A e a1 a2 a3 b1 b2 b3 K b : ℝ}
    (h1 : X1 ≤ D3 * (A * a1 + e * b1)) (h2 : X2 ≤ D3 * (A * a2 + e * b2))
    (h3 : X3 ≤ D3 * (A * a3 + e * b3)) (hD : 0 ≤ D3) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hK : a1 + a2 + a3 ≤ K) (hb : b1 + b2 + b3 ≤ b) :
    X1 + X2 + X3 ≤ D3 * (A * K + b * e) := by
  have e1 : D3 * (A * a1 + e * b1) + D3 * (A * a2 + e * b2) + D3 * (A * a3 + e * b3)
      = D3 * (A * (a1 + a2 + a3) + e * (b1 + b2 + b3)) := by ring
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hK hA) (mul_le_mul_of_nonneg_left hb he)) hD
  rw [mul_comm b e]; linarith

/-- `t|X| ≤ c(κtq/D²) + rε²(κt/D)` from `|X| ≤ c(qκ/D²) + rε²(κ/D)` -/
theorem bg_P {t κ q ε D c r X : ℝ} (ht : 0 ≤ t) (hX : |X| ≤ c * (q * κ / D ^ 2) + r * ε ^ 2 * (κ / D)) :
    t * |X| ≤ c * (κ * t * q / D ^ 2) + r * ε ^ 2 * (κ * t / D) := by
  have := mul_le_mul_of_nonneg_left hX ht
  have e : t * (c * (q * κ / D ^ 2) + r * ε ^ 2 * (κ / D))
      = c * (κ * t * q / D ^ 2) + r * ε ^ 2 * (κ * t / D) := by ring
  linarith

/-- `E/ζ ≤ cM` -/
theorem bg_M {E ζ cE ζ0 : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ cE) (hζ0 : 0 < ζ0) (hζ : ζ0 ≤ ζ) :
    E / ζ ≤ cE / ζ0 :=
  div_le_div₀ (hE0.trans hE) hE hζ0 hζ

end FirstOrderTerm
