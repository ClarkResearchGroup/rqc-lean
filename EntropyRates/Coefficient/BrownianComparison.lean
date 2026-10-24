import EntropyRates.Coefficient.BrownianComparisonBulk
import RqcLean.Spectral.Master
import EntropyRates.Coefficient.BrownianClosedForms
import RqcLean.Analysis.LogTaylor
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# Rate note 2, §6: comparison with the Brownian values (`lem:powers`, `prop:comp`, l. 585–634)

`d = k + 3`, `τ = tau3 B t = κt`, `D = d` (real). `d³(T₂ − T₂^B)` splits into four groups (`T2_split`,
**proved** from `exactT2` and the definition of `T2B`):
* (A) `GA`: partition values, `Σ_λ W_λ(ζ_λ^t − e^{τΛ(λ)})`, `W₃ = n₃(H_{d+2} − 11/6)`,
  `W₂₁ = n₂₁(H_{d−1} − 3/2) + n₂₁(H_{d+1} − 4/3)`, `W₁₁₁ = n₁₁₁(H_{d−2} − 5/2)`;
* (B) `GB`: derivative terms `t ζ^{t−1}Φ − τℓe^{τΛ}`;
* (C) `GC`: the label `e₁ + 2e₂`, `−n₁₁(d/2)(Ψ_e^t − e^{τΛ(e₁+2e₂)})`;
* (D) `GD2`, `GD11` (`BrownianComparisonBulk.lean`).

`pow_sub_exp_le` is Lemma 6.1, used by `FirstOrderTerm.BoundaryGAux`. `T2_split` and the groups `GA`, `GB`,
`GC` are used by rate note 3's sharper boundary-group bounds (`FirstOrderTerm/BoundaryG.lean`). The
second-order group bounds `abs_GA_le`, `abs_GB_le`, `abs_GC_le` and the glue `comp2`, `compT`
(the `O(q + ε²)` route of `Main.main_coeff`) were superseded and removed.
-/

open MeasureTheory Matrix Finset Real

noncomputable section

namespace Coefficient

open OneStep (zeta3 zeta21 zeta111)

/-- **Lemma 6.1** (powers): if `v = 1 + κL + e` with `|κL| + |e| ≤ 1/2`, then
`|v^t − e^{τL}| ≤ e^{τL} δ e^δ`, `τ = κt`, `δ = t(|e| + (|κL| + |e|)²)` (l. 587–593:
`|log v − (v−1)| ≤ (v−1)²` for `|v − 1| ≤ 1/2` (`Rqc.abs_log_one_add_sub_le_sq`), `|e^a − e^b| ≤ e^b|a−b|e^{|a−b|}`
(`Covariance.cc_exp_sub_one`)) -/
theorem pow_sub_exp_le {κ L e : ℝ} (t : ℕ) (h : |κ * L| + |e| ≤ 1 / 2) :
    |(1 + κ * L + e) ^ t - exp (κ * t * L)|
      ≤ exp (κ * t * L) * (t * (|e| + (|κ * L| + |e|) ^ 2))
        * exp (t * (|e| + (|κ * L| + |e|) ^ 2)) := by
  have hveq : (1 + κ * L + e : ℝ) = 1 + (κ * L + e) := by ring
  have hu_abs : |κ * L + e| ≤ |κ * L| + |e| := abs_add_le _ _
  have hu2 : |κ * L + e| ≤ 1 / 2 := hu_abs.trans h
  have hu1 : (-1 / 2 : ℝ) ≤ κ * L + e := by linarith [(abs_le.mp hu2).1]
  have hvpos : (0 : ℝ) < 1 + (κ * L + e) := by linarith [(abs_le.mp hu2).1]
  have hlog := Rqc.abs_log_one_add_sub_le_sq (κ * L + e) hu1
  set δ : ℝ := (t : ℝ) * (|e| + (|κ * L| + |e|) ^ 2) with hδ_def
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hδ0 : 0 ≤ δ := by rw [hδ_def]; positivity
  -- `|t log(1+u) − κtL| ≤ δ`, `u = κL + e`
  have hab : |(t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L| ≤ δ := by
    have hsplit : (t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L
        = (t : ℝ) * (log (1 + (κ * L + e)) - (κ * L + e)) + (t : ℝ) * e := by ring
    rw [hsplit]
    have h1 : |(t : ℝ) * (log (1 + (κ * L + e)) - (κ * L + e))|
        ≤ (t : ℝ) * (κ * L + e) ^ 2 := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left hlog ht0
    have h2 : (κ * L + e) ^ 2 ≤ (|κ * L| + |e|) ^ 2 := by
      rw [← sq_abs (κ * L + e)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
    have h3 : |(t : ℝ) * e| = (t : ℝ) * |e| := by rw [abs_mul, abs_of_nonneg ht0]
    calc |(t : ℝ) * (log (1 + (κ * L + e)) - (κ * L + e)) + (t : ℝ) * e|
        ≤ |(t : ℝ) * (log (1 + (κ * L + e)) - (κ * L + e))| + |(t : ℝ) * e| :=
          abs_add_le _ _
      _ ≤ (t : ℝ) * (κ * L + e) ^ 2 + (t : ℝ) * |e| := by rw [h3]; linarith
      _ ≤ (t : ℝ) * (|κ * L| + |e|) ^ 2 + (t : ℝ) * |e| := by
          have := mul_le_mul_of_nonneg_left h2 ht0
          linarith
      _ = δ := by rw [hδ_def]; ring
  -- `(1+κL+e)^t = exp(t log(1+u))`
  have hpow : (1 + κ * L + e : ℝ) ^ t = exp ((t : ℝ) * log (1 + (κ * L + e))) := by
    rw [Real.exp_nat_mul, Real.exp_log hvpos, hveq]
  rw [hpow]
  have hexp_eq : exp (κ * (t : ℝ) * L)
        * exp ((t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L)
      = exp ((t : ℝ) * log (1 + (κ * L + e))) := by
    rw [← exp_add]; congr 1; ring
  have hrw : exp ((t : ℝ) * log (1 + (κ * L + e))) - exp (κ * (t : ℝ) * L)
      = exp (κ * (t : ℝ) * L)
          * (exp ((t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L) - 1) := by
    rw [mul_sub, mul_one, hexp_eq]
  rw [hrw, abs_mul, abs_of_pos (exp_pos _)]
  have hexpabs : |exp ((t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L) - 1|
      ≤ |(t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L|
        * exp |(t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L| :=
    Covariance.cc_exp_sub_one _
  have hmono : |(t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L|
        * exp |(t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L|
      ≤ δ * exp δ :=
    mul_le_mul hab (exp_le_exp.2 hab) (exp_pos _).le hδ0
  calc exp (κ * (t : ℝ) * L)
      * |exp ((t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L) - 1|
      ≤ exp (κ * (t : ℝ) * L)
          * (|(t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L|
              * exp |(t : ℝ) * log (1 + (κ * L + e)) - κ * (t : ℝ) * L|) :=
        mul_le_mul_of_nonneg_left hexpabs (exp_pos _).le
    _ ≤ exp (κ * (t : ℝ) * L) * (δ * exp δ) :=
        mul_le_mul_of_nonneg_left hmono (exp_pos _).le
    _ = exp (κ * (t : ℝ) * L) * δ * exp δ := by ring

section groups

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ)

/-- group (A): partition values -/
def GA (t : ℕ) : ℝ :=
  nW3 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 + 2) - 11 / 6)
      * (zeta3 B ^ t - exp (tau3 B t * Lam3 ((k + 3 : ℕ) : ℝ)))
    + (nW21 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 - 1) - 3 / 2)
        + nW21 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 + 1) - 4 / 3))
      * (zeta21 B ^ t - exp (tau3 B t * Lam21 ((k + 3 : ℕ) : ℝ)))
    + nW111 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 - 2) - 5 / 2)
      * (zeta111 B ^ t - exp (tau3 B t * Lam111 ((k + 3 : ℕ) : ℝ)))

/-- group (B): derivative terms -/
def GB (t : ℕ) : ℝ :=
  nW3 ((k + 3 : ℕ) : ℝ) * (t * zeta3 B ^ (t - 1) * PhiA B
      - tau3 B t * ellA ((k + 3 : ℕ) : ℝ) * exp (tau3 B t * Lam3 ((k + 3 : ℕ) : ℝ)))
    + nW21 ((k + 3 : ℕ) : ℝ) * (t * zeta21 B ^ (t - 1) * (PhiB B + PhiC B)
      - tau3 B t * (ellB ((k + 3 : ℕ) : ℝ) + ellC ((k + 3 : ℕ) : ℝ))
        * exp (tau3 B t * Lam21 ((k + 3 : ℕ) : ℝ)))
    + nW111 ((k + 3 : ℕ) : ℝ) * (t * zeta111 B ^ (t - 1) * PhiD B
      - tau3 B t * ellD ((k + 3 : ℕ) : ℝ) * exp (tau3 B t * Lam111 ((k + 3 : ℕ) : ℝ)))

/-- group (C): the label `e₁ + 2e₂` -/
def GC (t : ℕ) : ℝ :=
  -(nW11 ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) / 2))
    * (Psi11 B 2 ^ t - exp (tau3 B t * LamE ((k + 3 : ℕ) : ℝ)))

/-- the splitting `d³(T₂ − T₂^B) = (A) + (B) + (C) + (D)` (l. 599) -/
theorem T2_split (hB : IsUnit B.det) (t : ℕ) :
    ((k + 3 : ℕ) : ℝ) ^ 3 * (T2 B t - T2B (k + 3) (tau3 B t))
      = GA B t + GB B t + GC B t + GD2 B t + GD11 B t := by
  have hT := exactT2 B hB t (hasDerivAt_PhiA B hB)
    (hasDerivAt_PhiB B hB) (hasDerivAt_PhiC B hB) (hasDerivAt_PhiD B hB)
  have hD : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hs2 : GD2 B t = ∑ m ∈ Icc 3 (k + 3), w2 (k + 3) m * Psi2 B m ^ t
      - ∑ m ∈ Icc 3 (k + 3), w2 (k + 3) m
          * (Covariance.zB (k + 3) (tau3 B t) m * Theta2B (k + 3) (tau3 B t)) := by
    unfold GD2; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hs11 : GD11 B t = ∑ m ∈ Icc 4 (k + 3), w11 (k + 3) m * Psi11 B m ^ t
      - ∑ m ∈ Icc 4 (k + 3), w11 (k + 3) m
          * (Covariance.zB (k + 3) (tau3 B t) m * Theta11B (k + 3) (tau3 B t)) := by
    unfold GD11; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hTB : ((k + 3 : ℕ) : ℝ) ^ 3 * T2B (k + 3) (tau3 B t)
      = nW3 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 + 2) - 11 / 6)
          * exp (tau3 B t * Lam3 ((k + 3 : ℕ) : ℝ))
        + nW21 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 - 1) - 3 / 2)
          * exp (tau3 B t * Lam21 ((k + 3 : ℕ) : ℝ))
        + ∑ m ∈ Icc 3 (k + 3), w2 (k + 3) m
          * (Covariance.zB (k + 3) (tau3 B t) m * Theta2B (k + 3) (tau3 B t))
        + nW21 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 + 1) - 4 / 3)
          * exp (tau3 B t * Lam21 ((k + 3 : ℕ) : ℝ))
        - nW11 ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) / 2) * exp (tau3 B t * LamE ((k + 3 : ℕ) : ℝ))
        + nW111 ((k + 3 : ℕ) : ℝ) * (EulerMaclaurin.H (k + 3 - 2) - 5 / 2)
          * exp (tau3 B t * Lam111 ((k + 3 : ℕ) : ℝ))
        + ∑ m ∈ Icc 4 (k + 3), w11 (k + 3) m
          * (Covariance.zB (k + 3) (tau3 B t) m * Theta11B (k + 3) (tau3 B t))
        + tau3 B t * (nW3 ((k + 3 : ℕ) : ℝ) * ellA ((k + 3 : ℕ) : ℝ)
            * exp (tau3 B t * Lam3 ((k + 3 : ℕ) : ℝ))
          + nW21 ((k + 3 : ℕ) : ℝ) * (ellB ((k + 3 : ℕ) : ℝ) + ellC ((k + 3 : ℕ) : ℝ))
            * exp (tau3 B t * Lam21 ((k + 3 : ℕ) : ℝ))
          + nW111 ((k + 3 : ℕ) : ℝ) * ellD ((k + 3 : ℕ) : ℝ)
            * exp (tau3 B t * Lam111 ((k + 3 : ℕ) : ℝ))) := by
    unfold T2B
    simp only
    rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero 3 hD), one_mul]
  rw [mul_sub, hT, hTB, hs2, hs11]
  unfold GA GB GC
  ring

end groups

end Coefficient
