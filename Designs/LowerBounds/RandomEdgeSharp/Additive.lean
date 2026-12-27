import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Designs.LowerBounds.GateCount.Proof
import Designs.LowerBounds.RandomEdgeSharp.Moments
import Designs.Operational.Strong
import Results.LowerBounds.EveryCircuit

/-!
# Weak additive error: every law of random edges needs `n log n / (4γ)` gates

Statement: `RandomEdgeAdditiveLowerSharp` in `Results/LowerBounds/EveryCircuit.lean`; `γ = (q² − 1)/(q² + 1)`.

## Proof

The test is that of `Designs/LowerBounds/GateCount/`: input `|0…0⟩` on two copies, `X` the sum of the swap signs of the
`n` sites. For a fixed list `l` of gates the mean of `X` is at least `n/q + (1 − 1/q) φ(l)`, where
`φ(l) = ⟨1, A_l 1⟩` is the sum of the entries of the product of the site matrices, and `X` is concentrated.
Over the random list, `φ` has mean at least `M = n (1 − 2γ/n)^T` and
variance at most `4T` (`Moments.lean`), so `φ(l) ≥ M/2` for most lists, by Chebyshev's inequality
(`le_mean_of_variance`). Together (`one_sub_le_random`)

`1 − ε ≤ 3 exp (−κ M²/n) + 16 T/M²`,

`κ = gapConst q`. For `T ≤ (1 − η) n log n/(4γ)` one has `M² ≥ n^(1 + η/2)` (`mul_rpow_le_mass_sq`), and the right side
tends to `0`, uniformly in `w`.

## Main results

* `one_sub_le_random`: the bound for the error at finite `n`.
* `randomEdgeAdditiveLowerSharp`.
-/

open Matrix StrongDesign Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.RandomEdgeSharp

open StrongKDesign.ScaleChain StrongKDesign.GateCount

variable {n q : ℕ}

/-! ## The mean for a fixed list -/

/-- The mean of the sum of the signs after the gates of `r` (latest gate first). -/
theorem le_evL_siteSum_siteAct {q : ℝ} (hq : 2 ≤ q) (r : List (Edge n)) :
    n / q + (1 - 1 / q) * ∑ i, siteAct (1 / (q ^ 2 + 1)) r (fun _ => 1) i ≤ evL (q / (q ^ 2 + 1)) r siteSum := by
  have hq' : 1 < q := by linarith only [hq]
  have hq0 : 0 < q := by linarith only [hq]
  have h1 : ∑ i, StrongDesign.WeakRelativeLower.chainVal q r i ≤ evL (q / (q ^ 2 + 1)) r siteSum := by
    refine le_of_le_of_eq (sum_le_sum fun i _ => ?_) (evL_sum_chiB _ r fun i : Fin n => {i}).symm
    show _ ≤ GateCount.pull (q / (q ^ 2 + 1)) r {i}
    rw [pull_eq_schedAct]
    have h := StrongDesign.WeakRelativeLower.prod_chainVal_le hq' r {i}
    rwa [prod_singleton] at h
  refine le_trans ?_ h1
  have h2 : ∀ i, 1 / q + (1 - 1 / q) * siteAct (1 / (q ^ 2 + 1)) r (fun _ => 1) i ≤
      StrongDesign.WeakRelativeLower.chainVal q r i := fun i => by
    refine le_of_mul_le_mul_left ?_ hq0
    have h3 := mul_siteAct_le hq' r i
    have e : q * (1 / q + (1 - 1 / q) * siteAct (1 / (q ^ 2 + 1)) r (fun _ => 1) i) =
        1 + (q - 1) * siteAct (1 / (q ^ 2 + 1)) r (fun _ => 1) i := by
      generalize siteAct (1 / (q ^ 2 + 1)) r (fun _ => 1) i = s
      linear_combination (1 - s) * one_div_mul_cancel hq0.ne'
    rw [e]
    linarith only [h3]
  have h4 : ∑ i : Fin n, (1 / q + (1 - 1 / q) * siteAct (1 / (q ^ 2 + 1)) r (fun _ => 1) i) =
      n / q + (1 - 1 / q) * ∑ i, siteAct (1 / (q ^ 2 + 1)) r (fun _ => 1) i := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [← h4]
  exact sum_le_sum fun i _ => h2 i

/-! ## The error at finite `n` -/

/-- The mean of a quadratic function. -/
theorem mean_quadratic (X : RandomSchedule n) (a b d : ℝ) (φ : List (Edge n) → ℝ) :
    X.mean (fun S => a + b * φ S + d * φ S ^ 2) = a + b * X.mean φ + d * X.mean fun S => φ S ^ 2 := by
  have h1 : X.mean (fun S => a + b * φ S + d * φ S ^ 2) =
      X.mean (fun S => a + b * φ S) + X.mean fun S => d * φ S ^ 2 :=
    X.mean_add (fun S => a + b * φ S) fun S => d * φ S ^ 2
  have h2 : X.mean (fun S => a + b * φ S) = X.mean (fun _ => a) + X.mean fun S => b * φ S :=
    X.mean_add (fun _ => a) fun S => b * φ S
  have h3 : X.mean (fun S => b * φ S) = b * X.mean φ := X.mean_const_mul b φ
  have h4 : X.mean (fun S => d * φ S ^ 2) = d * X.mean fun S => φ S ^ 2 := X.mean_const_mul d fun S => φ S ^ 2
  rw [h1, h2, h3, h4, X.mean_const]

/-- The ratio `V/n` in the exponential moment of the sum of the signs. -/
def varConst (q : ℕ) : ℝ := ((q : ℝ) ^ 2 + 1) / (q * ((q : ℝ) - 1))

/-- The constant `κ` in the exponent. -/
def gapConst (q : ℕ) : ℝ := (1 - 1 / (q : ℝ)) ^ 2 / (64 * varConst q)

theorem one_le_varConst (hq : 2 ≤ q) : 1 ≤ varConst q := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hq1 : 0 < (q : ℝ) - 1 := by linarith only [hqr]
  rw [varConst, le_div_iff₀ (mul_pos hq0 hq1)]
  nlinarith only [hq0]

theorem gapConst_pos (hq : 2 ≤ q) : 0 < gapConst q := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith only [hqr])).2 (by linarith only [hqr])
  have h2 := one_le_varConst hq
  unfold gapConst
  exact div_pos (pow_pos (sub_pos.2 h1) 2) (by linarith only [h2])

theorem varConst_mul (hq : 2 ≤ q) :
    varConst q * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) = 1 - 1 / q := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hq1 : 0 < (q : ℝ) - 1 := by linarith only [hqr]
  have hD : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  have h4 : ((q : ℝ) ^ 2 + 1) * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) = ((q : ℝ) - 1) ^ 2 := by
    linear_combination (-2 : ℝ) * mul_div_cancel₀ (q : ℝ) hD.ne'
  rw [varConst, div_mul_eq_mul_div, h4, div_eq_iff (mul_pos hq0 hq1).ne']
  linear_combination ((q : ℝ) - 1) * one_div_mul_cancel hq0.ne'

theorem exponent_eq (p M N G : ℝ) : (p * (M / 2)) ^ 2 / (16 * (N * G)) = p ^ 2 / (64 * G) * (M ^ 2 / N) := by
  ring

/-- Chebyshev's inequality for one list: `p` is a probability that is at least `1 − e` if `f ≥ M/2`. -/
theorem quadratic_le {K p e f m M : ℝ} (hK0 : 0 ≤ K) (hK : K * (M / 2) ^ 2 = 1) (he : 0 ≤ e) (hp : 0 ≤ p) (hM : 0 < M)
    (hMm : M ≤ m) (h : M / 2 ≤ f → 1 - e ≤ p) :
    1 - e - K * m ^ 2 + 2 * K * m * f + -K * f ^ 2 ≤ p := by
  have e1 : 1 - e - K * m ^ 2 + 2 * K * m * f + -K * f ^ 2 = 1 - e - K * (m - f) ^ 2 := by ring
  rw [e1]
  by_cases hf : M / 2 ≤ f
  · have h1 := h hf
    have h2 := mul_nonneg hK0 (sq_nonneg (m - f))
    linarith only [h1, h2]
  · have hf' : f < M / 2 := not_le.1 hf
    have h1 : M / 2 ≤ m - f := by linarith only [hf', hMm]
    have h2 : (M / 2) ^ 2 ≤ (m - f) ^ 2 := pow_le_pow_left₀ (by linarith only [hM]) h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hK0
    rw [hK] at h3
    linarith only [h3, he, hp]

/-- **Chebyshev's inequality for a random schedule.** If `P ≥ 1 − e` on the lists with `φ ≥ M/2`, and `φ` has mean
`m ≥ M` and variance at most `V`, then `P` has mean at least `1 − e − K V`, `K = 4/M²`. -/
theorem le_mean_of_variance (X : RandomSchedule n) {φ P : List (Edge n) → ℝ} {K e m M V : ℝ} (hK0 : 0 ≤ K)
    (hK : K * (M / 2) ^ 2 = 1) (he : 0 ≤ e) (hP : ∀ l, 0 ≤ P l) (hM : 0 < M) (hMm : M ≤ m)
    (h : ∀ l, M / 2 ≤ φ l → 1 - e ≤ P l) (h1 : X.mean φ = m) (h2 : X.mean (fun S => φ S ^ 2) ≤ m ^ 2 + V) :
    1 - e - K * V ≤ X.mean P := by
  have h3 : X.mean (fun S => 1 - e - K * m ^ 2 + 2 * K * m * φ S + -K * φ S ^ 2) ≤ X.mean P :=
    X.mean_mono fun l => quadratic_le hK0 hK he (hP l) hM hMm (h l)
  rw [mean_quadratic X (1 - e - K * m ^ 2) (2 * K * m) (-K) φ, h1] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 hK0
  linarith only [h3, h4]

/-- **The error of `T` random pairs against two parallel queries**, for every number `M > 0` below the mass
`⟨1, A^T 1⟩`: `1 − ε ≤ 3 exp (−κ M²/n) + 16 T/M²`. -/
theorem one_sub_le_random [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) {T : ℕ} {M ε : ℝ} (hM : 0 < M) (hMT : M ≤ siteMass (1 / ((q : ℝ) ^ 2 + 1)) w T)
    (herr : ParErrLe (randLaw q (randomEdges w h0 h1 T)) 2 0 ε) :
    1 - ε ≤ 3 * Real.exp (-(gapConst q * (M ^ 2 / n))) + 4 / M ^ 2 * (4 * (T : ℝ)) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1 : ℝ) < q := by linarith only [hqr]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith only [hqr])).2 (by linarith only [hqr])
  have hG := one_le_varConst hq
  have hV : 0 < (n : ℝ) * varConst q := mul_pos hn0 (by linarith only [hG])
  have hnV : (n : ℝ) ≤ 2 * (n * varConst q) := by
    have h := mul_le_mul_of_nonneg_left hG hn0.le
    linarith only [h, hn0]
  have hg : 0 ≤ (1 - 1 / (q : ℝ)) * (M / 2) := mul_nonneg (sub_nonneg.2 hinv) (by linarith only [hM])
  have hE : ((1 - 1 / (q : ℝ)) * (M / 2)) ^ 2 / (16 * (n * varConst q)) = gapConst q * (M ^ 2 / n) :=
    exponent_eq _ _ _ _
  obtain ⟨g, hgdef⟩ : ∃ g, g = (1 - 1 / (q : ℝ)) * (M / 2) := ⟨_, rfl⟩
  rw [← hgdef] at hg hE
  -- the two terms of the bound
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-(gapConst q * (M ^ 2 / n))) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact (Real.exp_pos _).le
  obtain ⟨K, hKdef⟩ : ∃ K, K = 4 / M ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact (div_pos (by norm_num) (pow_pos hM 2)).le
  have hK : K * (M / 2) ^ 2 = 1 := by
    have h : K * M ^ 2 = 4 := by rw [hKdef, div_mul_cancel₀ _ (pow_pos hM 2).ne']
    linear_combination (1 / 4 : ℝ) * h
  rw [← hEdef, ← hKdef]
  -- Haar
  have hH := sum_accept_haar_le hq hn hg hnV
  rw [hE, ← hEdef] at hH
  -- one list
  have hlist : ∀ l : List (Edge n), M / 2 ≤ ∑ i, siteAct (1 / ((q : ℝ) ^ 2 + 1)) l (fun _ => 1) i →
      1 - E ≤ ∑ s ∈ GateCount.accept n q g, signLaw (listState q l) s := by
    intro l hl
    have h2 := le_evL_siteSum_siteAct hqr l.reverse
    rw [sum_siteAct_reverse] at h2
    have h3 : g ≤ (1 - 1 / (q : ℝ)) * ∑ i, siteAct (1 / ((q : ℝ) ^ 2 + 1)) l (fun _ => 1) i := by
      rw [hgdef]
      exact mul_le_mul_of_nonneg_left hl (sub_nonneg.2 hinv)
    have hm : n / q + g ≤ evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse siteSum := by linarith only [h2, h3]
    have hW : n - evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse siteSum ≤
        n * varConst q * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) := by
      have e : (n : ℝ) * varConst q * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) = n - n / q := by
        rw [mul_assoc, varConst_mul hq, mul_sub, mul_one, mul_one_div]
      rw [e]
      linarith only [hm, hg]
    have h4 := le_sum_accept hq l hg hV hm hW
    rwa [hE, ← hEdef] at h4
  -- the mean over the list
  obtain ⟨m, hmdef⟩ : ∃ m, m = siteMass (1 / ((q : ℝ) ^ 2 + 1)) w T := ⟨_, rfl⟩
  rw [← hmdef] at hMT
  have hm1 : (randomEdges w h0 h1 T).mean (fun S => ∑ i, siteAct (1 / ((q : ℝ) ^ 2 + 1)) S (fun _ => 1) i) = m :=
    (mean_siteSum h0 h1 (1 / ((q : ℝ) ^ 2 + 1)) T).trans hmdef.symm
  have hm2 : (randomEdges w h0 h1 T).mean
      (fun S => (∑ i, siteAct (1 / ((q : ℝ) ^ 2 + 1)) S (fun _ => 1) i) ^ 2) ≤ m ^ 2 + 4 * (T : ℝ) := by
    rw [hmdef]
    exact mean_sq_siteSum_le h0 h1 (weight_mem hq').1 (weight_mem hq').2 T
  have h5 : 1 - E - K * (4 * (T : ℝ)) ≤ (randomEdges w h0 h1 T).mean
      (fun l => ∑ s ∈ GateCount.accept n q g, signLaw (listState q l) s) :=
    le_mean_of_variance (randomEdges w h0 h1 T)
      (φ := fun S => ∑ i, siteAct (1 / ((q : ℝ) ^ 2 + 1)) S (fun _ => 1) i)
      (P := fun l => ∑ s ∈ GateCount.accept n q g, signLaw (listState q l) s)
      hK0 hK hE0 (fun l => Finset.sum_nonneg fun s _ => signLaw_nonneg (posSemidef_listState l) s) hM hMT hlist hm1 hm2
  have hacc := mean_accept_sub_le (randomEdges w h0 h1 T) herr (GateCount.accept n q g)
  linarith only [h5, hacc, hH]

/-! ## Large `n` -/

/-- `N^(1 + η/2) ≤ (N (1 − a)^T)²` if `T ≤ (1 − η) B N log N`, `a = 1/(2 B N)` and `a ≤ min (1/2) (η/2)`. -/
theorem mul_rpow_le_mass_sq {N a B η : ℝ} {T : ℕ} (hN : 1 ≤ N) (ha : a * (2 * B * N) = 1) (ha0 : 0 < a)
    (ha1 : a ≤ 1 / 2) (ha2 : a ≤ η / 2) (hT : (T : ℝ) ≤ (1 - η) * (B * N * Real.log N)) :
    N * N ^ (η / 2) ≤ (N * (1 - a) ^ T) ^ 2 := by
  have hN0 : 0 < N := by linarith only [hN]
  have hr : 0 < 1 - a := by linarith only [ha1]
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN
  obtain ⟨b, hb⟩ : ∃ b, b = -Real.log (1 - a) := ⟨_, rfl⟩
  have hb1 : b * (1 - a) ≤ a := by
    have h1 := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hr) hr.le
    have h2 : (1 - (1 - a)⁻¹) * (1 - a) = -a := by linear_combination (-1 : ℝ) * inv_mul_cancel₀ hr.ne'
    rw [h2] at h1
    rw [hb]
    linarith only [h1]
  have hTa : 2 * (T : ℝ) * a ≤ (1 - η) * Real.log N := by
    have h1 := mul_le_mul_of_nonneg_right hT (show 0 ≤ 2 * a by linarith only [ha0])
    have h2 : (1 - η) * (B * N * Real.log N) * (2 * a) = (1 - η) * Real.log N := by
      linear_combination (1 - η) * Real.log N * ha
    rw [h2] at h1
    linarith only [h1]
  have hη : 0 ≤ η := by linarith only [ha0, ha2]
  have hTb : 2 * (T : ℝ) * b ≤ (1 - η / 2) * Real.log N := by
    refine le_of_mul_le_mul_right ?_ hr
    have h1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 2 * (T : ℝ) by positivity)
    have h2 : 0 ≤ Real.log N * (η / 2 - a + η / 2 * a) :=
      mul_nonneg hl (add_nonneg (sub_nonneg.2 ha2) (mul_nonneg (by linarith only [hη]) ha0.le))
    have h3 : (1 - η / 2) * Real.log N * (1 - a) - (1 - η) * Real.log N =
        Real.log N * (η / 2 - a + η / 2 * a) := by ring
    linarith only [h1, h2, h3, hTa]
  have e1 : N * N ^ (η / 2) = Real.exp (Real.log N + Real.log N * (η / 2)) := by
    rw [Real.exp_add, Real.exp_log hN0, Real.rpow_def_of_pos hN0]
  have e2 : (N * (1 - a) ^ T) ^ 2 = Real.exp ((2 : ℕ) * (Real.log N + T * Real.log (1 - a))) := by
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log hN0, Real.exp_nat_mul, Real.exp_log hr]
  rw [e1, e2]
  refine Real.exp_le_exp.2 ?_
  have h4 : Real.log (1 - a) = -b := by rw [hb, neg_neg]
  rw [h4, Nat.cast_ofNat]
  linarith only [hTb]

/-- `log x ≤ (4/η) x^(η/4)`. -/
theorem log_le_mul_rpow {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : Real.log x ≤ 4 / η * x ^ (η / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (η / 4))
  rw [Real.log_rpow hx] at h1
  have h2 : 4 / η * (η / 4 * Real.log x) = Real.log x := by
    have h3 : 4 / η * η = 4 := div_mul_cancel₀ _ hη.ne'
    linear_combination (Real.log x / 4) * h3
  have h4 : 0 ≤ 4 / η := by positivity
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (sub_le_self _ zero_le_one)) h4
  rwa [h2] at h5

/-- `e^{−z} ≤ 1/z`. -/
theorem exp_neg_le_inv {z : ℝ} (hz : 0 < z) : Real.exp (-z) ≤ z⁻¹ := by
  rw [Real.exp_neg]
  refine inv_anti₀ hz ?_
  linarith only [Real.add_one_le_exp z]

/-- The right side of `one_sub_le_random` for `M² ≥ n y²`, `T ≤ B n log n` and `log n ≤ (4/η) y`, `y ≥ 1`. -/
theorem error_le {κ B η y N M T : ℝ} (hκ : 0 < κ) (hB : 0 < B) (hη : 0 < η) (hy : 1 ≤ y) (hN : 0 < N) (hT0 : 0 ≤ T)
    (hM : N * (y * y) ≤ M ^ 2) (hT : T ≤ B * N * (4 / η * y)) :
    3 * Real.exp (-(κ * (M ^ 2 / N))) + 4 / M ^ 2 * (4 * T) ≤ (3 / κ + 64 * B / η) / y := by
  have hy0 : 0 < y := by linarith only [hy]
  have hyy : 0 < y * y := mul_pos hy0 hy0
  have hNy : 0 < N * (y * y) := mul_pos hN hyy
  have hyle : y ≤ y * y := le_mul_of_one_le_left hy0.le hy
  -- the exponential
  have h1 : κ * y ≤ κ * (M ^ 2 / N) := by
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    rw [le_div_iff₀ hN]
    refine le_trans ?_ hM
    rw [mul_comm N]
    exact mul_le_mul_of_nonneg_right hyle hN.le
  have h2 : Real.exp (-(κ * (M ^ 2 / N))) ≤ (κ * y)⁻¹ :=
    (Real.exp_le_exp.2 (neg_le_neg h1)).trans (exp_neg_le_inv (mul_pos hκ hy0))
  -- the variance
  have h3 : 4 / M ^ 2 * (4 * T) ≤ 64 * B / η / y := by
    have h4 : 4 / M ^ 2 ≤ 4 / (N * (y * y)) := div_le_div_of_nonneg_left (by norm_num) hNy hM
    have h5 : 4 / M ^ 2 * (4 * T) ≤ 4 / (N * (y * y)) * (4 * (B * N * (4 / η * y))) :=
      mul_le_mul h4 (mul_le_mul_of_nonneg_left hT (by norm_num)) (by linarith only [hT0]) (div_pos (by norm_num) hNy).le
    refine h5.trans (le_of_eq ?_)
    have a1 : N * N⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
    have a2 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0.ne'
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination 64 * B * η⁻¹ * y⁻¹ * (y * y⁻¹) * a1 + 64 * B * η⁻¹ * y⁻¹ * a2
  have h6 : (3 / κ + 64 * B / η) / y = 3 * (κ * y)⁻¹ + 64 * B / η / y := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [h6]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3

end StrongKDesign.RandomEdgeSharp

namespace StrongKDesign

open RandomEdgeSharp

/-- **Random edges, weak additive error**, for all probabilities of the pairs. -/
theorem randomEdgeAdditiveLowerSharp : RandomEdgeAdditiveLowerSharp := by
  intro q η ε hq hη hε
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hE : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith only [hqr]
  have hD : 0 < (q : ℝ) ^ 2 + 1 := by linarith only [hE]
  have hδ : 0 < 1 - ε := sub_pos.2 hε
  have hκ := gapConst_pos hq
  obtain ⟨B, hBdef⟩ : ∃ B, B = ((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdef]
    exact div_pos hD (by linarith only [hE])
  -- the size of `n`
  have hlim : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (η / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (show 0 < η / 4 by linarith only [hη])).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually (Filter.eventually_ge_atTop ((3 / gapConst q + 64 * B / η) / (1 - ε) + 1)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / B)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / (B * η))
  refine ⟨N₀ + N₁ + N₂ + 2, fun n k T w h0 h1 hn hk hd => ?_⟩
  rw [← hBdef]
  by_contra hT
  push Not at hT
  have : NeZero q := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hBn : 1 ≤ B * n := by
    have h2 : (N₁ : ℝ) ≤ n := by exact_mod_cast (show N₁ ≤ n by omega)
    have h3 := (div_le_iff₀ hB).1 (hN₁.trans h2)
    linarith only [h3]
  have hBηn : 1 ≤ B * n * η := by
    have h2 : (N₂ : ℝ) ≤ n := by exact_mod_cast (show N₂ ≤ n by omega)
    have h3 := (div_le_iff₀ (mul_pos hB hη)).1 (hN₂.trans h2)
    linarith only [h3]
  have hy : (3 / gapConst q + 64 * B / η) / (1 - ε) + 1 ≤ (n : ℝ) ^ (η / 4) := hN₀ n (by omega)
  have hC : 0 < 3 / gapConst q + 64 * B / η :=
    add_pos (div_pos (by norm_num) hκ) (div_pos (mul_pos (by norm_num) hB) hη)
  have hy1 : 1 ≤ (n : ℝ) ^ (η / 4) := by
    have h2 : 0 < (3 / gapConst q + 64 * B / η) / (1 - ε) := div_pos hC hδ
    linarith only [hy, h2]
  -- the rate `a = 2γ/n`
  obtain ⟨a, hadef⟩ : ∃ a, a = 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [hadef]
    exact div_pos (by linarith only [hE]) (mul_pos hD hn0)
  have ha : a * (2 * B * n) = 1 := by
    have a1 : ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1)⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    have a2 : ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - 1)⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
    have a3 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
    rw [hadef, hBdef]
    generalize (q : ℝ) ^ 2 + 1 = D at a1 ⊢
    generalize (q : ℝ) ^ 2 - 1 = F at a2 ⊢
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination F * F⁻¹ * ((n : ℝ) * (n : ℝ)⁻¹) * a1 + ((n : ℝ) * (n : ℝ)⁻¹) * a2 + a3
  have ha1 : a ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hBn ha0.le
    linarith only [h2, ha]
  have ha2 : a ≤ η / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hBηn ha0.le
    have h3 : a * (B * n * η) = η / 2 := by linear_combination (η / 2) * ha
    rw [h3, mul_one] at h2
    exact h2
  -- the mass
  have hsq := mul_rpow_le_mass_sq hn1 ha ha0 ha1 ha2 hT.le
  have hyy : (n : ℝ) ^ (η / 2) = (n : ℝ) ^ (η / 4) * (n : ℝ) ^ (η / 4) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  rw [hyy] at hsq
  have hM : 0 < (n : ℝ) * (1 - a) ^ T := mul_pos hn0 (pow_pos (by linarith only [ha1]) T)
  have hMT : (n : ℝ) * (1 - a) ^ T ≤ siteMass (1 / ((q : ℝ) ^ 2 + 1)) w T := by
    rw [hadef]
    exact pow_rate_le_siteMass hn2 h0 h1 T
  have hTle : (T : ℝ) ≤ B * n * (4 / η * (n : ℝ) ^ (η / 4)) := by
    have h2 : 0 ≤ B * n * Real.log n := mul_nonneg (mul_pos hB hn0).le (Real.log_nonneg hn1)
    have h3 := mul_le_mul_of_nonneg_left (log_le_mul_rpow hn0 hη) (mul_pos hB hn0).le
    have h4 := mul_nonneg hη.le h2
    refine hT.le.trans (le_trans ?_ h3)
    linarith only [h4]
  have herr := ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) hd 2 hk
  have h5 := (one_sub_le_random hq (by omega) h0 h1 hM hMT herr).trans
    (error_le hκ hB hη hy1 hn0 (Nat.cast_nonneg T) hsq hTle)
  -- the contradiction
  have hy0 : 0 < (n : ℝ) ^ (η / 4) := by linarith only [hy1]
  rw [le_div_iff₀ hy0] at h5
  have h6 : (3 / gapConst q + 64 * B / η) / (1 - ε) < (n : ℝ) ^ (η / 4) := by linarith only [hy]
  rw [div_lt_iff₀ hδ] at h6
  exact lt_irrefl _ (h5.trans_lt (h6.trans_eq (mul_comm _ _)))

end StrongKDesign

end
