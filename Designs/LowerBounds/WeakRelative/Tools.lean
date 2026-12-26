import Designs.ApproxDesign.StrongMono
import Designs.LowerBounds.WeakRelative.Characters
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.SecondMoments.Converse
import Designs.Weak.Relative.SecondMoments.SignChain.Labels
import Results.Definitions.ScheduleLaw

/-!
# Lower bounds for weak relative error: the common steps

The numbers `y_i ∈ [1/q, 1]` and the action `schedAct` of a circuit on functions of a set of sites are in
`Characters.lean`. The steps that fixed circuits, random matchings and random pairs share are:

* `mean_sum_schedAct_le`: a weak `k`-design, `k ≥ 2`, with relative error `ε` satisfies
  `E ∑_A schedAct q S 1 A ≤ (1 + ε) 2 ((q + 1)/q)^n`. The right side without `1 + ε` is an upper bound for the value of
  Haar.
* `le_sum_of_le`: if `H A = H Aᶜ ≥ ∏_{i ∈ A} y_i` for all `A` and `4 y_i ≤ r² (1 + y_i)²`, then
  `(2 − r^n) ∏_i (1 + y_i) ≤ ∑_A H A`. For `a = ∏_{i ∈ A} y_i` and `b = ∏_{i ∉ A} y_i` this uses
  `max a b ≥ a + b − √(ab)`.
* `le_prod_one_add`: `((q + 1)/q)^n (1 + n g/(q + 1)) ≤ ∏_i (1 + y_i)` if `n g ≤ ∑_i (q y_i − 1)`.
* `card_mul_le_sum`: the inequality of the means, `n g ≤ ∑_i w_i` if `g^n ≤ ∏_i w_i`.
* `four_mul_le`: `4 t ≤ ρ² (1 + t)²` for `0 ≤ t ≤ 2q/(q² + 1)`, where `ρ² = 1 − ((q − 1)/(q + 1))⁴`.
* `le_three_mul`, `log_sub_log_le`: the last arithmetic steps.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakRelativeLower

open BlockEquilibration

variable {n : ℕ}

/-! ## The value of a design -/

theorem pow_mul_sectorKernel_le {q : ℝ} (hq : 1 < q) :
    2 ^ n * sectorKernel q (plus n) (plus n) ≤ 2 * ((q + 1) / q) ^ n := by
  have hq0 : 0 < q := by linarith only [hq]
  have hpar : parity (plus n) = 1 := Finset.prod_eq_one fun _ _ => by simp [plus, spin]
  have hpi : 2 ^ n * piWeight q (plus n) = ((q + 1) / q) ^ n := by
    have h1 : piWeight q (plus n) = ((1 + 1 / q) / 2) ^ n := by
      have h : ∀ i : Fin n, (1 + spin (plus n i) / q) / 2 = (1 + 1 / q) / 2 := fun i => by simp [plus, spin]
      unfold piWeight
      simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (q + 1) / q = 1 + 1 / q := by rw [add_div, div_self hq0.ne']
    have h3 : 2 * ((1 + 1 / q) / 2) = 1 + 1 / q := by ring
    rw [h1, ← mul_pow, h2, h3]
  have hM : 1 / 2 ≤ sectorMass n q 1 := by
    rw [SLab.sectorMass_eq hq (Or.inl rfl)]
    have h : 0 ≤ q⁻¹ ^ n := pow_nonneg (inv_nonneg.2 hq0.le) n
    linarith only [h]
  have hp : 0 ≤ ((q + 1) / q) ^ n := by positivity
  rw [sectorKernel, ite_eq_left rfl, sectorWeight_eq, hpar, ← mul_div_assoc, hpi, div_le_iff₀ (by linarith only [hM])]
  have h := mul_le_mul_of_nonneg_left hM hp
  linarith only [h]

/-- **The hypothesis in terms of `schedAct`.** -/
theorem mean_sum_schedAct_le {q k : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) {X : RandomSchedule n} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ApproxDesign.IsRelativeDesign (ApproxDesign.scheduleLaw q X) k ε) :
    X.mean (fun S => ∑ A, schedAct (q : ℝ) S (fun _ => 1) A) ≤ (1 + ε) * (2 * (((q : ℝ) + 1) / q) ^ n) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : X.MomentLe q (1 + ε) :=
    ((StrongKDesign.moment_iff_weakRelLe (q := q) (by omega) X ε).2
      ((StrongKDesign.isRelativeDesign_scheduleLaw_iff (q := q) (by omega) X 2 ε).1 (h.of_le hk))).2
  have h2 := mean_schedKernel_le_of_momentLe hn hq h1 (plus n) (plus n)
  have h3 : X.mean (fun S => ∑ A, schedAct (q : ℝ) S (fun _ => 1) A) =
      2 ^ n * X.mean fun S => schedKernel (q : ℝ) (toGateList S.get) (plus n) (plus n) := by
    rw [← X.mean_const_mul]
    exact congrArg X.mean (funext fun S => (pow_mul_schedKernel hq' S).symm)
  calc X.mean (fun S => ∑ A, schedAct (q : ℝ) S (fun _ => 1) A)
      = 2 ^ n * X.mean fun S => schedKernel (q : ℝ) (toGateList S.get) (plus n) (plus n) := h3
    _ ≤ 2 ^ n * ((1 + ε) * sectorKernel (q : ℝ) (plus n) (plus n)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + ε) * (2 ^ n * sectorKernel (q : ℝ) (plus n) (plus n)) := by ring
    _ ≤ (1 + ε) * (2 * (((q : ℝ) + 1) / q) ^ n) :=
        mul_le_mul_of_nonneg_left (pow_mul_sectorKernel_le hq') (by linarith only [hε])

/-! ## The sum over the sets -/

/-- `h ≥ a + b − g` if `h ≥ a`, `h ≥ b` and `a b ≤ g²`. -/
theorem add_sub_le_of_mul_le {a b g h : ℝ} (hg : 0 ≤ g) (ha : a ≤ h) (hb : b ≤ h) (hab : a * b ≤ g * g) :
    a + b - g ≤ h := by
  by_contra hc
  push Not at hc
  have h1 : g < a := by linarith only [hc, hb]
  have h2 : g < b := by linarith only [hc, ha]
  linarith only [hab, mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_nonneg hg (sub_pos.2 h1).le,
    mul_nonneg hg (sub_pos.2 h2).le]

/-- **The sum over the sets.** -/
theorem le_sum_of_le {H : Finset (Fin n) → ℝ} {y : Fin n → ℝ} {r : ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (h1 : ∀ A, ∏ i ∈ A, y i ≤ H A) (h2 : ∀ A, H Aᶜ = H A) (hr0 : 0 ≤ r)
    (hr : ∀ i, 4 * y i ≤ r ^ 2 * (1 + y i) ^ 2) : (2 - r ^ n) * ∏ i, (1 + y i) ≤ ∑ A, H A := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ i, (1 + y i) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Finset.prod_nonneg fun i _ => by linarith only [hy0 i]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨g, hg⟩ : ∃ g, g = r ^ n * P / 2 ^ n := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact div_nonneg (mul_nonneg (pow_nonneg hr0 n) hP0) h2n.le
  have hgm : 2 ^ n * g = r ^ n * P := by rw [hg, mul_comm, div_mul_cancel₀ _ h2n.ne']
  have hprod : ∏ i, y i ≤ g * g := by
    have a : ∏ i, (4 * y i) ≤ ∏ i, (r ^ 2 * (1 + y i) ^ 2) :=
      Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by norm_num) (hy0 i)) fun i _ => hr i
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow, ← hP] at a
    have e1 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]
      norm_num
    have e2 : (r ^ 2) ^ n = r ^ n * r ^ n := by rw [sq, mul_pow]
    rw [e1, e2] at a
    have b : 2 ^ n * 2 ^ n * (g * g) = r ^ n * r ^ n * P ^ 2 := by
      linear_combination (2 ^ n * g + r ^ n * P) * hgm
    refine le_of_mul_le_mul_left ?_ (mul_pos h2n h2n)
    rw [b]
    exact a
  have key : ∀ A : Finset (Fin n), (∏ i ∈ A, y i) + (∏ i ∈ Aᶜ, y i) - g ≤ H A := fun A => by
    have h4 := h1 Aᶜ
    rw [h2] at h4
    exact add_sub_le_of_mul_le hg0 (h1 A) h4 ((Finset.prod_mul_prod_compl A y).trans_le hprod)
  have hs1 : ∑ A : Finset (Fin n), ∏ i ∈ A, y i = P := by rw [hP, Finset.prod_one_add, Finset.powerset_univ]
  have hs2 : ∑ A : Finset (Fin n), ∏ i ∈ Aᶜ, y i = P :=
    (Finset.sum_nbij' (fun A => Aᶜ) (fun A => Aᶜ) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun A _ => compl_compl A) (fun A _ => compl_compl A) fun _ _ => rfl).trans hs1
  have hcard : (Fintype.card (Finset (Fin n)) : ℝ) = 2 ^ n := by simp
  rw [← hP]
  calc (2 - r ^ n) * P = P + P - 2 ^ n * g := by
        rw [hgm]
        ring
    _ = ∑ A : Finset (Fin n), ((∏ i ∈ A, y i) + (∏ i ∈ Aᶜ, y i) - g) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard]
    _ ≤ _ := Finset.sum_le_sum fun A _ => key A

/-! ## Products and sums -/

theorem one_add_sum_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    1 + ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1 + w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => hw i
    have h1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + w a by linarith only [hw a])
    have h2 := mul_nonneg (hw a) h0
    linarith only [h1, h2]

/-- The inequality of the means: `n g ≤ ∑ w_i` if `g^n ≤ ∏ w_i`. -/
theorem card_mul_le_sum {w : Fin n → ℝ} {g : ℝ} (hg : 0 < g) (hw : ∀ i, 0 ≤ w i) (h : g ^ n ≤ ∏ i, w i) :
    n * g ≤ ∑ i, w i := by
  have h1 : ∏ i, (w i / g) ≤ ∏ i, Real.exp (w i / g - 1) :=
    Finset.prod_le_prod₀ (fun i _ => div_nonneg (hw i) hg.le) fun i _ => by
      linarith only [Real.add_one_le_exp (w i / g - 1)]
  have h2 : (1 : ℝ) ≤ ∏ i, (w i / g) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_div_iff₀ (pow_pos hg n),
      one_mul]
    exact h
  rw [← Real.exp_sum] at h1
  have h3 : 0 ≤ ∑ i, (w i / g - 1) := by
    by_contra h4
    push Not at h4
    have h5 := Real.exp_lt_exp.2 h4
    rw [Real.exp_zero] at h5
    linarith only [h1, h2, h5]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sub_nonneg, le_div_iff₀ hg] at h3
  exact h3

/-- **The product `∏ (1 + y_i)`** compared with its value at `y = 1/q`. -/
theorem le_prod_one_add {q : ℝ} (hq : 1 < q) {y : Fin n → ℝ} (hy : ∀ i, 1 ≤ q * y i) {g : ℝ}
    (h : n * g ≤ ∑ i, (q * y i - 1)) :
    ((q + 1) / q) ^ n * (1 + n * g / (q + 1)) ≤ ∏ i, (1 + y i) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q + 1 := by linarith only [hq]
  have e : ∀ i, 1 + y i = (q + 1) / q * (1 + (q * y i - 1) / (q + 1)) := fun i => by
    have a1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
    have a2 : (q + 1) * (q + 1)⁻¹ = 1 := mul_inv_cancel₀ hq1.ne'
    linear_combination (-(1 + y i)) * a1 - q⁻¹ * (q * y i - 1) * a2
  have e' : ∏ i, (1 + y i) = ((q + 1) / q) ^ n * ∏ i, (1 + (q * y i - 1) / (q + 1)) := by
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [e']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (one_add_sum_le univ fun i => div_nonneg (sub_nonneg.2 (hy i)) hq1.le)
  rw [← Finset.sum_div]
  have h1 := div_le_div_of_nonneg_right h hq1.le
  linarith only [h1]

/-! ## The constant `ρ` -/

/-- `ρ = √(1 − ((q − 1)/(q + 1))⁴)` is in `(0, 1]`. -/
theorem rho_spec {q : ℝ} (hq : 1 < q) :
    0 < Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ∧ Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ≤ 1 ∧
      Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ 2 = 1 - ((q - 1) / (q + 1)) ^ 4 := by
  have h0 : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith only [hq]) (by linarith only [hq])
  have h1 : (q - 1) / (q + 1) < 1 := (div_lt_one (by linarith only [hq])).2 (by linarith only [hq])
  have h2 : ((q - 1) / (q + 1)) ^ 4 < 1 := pow_lt_one₀ h0 h1 (by norm_num)
  have h3 : 0 ≤ ((q - 1) / (q + 1)) ^ 4 := pow_nonneg h0 4
  exact ⟨Real.sqrt_pos.2 (by linarith only [h2]), Real.sqrt_le_one.2 (by linarith only [h3]),
    Real.sq_sqrt (by linarith only [h2])⟩

/-- `4 t ≤ ρ² (1 + t)²` for `0 ≤ t ≤ 2q/(q² + 1)`, with equality at the right end. -/
theorem four_mul_le {q t : ℝ} (hq : 1 < q) (ht0 : 0 ≤ t) (ht : t ≤ eta q) :
    4 * t ≤ (1 - ((q - 1) / (q + 1)) ^ 4) * (1 + t) ^ 2 := by
  have hD : q ^ 2 + 1 ≠ 0 := by positivity
  have hq1 : 0 < q + 1 := by linarith only [hq]
  have h4 : (q + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hq1.ne'
  have e1 : 1 + eta q = (q + 1) ^ 2 / (q ^ 2 + 1) := by
    rw [eta, eq_div_iff hD, add_mul, one_mul, div_mul_cancel₀ _ hD]
    ring
  have e2 : 1 - ((q - 1) / (q + 1)) ^ 4 = 8 * q * (q ^ 2 + 1) / (q + 1) ^ 4 := by
    rw [div_pow, eq_div_iff h4, sub_mul, one_mul, div_mul_cancel₀ _ h4]
    ring
  have hk : (1 - ((q - 1) / (q + 1)) ^ 4) * (1 + eta q) ^ 2 = 4 * eta q := by
    rw [e1, e2, div_pow, div_mul_div_comm, eta, ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero h4 (pow_ne_zero 2 hD)) hD]
    ring
  have h0 := zero_lt_eta hq
  have h1 := eta_lt_one' hq
  have h2 : 0 ≤ 1 - eta q * t := by
    have h3 : eta q * t ≤ 1 := (mul_le_of_le_one_left ht0 h1.le).trans (ht.trans h1.le)
    linarith only [h3]
  have h : t * (1 + eta q) ^ 2 ≤ eta q * (1 + t) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 ht) h2]
  have hpos : 0 < (1 + eta q) ^ 2 := pow_pos (by linarith only [h0]) 2
  refine le_of_mul_le_mul_right ?_ hpos
  linear_combination 4 * h - (1 + t) ^ 2 * hk

/-! ## The last steps -/

/-- `ε` is positive if it is at least `ρ^n`. -/
theorem relEps_pos {q ε : ℝ} (hq : 1 < q) (h : Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ n ≤ ε) : 0 < ε :=
  (pow_pos (rho_spec hq).1 n).trans_le h

/-- `(2 − a) (1 + w) ≤ 2 (1 + ε)` and `0 ≤ a ≤ ε ≤ 1` give `w ≤ 3 ε`. -/
theorem le_three_mul {a w ε B : ℝ} (hB : 0 < B) (ha : a ≤ ε) (hε : ε ≤ 1) (hw : 0 ≤ w)
    (h : (2 - a) * (B * (1 + w)) ≤ (1 + ε) * (2 * B)) : w ≤ 3 * ε := by
  have h1 : (2 - a) * (1 + w) ≤ (1 + ε) * 2 := by
    refine le_of_mul_le_mul_right ?_ hB
    linear_combination h
  have h2 : 0 ≤ w * (1 - a) := mul_nonneg hw (by linarith only [ha, hε])
  nlinarith only [h1, h2, ha]

/-- The logarithmic form of the bounds. -/
theorem log_sub_log_le {q N ε v : ℝ} (hq : 1 < q) (hN : 0 < N) (hε : 0 < ε) (hv : 0 < v)
    (h : (q - 1) / (q + 1) * N * v⁻¹ ≤ 3 * ε) :
    Real.log (N / ε) - Real.log (3 * (q + 1) / (q - 1)) ≤ Real.log v := by
  have hq1 : 0 < q - 1 := by linarith only [hq]
  have hq2 : 0 < q + 1 := by linarith only [hq]
  have h2 : N / ε ≤ 3 * (q + 1) / (q - 1) * v := by
    rw [div_le_iff₀ hε]
    have h3 := mul_le_mul_of_nonneg_left h (mul_nonneg (div_nonneg hq2.le hq1.le) hv.le)
    have h4 : (q + 1) / (q - 1) * v * ((q - 1) / (q + 1) * N * v⁻¹) = N := by
      have a1 : (q + 1) * (q + 1)⁻¹ = 1 := mul_inv_cancel₀ hq2.ne'
      have a2 : (q - 1) * (q - 1)⁻¹ = 1 := mul_inv_cancel₀ hq1.ne'
      have a3 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
      linear_combination N * ((q - 1) * (q - 1)⁻¹ * (v * v⁻¹)) * a1 + N * (v * v⁻¹) * a2 + N * a3
    rw [h4] at h3
    refine h3.trans (le_of_eq ?_)
    ring
  have h5 := Real.log_le_log (div_pos hN hε) h2
  have h6 : 0 < 3 * (q + 1) / (q - 1) := div_pos (mul_pos (by norm_num) hq2) hq1
  rw [Real.log_mul h6.ne' hv.ne'] at h5
  linarith only [h5]

end StrongDesign.WeakRelativeLower

end
