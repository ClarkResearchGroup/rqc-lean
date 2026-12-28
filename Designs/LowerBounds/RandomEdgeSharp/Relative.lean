import Designs.LowerBounds.RandomEdgeSharp.Moments
import Designs.LowerBounds.WeakRelative.Tools
import Results.LowerBounds.EveryCircuit

/-!
# Weak relative error: every law of random edges needs `n log (n/ε) / (2γ)` gates

Statement: `RandomEdgeRelativeLowerSharp` in `Results/LowerBounds/EveryCircuit.lean`; `γ = (q² − 1)/(q² + 1)`.

## Proof

Let `P_S(+, +)` be the entry of the sign kernel of the list `S` at the all-true configuration, `y_i` the numbers
`chainVal q S i ∈ [1/q, 1]`, and `c = (q − 1)/(q + 1)`, `t_i = (q y_i − 1)/(q + 1) ∈ [0, c]`, `Z = ∑ t_i`. By
`WeakRelative/Characters.lean`, `2^n P_S(+, +) ≥ 2 ∏ (1 + y_i) − ∏ 2 √y_i`. In units of `((q + 1)/q)^n` the right side
is `2 P − √Q` with `P = ∏ (1 + t_i)` and `Q = ∏ (1 − c² + 2 (1 + c) t_i)`, and it is at least `2 + Z − ρ^n`
for `n ≥ 8 q`, `ρ² = 1 − c⁴` (`exists_core`):

* if `Z ≤ 4 c (1 + c)`, then `√Q ≤ ρ^n P`, by the inequality of the means and
  `1 − c² + 2 (1 + c) t ≤ (1 − c² + 2 c (1 + c) t) (1 + t)²`;
* if `Z ≥ 4 c (1 + c)`, then `√Q ≤ P`, and the second-order terms of `P` are at least `1`.

This holds for every list `S`, also if some sites have no gate. The bound is linear in `Z`, so it can be averaged over
`S`, and `E Z ≥ c n (1 − 2γ/n)^T` by `Moments.lean`. A design with relative error `ε` has mean value at most
`2 (1 + ε)`, hence `E Z ≤ 2 ε + ρ^n ≤ 3 ε`.

## Main results

* `le_sum_schedAct_linear`: the bound for one list.
* `randomEdgeRelativeLowerSharp`.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign.RandomEdgeSharp

open StrongDesign.WeakRelativeLower

variable {n : ℕ}

/-! ## Products and sums -/

/-- The inequality of the means: `∏ w_i ≤ g^n` if `∑ w_i ≤ n g`. -/
theorem prod_le_pow_of_sum_le {w : Fin n → ℝ} {g : ℝ} (hg : 0 < g) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i ≤ n * g) :
    ∏ i, w i ≤ g ^ n := by
  have h1 : ∏ i, (w i / g) ≤ ∏ i, Real.exp (w i / g - 1) :=
    Finset.prod_le_prod₀ (fun i _ => div_nonneg (hw i) hg.le) fun i _ => by
      linarith only [Real.add_one_le_exp (w i / g - 1)]
  have h2 : ∑ i, (w i / g - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sub_nonpos, div_le_iff₀ hg]
    exact h
  have h3 : Real.exp (∑ i, (w i / g - 1)) ≤ 1 := by
    have h4 := Real.exp_le_exp.2 h2
    rwa [Real.exp_zero] at h4
  rw [← Real.exp_sum] at h1
  have h5 := h1.trans h3
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_le_iff₀ (pow_pos hg n),
    one_mul] at h5
  exact h5

/-- One more factor `1 + x` in `second_order_le`. -/
theorem second_order_step {x S Q P : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h1 : 1 + S + (S ^ 2 - Q) / 2 ≤ P) (h2 : Q ≤ S ^ 2) :
    1 + (x + S) + ((x + S) ^ 2 - (x ^ 2 + Q)) / 2 ≤ (1 + x) * P ∧ x ^ 2 + Q ≤ (x + S) ^ 2 := by
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + x by linarith only [hx])
  have h4 : 0 ≤ x * (S ^ 2 - Q) := mul_nonneg hx (sub_nonneg.2 h2)
  have h5 : 0 ≤ x * S := mul_nonneg hx hS
  constructor
  · have e : (1 + x) * (1 + S + (S ^ 2 - Q) / 2) =
        1 + (x + S) + ((x + S) ^ 2 - (x ^ 2 + Q)) / 2 + x * (S ^ 2 - Q) / 2 := by ring
    rw [e] at h3
    linarith only [h3, h4]
  · have e : (x + S) ^ 2 = x ^ 2 + S ^ 2 + 2 * (x * S) := by ring
    rw [e]
    linarith only [h2, h5]

/-- The second-order bound for `∏ (1 + w_i)`. -/
theorem second_order_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    1 + ∑ i ∈ s, w i + ((∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2) / 2 ≤ ∏ i ∈ s, (1 + w i) ∧
      ∑ i ∈ s, w i ^ 2 ≤ (∑ i ∈ s, w i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact second_order_step (hw a) (Finset.sum_nonneg fun i _ => hw i) ih.1 ih.2

/-! ## The bound for numbers in `[0, c]` -/

/-- The tangent at `t = 0` of the ratio of the factors of `Q` and `P²`. -/
theorem factor_le_tangent {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    1 - c ^ 2 + 2 * (1 + c) * t ≤ (1 - c ^ 2 + 2 * c * (1 + c) * t) * (1 + t) ^ 2 := by
  have e : (1 - c ^ 2 + 2 * c * (1 + c) * t) * (1 + t) ^ 2 - (1 - c ^ 2 + 2 * (1 + c) * t) =
      t ^ 2 * (1 + 4 * c + 3 * c ^ 2) + 2 * c * (1 + c) * t ^ 3 := by ring
  have h : 0 ≤ t ^ 2 * (1 + 4 * c + 3 * c ^ 2) + 2 * c * (1 + c) * t ^ 3 := by positivity
  linarith only [e, h]

/-- The last step of `exists_core` for `Z ≥ 4 c (1 + c)`. -/
theorem core_arith {c Z Q P r : ℝ} (hc : 1 / 3 ≤ c) (hZ : 4 * c * (1 + c) < Z) (hso : 1 + Z + (Z ^ 2 - Q) / 2 ≤ P)
    (hsq : Q ≤ c * Z) (hr : 0 ≤ r) : 2 + Z - r ≤ 2 * P - P := by
  have hc0 : 0 ≤ c := by linarith only [hc]
  have d0 : 1 / 3 * (1 / 3) ≤ c * c := mul_le_mul hc hc (by norm_num) hc0
  have d1 : 16 / 9 ≤ Z := by linarith only [hZ, d0, hc]
  have d2 : 13 / 9 ≤ Z - c := by linarith only [hZ, d0, hc]
  have d3 : 16 / 9 * (13 / 9) ≤ Z * (Z - c) := mul_le_mul d1 d2 (by norm_num) (by linarith only [d1])
  linarith only [hso, hsq, d3, hr]

/-- **The core inequality**: `2 P − √Q ≥ 2 + Z − ρ^n`. The number `G` is an upper bound for `√Q`. -/
theorem exists_core {c ρ : ℝ} {t : Fin n → ℝ} (hc : 1 / 3 ≤ c) (hc1 : c < 1) (hn : 8 * (1 + c) ≤ n * (1 - c))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ^ 2 = 1 - c ^ 4) (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ c) :
    ∃ G, 0 ≤ G ∧ ∏ i, (1 - c ^ 2 + 2 * (1 + c) * t i) ≤ G * G ∧
      2 + ∑ i, t i - ρ ^ n ≤ 2 * ∏ i, (1 + t i) - G := by
  have hc0 : 0 < c := by linarith only [hc]
  have hc2 : c ^ 2 < 1 := by nlinarith only [hc0, hc1]
  have hZ0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => h0 i
  have hP1 : 1 + ∑ i, t i ≤ ∏ i, (1 + t i) := one_add_sum_le univ h0
  have hP0 : 0 ≤ ∏ i, (1 + t i) := by linarith only [hZ0, hP1]
  have hf0 : ∀ i, 0 ≤ 1 - c ^ 2 + 2 * (1 + c) * t i := fun i => by
    have h := mul_nonneg (show 0 ≤ 2 * (1 + c) by linarith only [hc0]) (h0 i)
    linarith only [h, hc2]
  have hρn0 : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
  have hρn1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1
  by_cases hZ : ∑ i, t i ≤ 4 * c * (1 + c)
  · refine ⟨ρ ^ n * ∏ i, (1 + t i), mul_nonneg hρn0 hP0, ?_, ?_⟩
    · -- the inequality of the means
      have ha0 : ∀ i, 0 ≤ 1 - c ^ 2 + 2 * c * (1 + c) * t i := fun i => by
        have h := mul_nonneg (show 0 ≤ 2 * c * (1 + c) by positivity) (h0 i)
        linarith only [h, hc2]
      have hc4 : 0 < 1 - c ^ 4 := by
        have e : 1 - c ^ 4 = (1 - c ^ 2) * (1 + c ^ 2) := by ring
        rw [e]
        exact mul_pos (sub_pos.2 hc2) (by positivity)
      have hsum : ∑ i, (1 - c ^ 2 + 2 * c * (1 + c) * t i) ≤ n * (1 - c ^ 4) := by
        have e : ∑ i, (1 - c ^ 2 + 2 * c * (1 + c) * t i) = n * (1 - c ^ 2) + 2 * c * (1 + c) * ∑ i, t i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
        have a1 := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2 * c * (1 + c) by positivity)
        have a2 := mul_le_mul_of_nonneg_left hn (show 0 ≤ c ^ 2 * (1 + c) by positivity)
        have e2 : (n : ℝ) * (1 - c ^ 4) - (n * (1 - c ^ 2) + 2 * c * (1 + c) * (4 * c * (1 + c))) =
            c ^ 2 * (1 + c) * (n * (1 - c)) - c ^ 2 * (1 + c) * (8 * (1 + c)) := by ring
        rw [e]
        linarith only [a1, a2, e2]
      have hprod := prod_le_pow_of_sum_le hc4 ha0 hsum
      have e3 : (1 - c ^ 4) ^ n = ρ ^ n * ρ ^ n := by rw [← hρ, sq, mul_pow]
      rw [e3] at hprod
      calc ∏ i, (1 - c ^ 2 + 2 * (1 + c) * t i)
          ≤ ∏ i, ((1 - c ^ 2 + 2 * c * (1 + c) * t i) * (1 + t i) ^ 2) :=
            Finset.prod_le_prod₀ (fun i _ => hf0 i) fun i _ => factor_le_tangent hc0.le (h0 i)
        _ = (∏ i, (1 - c ^ 2 + 2 * c * (1 + c) * t i)) * (∏ i, (1 + t i)) ^ 2 := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow]
        _ ≤ ρ ^ n * ρ ^ n * (∏ i, (1 + t i)) ^ 2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        _ = (ρ ^ n * ∏ i, (1 + t i)) * (ρ ^ n * ∏ i, (1 + t i)) := by ring
    · have b1 := mul_le_mul_of_nonneg_left hP1 (show 0 ≤ 2 - ρ ^ n by linarith only [hρn1])
      have b2 := mul_nonneg hZ0 (sub_nonneg.2 hρn1)
      linarith only [b1, b2]
  · refine ⟨∏ i, (1 + t i), hP0, ?_, ?_⟩
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => hf0 i) fun i _ => ?_
      linarith only [sq_nonneg (c - t i)]
    · have hso := (second_order_le univ h0).1
      have hsq : ∑ i, t i ^ 2 ≤ c * ∑ i, t i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (h1 i) (h0 i)
      exact core_arith hc (not_le.1 hZ) hso hsq hρn0

/-! ## The sum over the sets -/

/-- `2 ∏ (1 + y_i) − G ≤ ∑_A H A` if `H A = H Aᶜ ≥ ∏_{i ∈ A} y_i` and `∏ 4 y_i ≤ G²`. -/
theorem two_mul_prod_sub_le {H : Finset (Fin n) → ℝ} {y : Fin n → ℝ} {G : ℝ}
    (h1 : ∀ A, ∏ i ∈ A, y i ≤ H A) (h2 : ∀ A, H Aᶜ = H A) (hG0 : 0 ≤ G) (hG : ∏ i, (4 * y i) ≤ G * G) :
    2 * ∏ i, (1 + y i) - G ≤ ∑ A, H A := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨g, hg⟩ : ∃ g, g = G / 2 ^ n := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact div_nonneg hG0 h2n.le
  have hgm : 2 ^ n * g = G := by rw [hg, mul_comm, div_mul_cancel₀ _ h2n.ne']
  have hprod : ∏ i, y i ≤ g * g := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hG
    have e1 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]
      norm_num
    rw [e1, ← hgm] at hG
    refine le_of_mul_le_mul_left ?_ (mul_pos h2n h2n)
    refine hG.trans (le_of_eq ?_)
    ring
  have key : ∀ A : Finset (Fin n), (∏ i ∈ A, y i) + (∏ i ∈ Aᶜ, y i) - g ≤ H A := fun A => by
    have h4 := h1 Aᶜ
    rw [h2] at h4
    exact add_sub_le_of_mul_le hg0 (h1 A) h4 ((Finset.prod_mul_prod_compl A y).trans_le hprod)
  have hs1 : ∑ A : Finset (Fin n), ∏ i ∈ A, y i = ∏ i, (1 + y i) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hs2 : ∑ A : Finset (Fin n), ∏ i ∈ Aᶜ, y i = ∏ i, (1 + y i) :=
    (Finset.sum_nbij' (fun A => Aᶜ) (fun A => Aᶜ) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun A _ => compl_compl A) (fun A _ => compl_compl A) fun _ _ => rfl).trans hs1
  have hcard : (Fintype.card (Finset (Fin n)) : ℝ) = 2 ^ n := by simp
  calc 2 * ∏ i, (1 + y i) - G = (∏ i, (1 + y i)) + (∏ i, (1 + y i)) - 2 ^ n * g := by
        rw [hgm]
        ring
    _ = ∑ A : Finset (Fin n), ((∏ i ∈ A, y i) + (∏ i ∈ Aᶜ, y i) - g) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard]
    _ ≤ _ := Finset.sum_le_sum fun A _ => key A

/-! ## One list of gates -/

/-- `4 y` in terms of `c = (q − 1)/(q + 1)` and `t = (q y − 1)/(q + 1)`. -/
theorem four_mul_eq {q y : ℝ} (hq : 1 < q) :
    4 * y = (q + 1) / q * ((q + 1) / q) *
      (1 - ((q - 1) / (q + 1)) ^ 2 + 2 * (1 + (q - 1) / (q + 1)) * ((q * y - 1) / (q + 1))) := by
  have hq0 : q ≠ 0 := by
    have h : 0 < q := by linarith only [hq]
    exact h.ne'
  have hq1 : q + 1 ≠ 0 := by
    have h : 0 < q + 1 := by linarith only [hq]
    exact h.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = (q - 1) / (q + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (q * y - 1) / (q + 1) := ⟨_, rfl⟩
  have hc' : c * (q + 1) = q - 1 := by rw [hc, div_mul_cancel₀ _ hq1]
  have ht' : t * (q + 1) = q * y - 1 := by rw [ht, div_mul_cancel₀ _ hq1]
  rw [← hc, ← ht, div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hq0 hq0)]
  linear_combination (c * (q + 1) + (q - 1) - 2 * (q * y - 1)) * hc' - 2 * (1 + c) * (q + 1) * ht'

theorem one_add_eq {q y : ℝ} (hq : 1 < q) : 1 + y = (q + 1) / q * (1 + (q * y - 1) / (q + 1)) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q + 1 := by linarith only [hq]
  have a1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  have a2 : (q + 1) * (q + 1)⁻¹ = 1 := mul_inv_cancel₀ hq1.ne'
  linear_combination (-(1 + y)) * a1 - q⁻¹ * (q * y - 1) * a2

/-- **One list of gates.** The bound is linear in the numbers `q y_i − 1`, and every list is allowed. -/
theorem le_sum_schedAct_linear {q : ℝ} (hq : 2 ≤ q) (hn : 8 * q ≤ n) (S : List (Edge n)) :
    ((q + 1) / q) ^ n * (2 + ∑ i, (q * chainVal q S i - 1) / (q + 1) -
      Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ n) ≤ ∑ A, schedAct q S (fun _ => 1) A := by
  have hq' : 1 < q := by linarith only [hq]
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q + 1 := by linarith only [hq]
  obtain ⟨hρ0, hρ1, hρ2⟩ := rho_spec hq'
  have hB0 : 0 ≤ ((q + 1) / q) ^ n := pow_nonneg (div_nonneg hq1.le hq0.le) n
  have hc : 1 / 3 ≤ (q - 1) / (q + 1) := by
    rw [le_div_iff₀ hq1]
    linarith only [hq]
  have hc1 : (q - 1) / (q + 1) < 1 := (div_lt_one hq1).2 (by linarith only [hq])
  have hcn : 8 * (1 + (q - 1) / (q + 1)) ≤ n * (1 - (q - 1) / (q + 1)) := by
    have hc' : (q - 1) / (q + 1) * (q + 1) = q - 1 := div_mul_cancel₀ _ hq1.ne'
    refine le_of_mul_le_mul_right ?_ hq1
    have e1 : 8 * (1 + (q - 1) / (q + 1)) * (q + 1) = 16 * q := by linear_combination 8 * hc'
    have e2 : (n : ℝ) * (1 - (q - 1) / (q + 1)) * (q + 1) = 2 * n := by linear_combination (-(n : ℝ)) * hc'
    rw [e1, e2]
    linarith only [hn]
  have ht0 : ∀ i, 0 ≤ (q * chainVal q S i - 1) / (q + 1) := fun i =>
    div_nonneg (sub_nonneg.2 (chainVal_bounds hq' S i).1) hq1.le
  have ht1 : ∀ i, (q * chainVal q S i - 1) / (q + 1) ≤ (q - 1) / (q + 1) := fun i => by
    refine div_le_div_of_nonneg_right ?_ hq1.le
    have h := mul_le_mul_of_nonneg_left (chainVal_bounds hq' S i).2 hq0.le
    linarith only [h]
  obtain ⟨G, hG0, hG1, hG2⟩ : ∃ G, 0 ≤ G ∧
      ∏ i, (1 - ((q - 1) / (q + 1)) ^ 2 + 2 * (1 + (q - 1) / (q + 1)) * ((q * chainVal q S i - 1) / (q + 1))) ≤ G * G ∧
        2 + ∑ i, (q * chainVal q S i - 1) / (q + 1) - Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ n ≤
          2 * ∏ i, (1 + (q * chainVal q S i - 1) / (q + 1)) - G :=
    exists_core hc hc1 hcn hρ0.le hρ1 hρ2 ht0 ht1
  have hprod : ∏ i, (4 * chainVal q S i) ≤ ((q + 1) / q) ^ n * G * (((q + 1) / q) ^ n * G) := by
    rw [Finset.prod_congr rfl fun i _ => four_mul_eq (y := chainVal q S i) hq', Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    refine (mul_le_mul_of_nonneg_left hG1 (mul_nonneg hB0 hB0)).trans (le_of_eq ?_)
    ring
  have h1 : 2 * ∏ i, (1 + chainVal q S i) - ((q + 1) / q) ^ n * G ≤ ∑ A, schedAct q S (fun _ => 1) A :=
    two_mul_prod_sub_le (prod_chainVal_le hq' S) (schedAct_compl q S) (mul_nonneg hB0 hG0) hprod
  refine le_trans ?_ h1
  have e : ∏ i, (1 + chainVal q S i) =
      ((q + 1) / q) ^ n * ∏ i, (1 + (q * chainVal q S i - 1) / (q + 1)) := by
    rw [Finset.prod_congr rfl fun i _ => one_add_eq (y := chainVal q S i) hq', Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left hG2 hB0
  refine h2.trans (le_of_eq ?_)
  ring

/-- The same bound in terms of the site matrices. -/
theorem le_sum_schedAct_siteAct {q : ℝ} (hq : 2 ≤ q) (hn : 8 * q ≤ n) (S : List (Edge n)) :
    ((q + 1) / q) ^ n * (2 - Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ n) + ((q + 1) / q) ^ n * ((q - 1) / (q + 1)) *
      ∑ i, siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) i ≤ ∑ A, schedAct q S (fun _ => 1) A := by
  have hq' : 1 < q := by linarith only [hq]
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q + 1 := by linarith only [hq]
  have hB0 : 0 ≤ ((q + 1) / q) ^ n := pow_nonneg (div_nonneg hq1.le hq0.le) n
  refine le_trans ?_ (le_sum_schedAct_linear hq hn S)
  have h1 : (q - 1) / (q + 1) * ∑ i, siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) i ≤
      ∑ i, (q * chainVal q S i - 1) / (q + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_siteAct_le hq' S i) hq1.le
  have h2 := mul_le_mul_of_nonneg_left h1 hB0
  linarith only [h2]

/-- The mean of an affine function. -/
theorem mean_affine (X : RandomSchedule n) (a b : ℝ) (φ : List (Edge n) → ℝ) :
    X.mean (fun S => a + b * φ S) = a + b * X.mean φ :=
  (X.mean_add (fun _ => a) fun S => b * φ S).trans (by rw [X.mean_const, X.mean_const_mul])

end StrongKDesign.RandomEdgeSharp

namespace StrongKDesign

open StrongDesign.WeakRelativeLower RandomEdgeSharp

/-- **Random edges, weak relative error**, for all probabilities of the pairs. -/
theorem randomEdgeRelativeLowerSharp : RandomEdgeRelativeLowerSharp := by
  intro n q k T ε w h0 h1 hq hn hk _ hρ h
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1 : ℝ) < q := by linarith only [hq2]
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hq1 : (0 : ℝ) < q + 1 := by linarith only [hq2]
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn' : 8 * (q : ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : 0 < ε := relEps_pos hq' hρ
  have hB : 0 < (((q : ℝ) + 1) / q) ^ n := pow_pos (div_pos hq1 hq0) n
  have hc0 : 0 ≤ ((q : ℝ) - 1) / (q + 1) := div_nonneg (by linarith only [hq2]) hq1.le
  have hH := mean_sum_schedAct_le hn1 hq hk hε0.le h
  have hL := (randomEdges w h0 h1 T).mean_mono fun S => le_sum_schedAct_siteAct hq2 hn' S
  rw [mean_affine, mean_siteSum] at hL
  have hM := mul_le_mul_of_nonneg_left (pow_rate_le_siteMass (q := (q : ℝ)) hn2 h0 h1 T) hc0
  have hfin := hL.trans hH
  generalize siteMass (1 / ((q : ℝ) ^ 2 + 1)) w T = m at hM hfin
  generalize Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n = r at hρ hfin
  generalize (((q : ℝ) + 1) / q) ^ n = B at hB hfin
  have h3 : 2 - r + ((q : ℝ) - 1) / (q + 1) * m ≤ (1 + ε) * 2 := by
    refine le_of_mul_le_mul_left ?_ hB
    linarith only [hfin]
  calc ((q : ℝ) - 1) / (q + 1) * n * (1 - 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n)) ^ T
      = ((q : ℝ) - 1) / (q + 1) * (n * (1 - 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n)) ^ T) := mul_assoc _ _ _
    _ ≤ ((q : ℝ) - 1) / (q + 1) * m := hM
    _ ≤ 3 * ε := by linarith only [h3, hρ]

end StrongKDesign

end
