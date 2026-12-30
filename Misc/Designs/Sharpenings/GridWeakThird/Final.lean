import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Operational.AdditiveFromRelative
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Misc.Designs.Sharpenings.GridWeakThird.Half
import Misc.Designs.Sharpenings.GridWeakThird.Statement

/-!
# Grid brickwork, weak error, three copies: proofs

`gridWeakRelK`, `gridWeakAddK` and `gridWeakThird` from `half_le`. For relative error the circuit is cut in the middle, and
both halves satisfy the bound of the squared norm (`relDesignLe_of_hsN`). For additive error the whole circuit is one half:
the circuit followed by its reversal has relative error `ε²` (`additiveOfRelativeCircuit`).
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open StrongDesign.GridWeak (slab)
open ApproxDesign (IsRelativeDesign DiamondLe circuitLaw additiveOfRelativeCircuit)

variable {q L D k : ℕ}

/-- The bound of the squared norm for the first and the reversed second part of a circuit gives relative error. -/
theorem isRelativeDesign_of_halves (hq : 1 ≤ q) {n M : ℕ} {S : Fin M → Edge n} {l₁ l₂ : List (Edge n)}
    (hS : List.ofFn S = l₁ ++ l₂) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ l ∈ [l₁, l₂.reverse], ∀ t ≤ k, ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q))
      (PReg n q t 0 × (Fin t → Reg n q)) ℂ, Y.PosSemidef →
        hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y)) : IsRelativeDesign (circuitLaw q S) k ε :=
  (isRelativeDesign_circuitLaw_iff hq S k ε).2 ((forall_relDesignLe_iff_weakRelLe (q := q) S k ε).1 fun t ht =>
    relDesignLe_of_hsN hS hε fun l hl Y hY => h l hl t ht Y hY)

/-- Further gates before or after a word keep the bound. -/
theorem hsN_append_le {n t : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} {l : List (Edge n)}
    (h : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Y.PosSemidef →
      hsN (chanList t 0 α l Y) ≤ c * hsN (haarCE t 0 α Y)) (w w' : List (Edge n))
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (chanList t 0 α (w ++ l ++ w') Y) ≤ c * hsN (haarCE t 0 α Y) := by
  rw [chanList_append, chanList_append]
  refine (hsN_chanList_le_hsN α w' _).trans ((h _ (posSemidef_chanList t 0 α w hY)).trans_eq ?_)
  rw [haarCE_chanList]

/-- **Relative error.** `C` is twice the constant of `half_le`, plus `8 D`. -/
theorem gridWeakRelK : GridWeakRelK := by
  intro q D k hD hk hqk
  have hq : 2 ≤ q := by omega
  obtain ⟨C, hC, hhalf⟩ := half_le q D k hq hD hk hqk
  refine ⟨2 * C + 8 * D, by positivity, fun L T σ ε hε hε1 hσ hpair hL hT => ?_⟩
  obtain ⟨a, r, hT', hr⟩ : ∃ a r : ℕ, T = 2 * D * a + (2 * D * a + r) ∧ r < 4 * D := by
    refine ⟨T / (4 * D), T % (4 * D), ?_, Nat.mod_lt _ (by omega)⟩
    conv_lhs => rw [← Nat.div_add_mod T (4 * D)]
    ring
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + Real.log (1 / ε) + Real.log (1 + Real.log ((L : ℝ) ^ D / ε)) := ⟨_, rfl⟩
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hL1 : 1 ≤ L := by
    by_contra h0
    obtain rfl : L = 0 := by omega
    rw [Nat.cast_zero, zero_pow (by omega), zero_div, Real.log_zero, add_zero, one_pow, mul_one] at hL
    linarith only [hL, hC, hD0]
  have hLD : (1 : ℝ) ≤ (L : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hL1)
  have hlog : 0 ≤ Real.log ((L : ℝ) ^ D / ε) := Real.log_nonneg ((one_le_div hε).2 (hε1.trans hLD))
  have hX1 : 1 ≤ X := by
    have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
    have h2 : 0 ≤ Real.log (1 + Real.log ((L : ℝ) ^ D / ε)) := Real.log_nonneg (by linarith only [hlog])
    linarith only [hX, h1, h2]
  have hL' : C * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L :=
    (mul_le_mul_of_nonneg_right (by linarith only [hC, hD0]) (sq_nonneg _)).trans hL
  have ha : Real.log ((L : ℝ) ^ D) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) +
      C * (1 + Real.log (1 / ε) + Real.log (1 + Real.log ((L : ℝ) ^ D / ε))) ≤ 2 * D * a := by
    rw [← hX] at hT ⊢
    have e : Real.log ((L : ℝ) ^ D) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) =
        Real.log ((L : ℝ) ^ D) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) / 2 := by rw [div_div, mul_comm (2 : ℝ)]
    have h1 : (T : ℝ) = 2 * D * a + (2 * D * a + r) := by exact_mod_cast hT'
    have h2 : (r : ℝ) ≤ 4 * D := by exact_mod_cast hr.le
    have h3 := mul_le_mul_of_nonneg_left hX1 hD0.le
    rw [e]
    linarith only [hT, h1, h2, h3]
  have hrev := hhalf L a (revOrder D σ) ε hε hε1 (isBrickOrder_revOrder hσ) (revOrder_pair (by omega) hpair) hL' ha
  have hfwd := hhalf L a σ ε hε hε1 hσ hpair hL' ha
  refine isRelativeDesign_of_halves (by omega) (l₁ := slab L D σ 0 (2 * D * a))
    (l₂ := slab L D σ (2 * D * a) (2 * D * a) ++ slab L D σ (2 * D * a + 2 * D * a) r) ?_ hε.le ?_
  · rw [List.ofFn_get, brickwork_eq_slab_append σ (b := 2 * D * a) (by omega)]
    congr 1
    rw [show T - 2 * D * a = 2 * D * a + r by omega]
    unfold slab
    rw [← List.range'_append_1, List.flatMap_append]
  · intro l hl t ht Y hY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hfwd t ht Y hY
    · have hr : ∀ Z : Matrix (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q))
          (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q)) ℂ, Z.PosSemidef →
            hsN (chanList t 0 _ (slab L D σ (2 * D * a) (2 * D * a)).reverse Z) ≤ (1 + ε) * hsN (haarCE t 0 _ Z) :=
        fun Z hZ => by
          rw [chanList_slab_reverse t _ hσ a a]
          exact hrev t ht Z hZ
      have h := hsN_append_le hr (slab L D σ (2 * D * a + 2 * D * a) r).reverse [] hY
      rw [List.append_nil] at h
      rw [List.reverse_append]
      exact h

/-- **Additive error.** The constant is twice that of `half_le`, plus a multiple of `D`. -/
theorem gridWeakAddK : GridWeakAddK := by
  intro q D k hD hk hqk
  have hq : 2 ≤ q := by omega
  obtain ⟨C, hC, hhalf⟩ := half_le q D k hq hD hk hqk
  refine ⟨4 * C + 2 * D, by positivity, fun L T σ ε hε hε1 hσ hpair hL hT => ?_⟩
  obtain ⟨a, r, hT', hr⟩ : ∃ a r : ℕ, T = 2 * D * a + r ∧ r < 2 * D :=
    ⟨T / (2 * D), T % (2 * D), (Nat.div_add_mod T (2 * D)).symm, Nat.mod_lt _ (by omega)⟩
  -- the conditions of `half_le` for `ε²`
  have hcond : C * (1 + Real.log ((L : ℝ) ^ D / ε ^ 2)) ^ 2 ≤ L ∧
      Real.log ((L : ℝ) ^ D) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) +
        C * (1 + Real.log (1 / ε ^ 2) + Real.log (1 + Real.log ((L : ℝ) ^ D / ε ^ 2))) ≤ 2 * D * a := by
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hL1 : 1 ≤ L := by
      by_contra h0
      obtain rfl : L = 0 := by omega
      rw [Nat.cast_zero, zero_pow (by omega), zero_div, Real.log_zero, add_zero, one_pow, mul_one] at hL
      linarith only [hL, hC, hD0]
    have hLD : (1 : ℝ) ≤ (L : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hL1)
    have hLD0 : (L : ℝ) ^ D ≠ 0 := (lt_of_lt_of_le zero_lt_one hLD).ne'
    have hA : 0 ≤ Real.log ((L : ℝ) ^ D) := Real.log_nonneg hLD
    have he : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
    have e1 : Real.log ((L : ℝ) ^ D / ε) = Real.log ((L : ℝ) ^ D) - Real.log ε :=
      Real.log_div hLD0 hε.ne'
    have e2 : Real.log ((L : ℝ) ^ D / ε ^ 2) = Real.log ((L : ℝ) ^ D) - 2 * Real.log ε := by
      rw [Real.log_div hLD0 (pow_pos hε 2).ne', Real.log_pow ε 2, Nat.cast_ofNat]
    have e3 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have e4 : Real.log (1 / ε ^ 2) = -(2 * Real.log ε) := by
      rw [one_div, Real.log_inv, Real.log_pow ε 2, Nat.cast_ofNat]
    have h1 : (T : ℝ) = 2 * D * a + r := by exact_mod_cast hT'
    have h2 : (r : ℝ) ≤ 2 * D := by exact_mod_cast hr.le
    rw [e1] at hL hT
    rw [e3] at hT
    rw [e2, e4]
    generalize Real.log ((L : ℝ) ^ D) = A at *
    generalize Real.log ε = e at *
    have hx1 : 1 ≤ 1 + (A - e) := by linarith only [hA, he]
    have hy : 0 < 1 + (A - 2 * e) := by linarith only [hA, he]
    have hyx : 1 + (A - 2 * e) ≤ 2 * (1 + (A - e)) := by linarith only [hA]
    have h3 : Real.log (1 + (A - 2 * e)) ≤ 1 + Real.log (1 + (A - e)) := by
      have h := Real.log_le_log hy hyx
      rw [Real.log_mul two_ne_zero (lt_of_lt_of_le zero_lt_one hx1).ne'] at h
      linarith only [h, Real.log_two_lt_d9]
    have h4 : 0 ≤ Real.log (1 + (A - e)) := Real.log_nonneg hx1
    refine ⟨?_, ?_⟩
    · have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyx 2) hC.le
      generalize 1 + (A - e) = x at *
      have h6 := mul_nonneg hD0.le (sq_nonneg x)
      linarith only [hL, h5, h6]
    · generalize Real.log (1 + (A - e)) = z at *
      have h5 := mul_le_mul_of_nonneg_left h3 hC.le
      have h6 := mul_nonneg hC.le (by linarith only [he, h4] : 0 ≤ 2 - 2 * e + 3 * z)
      have h7 := mul_nonneg hD0.le (by linarith only [he, h4] : 0 ≤ z - e)
      linarith only [hT, h1, h2, h5, h6, h7]
  have hfwd := hhalf L a σ (ε ^ 2) (pow_pos hε 2) (pow_le_one₀ hε.le hε1) hσ hpair hcond.1 hcond.2
  have hall : ∀ t ≤ k, ∀ Y : Matrix (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q))
      (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q)) ℂ, Y.PosSemidef →
        hsN (chanList t 0 _ (brickwork L D T σ) Y) ≤ (1 + ε ^ 2) * hsN (haarCE t 0 _ Y) := fun t ht Y hY => by
    rw [brickwork_eq_slab_append σ (b := 2 * D * a) (by omega), ← List.nil_append (slab L D σ 0 _)]
    exact hsN_append_le (hfwd t ht) _ _ hY
  refine additiveOfRelativeCircuit _ q _ (brickwork L D T σ).get k ε (by omega) hε.le ?_
  refine isRelativeDesign_of_halves (by omega) (l₁ := brickwork L D T σ) (l₂ := (brickwork L D T σ).reverse) ?_
    (sq_nonneg ε) ?_
  · rw [List.ofFn_fin_append, List.ofFn_get]
    congr 1
    exact (ofFn_comp_rev' (brickwork L D T σ).get).trans (by rw [List.ofFn_get])
  · intro l hl t ht Y hY
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.reverse_reverse, or_self] at hl
    rw [hl]
    exact hall t ht Y hY

/-- For large sides `L` the conditions of `gridWeakRelK` and `gridWeakAddK` hold, and the terms of lower order are at most
`0.06 log n`. -/
private theorem exists_side {D : ℕ} (hD : 1 ≤ D) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → C * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L ∧
      C * (1 + Real.log (1 / ε) + Real.log (1 + Real.log ((L : ℝ) ^ D / ε))) ≤ 0.06 * Real.log ((L : ℝ) ^ D) ∧
      0 ≤ Real.log ((L : ℝ) ^ D) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨e, he⟩ : ∃ e, e = Real.log (1 / ε) := ⟨_, rfl⟩
  have he' : Real.log ε = -e := by rw [he, one_div, Real.log_inv, neg_neg]
  have he0 : 0 ≤ e := he ▸ Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + e + D := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith only [hK, he0, hD1]
  obtain ⟨m, hm⟩ : ∃ m, m = C * (1 + e + Real.log (100 * C)) := ⟨_, rfl⟩
  have hCK : 0 ≤ 27 * C * K ^ 2 := by positivity
  have hm0 := abs_nonneg m
  refine ⟨⌈Real.exp (27 * C * K ^ 2 + 20 * (|m| + (1 + e)))⌉₊, fun L hL => ?_⟩
  have hL1 : Real.exp (27 * C * K ^ 2 + 20 * (|m| + (1 + e))) ≤ L := Nat.ceil_le.1 hL
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hL1
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log L := ⟨_, rfl⟩
  have htL : 27 * C * K ^ 2 + 20 * (|m| + (1 + e)) ≤ t := by
    rw [ht]
    exact (Real.le_log_iff_exp_le hL0).2 hL1
  have ht0 : 0 ≤ t := by linarith only [htL, hCK, hm0, he0]
  have hexp : Real.exp t = L := by rw [ht, Real.exp_log hL0]
  have hG : Real.log ((L : ℝ) ^ D) = D * t := by rw [Real.log_pow, ht]
  have hlogn : Real.log ((L : ℝ) ^ D / ε) = D * t + e := by
    rw [Real.log_div (pow_pos hL0 D).ne' hε.ne', hG, he', sub_neg_eq_add]
  have hDt : t ≤ D * t := by
    have h := mul_le_mul_of_nonneg_right hD1 ht0
    linarith only [h]
  rw [hlogn, hG, ← he]
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + (D * t + e) := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 < x := by linarith only [hx, hDt, ht0, he0]
  refine ⟨?_, ?_, by linarith only [hDt, ht0]⟩
  · -- a square of the logarithm against the side
    have h1 : (1 + t) ^ 3 ≤ 27 * L := by
      have h2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (t / 3)) 3
      have h3 : Real.exp (t / 3) ^ 3 = L := by
        rw [← hexp, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h3] at h2
      have h4 := pow_le_pow_left₀ (by positivity) (by linarith : 1 + t ≤ 3 * (t / 3 + 1)) 3
      rw [mul_pow] at h4
      linarith only [h2, h4]
    have h2 : x ≤ K * (1 + t) := by
      have h3 := mul_nonneg he0 ht0
      rw [hK]
      linarith only [hx, h3, ht0, hD1]
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le h2 2) (by positivity : 0 ≤ 27 * C)
    have h4 : 27 * C * K ^ 2 ≤ 1 + t := by linarith only [htL, hm0, he0]
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (1 + t))
    have e1 : 27 * C * (K * (1 + t)) ^ 2 = 27 * C * K ^ 2 * (1 + t) ^ 2 := by ring
    have e2 : (1 + t) * (1 + t) ^ 2 = (1 + t) ^ 3 := by ring
    rw [e1] at h3
    rw [e2] at h5
    linarith only [h1, h3, h5]
  · -- the logarithm of the logarithm
    have hC1 : 0 < 100 * C := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hC1)
    rw [Real.log_div hx0.ne' hC1.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 : C * (x / (100 * C)) = x / 100 := by
      rw [mul_div_assoc', mul_comm C x, mul_div_mul_right _ _ hC.ne']
    rw [mul_sub, mul_sub, h3] at h2
    have h4 := le_abs_self m
    linarith only [h2, h4, hm, hx, htL, hCK, hDt, he0, hC]

/-- **Three copies of qubits, leading order.** `1/log (5/4) < 4.75`, and the other terms are of lower order in `log L`. -/
theorem gridWeakThird : GridWeakThird := by
  intro D ε hD hε hε1
  obtain ⟨C₁, hC₁, h₁⟩ := gridWeakRelK 2 D 3 hD (by norm_num) (Or.inr ⟨rfl, le_rfl⟩)
  obtain ⟨C₂, hC₂, h₂⟩ := gridWeakAddK 2 D 3 hD (by norm_num) (Or.inr ⟨rfl, le_rfl⟩)
  obtain ⟨L₁, hL₁⟩ := exists_side (by omega : 1 ≤ D) hC₁ hε hε1
  obtain ⟨L₂, hL₂⟩ := exists_side (by omega : 1 ≤ D) hC₂ hε hε1
  have hr : (((2 : ℕ) : ℝ) ^ 2 + 1) / (2 * ((2 : ℕ) : ℝ)) = 5 / 4 := by norm_num
  -- `(5/4)^16 ≥ 2^5`
  have hlog : 0.216 ≤ Real.log (5 / 4) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5) (by norm_num : (2 : ℝ) ^ 5 ≤ (5 / 4) ^ 16)
    rw [Real.log_pow 2 5, Real.log_pow (5 / 4) 16, Nat.cast_ofNat, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  have hlog0 : 0 < Real.log (5 / 4) := by linarith only [hlog]
  refine ⟨max L₁ L₂, fun L T σ hL hσ hpair => ⟨fun hT => ?_, fun hT => ?_⟩⟩
  · obtain ⟨c1, c2, c3⟩ := hL₁ L ((le_max_left _ _).trans hL)
    refine h₁ L T σ ε hε hε1 hσ hpair c1 ?_
    rw [hr]
    have h3 : Real.log ((L : ℝ) ^ D) / Real.log (5 / 4) ≤ 4.63 * Real.log ((L : ℝ) ^ D) := by
      rw [div_le_iff₀ hlog0]
      have h := mul_le_mul_of_nonneg_left hlog c3
      linarith only [h, c3]
    linarith only [h3, c2, c3, hT]
  · obtain ⟨c1, c2, c3⟩ := hL₂ L ((le_max_right _ _).trans hL)
    refine h₂ L T σ ε hε hε1 hσ hpair c1 ?_
    rw [hr]
    have h3 : Real.log ((L : ℝ) ^ D) / (2 * Real.log (5 / 4)) ≤ 2.315 * Real.log ((L : ℝ) ^ D) := by
      rw [div_le_iff₀ (mul_pos two_pos hlog0)]
      have h := mul_le_mul_of_nonneg_left hlog c3
      linarith only [h, c3]
    linarith only [h3, c2, c3, hT]

end StrongKDesign.GridK

end
