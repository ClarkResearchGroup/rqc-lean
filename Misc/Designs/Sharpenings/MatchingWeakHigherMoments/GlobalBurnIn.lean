import Designs.Weak.Relative.HigherMoments.Matchings.LinearProof

/-!
# Burn-in for all partitions in a constant number of layers

`crossPot` is the potential of a partition of the sites. A constant number of layers brings the squared norm of a positive
semidefinite matrix after the twirls of a partition `P` below `exp (x n + 1 + crossPot P / 2)` times the one after the global
twirl, for every `x > 0`. This uses only the merging recursion for one layer (`hsN_partCE_matchOut_succ_le`) and the initial
bound `hsN_partCE_le`.

## Main results

* `exists_hsN_partCE_matchOut_le_exp`: this burn-in;
* `hsN_partCE_matchOut_decay_add`: the decay of the potential in the presence of an additive constant.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

/-! ## The start -/

/-- The number of nonempty blocks in a list is at most the number of sites in these blocks. -/
theorem nBlocks_le_sum_card {n : ℕ} (L : List (Finset (Fin n))) :
    (nBlocks L : ℝ) ≤ (L.map fun A => (A.card : ℝ)).sum := by
  induction L with
  | nil =>
    have h : nBlocks ([] : List (Finset (Fin n))) = 0 := rfl
    rw [h, List.map_nil, List.sum_nil, Nat.cast_zero]
  | cons A L ih =>
    rw [nBlocks_cons, List.map_cons, List.sum_cons]
    by_cases hA : A = ∅
    · have h0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      rw [ite_eq_left hA, add_zero]
      linarith only [ih, h0]
    · have h1 : 1 ≤ A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA)
      have h1' : (1 : ℝ) ≤ A.card := by exact_mod_cast h1
      rw [ite_eq_right hA, Nat.cast_add, Nat.cast_one]
      linarith only [ih, h1']

/-- The number of nonempty blocks minus one is at most `sepRho P`. -/
theorem nBlocks_sub_one_le_sepRho {n : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) :
    ((nBlocks P - 1 : ℕ) : ℝ) ≤ sepRho P := by
  obtain ⟨B, hB, hmax⟩ := hP.exists_largest hn
  have hperm : P.Perm (B :: P.erase B) := List.perm_cons_erase hB
  obtain ⟨hdis, hL⟩ := List.pairwise_cons.1 (hP.perm hperm).1
  have h1 := sum_card_le_of_disjoint hL Bᶜ fun A hA => subset_compl_iff_disjoint_right.2 (hdis A hA).symm
  have h2 : nBlocks P = nBlocks (B :: P.erase B) := hperm.countP_eq _
  have h3 : nBlocks P - 1 ≤ nBlocks (P.erase B) := by
    rw [h2, nBlocks_cons]
    split_ifs <;> omega
  have h4 : ((nBlocks P - 1 : ℕ) : ℝ) ≤ (nBlocks (P.erase B) : ℝ) := Nat.cast_le.2 h3
  linarith only [h4, nBlocks_le_sum_card (P.erase B), h1, card_compl_le_sepRho hP hn hmax]

/-- **The start.** After any number of layers the squared norm after the twirls of a partition is at most
`exp (A sepRho P)` times the one after the global twirl, for `A = 1 + log (relKappa q k)`. -/
theorem hsN_partCE_matchOut_le_start {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    (ht : t ≤ k) (s : ℕ) {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE t α P (matchOut t 0 α n s Y)) ≤
      Real.exp ((1 + Real.log (relKappa q k)) * sepRho P) * hsN (haarCE t 0 α Y) := by
  have hκ : 1 ≤ relKappa q k := one_le_relKappa (by omega)
  have hκ0 : 0 < relKappa q k := one_pos.trans_le hκ
  have hlκ : 0 ≤ Real.log (relKappa q k) := Real.log_nonneg hκ
  have h1 := hsN_partCE_le α hq ht hP (posSemidef_matchOut t 0 α s hY)
  rw [haarCE_matchOut] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg _))
  have h2 : relKappa q k ^ (nBlocks P - 1) =
      Real.exp (((nBlocks P - 1 : ℕ) : ℝ) * Real.log (relKappa q k)) := by
    rw [Real.exp_nat_mul, Real.exp_log hκ0]
  rw [h2]
  refine Real.exp_le_exp.2 ?_
  have h3 := mul_le_mul_of_nonneg_right (nBlocks_sub_one_le_sepRho hP hn) hlκ
  have h4 := sepRho_nonneg P
  linarith only [h3, h4]

/-- **The burn-in after `T` layers.** With `A = 1 + log (relKappa q k)` the constant in the exponent is
`(1 - 1/(8000 A))^T A n`. -/
theorem hsN_partCE_matchOut_le_exp_pow {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    (ht : t ≤ k) {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef)
    (hH : 0 < hsN (haarCE t 0 α Y)) {A y : ℝ} (hA : A = 1 + Real.log (relKappa q k)) (hA1 : 1 ≤ A)
    (hy0 : 0 < y) (hy : y * A = 1 / 8000) (T : ℕ) :
    ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n T Y)) ≤
      Real.exp ((1 - y) ^ T * (A * n) + 1 / 2 * crossPot P) * hsN (haarCE t 0 α Y) := by
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hy1 : y ≤ 1 / 8000 := by
    have h := mul_le_mul_of_nonneg_left hA1 hy0.le
    linarith only [h, hy]
  induction T with
  | zero =>
    intro P hP
    refine (hsN_partCE_matchOut_le_start α hq hn ht 0 hY hP).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
    rw [← hA, pow_zero, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (sepRho_le P) hA0.le
    linarith only [h1, crossPot_nonneg P]
  | succ T ih =>
    intro P hP
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1 - y) ^ T * (A * n) := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by
      rw [hb]
      exact mul_nonneg (pow_nonneg (by linarith only [hy1]) T) (mul_nonneg hA0.le (Nat.cast_nonneg n))
    have hb' : (1 - y) ^ (T + 1) * (A * n) = b - y * b := by
      rw [hb, pow_succ]
      ring
    rw [← hb] at ih
    rw [hb']
    rcases le_total (4000 * (y * b)) (sepRho P) with h | h
    · -- many separated pairs: the gain of one layer
      refine (hsN_partCE_matchOut_succ_le t α hq hn Y T (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hH ih hP).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
      linarith only [h]
    · -- few separated pairs: the start
      refine (hsN_partCE_matchOut_le_start α hq hn ht (T + 1) hY hP).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
      rw [← hA]
      have h1 := mul_le_mul_of_nonneg_left h hA0.le
      have h2 : A * (4000 * (y * b)) = b / 2 := by
        calc A * (4000 * (y * b)) = 4000 * (y * A) * b := by ring
          _ = b / 2 := by
            rw [hy]
            ring
      have h3 := mul_le_mul_of_nonneg_right hy1 hb0
      linarith only [h1, h2, h3, hb0, crossPot_nonneg P]

/-- **A constant number of layers.** -/
theorem exists_hsN_partCE_matchOut_le_exp {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ a : ℕ, ∀ n T t : ℕ, 1 ≤ n → a ≤ T → t ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef → ∀ P, ValidP P →
        hsN (partCE t α P (matchOut t 0 α n T Y)) ≤ Real.exp (x * n + 1 + crossPot P / 2) * hsN (haarCE t 0 α Y) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + Real.log (relKappa q k) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h := Real.log_nonneg (one_le_relKappa (q := q) (k := k) (by omega))
    linarith only [hA, h]
  have hA0 : 0 < A := one_pos.trans_le hA1
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = 1 / 8000 / A := ⟨_, rfl⟩
  have hy : y * A = 1 / 8000 := by
    rw [hyd]
    exact div_mul_cancel₀ _ hA0.ne'
  have hy0 : 0 < y := by
    rw [hyd]
    exact div_pos (by norm_num) hA0
  have hy1 : y ≤ 1 / 8000 := by
    have h := mul_le_mul_of_nonneg_left hA1 hy0.le
    linarith only [h, hy]
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (div_pos hx hA0) (by linarith only [hy0] : 1 - y < 1)
  refine ⟨a, fun n T t hn hT ht α _ _ Y hY P hP => ?_⟩
  rcases (hsN_nonneg (haarCE t 0 α Y)).eq_or_lt with h0 | hH
  · have h := hsN_partCE_matchOut_le_start α hq hn ht T hY hP
    rw [← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  · refine (hsN_partCE_matchOut_le_exp_pow α hq hn ht hY hH hA hA1 hy0 hy T P hP).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
    have h1 : (1 - y) ^ T ≤ x / A :=
      (pow_le_pow_of_le_one (by linarith only [hy1]) (by linarith only [hy0]) hT).trans ha.le
    have h2 : (1 - y) ^ T * A ≤ x := (le_div_iff₀ hA0).1 h1
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [mul_assoc] at h3
    linarith only [h3]

/-! ## The recursion with an additive constant -/

/-- **One more layer, with an additive constant.** `hsN_partCE_matchOut_succ_le` for the bound `D + exp (…)`. -/
theorem hsN_partCE_matchOut_succ_le_add {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (hn : 1 ≤ n) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) {a b D N : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (_hD : 0 ≤ D) (hN : 0 < N)
    (h : ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n s Y)) ≤ (D + Real.exp (b + a * crossPot P)) * N)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE t α P (matchOut t 0 α n (s + 1) Y)) ≤
      (D + Real.exp (b + a * crossPot P - a / 2000 * sepRho P)) * N := by
  obtain ⟨V, hV⟩ : ∃ V, V = matchOut t 0 α n s Y := ⟨_, rfl⟩
  rw [← hV] at h
  have hK := (mergeRec_procK t α hq V).affine (inv_nonneg.2 hN.le) (-D)
  have hl : ∀ Q, ValidP Q → N⁻¹ * procK t α V [] Q + -D ≤ Real.exp (b + a * crossPot Q) := by
    intro Q hQ
    have h1 := h Q hQ
    have h2 : procK t α V [] Q = hsN (partCE t α Q V) := by
      unfold procK
      rw [chanList_nil]
    have h3 : N⁻¹ * procK t α V [] Q ≤ D + Real.exp (b + a * crossPot Q) := by
      rw [inv_mul_le_iff₀ hN, mul_comm N, h2]
      exact h1
    linarith only [h3]
  have h1 := sum_perm_pairsRev_le hK hn ha ha' rfl [] hl n (fun x => x) (fun _ _ h => h) P hP
  have hc : ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ) = n.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have h0 : ∑ σ : Equiv.Perm (Fin n), procK t α V ([] ++ pairsRev n ((fun x : Fin n => x) ∘ σ)) P =
      ∑ σ : Equiv.Perm (Fin n), procK t α V (matchLayer σ) P :=
    (sum_matchLayer_eq fun S => procK t α V S P).symm
  have h2 : ∑ σ : Equiv.Perm (Fin n), (N⁻¹ * procK t α V ([] ++ pairsRev n ((fun x : Fin n => x) ∘ σ)) P + -D) =
      N⁻¹ * ∑ σ : Equiv.Perm (Fin n), procK t α V (matchLayer σ) P - n.factorial * D := by
    rw [sum_add_distrib, ← mul_sum, h0, sum_const, nsmul_eq_mul, hc, mul_neg, ← sub_eq_add_neg]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : a / (2000 * (n : ℝ) ^ 2) * n * sepSum P (fun x : Fin n => x) = a / 2000 * sepRho P := by
    unfold sepRho
    field_simp
  rw [h2, e] at h1
  have h4 : N⁻¹ * ∑ σ : Equiv.Perm (Fin n), procK t α V (matchLayer σ) P ≤
      n.factorial * (D + Real.exp (b + a * crossPot P - a / 2000 * sepRho P)) := by
    rw [mul_add]
    linarith only [h1]
  rw [inv_mul_le_iff₀ hN] at h4
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h3 : hsN (partCE t α P (matchOut t 0 α n (s + 1) Y)) ≤
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), procK t α V (matchLayer σ) P := by
    rw [matchOut_succ, ← hV]
    refine (hsN_map_layerAvg_le t α (partCE t α P) V).trans (le_of_eq ?_)
    show ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * hsN (partCE t α P (chanList t 0 α (matchLayer σ) V)) = _
    rw [← mul_sum, one_div]
    rfl
  refine h3.trans ((inv_mul_le_iff₀ hfac).2 (h4.trans (le_of_eq ?_)))
  ring

/-- **The decay of the potential, with an additive constant.** -/
theorem hsN_partCE_matchOut_decay_add {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (hn : 1 ≤ n) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) {b D N : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (h : ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n s Y)) ≤ (D + Real.exp (b + crossPot P)) * N) (i : ℕ) :
    ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n (s + i) Y)) ≤
      (D + Real.exp (b + 1 + (1 - 1 / 4000) ^ i * crossPot P)) * N := by
  have key : ∀ i : ℕ, ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n (s + i) Y)) ≤
      (D + Real.exp (b + (1 - (1 - 1 / 4000) ^ i) + (1 - 1 / 4000) ^ i * crossPot P)) * N := by
    intro i
    induction i with
    | zero =>
      intro P hP
      simp only [pow_zero, sub_self, add_zero, one_mul]
      exact h P hP
    | succ i ih =>
      intro P hP
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - 1 / 4000) ^ i := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := by
        rw [hx]
        exact pow_nonneg (by norm_num) i
      have hx1 : x ≤ 1 := by
        rw [hx]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      rw [← hx] at ih
      have h1 := hsN_partCE_matchOut_succ_le_add t α hq hn Y (s + i) hx0 hx1 hD hN ih hP
      refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
      have h2 := mul_le_mul_of_nonneg_left (crossPot_le hP hn) hx0
      rw [pow_succ, ← hx]
      linarith only [h2]
  intro P hP
  refine (key i P hP).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
  have hx0 : (0 : ℝ) ≤ (1 - 1 / 4000) ^ i := pow_nonneg (by norm_num) i
  linarith only [hx0]

end StrongKDesign.MatchWeak

end
