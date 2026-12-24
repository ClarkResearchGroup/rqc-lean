import PathGap.SmallOrder.Defs

/-!
# The trace criterion at order three

For `t = 3` the trace of the transfer map is computed symbolically in `q`. All matrices involved are functions of the
number of cycles of `π⁻¹ σ`, so every matrix product reduces to one sum over the six permutations (`sum_cyc_mul`).

## Main results

* `trace_transfer`: the trace of the transfer map as a double sum over permutations, at any order;
* `invGram_mul`: the explicit inverse `invGram q` of `permGram (q ^ 2) 3`, a function of the number of cycles;
* `trace_transfer_three`: for `q ≥ 2` the trace at order three is `6 + 18 f + 12 h²`, with `f = (q / (q² + 1))²` and
  `h = (q⁴ - 2 q² - 2) / ((q² + 1) (q⁴ - 4))`;
* **`traceCriterion_three`**: the trace criterion holds at order `3` with exponent `1` for every `q ≥ 3`.
-/

open Matrix Equiv

namespace PathGap

/-- The trace of the transfer map as a double sum over permutations. -/
theorem trace_transfer (q : ℕ) {t : ℕ} (W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ) :
    LinearMap.trace ℚ _ (transfer q W) = ∑ a, ∑ b,
      (∑ p, W a p * (permGram q t p a * permGram q t p b)) *
        ∑ s, permGram q t b s * permGram q t a s * W s b := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Matrix.stdBasis ℚ (Perm (Fin t)) (Perm (Fin t))), Matrix.trace,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  change (((W * ((permGram q t * Matrix.single a b 1) ⊙ permGram q t)) * permGram q t) ⊙ permGram q t * W) a b = _
  have hY : ∀ s, (W * ((permGram q t * Matrix.single a b 1) ⊙ permGram q t)) a s =
      if s = b then ∑ p, W a p * (permGram q t p a * permGram q t p b) else 0 := by
    intro s
    rw [Matrix.mul_apply]
    split_ifs with h
    · subst h
      simp [Matrix.hadamard_apply]
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [Matrix.hadamard_apply, Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul, mul_zero]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.hadamard_apply, Matrix.mul_apply]
  simp only [hY, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- For three copies the number of cycles is determined by the sign and by whether the permutation is trivial. -/
theorem cyc_three : ∀ σ : Perm (Fin 3), cyc σ = if σ = 1 then 3 else if Perm.sign σ = 1 then 1 else 2 := by
  decide

/-- The sum `∑ p, F (cyc p) (cyc (p⁻¹ c))` over the permutations of three copies, as a function of `n = cyc c`. -/
def classSum (F : ℕ → ℕ → ℚ) (n : ℕ) : ℚ :=
  if n = 3 then F 3 3 + 3 * F 2 2 + 2 * F 1 1
  else if n = 2 then F 3 2 + F 2 3 + 2 * F 2 1 + 2 * F 1 2
  else F 3 1 + F 1 3 + 3 * F 2 2 + F 1 1

/-- The multiplication table of the conjugacy classes of `S₃`. -/
theorem sum_cyc_mul (F : ℕ → ℕ → ℚ) (c : Perm (Fin 3)) :
    ∑ p, F (cyc p) (cyc (p⁻¹ * c)) = classSum F (cyc c) := by
  have key : ∀ c : Perm (Fin 3),
      (Finset.univ : Finset (Perm (Fin 3))).val.map (fun p => (cyc p, cyc (p⁻¹ * c))) =
        if cyc c = 3 then {(3, 3), (2, 2), (2, 2), (2, 2), (1, 1), (1, 1)}
        else if cyc c = 2 then {(3, 2), (2, 3), (2, 1), (2, 1), (1, 2), (1, 2)}
        else {(3, 1), (1, 3), (2, 2), (2, 2), (2, 2), (1, 1)} := by
    simp only [cyc_three]
    decide
  have h : ∑ p, F (cyc p) (cyc (p⁻¹ * c)) =
      (((Finset.univ : Finset (Perm (Fin 3))).val.map (fun p => (cyc p, cyc (p⁻¹ * c)))).map
        fun x => F x.1 x.2).sum := by
    rw [Multiset.map_map]
    rfl
  rw [h, key, classSum]
  split_ifs <;> simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton] <;> ring

/-- The inverse of `permGram (q ^ 2) 3` at a permutation with `n` cycles. -/
def invGramVal (q : ℚ) (n : ℕ) : ℚ :=
  (if n = 3 then q ^ 4 - 2 else if n = 2 then -q ^ 2 else 2) / (q ^ 2 * ((q ^ 4 - 1) * (q ^ 4 - 4)))

/-- The inverse of `permGram (q ^ 2) 3`. -/
def invGram (q : ℕ) : Matrix (Perm (Fin 3)) (Perm (Fin 3)) ℚ := Matrix.of fun π σ => invGramVal q (cyc (π⁻¹ * σ))

/-- The three conjugacy classes, by number of cycles. -/
theorem cyc_three_cases (σ : Perm (Fin 3)) : cyc σ = 3 ∧ σ = 1 ∨ cyc σ = 2 ∧ σ ≠ 1 ∨ cyc σ = 1 ∧ σ ≠ 1 := by
  rw [cyc_three]
  split_ifs <;> simp_all

/-- The denominators at order three do not vanish. -/
theorem denominators_pos {q : ℚ} (hq : 2 ≤ q) : 0 < q ∧ 0 < q ^ 4 - 1 ∧ 0 < q ^ 4 - 4 := by
  have h : (2 : ℚ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq 4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `invGram q` is the inverse of `permGram (q ^ 2) 3`. -/
theorem invGram_mul {q : ℕ} (hq : 2 ≤ q) : invGram q * permGram (q ^ 2) 3 = 1 := by
  obtain ⟨h0, h1, h4⟩ := denominators_pos (q := q) (by exact_mod_cast hq)
  ext a b
  have h : (invGram q * permGram (q ^ 2) 3) a b =
      classSum (fun m n => invGramVal q m * ((q : ℚ) ^ 2) ^ n) (cyc (a⁻¹ * b)) := by
    rw [← sum_cyc_mul, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.mulLeft a)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [invGram, permGram, Matrix.of_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, _root_.mul_inv_rev,
      mul_assoc, Nat.cast_pow]
  rw [h, Matrix.one_apply]
  have hab : a⁻¹ * b = 1 ↔ a = b := inv_mul_eq_one
  rcases cyc_three_cases (a⁻¹ * b) with ⟨hc, h'⟩ | ⟨hc, h'⟩ | ⟨hc, h'⟩ <;> rw [hc] <;> simp only [ne_eq, hab] at h' <;>
    simp only [h', classSum, invGramVal, ite_true, ite_false, OfNat.one_ne_ofNat, Nat.reduceEqDiff] <;>
    field_simp <;> ring

/-- The factor `h (a⁻¹ b)` of the trace, at a permutation with `n` cycles. -/
def factorVal (q : ℚ) (n : ℕ) : ℚ := classSum (fun m k => invGramVal q m * (q ^ m * q ^ k)) n

/-- The trace at order three as a sum over the three conjugacy classes. -/
theorem trace_transfer_invGram (q : ℕ) :
    LinearMap.trace ℚ _ (transfer q (invGram q)) =
      6 * (factorVal q 3 ^ 2 + 3 * factorVal q 2 ^ 2 + 2 * factorVal q 1 ^ 2) := by
  have hl : ∀ a b : Perm (Fin 3), ∑ p, invGram q a p * (permGram q 3 p a * permGram q 3 p b) =
      factorVal q (cyc (a⁻¹ * b)) := by
    intro a b
    rw [factorVal, ← sum_cyc_mul, ← Equiv.sum_comp (Equiv.mulLeft a)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [invGram, permGram, Matrix.of_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, _root_.mul_inv_rev,
      mul_assoc, inv_mul_cancel, mul_one, cyc_inv]
  have hr : ∀ a b : Perm (Fin 3), ∑ s, permGram q 3 b s * permGram q 3 a s * invGram q s b =
      factorVal q (cyc (a⁻¹ * b)) := by
    intro a b
    rw [← cyc_inv, factorVal, ← sum_cyc_mul, ← Equiv.sum_comp (Equiv.mulLeft b)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h : cyc (a⁻¹ * (b * p)) = cyc (p⁻¹ * (a⁻¹ * b)⁻¹) := by
      rw [← cyc_inv, ← mul_assoc, _root_.mul_inv_rev]
    have h' : cyc ((b * p)⁻¹ * b) = cyc p := by
      rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, cyc_inv]
    simp only [invGram, permGram, Matrix.of_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, h, h']
    ring
  have hs : ∀ a : Perm (Fin 3), ∑ b, factorVal q (cyc (a⁻¹ * b)) * factorVal q (cyc (a⁻¹ * b)) =
      factorVal q 3 ^ 2 + 3 * factorVal q 2 ^ 2 + 2 * factorVal q 1 ^ 2 := by
    intro a
    rw [← Equiv.sum_comp (Equiv.mulLeft a)]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    rw [sum_cyc_mul (fun m _ => factorVal q m * factorVal q m) 1, cyc_three]
    simp only [classSum, ite_true]
    ring
  rw [trace_transfer]
  simp only [hl, hr, hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

/-- The trace of the transfer map at order three, for `q ≥ 2`. -/
theorem trace_transfer_three {q : ℕ} (hq : 2 ≤ q) :
    LinearMap.trace ℚ _ (transfer q (invGram q)) = 6 + 18 * overlapSq q +
      12 * (((q : ℚ) ^ 4 - 2 * (q : ℚ) ^ 2 - 2) / (((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 4 - 4))) ^ 2 := by
  obtain ⟨h0, h1, h4⟩ := denominators_pos (q := q) (by exact_mod_cast hq)
  have hp : (0 : ℚ) < (q : ℚ) ^ 2 + 1 := by positivity
  have e3 : factorVal q 3 = 1 := by
    simp only [factorVal, classSum, invGramVal, ite_true, ite_false, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
    field_simp
    ring
  have e2 : factorVal q 2 = q / ((q : ℚ) ^ 2 + 1) := by
    simp only [factorVal, classSum, invGramVal, ite_true, ite_false, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
    field_simp
    ring
  have e1 : factorVal q 1 = ((q : ℚ) ^ 4 - 2 * (q : ℚ) ^ 2 - 2) / (((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 4 - 4)) := by
    simp only [factorVal, classSum, invGramVal, ite_true, ite_false, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
    field_simp
    ring
  rw [trace_transfer_invGram, e3, e2, e1, overlapSq]
  ring

/-- The remaining eigenvalues at order three contribute at most `f` to the trace, for `q ≥ 3`. -/
theorem remainder_three_le {q : ℕ} (hq : 3 ≤ q) :
    12 * (((q : ℚ) ^ 4 - 2 * (q : ℚ) ^ 2 - 2) / (((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 4 - 4))) ^ 2 ≤ overlapSq q := by
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq
  obtain ⟨-, -, h4⟩ := denominators_pos (q := q) (by linarith)
  have hp : (0 : ℚ) < (q : ℚ) ^ 2 + 1 := by positivity
  obtain ⟨y, hy, hxy⟩ : ∃ y : ℚ, 0 ≤ y ∧ (q : ℚ) ^ 2 = 9 + y := ⟨(q : ℚ) ^ 2 - 9, by nlinarith only [hq'], by ring⟩
  have key : 12 * ((q : ℚ) ^ 4 - 2 * (q : ℚ) ^ 2 - 2) ^ 2 ≤ (q : ℚ) ^ 2 * ((q : ℚ) ^ 4 - 4) ^ 2 := by
    have hx : (q : ℚ) ^ 4 = (9 + y) ^ 2 := by rw [← hxy]; ring
    rw [hx, hxy, ← sub_nonneg]
    have : (9 + y) * ((9 + y) ^ 2 - 4) ^ 2 - 12 * ((9 + y) ^ 2 - 2 * (9 + y) - 2) ^ 2 =
        y ^ 5 + 33 * y ^ 4 + 418 * y ^ 3 + 2538 * y ^ 2 + 7453 * y + 8709 := by ring
    rw [this]
    positivity
  rw [overlapSq, div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 12 * ((q : ℚ) ^ 4 - 2 * (q : ℚ) ^ 2 - 2) ^ 2 * ((q : ℚ) ^ 2 + 1) ^ 2
      ≤ (q : ℚ) ^ 2 * ((q : ℚ) ^ 4 - 4) ^ 2 * ((q : ℚ) ^ 2 + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = _ := by ring

/-- **The trace criterion at order three**, with exponent `1`, for every `q ≥ 3`. -/
theorem traceCriterion_three {q : ℕ} (hq : 3 ≤ q) : TraceCriterion q 3 1 := by
  refine ⟨invGram q, invGram_mul (by omega), ?_⟩
  rw [pow_one, pow_one, trace_transfer_three (by omega)]
  have h := remainder_three_le hq
  have hc : ((Nat.choose 3 2 : ℕ) : ℚ) = 3 := by norm_num [Nat.choose]
  have hf : ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by norm_num [Nat.factorial]
  rw [hc, hf]
  linarith

end PathGap
