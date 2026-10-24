import RqcLean.Haar.Twirl2Operator
import RqcLean.Haar.Twirl3
import RqcLean.Haar.Weingarten.Formula

/-!
# General Weingarten calculus: the case `k = 3`

The explicit degree-three Weingarten function, derived from the general Gram matrix
`gram d k σ τ = d ^ numCycles (σ⁻¹ * τ)` (`Rqc.Weingarten.gram_eq_pow_numCycles`) by inverting the
`6 × 6` matrix of `S₃`; it is the analogue of `Wg_k2_apply` one degree higher.

The cycle count of a permutation of `Fin 3` is `3` for the identity, `2` for a transposition and `1` for a
3-cycle.  The Weingarten function `Wg d 3 σ τ = wg3 d (σ⁻¹ * τ)` is a class function of `σ⁻¹ * τ`, with
(for `d ≥ 3`; `d² - 4 = 0` at `d = 2`, where the permutation operators of `S₃` are dependent)

* `(d² - 2) / (d (d² - 1) (d² - 4))` for the identity (`3` cycles),
* `-1 / ((d² - 1) (d² - 4))` for a transposition (`2` cycles),
* `2 / (d (d² - 1) (d² - 4))` for a 3-cycle (`1` cycle).

## Main results

* `cycles3`, `numCycles_fin_three`: a decidable formula for `numCycles` on `Perm (Fin 3)`;
  `numCycles_fin_three_cases` (`numCycles = 3, 2, 1` for the identity, a transposition, a 3-cycle) and
  `numCycles_of_isSwap`, `numCycles_of_isThreeCycle`;
* `gram_k3_apply`: the entries of `gram d 3` (`d³`, `d²`, `d` according to the class of `σ⁻¹ * τ`);
* `wg3`: the degree-three Weingarten function, defined from `numCycles`; `wg3_one`, `wg3_of_isSwap`,
  `wg3_of_isThreeCycle` for its three values;
* `Wg_k3_apply`: `Wg d 3 σ τ = wg3 d (σ⁻¹ * τ)` for `3 ≤ d` (via `sum_pow_cycles_mul_wg3`, the identity
  `gram * wg3 = 1` for the class function);
* `sum_wg3`: `∑_π wg3 d π = 1 / (d (d + 1) (d + 2))`, and `sum_wg3_inv_mul`;
* `integral_prod_mul_prod_star_k3`: the moment formula of `Formula` at `k = 3` with `Wg` written out;
  `twirlK_k3`: the operator form of the degree-three twirl;
* sanity check, the sixth moment of a matrix entry: `integral_pow_three_mul_star_pow_three`,
  `∫ (U a b)³ conj (U a b)³ dU = 6 / (d (d + 1) (d + 2))`, and its real form `integral_norm_pow_six`,
  `∫ ‖U a b‖⁶ dU = 6 / (d (d + 1) (d + 2))`;
* cross-check against the invariance-based table `Rqc.Cubic` of `RqcLean.Haar.Twirl3`: the third moment of a
  diagonal entry of `U diag(c) U†` for arbitrary complex `c`, `integral_cj_diagonal_pow_three`,
  `∫ ((U diag(c) U†)_{xx})³ dU = (p₁³ + 3 p₁ p₂ + 2 p₃) / (d (d + 1) (d + 2))` (through
  `integral_cj_diagonal_pow_three_eq_twirlK`, `twirlK_k3_const_apply`,
  `trace_conjTranspose_permOp_mul_tpow_diagonal` and the finite sums `univ_perm_fin_three`, `sum_perm_fin_three`,
  `sum_idx_three`, `card_stab_idx_three`, `sum_triple_weighted`), and `E_diag_cube_of_weingarten`, the
  statement of `Rqc.Cubic.E_diag_cube` (`E (C̃_kk)³ = 2 p₃ / (d (d + 1) (d + 2))` for `Σ c = 0`) rederived
  from it.
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d : ℕ}

/-! ## Cycle counts on `S₃` -/

/-- the cycle count of a permutation of `Fin 3` as a decidable function: `3` for the identity, `2` if
there is a fixed point but the permutation is not the identity (a transposition), `1` otherwise (a
3-cycle).  See `numCycles_fin_three`. -/
def cycles3 (π : Equiv.Perm (Fin 3)) : ℕ :=
  if π = 1 then 3 else if ∃ a, π a = a then 2 else 1

/-- `numCycles` on `Perm (Fin 3)` is the decidable function `cycles3`.  (Proof: both sides give the same
power of `2` through `card_filter_eq_comp` at `d = 2`, checked by `decide` on the six permutations.) -/
theorem numCycles_fin_three (π : Equiv.Perm (Fin 3)) : numCycles π = cycles3 π := by
  have h := card_filter_eq_comp (d := 2) π
  have key : ∀ π : Equiv.Perm (Fin 3),
      (Finset.univ.filter fun i : Fin 3 → Fin 2 => i = i ∘ π).card = 2 ^ cycles3 π := by
    decide
  rw [key] at h
  exact (Nat.pow_right_injective (le_refl 2) h).symm

/-- the six permutations of `Fin 3` by cycle count: the identity (`3` cycles), the three transpositions
(`2` cycles) and the two 3-cycles (`1` cycle) -/
theorem numCycles_fin_three_cases (π : Equiv.Perm (Fin 3)) :
    (π = 1 ∧ numCycles π = 3) ∨ (π.IsSwap ∧ numCycles π = 2) ∨ (π.IsThreeCycle ∧ numCycles π = 1) := by
  have h : ∀ π : Equiv.Perm (Fin 3), (π = 1 ∧ cycles3 π = 3) ∨ (π.support.card = 2 ∧ cycles3 π = 2)
      ∨ (π.support.card = 3 ∧ cycles3 π = 1) := by decide
  rw [numCycles_fin_three]
  rcases h π with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨Equiv.Perm.card_support_eq_two.mp h.1, h.2⟩)
  · exact Or.inr (Or.inr ⟨card_support_eq_three_iff.mp h.1, h.2⟩)

/-- a transposition of `Fin 3` has `2` cycles -/
theorem numCycles_of_isSwap {π : Equiv.Perm (Fin 3)} (h : π.IsSwap) : numCycles π = 2 := by
  rcases numCycles_fin_three_cases π with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
  · exact absurd rfl h.isCycle.ne_one
  · exact h2
  · have h3' := h3.card_support
    have h2' := Equiv.Perm.card_support_eq_two.mpr h
    omega

/-- a 3-cycle of `Fin 3` has `1` cycle -/
theorem numCycles_of_isThreeCycle {π : Equiv.Perm (Fin 3)} (h : π.IsThreeCycle) :
    numCycles π = 1 := by
  rcases numCycles_fin_three_cases π with ⟨rfl, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩
  · exact absurd rfl h.ne_one
  · have h3' := h.card_support
    have h2' := Equiv.Perm.card_support_eq_two.mpr h2
    omega
  · exact h3

/-- the cycle count is `3, 2, 1` exactly on the three classes of `cycles3` (a decidable statement) -/
theorem cycles3_cases (π : Equiv.Perm (Fin 3)) :
    (cycles3 π = 3 ∧ π = 1) ∨ (cycles3 π = 2 ∧ π ≠ 1) ∨ (cycles3 π = 1 ∧ π ≠ 1) := by
  revert π
  decide

/-! ## The Gram matrix for `k = 3` -/

/-- `k = 3`: `gram d 3 σ τ` is `d³` for `σ = τ`, `d²` if `σ⁻¹ * τ` is a transposition (it has a fixed
point but is not the identity), and `d` if `σ⁻¹ * τ` is a 3-cycle -/
theorem gram_k3_apply (σ τ : Equiv.Perm (Fin 3)) :
    gram d 3 σ τ = if σ = τ then (d : ℂ) ^ 3 else if ∃ a, (σ⁻¹ * τ) a = a then (d : ℂ) ^ 2 else (d : ℂ) := by
  rw [gram_eq_pow_numCycles, numCycles_fin_three, cycles3]
  simp only [inv_mul_eq_one]
  split_ifs <;> simp

/-! ## The Weingarten function for `k = 3` -/

/-- the degree-three Weingarten function, a function of the cycle count `numCycles π` of `π = σ⁻¹ * τ`:
`(d² - 2) / (d (d² - 1) (d² - 4))` for `3` cycles (the identity), `-1 / ((d² - 1) (d² - 4))` for `2`
cycles (a transposition) and `2 / (d (d² - 1) (d² - 4))` for `1` cycle (a 3-cycle).  By `Wg_k3_apply`,
`Wg d 3 σ τ = wg3 d (σ⁻¹ * τ)` for `3 ≤ d`. -/
def wg3 (d : ℕ) (π : Equiv.Perm (Fin 3)) : ℂ :=
  if numCycles π = 3 then ((d : ℂ) ^ 2 - 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
  else if numCycles π = 2 then -1 / (((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
  else 2 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))

/-- `wg3` at the identity (`3` cycles) -/
theorem wg3_one (d : ℕ) :
    wg3 d 1 = ((d : ℂ) ^ 2 - 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4)) := by
  simp [wg3, numCycles_one]

/-- `wg3` at a transposition (`2` cycles) -/
theorem wg3_of_isSwap {π : Equiv.Perm (Fin 3)} (h : π.IsSwap) (d : ℕ) :
    wg3 d π = -1 / (((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4)) := by
  simp [wg3, numCycles_of_isSwap h]

/-- `wg3` at a 3-cycle (`1` cycle) -/
theorem wg3_of_isThreeCycle {π : Equiv.Perm (Fin 3)} (h : π.IsThreeCycle) (d : ℕ) :
    wg3 d π = 2 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4)) := by
  simp [wg3, numCycles_of_isThreeCycle h]

/-- `d² - 4 ≠ 0` in `ℂ` for `d ≥ 3` (a denominator of `wg3`) -/
theorem natCast_sq_sub_four_ne_zero (hd : 3 ≤ d) : (d : ℂ) ^ 2 - 4 ≠ 0 := by
  intro h0
  have : ((d : ℝ) ^ 2 - 4 : ℝ) = 0 := by exact_mod_cast h0
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- `wg3` through the decidable cycle count `cycles3` (the form used in the computations) -/
theorem wg3_eq_cycles3 (d : ℕ) (π : Equiv.Perm (Fin 3)) :
    wg3 d π = if cycles3 π = 3 then ((d : ℂ) ^ 2 - 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
      else if cycles3 π = 2 then -1 / (((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
      else 2 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4)) := by
  rw [wg3, numCycles_fin_three]

/-- the table of `(cycles3 π, cycles3 (π⁻¹ * l))` over `π ∈ S₃`, by the class of `l`: this is the
whole combinatorial content of the identity `gram * wg3 = 1` -/
theorem pairs_cycles3 (l : Equiv.Perm (Fin 3)) :
    (Finset.univ.val.map fun π : Equiv.Perm (Fin 3) => (cycles3 π, cycles3 (π⁻¹ * l)))
      = if cycles3 l = 3 then ({(3, 3), (2, 2), (2, 2), (2, 2), (1, 1), (1, 1)} : Multiset (ℕ × ℕ))
        else if cycles3 l = 2 then {(3, 2), (2, 3), (2, 1), (2, 1), (1, 2), (1, 2)}
        else {(3, 1), (1, 3), (1, 1), (2, 2), (2, 2), (2, 2)} := by
  revert l
  decide

/-- the row sums of `gram d 3 * W` with `W σ τ = wg3 d (σ⁻¹ * τ)`: `∑_π d ^ #cycles π * wg3 (π⁻¹ l)` is
`1` for `l = 1` and `0` otherwise -/
theorem sum_pow_cycles_mul_wg3 (hd : 3 ≤ d) (l : Equiv.Perm (Fin 3)) :
    ∑ π : Equiv.Perm (Fin 3), (d : ℂ) ^ numCycles π * wg3 d (π⁻¹ * l) = if l = 1 then 1 else 0 := by
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le (by omega)
  have h1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero (by omega)
  have h4 : (d : ℂ) ^ 2 - 4 ≠ 0 := natCast_sq_sub_four_ne_zero hd
  set W : ℕ → ℂ := fun n => if n = 3 then ((d : ℂ) ^ 2 - 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
      else if n = 2 then -1 / (((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
      else 2 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4)) with hW
  have hrw : ∑ π : Equiv.Perm (Fin 3), (d : ℂ) ^ numCycles π * wg3 d (π⁻¹ * l)
      = ((Finset.univ.val.map fun π : Equiv.Perm (Fin 3) => (cycles3 π, cycles3 (π⁻¹ * l))).map
          fun p : ℕ × ℕ => (d : ℂ) ^ p.1 * W p.2).sum := by
    rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun π _ => ?_
    simp only [Function.comp_apply, numCycles_fin_three, wg3_eq_cycles3, hW]
  rw [hrw, pairs_cycles3]
  rcases cycles3_cases l with ⟨h, hl⟩ | ⟨h, hl⟩ | ⟨h, hl⟩
  · simp only [h, eq_true hl, ite_true, hW]
    norm_num
    field_simp
    ring
  · simp only [h, eq_false hl, ite_false, hW]
    norm_num
    field_simp
    ring
  · simp only [h, eq_false hl, ite_false, hW]
    norm_num
    field_simp
    ring

/-- **The degree-three Weingarten function.**  For `3 ≤ d`, `Wg d 3 σ τ = wg3 d (σ⁻¹ * τ)`:
`(d² - 2) / (d (d² - 1) (d² - 4))` on the diagonal, `-1 / ((d² - 1) (d² - 4))` if `σ⁻¹ * τ` is a
transposition and `2 / (d (d² - 1) (d² - 4))` if it is a 3-cycle. -/
theorem Wg_k3_apply (hd : 3 ≤ d) (σ τ : Equiv.Perm (Fin 3)) : Wg d 3 σ τ = wg3 d (σ⁻¹ * τ) := by
  set W : Matrix (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) ℂ := Matrix.of fun σ τ => wg3 d (σ⁻¹ * τ)
    with hW
  have hmul : gram d 3 * W = 1 := by
    ext σ τ
    rw [Matrix.mul_apply, Matrix.one_apply]
    -- reindex the sum over `ρ = σ * π`
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    have h := sum_pow_cycles_mul_wg3 hd (σ⁻¹ * τ)
    simp only [gram_eq_pow_numCycles, hW, Matrix.of_apply, Equiv.coe_mulLeft, _root_.mul_inv_rev,
      inv_mul_cancel_left, mul_assoc] at h ⊢
    rw [h]
    simp only [inv_mul_eq_one]
  have hWg : Wg d 3 = W := Matrix.inv_eq_right_inv hmul
  rw [hWg]
  rfl

/-- the sum of the degree-three Weingarten function over `S₃` is `1 / (d (d + 1) (d + 2))` -/
theorem sum_wg3 (hd : 3 ≤ d) :
    ∑ π : Equiv.Perm (Fin 3), wg3 d π = 1 / ((d : ℂ) * (d + 1) * (d + 2)) := by
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le (by omega)
  have h1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero (by omega)
  have h4 : (d : ℂ) ^ 2 - 4 ≠ 0 := natCast_sq_sub_four_ne_zero hd
  have h6 : (d : ℂ) + 2 ≠ 0 := by
    have : ((d + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
    simpa using this
  have hms : (Finset.univ.val.map fun π : Equiv.Perm (Fin 3) => cycles3 π)
      = ({3, 2, 2, 2, 1, 1} : Multiset ℕ) := by decide
  rw [Finset.sum_eq_multiset_sum]
  have : (Finset.univ.val.map fun π : Equiv.Perm (Fin 3) => wg3 d π)
      = (Finset.univ.val.map fun π : Equiv.Perm (Fin 3) => cycles3 π).map fun n : ℕ =>
          if n = 3 then ((d : ℂ) ^ 2 - 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
          else if n = 2 then -1 / (((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4))
          else 2 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4)) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun π _ => wg3_eq_cycles3 d π
  rw [this, hms]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num
  field_simp
  ring

/-- `∑_τ wg3 (σ⁻¹ τ)` does not depend on `σ` -/
theorem sum_wg3_inv_mul (d : ℕ) (σ : Equiv.Perm (Fin 3)) :
    ∑ τ : Equiv.Perm (Fin 3), wg3 d (σ⁻¹ * τ) = ∑ π : Equiv.Perm (Fin 3), wg3 d π :=
  Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun π => wg3 d π)

/-! ## The moment formula and the twirl for `k = 3` -/

/-- **The moment formula for `k = 3`** (`3 ≤ d`): `Formula.integral_prod_mul_prod_star` with `Wg d 3`
written out through `wg3`.  `τ` acts on the row indices, `σ` on the column indices. -/
theorem integral_prod_mul_prod_star_k3 (hd : 3 ≤ d) (i j i' j' : Idx d 3) :
    ∫ U : UG d, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) (j m))
        * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (i' m) (j' m)) ∂haarU
      = ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          (if i' = i ∘ ⇑τ then 1 else 0) * (if j' = j ∘ ⇑σ then 1 else 0) * wg3 d (σ⁻¹ * τ) := by
  rw [integral_prod_mul_prod_star hd]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [Wg_symm τ σ, Wg_k3_apply hd]

/-- **The degree-three twirl** (`3 ≤ d`): `Formula.twirlK_eq_sum_Wg` at `k = 3` with `Wg d 3` written
out through `wg3`, `twirlK 3 X = Σ_τ (Σ_σ wg3 (σ⁻¹ τ) tr (P_σ† X)) • P_τ`. -/
theorem twirlK_k3 (hd : 3 ≤ d) (X : Matrix (Idx d 3) (Idx d 3) ℂ) :
    twirlK 3 X = ∑ τ : Equiv.Perm (Fin 3),
      (∑ σ : Equiv.Perm (Fin 3), wg3 d (σ⁻¹ * τ) * trace ((permOp d σ)ᴴ * X)) • permOp d τ := by
  rw [twirlK_eq_sum_Wg hd]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Wg_symm τ σ, Wg_k3_apply hd]

/-! ## Sanity check: the sixth moment of a matrix entry -/

/-- **The sixth moment of a matrix entry**, `∫ (U a b)³ conj (U a b)³ dU = 6 / (d (d + 1) (d + 2))`
(`3 ≤ d`), from the moment formula at `k = 3` with all indices equal. -/
theorem integral_pow_three_mul_star_pow_three (hd : 3 ≤ d) (a b : Fin d) :
    ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) a b) ^ 3 * (star ((U : Matrix (Fin d) (Fin d) ℂ) a b)) ^ 3
        ∂haarU = 6 / ((d : ℂ) * (d + 1) * (d + 2)) := by
  have h := integral_prod_mul_prod_star_k3 hd (fun _ => a) (fun _ => b) (fun _ => a) (fun _ => b)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  simp only [Function.comp_def, ite_true, one_mul, mul_one]
  simp only [sum_wg3_inv_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, sum_wg3 hd]
  have h6 : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  rw [nsmul_eq_mul, h6]
  ring

/-- the real form of the sixth moment: `∫ ‖U a b‖⁶ dU = 6 / (d (d + 1) (d + 2))` (`3 ≤ d`) -/
theorem integral_norm_pow_six (hd : 3 ≤ d) (a b : Fin d) :
    ∫ U : UG d, ‖(U : Matrix (Fin d) (Fin d) ℂ) a b‖ ^ 6 ∂haarU = 6 / ((d : ℝ) * (d + 1) * (d + 2)) := by
  have h := integral_pow_three_mul_star_pow_three hd a b
  have hpt : ∀ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) a b) ^ 3 * (star ((U : Matrix (Fin d) (Fin d) ℂ) a b)) ^ 3
      = ((‖(U : Matrix (Fin d) (Fin d) ℂ) a b‖ ^ 6 : ℝ) : ℂ) := fun U => by
    rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp only [hpt] at h
  rw [integral_complex_ofReal] at h
  have h' : ((6 / ((d : ℝ) * (d + 1) * (d + 2)) : ℝ) : ℂ) = 6 / ((d : ℂ) * (d + 1) * (d + 2)) := by
    push_cast
    ring
  exact Complex.ofReal_injective (h.trans h'.symm)

/-! ## The third moment of a diagonal entry of `U diag(c) U†` -/

/-- sums over `Idx d 3 = Fin 3 → Fin d` as triple sums -/
theorem sum_idx_three (F : (Fin 3 → Fin d) → ℂ) : ∑ i, F i = ∑ a, ∑ b, ∑ e, F ![a, b, e] := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => Fin d)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 2 => Fin d)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Fin d)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_unique]
  refine congrArg F ?_
  funext m
  fin_cases m <;> rfl

/-- the six elements of `Perm (Fin 3)`: the identity, the three transpositions, the two 3-cycles -/
theorem univ_perm_fin_three : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} := by decide

/-- a sum over `Perm (Fin 3)` as a sum of six terms (identity, three transpositions, two 3-cycles) -/
theorem sum_perm_fin_three {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ σ, f σ = f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2)
      + f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  rw [univ_perm_fin_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

/-- the number of permutations of `Fin 3` fixing the index `(a, b, e)`, `#{σ | (a, b, e) ∘ σ = (a, b, e)}`:
`1 + [a = b] + [a = e] + [b = e] + 2 [a = b = e]` (the order of the stabilizer) -/
theorem card_stab_idx_three (a b e : Fin d) :
    ∑ σ : Equiv.Perm (Fin 3), (if (![a, b, e] ∘ ⇑σ = ![a, b, e]) then (1 : ℂ) else 0)
      = 1 + (if a = b then 1 else 0) + (if a = e then 1 else 0) + (if b = e then 1 else 0)
        + 2 * (if a = b ∧ b = e then 1 else 0) := by
  rw [sum_perm_fin_three]
  simp [funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_def]
  by_cases hab : a = b <;> by_cases hbe : b = e <;> by_cases hae : a = e <;> simp_all
  norm_num

/-- the triple sum weighted by the order of the stabilizer: `p₁³ + 3 p₁ p₂ + 2 p₃` -/
theorem sum_triple_weighted (c : Fin d → ℂ) :
    ∑ a, ∑ b, ∑ e, c a * c b * c e * (1 + (if a = b then 1 else 0) + (if a = e then 1 else 0)
        + (if b = e then 1 else 0) + 2 * (if a = b ∧ b = e then 1 else 0))
      = (∑ a, c a) ^ 3 + 3 * (∑ a, c a) * (∑ a, c a ^ 2) + 2 * ∑ a, c a ^ 3 := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ a, ∑ b, ∑ e, c a * c b * c e * (1 : ℂ) = (∑ a, c a) ^ 3 := by
    simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have h2 : ∑ a, ∑ b, ∑ e, c a * c b * c e * (if a = b then (1 : ℂ) else 0)
      = (∑ a, c a ^ 2) * ∑ a, c a := by
    simp [mul_ite, Finset.sum_ite_irrel, Finset.sum_ite_eq, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h3 : ∑ a, ∑ b, ∑ e, c a * c b * c e * (if a = e then (1 : ℂ) else 0)
      = (∑ a, c a ^ 2) * ∑ a, c a := by
    simp [mul_ite, Finset.sum_ite_eq, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h4 : ∑ a, ∑ b, ∑ e, c a * c b * c e * (if b = e then (1 : ℂ) else 0)
      = (∑ a, c a ^ 2) * ∑ a, c a := by
    simp [mul_ite, Finset.sum_ite_eq, sq]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h5 : ∑ a, ∑ b, ∑ e, c a * c b * c e * (2 * if a = b ∧ b = e then (1 : ℂ) else 0)
      = 2 * ∑ a, c a ^ 3 := by
    simp [mul_ite, ite_and, Finset.sum_ite_eq, pow_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2, h3, h4, h5]
  ring

/-- `tr (P_σ† (diag c)^{⊗k}) = ∑_{i = i ∘ σ⁻¹} ∏_m c (i m)` -/
theorem trace_conjTranspose_permOp_mul_tpow_diagonal {k : ℕ} (σ : Equiv.Perm (Fin k)) (c : Fin d → ℂ) :
    trace ((permOp d σ)ᴴ * tpow k (Matrix.diagonal c))
      = ∑ i : Idx d k, if i ∘ ⇑σ⁻¹ = i then ∏ m, c (i m) else 0 := by
  rw [conjTranspose_permOp, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, permOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (i ∘ ⇑σ⁻¹)]
  · simp only [ite_true, one_mul, tpow_apply, Matrix.diagonal_apply]
    rw [Finset.prod_ite_zero]
    have hcond : (∀ m ∈ (Finset.univ : Finset (Fin k)), (i ∘ ⇑σ⁻¹) m = i m) ↔ i ∘ ⇑σ⁻¹ = i :=
      ⟨fun H => funext fun m => H m (Finset.mem_univ m), fun H m _ => congrFun H m⟩
    simp only [hcond]
    split_ifs with h
    · exact Finset.prod_congr rfl fun m _ => by rw [h]
    · rfl
  · intro j _ hj
    simp only [hj, ite_false, zero_mul]
  · simp

/-- `∫ (U diag(c) U†)_{xx}³ dU` is the `(xxx, xxx)` entry of `twirlK 3 ((diag c)^{⊗3})` -/
theorem integral_cj_diagonal_pow_three_eq_twirlK (c : Fin d → ℂ) (x : Fin d) :
    ∫ U : UG d, (cj U (Matrix.diagonal c) x x) ^ 3 ∂haarU
      = twirlK 3 (tpow 3 (Matrix.diagonal c)) (fun _ => x) (fun _ => x) := by
  rw [twirlK_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  rw [conjTranspose_tpow, ← tpow_mul, ← tpow_mul, tpow_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- the `(xxx, xxx)` entry of the degree-three twirl -/
theorem twirlK_k3_const_apply (hd : 3 ≤ d) (X : Matrix (Idx d 3) (Idx d 3) ℂ) (x : Fin d) :
    twirlK 3 X (fun _ => x) (fun _ => x)
      = (1 / ((d : ℂ) * (d + 1) * (d + 2))) * ∑ σ, trace ((permOp d σ)ᴴ * X) := by
  rw [twirlK_k3 hd]
  simp only [Matrix.sum_apply, Matrix.smul_apply, permOp_apply, smul_eq_mul, Function.comp_def,
    ite_true, mul_one]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul, sum_wg3_inv_mul, sum_wg3 hd]

/-- **The third moment of a diagonal entry of `U diag(c) U†`**, from the Weingarten calculus at `k = 3`
(`3 ≤ d`, `c` complex): `∫ ((U diag(c) U†)_{xx})³ dU = (p₁³ + 3 p₁ p₂ + 2 p₃) / (d (d + 1) (d + 2))`
with the power sums `p_j = ∑ c_a^j`. -/
theorem integral_cj_diagonal_pow_three (hd : 3 ≤ d) (c : Fin d → ℂ) (x : Fin d) :
    ∫ U : UG d, (cj U (Matrix.diagonal c) x x) ^ 3 ∂haarU
      = ((∑ a, c a) ^ 3 + 3 * (∑ a, c a) * (∑ a, c a ^ 2) + 2 * ∑ a, c a ^ 3)
          / ((d : ℂ) * (d + 1) * (d + 2)) := by
  rw [integral_cj_diagonal_pow_three_eq_twirlK, twirlK_k3_const_apply hd]
  simp only [trace_conjTranspose_permOp_mul_tpow_diagonal]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Idx d 3, ∑ σ : Equiv.Perm (Fin 3), (if i ∘ ⇑σ⁻¹ = i then ∏ m, c (i m) else 0)
      = (∏ m, c (i m)) * ∑ σ : Equiv.Perm (Fin 3), if i ∘ ⇑σ = i then (1 : ℂ) else 0 := by
    intro i
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3))) (fun σ => if i ∘ ⇑σ = i then (1 : ℂ) else 0),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rfl
  simp only [h1]
  rw [sum_idx_three]
  simp only [card_stab_idx_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [sum_triple_weighted c]
  ring

/-- **`Rqc.Cubic.E_diag_cube` from the Weingarten calculus.**  For `Σ c = 0` and `3 ≤ d`,
`E (C̃_kk)³ = 2 p₃ / (d (d + 1) (d + 2))` with `C̃ = U diag(c) U†`: the statement of `Rqc.Cubic.E_diag_cube`
(there proved by invariance and a linear system for the pattern moments), rederived from
`integral_cj_diagonal_pow_three`, i.e. from the degree-three Weingarten function. -/
theorem E_diag_cube_of_weingarten (c : Fin d → ℝ) (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (k : Fin d) :
    ∫ U : UG d, (Cubic.Ct c U k k).re ^ 3 ∂haarU
      = 2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * (d + 1) * (d + 2)) := by
  have hpt : ∀ U : UG d, (Cubic.Ct c U k k).re ^ 3 = ((Cubic.Ct c U k k) ^ 3).re := fun U => by
    conv_rhs => rw [← Cubic.Ct_diag_real U k]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [hpt]
  have h := integral_cj_diagonal_pow_three hd (fun i => (c i : ℂ)) k
  rw [integral_re_haarU (by fun_prop), show (∫ U : UG d, (Cubic.Ct c U k k) ^ 3 ∂haarU) = _ from h]
  have hc0' : (∑ a, (c a : ℂ)) = 0 := by exact_mod_cast hc0
  rw [hc0']
  have : ((0 : ℂ) ^ 3 + 3 * 0 * (∑ a, (c a : ℂ) ^ 2) + 2 * ∑ a, (c a : ℂ) ^ 3)
        / ((d : ℂ) * (d + 1) * (d + 2))
      = ((2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * (d + 1) * (d + 2)) : ℝ) : ℂ) := by
    simp only [Rqc.PowerSums.p]
    push_cast
    ring
  rw [this, Complex.ofReal_re]

end Rqc.Weingarten
