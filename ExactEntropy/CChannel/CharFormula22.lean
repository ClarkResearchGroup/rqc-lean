import ExactEntropy.Spectral.Alternant

/-!
# Corollary charformula: `p₂² = s₍₄₎ − s₍₃,₁₎ + 2 s₍₂,₂₎ − s₍₂,₁,₁₎ + s₍₁⁴₎` and `E m̂₂²` exactly

Throughout `d = k + 4`, `δ = staircase d`, and the five labels are `δ + μ` for the partitions
`μ ∈ {(4), (3,1), (2,2), (2,1,1), (1,1,1,1)}` of `4`:

* `lab4 = δ + 4e₀`, `lab31 = δ + 3e₀ + e₁`, `lab22 = δ + 2e₀ + 2e₁`, `lab211 = δ + 2e₀ + e₁ + e₂`,
  `lab1111 = δ + e₀ + e₁ + e₂ + e₃`.

Main results:

* `charformula22` : `p₂(y)² a_δ(y) = a_{(4)} − a_{(3,1)} + 2a_{(2,2)} − a_{(2,1,1)} + a_{(1⁴)}`, i.e.
  `p₂² = Σ_μ χ_μ s_μ` with `χ = (1, −1, 2, −1, 1)`, by two node shifts (`Spherical.node_shift`):
  `p₂² a_δ = Σ_{m,m'} a_{δ + 2e_m + 2e_{m'}}`; exactly ten pairs `(m, m') ∈ {0,1,2,3}²` give a label with
  distinct entries, and sorting them (by transpositions, `alternant_perm`) gives the signs.
* `n4_eq`, `n31_eq`, `n22_eq`, `n211_eq`, `n1111_eq` (bundled in `nμ_closed_forms`) : the Weyl dimensions
  `n_μ = Δ(δ+μ)/Δ(δ) = s_μ(1^d)`, computed by iterating the Lagrange form `vand_shift_div` along a chain of
  single node shifts.
* `sum_abs_chi_n`, `sum_chi_n` : `Σ |χ_μ| n_μ = d²(d²+1)/2`, `Σ χ_μ n_μ = d²`.
* (the process-level `Em2sq_exact` is `Walk.Em2sq_exact`.)
-/

open Matrix BigOperators Finset

namespace CChannel
open Spherical Finset

variable {k : ℕ}

/-! ## Bookkeeping in `Fin (k+4)` -/

theorem val_zero' : ((0 : Fin (k + 4)) : ℕ) = 0 := rfl
theorem val_one' : ((1 : Fin (k + 4)) : ℕ) = 1 := rfl
theorem val_two' : ((2 : Fin (k + 4)) : ℕ) = 2 := rfl
theorem val_three : ((3 : Fin (k + 4)) : ℕ) = 3 := rfl
theorem succ_two_eq_three : (2 : Fin (k + 3)).succ = (3 : Fin (k + 4)) := rfl

theorem shift_apply_val {n : ℕ} (α : Fin n → ℝ) (c : ℝ) (m j : Fin n) :
    shift α c m j = α j + if (j : ℕ) = (m : ℕ) then c else 0 := by
  unfold shift
  by_cases h : j = m
  · simp [h]
  · have h' : ¬ ((j : ℕ) = (m : ℕ)) := fun h' => h (Fin.ext h')
    simp [h, h']

theorem staircase_apply (j : Fin (k + 4)) : staircase (k + 4) j = (k : ℝ) + 3 - (j : ℕ) := by
  simp [staircase]; ring

theorem vand_eq_zero_of_apply_eq {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (h : β i = β j) : vand β = 0 :=
  det_vandermonde_eq_zero_iff.mpr ⟨i, j, h, hij⟩

theorem alternant_eq_zero_of_apply_eq {n : ℕ} (y β : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (h : β i = β j) : alternant y β = 0 :=
  alternant_eq_zero_of_vand_eq_zero y β (vand_eq_zero_of_apply_eq β i j hij h)

/-- two explicit indices of `Fin (k+4)` are distinct -/
macro "finne" : tactic => `(tactic| (
  apply Fin.ne_of_val_ne
  simp only [Fin.val_succ, Fin.val_castSucc, val_zero', val_one', val_two', val_three]
  try omega))

/-! ## The five labels `δ + μ`, `|μ| = 4` -/

/-- `δ + (4)` -/
noncomputable def lab4 (k : ℕ) : Fin (k + 4) → ℝ := shift (staircase (k + 4)) 4 0
/-- `δ + (3,1)` -/
noncomputable def lab31 (k : ℕ) : Fin (k + 4) → ℝ := shift (shift (staircase (k + 4)) 3 0) 1 1
/-- `δ + (2,2)` -/
noncomputable def lab22 (k : ℕ) : Fin (k + 4) → ℝ := shift (shift (staircase (k + 4)) 2 0) 2 1
/-- `δ + (2,1,1)` -/
noncomputable def lab211 (k : ℕ) : Fin (k + 4) → ℝ :=
  shift (shift (shift (staircase (k + 4)) 2 0) 1 1) 1 2
/-- `δ + (1,1,1,1)` -/
noncomputable def lab1111 (k : ℕ) : Fin (k + 4) → ℝ :=
  shift (shift (shift (shift (staircase (k + 4)) 1 0) 1 1) 1 2) 1 3

/-- an equation between values of explicit shifted staircases at explicit indices -/
macro "labeq" : tactic => `(tactic| (
  simp (disch := omega) only [lab4, lab31, lab22, lab211, lab1111, shift_apply_val, staircase_apply,
    Fin.val_succ, Fin.val_castSucc, val_zero', val_one', val_two', val_three, ite_eq_left, ite_eq_right]
  try push_cast
  try ring))

/-- evaluate labels (and their permutations by swaps) at explicit indices -/
macro "labval" : tactic => `(tactic| (
  simp (disch := omega) [lab4, lab31, lab22, lab211, lab1111, shift_apply_val, staircase_apply,
    Nat.mod_eq_of_lt, Equiv.swap_apply_def, Fin.ext_iff, Equiv.Perm.mul_apply]
  try ring))

/-- a function on `Fin (k+4)` is determined by its values at `0,1,2,3` and on the tail `j+4` -/
theorem funext_fin4 (f g : Fin (k + 4) → ℝ) (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (ht : ∀ j : Fin k, f j.succ.succ.succ.succ = g j.succ.succ.succ.succ) : f = g := by
  funext i
  obtain ⟨i, hi⟩ := i
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | j + 4, hj => exact ht ⟨j, by omega⟩

/-! ## The ten surviving pairs of `p₂² a_δ = Σ_{m,m'} a_{δ+2e_m+2e_{m'}}`

Write `β(m,m') = δ + 2e_m + 2e_{m'}`.  Six pairs in `{0,1,2,3}²` and every pair with an index `≥ 4` give
a label with a repeated entry. -/

section Vanishing
variable (y : Fin (k + 4) → ℝ)

theorem van_03 : alternant y (shift (shift (staircase (k + 4)) 2 0) 2 3) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 1 3 (by finne) (by labeq)
theorem van_30 : alternant y (shift (shift (staircase (k + 4)) 2 3) 2 0) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 1 3 (by finne) (by labeq)
theorem van_12 : alternant y (shift (shift (staircase (k + 4)) 2 1) 2 2) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 0 2 (by finne) (by labeq)
theorem van_21 : alternant y (shift (shift (staircase (k + 4)) 2 2) 2 1) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 0 2 (by finne) (by labeq)
theorem van_23 : alternant y (shift (shift (staircase (k + 4)) 2 2) 2 3) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 0 2 (by finne) (by labeq)
theorem van_32 : alternant y (shift (shift (staircase (k + 4)) 2 3) 2 2) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 0 2 (by finne) (by labeq)

/-- `m ∈ {0,1}`, `m' ≥ 4`: `β_{m'} = δ_{m'} + 2 = δ_{m'-2} = β_{m'-2}` -/
theorem van_0t (j : Fin k) :
    alternant y (shift (shift (staircase (k + 4)) 2 0) 2 j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ j.succ.succ.castSucc.castSucc (by finne) (by labeq)
theorem van_1t (j : Fin k) :
    alternant y (shift (shift (staircase (k + 4)) 2 1) 2 j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ j.succ.succ.castSucc.castSucc (by finne) (by labeq)
/-- `m ∈ {2,3}`, `m' ≥ 4`: `β_m = δ_m + 2 = δ_{m-2} = β_{m-2}` -/
theorem van_2t (j : Fin k) :
    alternant y (shift (shift (staircase (k + 4)) 2 2) 2 j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 2 0 (by finne) (by labeq)
theorem van_3t (j : Fin k) :
    alternant y (shift (shift (staircase (k + 4)) 2 3) 2 j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 3 1 (by finne) (by labeq)

/-- `m ≥ 4`, any `m'`: repeated entry at `(m, m−4)`, `(m−2, m−4)` or `(m, m−2)` -/
theorem van_t (j : Fin k) (m' : Fin (k + 4)) :
    alternant y (shift (shift (staircase (k + 4)) 2 j.succ.succ.succ.succ) 2 m') = 0 := by
  by_cases h1 : m' = j.succ.succ.succ.succ
  · subst h1
    exact alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ
      j.castSucc.castSucc.castSucc.castSucc (by finne) (by labeq)
  by_cases h2 : m' = j.succ.succ.castSucc.castSucc
  · subst h2
    exact alternant_eq_zero_of_apply_eq y _ j.succ.succ.castSucc.castSucc
      j.castSucc.castSucc.castSucc.castSucc (by finne) (by labeq)
  have h1' : (m' : ℕ) ≠ (j : ℕ) + 4 :=
    fun h => h1 (Fin.ext (by simp only [Fin.val_succ]; omega))
  have h2' : (m' : ℕ) ≠ (j : ℕ) + 2 :=
    fun h => h2 (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
  exact alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ j.succ.succ.castSucc.castSucc
    (by finne) (by labeq)

end Vanishing

/-! ### Sorting the ten surviving labels -/

theorem tail_ne0 (j : Fin k) : j.succ.succ.succ.succ ≠ (0 : Fin (k + 4)) := by finne
theorem tail_ne1 (j : Fin k) : j.succ.succ.succ.succ ≠ (1 : Fin (k + 4)) := by finne
theorem tail_ne2 (j : Fin k) : j.succ.succ.succ.succ ≠ (2 : Fin (k + 4)) := by finne
theorem tail_ne3 (j : Fin k) : j.succ.succ.succ.succ ≠ (3 : Fin (k + 4)) := by finne
theorem swap_tail01 (j : Fin k) : Equiv.swap (0 : Fin (k + 4)) 1 j.succ.succ.succ.succ = j.succ.succ.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (tail_ne0 j) (tail_ne1 j)
theorem swap_tail12 (j : Fin k) : Equiv.swap (1 : Fin (k + 4)) 2 j.succ.succ.succ.succ = j.succ.succ.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (tail_ne1 j) (tail_ne2 j)
theorem swap_tail23 (j : Fin k) : Equiv.swap (2 : Fin (k + 4)) 3 j.succ.succ.succ.succ = j.succ.succ.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (tail_ne2 j) (tail_ne3 j)

theorem ne01 : (0 : Fin (k + 4)) ≠ 1 := by finne
theorem ne12 : (1 : Fin (k + 4)) ≠ 2 := by finne
theorem ne23 : (2 : Fin (k + 4)) ≠ 3 := by finne

/-- `(0,0)`: `δ + 4e₀ = lab4` -/
theorem id_00 : shift (shift (staircase (k + 4)) 2 0) 2 0 = lab4 k := by
  funext i; simp only [lab4, shift_apply_val]; split_ifs <;> ring
/-- `(0,1)`: `lab22` -/
theorem id_01 : shift (shift (staircase (k + 4)) 2 0) 2 1 = lab22 k := rfl
/-- `(1,0)`: `lab22` -/
theorem id_10 : shift (shift (staircase (k + 4)) 2 1) 2 0 = lab22 k := by
  funext i; simp only [lab22, shift_apply_val]; ring
/-- `(1,1)`: `δ + 4e₁ = (d−1, d+2, d−3, …) = lab31 ∘ (0 1)` -/
theorem id_11 : shift (shift (staircase (k + 4)) 2 1) 2 1 = lab31 k ∘ Equiv.swap 0 1 :=
  funext_fin4 _ _ (by labval) (by labval) (by labval) (by labval) fun j => by
    simp only [Function.comp_apply, swap_tail01]; labeq
/-- `(2,2)`: `δ + 4e₂ = (d−1, d−2, d+1, …) = lab211 ∘ (0 1)(1 2)` -/
theorem id_22 : shift (shift (staircase (k + 4)) 2 2) 2 2
    = lab211 k ∘ (Equiv.swap (0 : Fin (k + 4)) 1 * Equiv.swap (1 : Fin (k + 4)) 2) :=
  funext_fin4 _ _ (by labval) (by labval) (by labval) (by labval) fun j => by
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, swap_tail01, swap_tail12]; labeq
/-- `(0,2)`: `δ + 2e₀ + 2e₂ = (d+1, d−2, d−1, …) = lab211 ∘ (1 2)` -/
theorem id_02 : shift (shift (staircase (k + 4)) 2 0) 2 2 = lab211 k ∘ Equiv.swap 1 2 :=
  funext_fin4 _ _ (by labval) (by labval) (by labval) (by labval) fun j => by
    simp only [Function.comp_apply, swap_tail12]; labeq
theorem id_20 : shift (shift (staircase (k + 4)) 2 2) 2 0 = lab211 k ∘ Equiv.swap 1 2 := by
  rw [← id_02]; funext i; simp only [shift_apply_val]; ring
/-- `(3,3)`: `δ + 4e₃ = (d−1, d−2, d−3, d, …) = lab1111 ∘ (0 1)(1 2)(2 3)` -/
theorem id_33 : shift (shift (staircase (k + 4)) 2 3) 2 3
    = lab1111 k ∘ (Equiv.swap (0 : Fin (k + 4)) 1 * Equiv.swap (1 : Fin (k + 4)) 2
        * Equiv.swap (2 : Fin (k + 4)) 3) :=
  funext_fin4 _ _ (by labval) (by labval) (by labval) (by labval) fun j => by
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, swap_tail01, swap_tail12, swap_tail23]; labeq
/-- `(1,3)`: `δ + 2e₁ + 2e₃ = (d−1, d, d−3, d−2, …) = lab1111 ∘ (0 1)(2 3)` -/
theorem id_13 : shift (shift (staircase (k + 4)) 2 1) 2 3
    = lab1111 k ∘ (Equiv.swap (0 : Fin (k + 4)) 1 * Equiv.swap (2 : Fin (k + 4)) 3) :=
  funext_fin4 _ _ (by labval) (by labval) (by labval) (by labval) fun j => by
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, swap_tail01, swap_tail23]; labeq
theorem id_31 : shift (shift (staircase (k + 4)) 2 3) 2 1
    = lab1111 k ∘ (Equiv.swap (0 : Fin (k + 4)) 1 * Equiv.swap (2 : Fin (k + 4)) 3) := by
  rw [← id_13]; funext i; simp only [shift_apply_val]; ring

section Sorted
variable (y : Fin (k + 4) → ℝ)

theorem alt_00 : alternant y (shift (shift (staircase (k + 4)) 2 0) 2 0) = alternant y (lab4 k) := by
  rw [id_00]
theorem alt_01 : alternant y (shift (shift (staircase (k + 4)) 2 0) 2 1) = alternant y (lab22 k) := by
  rw [id_01]
theorem alt_10 : alternant y (shift (shift (staircase (k + 4)) 2 1) 2 0) = alternant y (lab22 k) := by
  rw [id_10]
theorem alt_11 : alternant y (shift (shift (staircase (k + 4)) 2 1) 2 1) = - alternant y (lab31 k) := by
  rw [id_11, alternant_perm, Equiv.Perm.sign_swap ne01]; simp
theorem alt_22 : alternant y (shift (shift (staircase (k + 4)) 2 2) 2 2) = alternant y (lab211 k) := by
  rw [id_22, alternant_perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ne01, Equiv.Perm.sign_swap ne12]
  simp
theorem alt_02 : alternant y (shift (shift (staircase (k + 4)) 2 0) 2 2) = - alternant y (lab211 k) := by
  rw [id_02, alternant_perm, Equiv.Perm.sign_swap ne12]; simp
theorem alt_20 : alternant y (shift (shift (staircase (k + 4)) 2 2) 2 0) = - alternant y (lab211 k) := by
  rw [id_20, alternant_perm, Equiv.Perm.sign_swap ne12]; simp
theorem alt_33 : alternant y (shift (shift (staircase (k + 4)) 2 3) 2 3) = - alternant y (lab1111 k) := by
  rw [id_33, alternant_perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ne01,
    Equiv.Perm.sign_swap ne12, Equiv.Perm.sign_swap ne23]
  simp
theorem alt_13 : alternant y (shift (shift (staircase (k + 4)) 2 1) 2 3) = alternant y (lab1111 k) := by
  rw [id_13, alternant_perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ne01, Equiv.Perm.sign_swap ne23]
  simp
theorem alt_31 : alternant y (shift (shift (staircase (k + 4)) 2 3) 2 1) = alternant y (lab1111 k) := by
  rw [id_31, alternant_perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ne01, Equiv.Perm.sign_swap ne23]
  simp

end Sorted

/-- **Corollary charformula, `k = 2`.**  `p₂(y)² a_δ(y) = a_{(4)} − a_{(3,1)} + 2a_{(2,2)} − a_{(2,1,1)} + a_{(1⁴)}`,
i.e. `p₂² = s₍₄₎ − s₍₃,₁₎ + 2 s₍₂,₂₎ − s₍₂,₁,₁₎ + s₍₁⁴₎`, `d = k + 4`. -/
theorem charformula22 (y : Fin (k + 4) → ℝ) (hy : ∀ i, 0 < y i) :
    (∑ i, y i ^ 2) ^ 2 * alternant y (staircase (k + 4))
      = alternant y (lab4 k) - alternant y (lab31 k) + 2 * alternant y (lab22 k)
        - alternant y (lab211 k) + alternant y (lab1111 k) := by
  have hpow2 : powerSum y 2 = ∑ i, y i ^ 2 := by
    unfold powerSum; exact Finset.sum_congr rfl fun i _ => Real.rpow_two (y i)
  have h1 := node_shift y (staircase (k + 4)) 2 hy
  have h2 : ∀ m, powerSum y 2 * alternant y (shift (staircase (k + 4)) 2 m)
      = ∑ m', alternant y (shift (shift (staircase (k + 4)) 2 m) 2 m') :=
    fun m => node_shift y _ 2 hy
  have hdbl : (∑ i, y i ^ 2) ^ 2 * alternant y (staircase (k + 4))
      = ∑ m, ∑ m', alternant y (shift (shift (staircase (k + 4)) 2 m) 2 m') := by
    rw [← hpow2, pow_two, mul_assoc, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => h2 m
  rw [hdbl]
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, succ_two_eq_three]
  simp only [van_t, van_0t, van_1t, van_2t, van_3t, van_03, van_30, van_12, van_21, van_23, van_32,
    Finset.sum_const_zero, add_zero, alt_00, alt_01, alt_10, alt_11, alt_22, alt_02, alt_20, alt_33,
    alt_13, alt_31]
  ring

/-! ## The Weyl dimensions `n_μ = Δ(δ+μ)/Δ(δ)` -/

/-- the product over `univ.erase m` in `Fin (k+4)`, with the first four indices peeled off -/
theorem prod_erase_peel (g : Fin (k + 4) → ℝ) (m : Fin (k + 4)) :
    ∏ j ∈ univ.erase m, g j
      = (if (0 : Fin (k + 4)) = m then 1 else g 0) * ((if (1 : Fin (k + 4)) = m then 1 else g 1)
        * ((if (2 : Fin (k + 4)) = m then 1 else g 2) * ((if (3 : Fin (k + 4)) = m then 1 else g 3)
        * ∏ j : Fin k, (if j.succ.succ.succ.succ = m then 1 else g j.succ.succ.succ.succ)))) := by
  rw [prod_erase_eq_prod_ite, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ]
  rfl

theorem prod_ratio_succ (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∏ r ∈ range n, (x + r + 1) / (x + r) = (x + n) / x := by
  induction n with
  | zero => simp [hx.ne']
  | succ n ih =>
    rw [prod_range_succ, ih]
    have : x + n ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `∏_{i<k} (i+a+n)/(i+a) = ∏_{r<n} (k+a+r)/(a+r)`, `a > 0` -/
theorem prod_ratio_range (a : ℝ) (ha : 0 < a) (n k : ℕ) :
    ∏ i ∈ range k, ((i : ℝ) + a + n) / ((i : ℝ) + a)
      = ∏ r ∈ range n, ((k : ℝ) + a + r) / (a + r) := by
  induction k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.cast_zero, zero_add]
    exact (prod_eq_one fun r _ => div_self (by positivity)).symm
  | succ k ih =>
    rw [prod_range_succ, ih]
    have h : ∏ r ∈ range n, (((k + 1 : ℕ) : ℝ) + a + r) / (a + r)
        = ∏ r ∈ range n, (((k : ℝ) + a + r) / (a + r) * (((k : ℝ) + a + r + 1) / ((k : ℝ) + a + r))) := by
      refine prod_congr rfl fun r _ => ?_
      have : (k : ℝ) + a + r ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [h, prod_mul_distrib, prod_ratio_succ _ (by positivity)]

/-- **One node shift on a label whose tail is the staircase.**  For `α` injective with
`α_{j+4} = δ_{j+4} = k − 1 − j`, `m < 4` and `n ∈ ℕ`:
`Δ(α + n e_m)/Δ(α) = ∏_{j<4, j≠m} (α_m + n − α_j)/(α_m − α_j) · ∏_{r<n} (α_m + 1 + r)/(α_m − k + 1 + r)`. -/
theorem ratio_step (α : Fin (k + 4) → ℝ) (hα : Function.Injective α)
    (htail : ∀ j : Fin k, α j.succ.succ.succ.succ = (k : ℝ) - 1 - j)
    (n : ℝ) (nn : ℕ) (hn : n = nn) (m : Fin (k + 4)) (hm : (m : ℕ) < 4) (ha : 0 < α m - k + 1) :
    vand (shift α n m) / vand α
      = (if (0 : Fin (k + 4)) = m then 1 else (α m + n - α 0) / (α m - α 0))
        * ((if (1 : Fin (k + 4)) = m then 1 else (α m + n - α 1) / (α m - α 1))
        * ((if (2 : Fin (k + 4)) = m then 1 else (α m + n - α 2) / (α m - α 2))
        * ((if (3 : Fin (k + 4)) = m then 1 else (α m + n - α 3) / (α m - α 3))
        * ∏ r ∈ range nn, ((k : ℝ) + (α m - k + 1) + r) / (α m - k + 1 + r)))) := by
  subst hn
  rw [vand_shift_div α hα _ m, prod_erase_peel]
  have hne : ∀ j : Fin k, j.succ.succ.succ.succ ≠ m := fun j h => by
    have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
  have htail' : ∏ j : Fin k, (if j.succ.succ.succ.succ = m then 1
        else (α m + nn - α j.succ.succ.succ.succ) / (α m - α j.succ.succ.succ.succ))
      = ∏ r ∈ range nn, ((k : ℝ) + (α m - k + 1) + r) / (α m - k + 1 + r) := by
    calc ∏ j : Fin k, (if j.succ.succ.succ.succ = m then 1
            else (α m + nn - α j.succ.succ.succ.succ) / (α m - α j.succ.succ.succ.succ))
        = ∏ j : Fin k, (fun i : ℕ => ((i : ℝ) + (α m - k + 1) + nn) / ((i : ℝ) + (α m - k + 1))) (j : ℕ) := by
          refine prod_congr rfl fun j _ => ?_
          rw [ite_eq_right (hne j), htail j]
          dsimp only
          congr 1 <;> ring
      _ = ∏ i ∈ range k, ((i : ℝ) + (α m - k + 1) + nn) / ((i : ℝ) + (α m - k + 1)) :=
          Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i : ℝ) + (α m - k + 1) + nn) / ((i : ℝ) + (α m - k + 1))) k
      _ = _ := prod_ratio_range _ ha nn k
  rw [htail']

/-- injectivity of a label from a nonzero Vandermonde ratio -/
theorem inj_of_ratio {α β : Fin (k + 4) → ℝ} {c : ℝ} (h : vand α / vand β = c) (hc : 0 < c) :
    Function.Injective α :=
  det_vandermonde_ne_zero_iff.mp (show vand α ≠ 0 from fun h0 => by
    rw [h0, zero_div] at h; exact absurd h hc.ne)

theorem vand_ne_of_ratio {α β : Fin (k + 4) → ℝ} {c : ℝ} (h : vand α / vand β = c) (hc : 0 < c) :
    vand α ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr (inj_of_ratio h hc)

/-- tail of a shifted staircase: `α_{j+4} = k − 1 − j` -/
macro "tailval" : tactic => `(tactic| labeq)

/-- evaluate the right side of `ratio_step` -/
macro "stepval" : tactic => `(tactic| (
  simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt, Fin.ext_iff,
    prod_range_succ]
  try ring_nf
  try field_simp
  try ring))

/-! ### The chain `δ → δ+(2) → δ+(2,1)`, `δ → δ+(1) → δ+(1,1) → δ+(1,1,1)` -/

/-- `Δ(δ+(2))/Δ(δ) = d(d+1)/2` -/
theorem r_A : vand (shift (staircase (k + 4)) 2 0) / vand (staircase (k + 4))
    = ((k : ℝ) + 4) * ((k : ℝ) + 5) / 2 := by
  rw [ratio_step _ staircase_injective (fun j => by tailval) 2 2 (by norm_num) 0 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp [staircase_apply]; try linarith)]
  stepval

theorem A_inj : Function.Injective (shift (staircase (k + 4)) 2 0) :=
  inj_of_ratio r_A (by positivity)

/-- `Δ(δ+(2,2))/Δ(δ+(2)) = d(d−1)/6` -/
theorem r_22 : vand (lab22 k) / vand (shift (staircase (k + 4)) 2 0)
    = ((k : ℝ) + 4) * ((k : ℝ) + 3) / 6 := by
  rw [lab22, ratio_step _ A_inj (fun j => by tailval) 2 2 (by norm_num) 1 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

/-- `Δ(δ+(2,1))/Δ(δ+(2)) = 2(d−1)/3` -/
theorem r_B : vand (shift (shift (staircase (k + 4)) 2 0) 1 1) / vand (shift (staircase (k + 4)) 2 0)
    = 2 * ((k : ℝ) + 3) / 3 := by
  rw [ratio_step _ A_inj (fun j => by tailval) 1 1 (by norm_num) 1 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

theorem B_inj : Function.Injective (shift (shift (staircase (k + 4)) 2 0) 1 1) :=
  inj_of_ratio r_B (by positivity)

/-- `Δ(δ+(2,1,1))/Δ(δ+(2,1)) = 3(d−2)/8` -/
theorem r_211 : vand (lab211 k) / vand (shift (shift (staircase (k + 4)) 2 0) 1 1)
    = 3 * ((k : ℝ) + 2) / 8 := by
  rw [lab211, ratio_step _ B_inj (fun j => by tailval) 1 1 (by norm_num) 2 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

/-- `Δ(δ+(4))/Δ(δ+(2)) = (d+2)(d+3)/12` -/
theorem r_4 : vand (lab4 k) / vand (shift (staircase (k + 4)) 2 0)
    = ((k : ℝ) + 6) * ((k : ℝ) + 7) / 12 := by
  rw [← id_00, ratio_step _ A_inj (fun j => by tailval) 2 2 (by norm_num) 0 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

/-- `lab31 = (δ+(2,1)) + e₀` -/
theorem lab31_eq : lab31 k = shift (shift (shift (staircase (k + 4)) 2 0) 1 1) 1 0 := by
  funext i; simp only [lab31, shift_apply_val]; split_ifs <;> ring

/-- `Δ(δ+(3,1))/Δ(δ+(2,1)) = 3(d+2)/8` -/
theorem r_31 : vand (lab31 k) / vand (shift (shift (staircase (k + 4)) 2 0) 1 1)
    = 3 * ((k : ℝ) + 6) / 8 := by
  rw [lab31_eq, ratio_step _ B_inj (fun j => by tailval) 1 1 (by norm_num) 0 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

/-- `Δ(δ+(1))/Δ(δ) = d` -/
theorem r_C : vand (shift (staircase (k + 4)) 1 0) / vand (staircase (k + 4)) = (k : ℝ) + 4 := by
  rw [ratio_step _ staircase_injective (fun j => by tailval) 1 1 (by norm_num) 0 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp [staircase_apply]; try linarith)]
  stepval

theorem C_inj : Function.Injective (shift (staircase (k + 4)) 1 0) :=
  inj_of_ratio r_C (by positivity)

/-- `Δ(δ+(1,1))/Δ(δ+(1)) = (d−1)/2` -/
theorem r_C1 : vand (shift (shift (staircase (k + 4)) 1 0) 1 1) / vand (shift (staircase (k + 4)) 1 0)
    = ((k : ℝ) + 3) / 2 := by
  rw [ratio_step _ C_inj (fun j => by tailval) 1 1 (by norm_num) 1 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

theorem C1_inj : Function.Injective (shift (shift (staircase (k + 4)) 1 0) 1 1) :=
  inj_of_ratio r_C1 (by positivity)

/-- `Δ(δ+(1,1,1))/Δ(δ+(1,1)) = (d−2)/3` -/
theorem r_C2 : vand (shift (shift (shift (staircase (k + 4)) 1 0) 1 1) 1 2)
    / vand (shift (shift (staircase (k + 4)) 1 0) 1 1) = ((k : ℝ) + 2) / 3 := by
  rw [ratio_step _ C1_inj (fun j => by tailval) 1 1 (by norm_num) 2 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

theorem C2_inj : Function.Injective (shift (shift (shift (staircase (k + 4)) 1 0) 1 1) 1 2) :=
  inj_of_ratio r_C2 (by positivity)

/-- `Δ(δ+(1⁴))/Δ(δ+(1,1,1)) = (d−3)/4` -/
theorem r_1111 : vand (lab1111 k) / vand (shift (shift (shift (staircase (k + 4)) 1 0) 1 1) 1 2)
    = ((k : ℝ) + 1) / 4 := by
  rw [lab1111, ratio_step _ C2_inj (fun j => by tailval) 1 1 (by norm_num) 3 (by simp only [val_zero', val_one', val_two', val_three]; try omega)
    (by simp (disch := omega) [shift_apply_val, staircase_apply, Nat.mod_eq_of_lt]; try linarith)]
  stepval

/-! ### The five dimensions -/

/-- `n₍₄₎ = Δ(δ+(4))/Δ(δ)` -/
noncomputable def n4 (k : ℕ) : ℝ := vand (lab4 k) / vand (staircase (k + 4))
/-- `n₍₃,₁₎` -/
noncomputable def n31 (k : ℕ) : ℝ := vand (lab31 k) / vand (staircase (k + 4))
/-- `n₍₂,₂₎` -/
noncomputable def n22 (k : ℕ) : ℝ := vand (lab22 k) / vand (staircase (k + 4))
/-- `n₍₂,₁,₁₎` -/
noncomputable def n211 (k : ℕ) : ℝ := vand (lab211 k) / vand (staircase (k + 4))
/-- `n₍₁⁴₎` -/
noncomputable def n1111 (k : ℕ) : ℝ := vand (lab1111 k) / vand (staircase (k + 4))

theorem vand_A_ne : vand (shift (staircase (k + 4)) 2 0) ≠ 0 := vand_ne_of_ratio r_A (by positivity)
theorem vand_B_ne : vand (shift (shift (staircase (k + 4)) 2 0) 1 1) ≠ 0 :=
  vand_ne_of_ratio r_B (by positivity)
theorem vand_C_ne : vand (shift (staircase (k + 4)) 1 0) ≠ 0 := vand_ne_of_ratio r_C (by positivity)
theorem vand_C1_ne : vand (shift (shift (staircase (k + 4)) 1 0) 1 1) ≠ 0 :=
  vand_ne_of_ratio r_C1 (by positivity)
theorem vand_C2_ne : vand (shift (shift (shift (staircase (k + 4)) 1 0) 1 1) 1 2) ≠ 0 :=
  vand_ne_of_ratio r_C2 (by positivity)

/-- `n₍₄₎ = d(d+1)(d+2)(d+3)/24` -/
theorem n4_eq : n4 k = ((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6) * ((k : ℝ) + 7) / 24 := by
  have h : vand (lab4 k) / vand (staircase (k + 4))
      = vand (lab4 k) / vand (shift (staircase (k + 4)) 2 0)
        * (vand (shift (staircase (k + 4)) 2 0) / vand (staircase (k + 4))) := by
    rw [div_mul_div_cancel₀ vand_A_ne]
  rw [n4, h, r_4, r_A]; ring

/-- `n₍₃,₁₎ = (d+2)(d+1)d(d−1)/8` -/
theorem n31_eq : n31 k = ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3) / 8 := by
  have h : vand (lab31 k) / vand (staircase (k + 4))
      = vand (lab31 k) / vand (shift (shift (staircase (k + 4)) 2 0) 1 1)
        * (vand (shift (shift (staircase (k + 4)) 2 0) 1 1) / vand (shift (staircase (k + 4)) 2 0))
        * (vand (shift (staircase (k + 4)) 2 0) / vand (staircase (k + 4))) := by
    rw [div_mul_div_cancel₀ vand_B_ne, div_mul_div_cancel₀ vand_A_ne]
  rw [n31, h, r_31, r_B, r_A]; ring

/-- `n₍₂,₂₎ = d²(d²−1)/12` -/
theorem n22_eq : n22 k = ((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 3) * ((k : ℝ) + 5) / 12 := by
  have h : vand (lab22 k) / vand (staircase (k + 4))
      = vand (lab22 k) / vand (shift (staircase (k + 4)) 2 0)
        * (vand (shift (staircase (k + 4)) 2 0) / vand (staircase (k + 4))) := by
    rw [div_mul_div_cancel₀ vand_A_ne]
  rw [n22, h, r_22, r_A]; ring

/-- `n₍₂,₁,₁₎ = (d+1)d(d−1)(d−2)/8` -/
theorem n211_eq : n211 k = ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3) * ((k : ℝ) + 2) / 8 := by
  have h : vand (lab211 k) / vand (staircase (k + 4))
      = vand (lab211 k) / vand (shift (shift (staircase (k + 4)) 2 0) 1 1)
        * (vand (shift (shift (staircase (k + 4)) 2 0) 1 1) / vand (shift (staircase (k + 4)) 2 0))
        * (vand (shift (staircase (k + 4)) 2 0) / vand (staircase (k + 4))) := by
    rw [div_mul_div_cancel₀ vand_B_ne, div_mul_div_cancel₀ vand_A_ne]
  rw [n211, h, r_211, r_B, r_A]; ring

/-- `n₍₁⁴₎ = d(d−1)(d−2)(d−3)/24` -/
theorem n1111_eq : n1111 k = ((k : ℝ) + 4) * ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) / 24 := by
  have h : vand (lab1111 k) / vand (staircase (k + 4))
      = vand (lab1111 k) / vand (shift (shift (shift (staircase (k + 4)) 1 0) 1 1) 1 2)
        * (vand (shift (shift (shift (staircase (k + 4)) 1 0) 1 1) 1 2)
            / vand (shift (shift (staircase (k + 4)) 1 0) 1 1))
        * (vand (shift (shift (staircase (k + 4)) 1 0) 1 1) / vand (shift (staircase (k + 4)) 1 0))
        * (vand (shift (staircase (k + 4)) 1 0) / vand (staircase (k + 4))) := by
    rw [div_mul_div_cancel₀ vand_C2_ne, div_mul_div_cancel₀ vand_C1_ne, div_mul_div_cancel₀ vand_C_ne]
  rw [n1111, h, r_1111, r_C2, r_C1, r_C]; ring

/-- **The Weyl dimensions**, `d = k + 4`:
`n₍₄₎ = d(d+1)(d+2)(d+3)/24`, `n₍₃,₁₎ = (d+2)(d+1)d(d−1)/8`, `n₍₂,₂₎ = d²(d²−1)/12`,
`n₍₂,₁,₁₎ = (d+1)d(d−1)(d−2)/8`, `n₍₁⁴₎ = d(d−1)(d−2)(d−3)/24`. -/
theorem nμ_closed_forms :
    n4 k = ((k : ℝ) + 4) * (((k : ℝ) + 4) + 1) * (((k : ℝ) + 4) + 2) * (((k : ℝ) + 4) + 3) / 24
    ∧ n31 k = (((k : ℝ) + 4) + 2) * (((k : ℝ) + 4) + 1) * ((k : ℝ) + 4) * (((k : ℝ) + 4) - 1) / 8
    ∧ n22 k = ((k : ℝ) + 4) ^ 2 * (((k : ℝ) + 4) ^ 2 - 1) / 12
    ∧ n211 k = (((k : ℝ) + 4) + 1) * ((k : ℝ) + 4) * (((k : ℝ) + 4) - 1) * (((k : ℝ) + 4) - 2) / 8
    ∧ n1111 k = ((k : ℝ) + 4) * (((k : ℝ) + 4) - 1) * (((k : ℝ) + 4) - 2) * (((k : ℝ) + 4) - 3) / 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [n4_eq]; ring
  · rw [n31_eq]; ring
  · rw [n22_eq]; ring
  · rw [n211_eq]; ring
  · rw [n1111_eq]; ring

/-- `Σ_μ |χ_μ| n_μ = d²(d²+1)/2` -/
theorem sum_abs_chi_n :
    n4 k + n31 k + 2 * n22 k + n211 k + n1111 k = ((k : ℝ) + 4) ^ 2 * (((k : ℝ) + 4) ^ 2 + 1) / 2 := by
  rw [n4_eq, n31_eq, n22_eq, n211_eq, n1111_eq]; ring

/-- `Σ_μ χ_μ n_μ = d²` (`p₂(1^d)² = d²`) -/
theorem sum_chi_n :
    n4 k - n31 k + 2 * n22 k - n211 k + n1111 k = ((k : ℝ) + 4) ^ 2 := by
  rw [n4_eq, n31_eq, n22_eq, n211_eq, n1111_eq]; ring

theorem n4_pos : 0 < n4 k := by rw [n4_eq]; positivity
theorem n31_pos : 0 < n31 k := by rw [n31_eq]; positivity
theorem n22_pos : 0 < n22 k := by rw [n22_eq]; positivity
theorem n211_pos : 0 < n211 k := by rw [n211_eq]; positivity
theorem n1111_pos : 0 < n1111 k := by rw [n1111_eq]; positivity

theorem vand_lab4_ne : vand (lab4 k) ≠ 0 := vand_ne_of_ratio (n4_eq (k := k)) (by positivity)
theorem vand_lab31_ne : vand (lab31 k) ≠ 0 := vand_ne_of_ratio (n31_eq (k := k)) (by positivity)
theorem vand_lab22_ne : vand (lab22 k) ≠ 0 := vand_ne_of_ratio (n22_eq (k := k)) (by positivity)
theorem vand_lab211_ne : vand (lab211 k) ≠ 0 := vand_ne_of_ratio (n211_eq (k := k)) (by positivity)
theorem vand_lab1111_ne : vand (lab1111 k) ≠ 0 := vand_ne_of_ratio (n1111_eq (k := k)) (by positivity)

end CChannel

#print axioms CChannel.charformula22
#print axioms CChannel.nμ_closed_forms
#print axioms CChannel.sum_abs_chi_n
#print axioms CChannel.sum_chi_n
