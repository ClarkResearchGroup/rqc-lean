import Mathlib

/-!
# Lyapunov tails and restarts for finite Markov kernels

`K` is a nonnegative matrix on a finite set, read as a transition kernel.

* `lyapunov_pow`: if `∑ y, K x y * Ψ y ≤ ρ * Ψ x` for every `x`, then `∑ y, K^t x y * Ψ y ≤ ρ^t * Ψ x`.
* `lyapunov_tail`: if moreover `β * bad ≤ Ψ`, then `β * ∑ y, K^t x y * bad y ≤ ρ^t * Ψ x`.
* `restart_contracts`: the restart argument in one step. Let `good` be a set that the chain does not leave, on which
  `Ψ ≤ κ ≤ 1` contracts by `ρ`, and which is entered from every other state with probability at least `η`. Then `Ψ`
  on `good`, extended by `1`, contracts by `max ρ (1 − η (1 − κ))` from every state.
-/

open Finset

namespace StrongKDesign

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem lyapunov_pow (K : Matrix X X ℝ) (hK : ∀ x y, 0 ≤ K x y) (Ψ : X → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ x, ∑ y, K x y * Ψ y ≤ ρ * Ψ x) (t : ℕ) (x : X) : ∑ y, (K ^ t) x y * Ψ y ≤ ρ ^ t * Ψ x := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    have e : ∑ y, (K ^ (t + 1)) x y * Ψ y = ∑ z, K x z * ∑ y, (K ^ t) z y * Ψ y := by
      simp only [pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [e]
    calc ∑ z, K x z * ∑ y, (K ^ t) z y * Ψ y ≤ ∑ z, K x z * (ρ ^ t * Ψ z) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (hK x z)
      _ = ρ ^ t * ∑ z, K x z * Ψ z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ρ ^ t * (ρ * Ψ x) := mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hρ t)
      _ = ρ ^ (t + 1) * Ψ x := by ring

theorem pow_entry_nonneg (K : Matrix X X ℝ) (hK : ∀ x y, 0 ≤ K x y) (t : ℕ) (x y : X) : 0 ≤ (K ^ t) x y := by
  induction t generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hK x z) (ih z)

theorem lyapunov_tail (K : Matrix X X ℝ) (hK : ∀ x y, 0 ≤ K x y) (Ψ bad : X → ℝ) {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ x, ∑ y, K x y * Ψ y ≤ ρ * Ψ x) (hbad : ∀ x, β * bad x ≤ Ψ x) (t : ℕ) (x : X) :
    β * ∑ y, (K ^ t) x y * bad y ≤ ρ ^ t * Ψ x := by
  refine le_trans ?_ (lyapunov_pow K hK Ψ hρ hstep t x)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbad y) (pow_entry_nonneg K hK t x y)

omit [DecidableEq X] in
theorem restart_contracts (K : Matrix X X ℝ) (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1)
    (good : X → Prop) [DecidablePred good] (hclosed : ∀ x y, good x → K x y ≠ 0 → good y) (Ψ : X → ℝ)
    {ρ κ η : ℝ} (hΨ : ∀ x, good x → 0 ≤ Ψ x) (hκ : ∀ x, good x → Ψ x ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ x, good x → ∑ y, K x y * Ψ y ≤ ρ * Ψ x)
    (henter : ∀ x, ¬ good x → η ≤ ∑ y ∈ univ.filter good, K x y) (x : X) :
    ∑ y, K x y * (if good y then Ψ y else 1) ≤ max ρ (1 - η * (1 - κ)) * (if good x then Ψ x else 1) := by
  by_cases hx : good x
  · have e : ∑ y, K x y * (if good y then Ψ y else 1) = ∑ y, K x y * Ψ y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h0 : K x y = 0
      · simp [h0]
      · rw [ite_eq_left (hclosed x y hx h0)]
    rw [e, ite_eq_left hx]
    exact (hstep x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΨ x hx))
  · rw [ite_eq_right hx, mul_one]
    refine le_trans ?_ (le_max_right _ _)
    have h1 : ∑ y, K x y * (if good y then Ψ y else 1) ≤
        ∑ y, (K x y - (1 - κ) * if good y then K x y else 0) := by
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (hκ y h) (hK x y)
        linarith
      · simp
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hrow] at h1
    have h2 := mul_le_mul_of_nonneg_left (henter x hx) (sub_nonneg.2 hκ1)
    linarith

end StrongKDesign
