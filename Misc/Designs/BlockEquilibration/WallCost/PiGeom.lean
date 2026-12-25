import Misc.Designs.BlockEquilibration.WallCost.Basic
import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters

/-!
# The geometry of `L²(π)` for the wall theorem

Elementary (spectrum-free) `L²(π)` tools used in the proof of Theorem 1 of the note
`BlockEquilibration/note/wall_cost.md`.

* `piInner`: the inner product `⟨f, g⟩ = ∑ π f g`; `l2sq q f = piInner q f f` (`wc_l2sq_eq_piInner`).
* `IsPiAdj q A B`: `B` is the `L²(π)`-adjoint of `A` (`π x A x y = π y B y x`), with closure under products,
  differences and powers; `piInner_mulVec` is the adjoint identity.
* Detailed balance: `wc_gate_detailed`, `wc_sched_detailed` (the adjoint of `P_S` is `P_{S.reverse}`), and
  `wc_schedKernel_append`, `wc_sched_row_sum`.
* `wc_l2sq_mulVec_le`: the Hilbert–Schmidt bound `‖A f‖² ≤ tr(A A) ‖f‖²` for self-adjoint `A`.
* `wc_cs_pow`: the Cauchy–Schwarz iteration `⟨f, A f⟩^(2^j) ≤ ‖f‖^(2(2^j - 1)) ⟨f, A^(2^j) f⟩`.
* `wc_le_of_pow_le`: if `x^(2^(k+1)) ≤ C t^(2^(k+1))` for all `k` then `x ≤ t`.
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Inner product and adjoints -/

/-- The inner product of `L²(π)`. -/
def piInner (q : ℝ) (f g : Config n → ℝ) : ℝ := ∑ x, piWeight q x * f x * g x

theorem wc_l2sq_eq_piInner (q : ℝ) (f : Config n → ℝ) : l2sq q f = piInner q f f := by
  simp only [l2sq, piInner, sq, mul_assoc]

theorem wc_l2sq_nonneg {q : ℝ} (hq : 1 < q) (f : Config n → ℝ) : 0 ≤ l2sq q f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (piWeight_pos hq x).le (sq_nonneg _)

/-- `B` is the `L²(π)`-adjoint of `A`: `π(x) A(x,y) = π(y) B(y,x)`. -/
def IsPiAdj (q : ℝ) (A B : Matrix (Config n) (Config n) ℝ) : Prop :=
  ∀ x y, piWeight q x * A x y = piWeight q y * B y x

theorem isPiAdj_iff (q : ℝ) (A B : Matrix (Config n) (Config n) ℝ) :
    IsPiAdj q A B ↔ Matrix.diagonal (piWeight q) * A = Bᵀ * Matrix.diagonal (piWeight q) := by
  constructor
  · intro h
    ext x y
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h x y, mul_comm]
  · intro h x y
    have := congrFun (congrFun h x) y
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] using this

theorem isPiAdj_mul {q : ℝ} {A B C E : Matrix (Config n) (Config n) ℝ} (h1 : IsPiAdj q A B)
    (h2 : IsPiAdj q C E) : IsPiAdj q (A * C) (E * B) := by
  rw [isPiAdj_iff] at *
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

theorem isPiAdj_sub {q : ℝ} {A B C E : Matrix (Config n) (Config n) ℝ} (h1 : IsPiAdj q A B)
    (h2 : IsPiAdj q C E) : IsPiAdj q (A - C) (B - E) := fun x y => by
  simp only [Matrix.sub_apply, mul_sub, h1 x y, h2 x y]

theorem isPiAdj_one (q : ℝ) : IsPiAdj q (1 : Matrix (Config n) (Config n) ℝ) 1 := fun x y => by
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

theorem isPiAdj_pow {q : ℝ} {A : Matrix (Config n) (Config n) ℝ} (h : IsPiAdj q A A) (k : ℕ) :
    IsPiAdj q (A ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using isPiAdj_one q
  | succ k ih =>
    have := isPiAdj_mul ih h
    rwa [← pow_succ, ← pow_succ'] at this

/-- The adjoint identity `⟨A f, g⟩ = ⟨f, B g⟩`. -/
theorem piInner_mulVec {q : ℝ} {A B : Matrix (Config n) (Config n) ℝ} (h : IsPiAdj q A B)
    (f g : Config n → ℝ) : piInner q (A.mulVec f) g = piInner q f (B.mulVec g) := by
  simp only [piInner, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  linear_combination (f y * g x) * h x y


/-! ## Detailed balance -/

theorem wc_schedKernel_nil (q : ℝ) : schedKernel q ([] : List (Gate n)) = 1 := by simp [schedKernel]

theorem wc_schedKernel_cons (q : ℝ) (e : Gate n) (S : List (Gate n)) :
    schedKernel q (e :: S) = gateKernel q e * schedKernel q S := by simp [schedKernel]

theorem wc_schedKernel_append (q : ℝ) (S T : List (Gate n)) :
    schedKernel q (S ++ T) = schedKernel q S * schedKernel q T := by
  simp [schedKernel, List.prod_append]

theorem wc_gate_detailed {q : ℝ} (hq : 1 < q) (e : Gate n) :
    IsPiAdj q (gateKernel q e) (gateKernel q e) := by
  intro x y
  have hZ : 0 < piWeight q x + piWeight q (e.flip x) :=
    add_pos (piWeight_pos hq _) (piWeight_pos hq _)
  by_cases h1 : y = x
  · subst h1; rfl
  by_cases h2 : y = e.flip x
  · subst h2
    have hne : x ≠ e.flip x := fun h => h1 h.symm
    simp only [gateKernel, h1, hne, flip_flip, ite_true, ite_false, zero_add]
    rw [add_comm (piWeight q (e.flip x)) (piWeight q x)]
    field_simp
  · have h3 : x ≠ e.flip y := fun h => h2 (by rw [h, flip_flip])
    have h4 : x ≠ y := fun h => h1 h.symm
    simp [gateKernel, h1, h2, h3, h4]

theorem wc_sched_detailed {q : ℝ} (hq : 1 < q) (S : List (Gate n)) :
    IsPiAdj q (schedKernel q S) (schedKernel q S.reverse) := by
  induction S with
  | nil => simpa [wc_schedKernel_nil] using isPiAdj_one (n := n) q
  | cons e S ih =>
    rw [wc_schedKernel_cons, List.reverse_cons, wc_schedKernel_append]
    have : schedKernel q [e] = gateKernel q e := by simp [schedKernel]
    rw [this]
    exact isPiAdj_mul (wc_gate_detailed hq e) ih

theorem wc_gate_row_sum {q : ℝ} (hq : 1 < q) (e : Gate n) (x : Config n) :
    ∑ y, gateKernel q e x y = 1 := by
  have hZ : 0 < piWeight q x + piWeight q (e.flip x) :=
    add_pos (piWeight_pos hq _) (piWeight_pos hq _)
  simp only [gateKernel, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem wc_sched_row_sum {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (x : Config n) :
    ∑ y, schedKernel q S x y = 1 := by
  induction S generalizing x with
  | nil => simp [wc_schedKernel_nil, Matrix.one_apply]
  | cons e S ih =>
    rw [wc_schedKernel_cons]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact wc_gate_row_sum hq e x

/-! ## Cauchy–Schwarz and Hilbert–Schmidt -/

theorem piInner_sq_le {q : ℝ} (hq : 1 < q) (f g : Config n → ℝ) :
    piInner q f g ^ 2 ≤ piInner q f f * piInner q g g := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Config n))
    (fun x => Real.sqrt (piWeight q x) * f x) (fun x => Real.sqrt (piWeight q x) * g x)
  have hs : ∀ x : Config n, Real.sqrt (piWeight q x) * Real.sqrt (piWeight q x) = piWeight q x :=
    fun x => Real.mul_self_sqrt (piWeight_pos hq x).le
  have e1 : piInner q f g = ∑ x, (Real.sqrt (piWeight q x) * f x) * (Real.sqrt (piWeight q x) * g x) :=
    Finset.sum_congr rfl fun x _ => by linear_combination (-(f x * g x)) * hs x
  have e2 : piInner q f f = ∑ x, (Real.sqrt (piWeight q x) * f x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by linear_combination (-(f x * f x)) * hs x
  have e3 : piInner q g g = ∑ x, (Real.sqrt (piWeight q x) * g x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by linear_combination (-(g x * g x)) * hs x
  rw [e1, e2, e3]
  exact key

/-- Hilbert–Schmidt bound for an `L²(π)`-self-adjoint matrix: `‖A f‖² ≤ tr(A A) ‖f‖²`. -/
theorem wc_l2sq_mulVec_le {q : ℝ} (hq : 1 < q) {A : Matrix (Config n) (Config n) ℝ}
    (hA : IsPiAdj q A A) (f : Config n → ℝ) :
    l2sq q (A.mulVec f) ≤ (A * A).trace * l2sq q f := by
  have hpt : ∀ x, piWeight q x * (A.mulVec f x) ^ 2 ≤ (∑ y, A x y * A y x) * l2sq q f := by
    intro x
    have key := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Config n))
      (fun y => A x y / Real.sqrt (piWeight q y)) (fun y => Real.sqrt (piWeight q y) * f y)
    have hs : ∀ y : Config n, 0 < Real.sqrt (piWeight q y) := fun y => Real.sqrt_pos.2 (piWeight_pos hq y)
    have e1 : ∀ y : Config n, A x y / Real.sqrt (piWeight q y) * (Real.sqrt (piWeight q y) * f y) =
        A x y * f y := fun y => by field_simp [(hs y).ne']
    have e2 : ∀ y : Config n, (A x y / Real.sqrt (piWeight q y)) ^ 2 = A x y ^ 2 / piWeight q y :=
      fun y => by rw [div_pow, Real.sq_sqrt (piWeight_pos hq y).le]
    have e3 : ∀ y : Config n, (Real.sqrt (piWeight q y) * f y) ^ 2 = piWeight q y * f y ^ 2 :=
      fun y => by rw [mul_pow, Real.sq_sqrt (piWeight_pos hq y).le]
    simp only [e1, e2, e3] at key
    have hm : A.mulVec f x = ∑ y, A x y * f y := rfl
    have hx : 0 ≤ piWeight q x := (piWeight_pos hq x).le
    have hsum : piWeight q x * ∑ y, A x y ^ 2 / piWeight q y = ∑ y, A x y * A y x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h := hA x y
      have hp := (piWeight_pos hq y).ne'
      rw [mul_div_assoc', div_eq_iff hp]
      linear_combination (A x y) * h
    rw [hm]
    calc piWeight q x * (∑ y, A x y * f y) ^ 2
        ≤ piWeight q x * ((∑ y, A x y ^ 2 / piWeight q y) * l2sq q f) := by
          gcongr
          exact key
      _ = (∑ y, A x y * A y x) * l2sq q f := by rw [← mul_assoc, hsum]
  calc l2sq q (A.mulVec f) = ∑ x, piWeight q x * (A.mulVec f x) ^ 2 := rfl
    _ ≤ ∑ x, (∑ y, A x y * A y x) * l2sq q f := Finset.sum_le_sum fun x _ => hpt x
    _ = (A * A).trace * l2sq q f := by
      rw [← Finset.sum_mul]
      simp [Matrix.trace, Matrix.mul_apply]

/-- Cauchy–Schwarz iteration: for self-adjoint `A` and `0 ≤ ⟨f, A f⟩`,
`⟨f, A f⟩^(2^j) ≤ ‖f‖^(2(2^j - 1)) ⟨f, A^(2^j) f⟩`. -/
theorem wc_cs_pow {q : ℝ} (hq : 1 < q) {A : Matrix (Config n) (Config n) ℝ} (hA : IsPiAdj q A A)
    (f : Config n → ℝ) (ha : 0 ≤ piInner q f (A.mulVec f)) (j : ℕ) :
    piInner q f (A.mulVec f) ^ (2 ^ j) ≤
      l2sq q f ^ (2 ^ j - 1) * piInner q f ((A ^ (2 ^ j)).mulVec f) := by
  have hl : 0 ≤ l2sq q f := wc_l2sq_nonneg hq f
  -- `a_m² ≤ a_0 a_{2m}`
  have hstep : ∀ m : ℕ, piInner q f ((A ^ m).mulVec f) ^ 2 ≤
      l2sq q f * piInner q f ((A ^ (m + m)).mulVec f) := by
    intro m
    have h1 := piInner_sq_le hq f ((A ^ m).mulVec f)
    have h2 : piInner q ((A ^ m).mulVec f) ((A ^ m).mulVec f) =
        piInner q f ((A ^ (m + m)).mulVec f) := by
      rw [piInner_mulVec (isPiAdj_pow hA m), Matrix.mulVec_mulVec, ← pow_add]
    rw [h2, ← wc_l2sq_eq_piInner] at h1
    exact h1
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < 2 ^ j := by positivity
    have h2 : (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have hexp : 2 * (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by rw [pow_succ]; omega
    calc piInner q f (A.mulVec f) ^ (2 ^ (j + 1))
        = (piInner q f (A.mulVec f) ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (l2sq q f ^ (2 ^ j - 1) * piInner q f ((A ^ (2 ^ j)).mulVec f)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg ha _) ih 2
      _ = l2sq q f ^ (2 * (2 ^ j - 1)) * piInner q f ((A ^ (2 ^ j)).mulVec f) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ j - 1) 2]
      _ ≤ l2sq q f ^ (2 * (2 ^ j - 1)) * (l2sq q f * piInner q f ((A ^ (2 ^ j + 2 ^ j)).mulVec f)) := by
          gcongr
          exact hstep _
      _ = l2sq q f ^ (2 ^ (j + 1) - 1) * piInner q f ((A ^ (2 ^ (j + 1))).mulVec f) := by
          rw [← mul_assoc, ← pow_succ, hexp, h2]

/-- If `x^N ≤ C t^N` for `N = 2^(k+1)` and all `k`, then `x ≤ t`. -/
theorem wc_le_of_pow_le {x t C : ℝ} (ht : 0 ≤ t)
    (h : ∀ k : ℕ, x ^ (2 ^ (k + 1)) ≤ C * t ^ (2 ^ (k + 1))) : x ≤ t := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have := h 0
    have hxp : 0 < x ^ (2 ^ (0 + 1)) := pow_pos hlt _
    rw [zero_pow (by positivity), mul_zero] at this
    linarith
  · have hr : 1 < x / t := by rwa [lt_div_iff₀ hpos, one_mul]
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hr
    have h1 : (x / t) ^ m ≤ (x / t) ^ (2 ^ (m + 1)) :=
      pow_le_pow_right₀ hr.le (by have := Nat.lt_two_pow_self (n := m + 1); omega)
    have h2 : (x / t) ^ (2 ^ (m + 1)) ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos hpos _)]
      exact h m
    linarith
end BlockEquilibration
