import Misc.Designs.Sharpenings.HubGraph.Defs

/-!
# Opposite directions: few differences between two supports are invisible

**`smoothList : SmoothList`**. The outcomes of the gates that share no site with another gate are independent. A sum of
independent 0/1 variables hides a shift by one (`abs_shift_le`).
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

/-- The mean of `F` over `k` independent 0/1 variables with mean `p`. -/
def bernEx (p : ℝ) (k : ℕ) (F : (Fin k → Bool) → ℝ) : ℝ := ∑ ω, (∏ i, if ω i then p else 1 - p) * F ω

/-- The number of ones. -/
def ones {k : ℕ} (ω : Fin k → Bool) : ℕ := (univ.filter fun i => ω i = true).card

/-! ## Sums of independent 0/1 variables -/

private theorem bernEx_succ (p : ℝ) (k : ℕ) (F : (Fin (k + 1) → Bool) → ℝ) :
    bernEx p (k + 1) F =
      p * bernEx p k (fun ω => F (Fin.cons true ω)) + (1 - p) * bernEx p k fun ω => F (Fin.cons false ω) := by
  have hprod : ∀ (b : Bool) (ω : Fin k → Bool),
      (∏ i : Fin (k + 1), if (Fin.cons b ω : Fin (k + 1) → Bool) i = true then p else 1 - p) =
        (if b = true then p else 1 - p) * ∏ i, if ω i = true then p else 1 - p := by
    intro b ω
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hsum : ∀ H : (Fin (k + 1) → Bool) → ℝ, ∑ ω, H ω = ∑ b : Bool, ∑ ω : Fin k → Bool, H (Fin.cons b ω) := by
    intro H
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    rfl
  have h1 : ∀ ω : Fin k → Bool,
      (∏ i : Fin (k + 1), if (Fin.cons true ω : Fin (k + 1) → Bool) i = true then p else 1 - p) =
        p * ∏ i, if ω i = true then p else 1 - p := by
    intro ω
    rw [hprod true ω, ite_eq_left rfl]
  have h0 : ∀ ω : Fin k → Bool,
      (∏ i : Fin (k + 1), if (Fin.cons false ω : Fin (k + 1) → Bool) i = true then p else 1 - p) =
        (1 - p) * ∏ i, if ω i = true then p else 1 - p := by
    intro ω
    rw [hprod false ω, ite_eq_right Bool.false_ne_true]
  unfold bernEx
  rw [hsum, Fintype.sum_bool, mul_sum, mul_sum]
  refine congrArg₂ (fun x y : ℝ => x + y) (sum_congr rfl fun ω _ => ?_) (sum_congr rfl fun ω _ => ?_)
  · rw [h1 ω, mul_assoc]
  · rw [h0 ω, mul_assoc]

private theorem ones_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) :
    ones (Fin.cons b ω : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + ones ω := by
  unfold ones
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The mean of a function of the number of ones. -/
private def bn (p : ℝ) (k : ℕ) (f : ℕ → ℝ) : ℝ := bernEx p k fun ω => f (ones ω)

private theorem bn_zero (p : ℝ) (f : ℕ → ℝ) : bn p 0 f = f 0 := by
  have h2 : ∀ ω : Fin 0 → Bool, ones ω = 0 := by
    intro ω
    unfold ones
    rw [card_filter, Fin.sum_univ_zero]
  unfold bn bernEx
  rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
  exact congrArg f (h2 _)

private theorem bn_succ (p : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    bn p (k + 1) f = p * bn p k (fun j => f (j + 1)) + (1 - p) * bn p k f := by
  have h1 : (fun ω : Fin k → Bool => f (ones (Fin.cons true ω : Fin (k + 1) → Bool))) = fun ω => f (ones ω + 1) := by
    funext ω
    rw [ones_cons, ite_eq_left rfl, add_comm]
  have h0 : (fun ω : Fin k → Bool => f (ones (Fin.cons false ω : Fin (k + 1) → Bool))) = fun ω => f (ones ω) := by
    funext ω
    rw [ones_cons, ite_eq_right Bool.false_ne_true, zero_add]
  unfold bn
  rw [bernEx_succ, h1, h0]

private theorem bn_add (p : ℝ) (k : ℕ) (f g : ℕ → ℝ) : bn p k (fun j => f j + g j) = bn p k f + bn p k g := by
  unfold bn bernEx
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ω _ => mul_add _ _ _

private theorem bn_const_mul (p : ℝ) (k : ℕ) (a : ℝ) (f : ℕ → ℝ) : bn p k (fun j => a * f j) = a * bn p k f := by
  unfold bn bernEx
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => mul_left_comm _ _ _

private theorem bn_const (p : ℝ) (k : ℕ) (a : ℝ) : bn p k (fun _ => a) = a := by
  induction k with
  | zero => exact bn_zero p _
  | succ k ih =>
    have h2 := bn_succ p k fun _ => a
    rw [h2, ih]
    ring

private theorem bn_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) :
    bn p k f ≤ bn p k g := by
  unfold bn bernEx
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun i _ => ?_)
  split_ifs
  · exact hp
  · exact sub_nonneg.2 hp1

/-- The mean of `K h(K)`. -/
private theorem bn_key (p : ℝ) (k : ℕ) :
    ∀ h : ℕ → ℝ, bn p (k + 1) (fun j => (j : ℝ) * h j) = ((k : ℝ) + 1) * p * bn p k fun j => h (j + 1) := by
  induction k with
  | zero =>
    intro h
    have h2 := bn_succ p 0 fun j => (j : ℝ) * h j
    have h3 := bn_zero p fun j => ((j + 1 : ℕ) : ℝ) * h (j + 1)
    have h4 := bn_zero p fun j => (j : ℝ) * h j
    have h5 := bn_zero p fun j => h (j + 1)
    rw [h2, h3, h4, h5, Nat.zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  | succ k ih =>
    intro h
    have h2 : bn p (k + 1 + 1) (fun j => (j : ℝ) * h j) =
        p * bn p (k + 1) (fun j => ((j + 1 : ℕ) : ℝ) * h (j + 1)) + (1 - p) * bn p (k + 1) fun j => (j : ℝ) * h j :=
      bn_succ p (k + 1) fun j => (j : ℝ) * h j
    have h3 : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * h (j + 1)) = fun j : ℕ => (j : ℝ) * h (j + 1) + h (j + 1) := by
      funext j
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have h4 : bn p (k + 1) (fun j : ℕ => (j : ℝ) * h (j + 1) + h (j + 1)) =
        bn p (k + 1) (fun j : ℕ => (j : ℝ) * h (j + 1)) + bn p (k + 1) fun j => h (j + 1) :=
      bn_add p (k + 1) (fun j : ℕ => (j : ℝ) * h (j + 1)) fun j => h (j + 1)
    have h5 : bn p (k + 1) (fun j : ℕ => (j : ℝ) * h (j + 1)) = ((k : ℝ) + 1) * p * bn p k fun j => h (j + 1 + 1) :=
      ih fun j => h (j + 1)
    have h6 : bn p (k + 1) (fun j => h (j + 1)) =
        p * bn p k (fun j => h (j + 1 + 1)) + (1 - p) * bn p k fun j => h (j + 1) := bn_succ p k fun j => h (j + 1)
    rw [h2, h3, h4, h5, ih h, h6, Nat.cast_add, Nat.cast_one]
    ring

private theorem bn_shift (p : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    ((k : ℝ) + 1) * (p * (1 - p)) * (bn p k (fun j => f (j + 1)) - bn p k f) =
      bn p (k + 1) fun j => f j * ((j : ℝ) - ((k : ℝ) + 1) * p) := by
  have h2 : (fun j : ℕ => f j * ((j : ℝ) - ((k : ℝ) + 1) * p)) =
      fun j : ℕ => (j : ℝ) * f j + -(((k : ℝ) + 1) * p) * f j := by
    funext j
    ring
  have h3 : bn p (k + 1) (fun j : ℕ => (j : ℝ) * f j + -(((k : ℝ) + 1) * p) * f j) =
      bn p (k + 1) (fun j : ℕ => (j : ℝ) * f j) + bn p (k + 1) fun j : ℕ => -(((k : ℝ) + 1) * p) * f j :=
    bn_add p (k + 1) (fun j : ℕ => (j : ℝ) * f j) fun j : ℕ => -(((k : ℝ) + 1) * p) * f j
  rw [h2, h3, bn_key, bn_const_mul, bn_succ]
  ring

/-- The mean of a shift of the sum of `k` variables, as a mean over `k + 1` variables. -/
theorem bernEx_shift (p : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    ((k : ℝ) + 1) * (p * (1 - p)) * (bernEx p k (fun ω => f (ones ω + 1)) - bernEx p k fun ω => f (ones ω)) =
      bernEx p (k + 1) fun ω => f (ones ω) * (ones ω - (k + 1) * p) :=
  bn_shift p k f

/-- `2 s |f Y| ≤ Y² + s²` for `0 ≤ f ≤ 1`. -/
private theorem two_mul_le {f Y s : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    2 * s * (f * Y) ≤ Y * Y + s * s ∧ -(2 * s) * (f * Y) ≤ Y * Y + s * s := by
  have h1 : f * f ≤ 1 := (mul_le_mul hf1 hf1 hf0 zero_le_one).trans_eq (one_mul 1)
  have h2 : f * f * (s * s) ≤ 1 * (s * s) := mul_le_mul_of_nonneg_right h1 (mul_self_nonneg s)
  have h3 := mul_self_nonneg (s * f - Y)
  have h4 := mul_self_nonneg (s * f + Y)
  constructor
  · linarith only [h2, h3]
  · linarith only [h2, h4]

/-- A sum of `k` independent 0/1 variables hides a shift by one up to an error of order `1/√k`. -/
theorem abs_shift_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (k : ℕ) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    |bernEx p k (fun ω => f (ones ω + 1)) - bernEx p k fun ω => f (ones ω)| ≤ 1 / √((k + 1) * (p * (1 - p))) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = bn p k (fun j => f (j + 1)) - bn p k f := ⟨_, rfl⟩
  have hgoal : |Δ| ≤ 1 / √((k + 1) * (p * (1 - p))) := by
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ((k : ℝ) + 1) * (p * (1 - p)) := ⟨_, rfl⟩
    have hV0 : 0 < V := by
      rw [hV]
      exact mul_pos (Nat.cast_add_one_pos k) (mul_pos hp (sub_pos.2 hp1))
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √V := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.2 hV0
    have hss : s * s = V := by
      rw [hs]
      exact Real.mul_self_sqrt hV0.le
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, Y = fun j : ℕ => (j : ℝ) - ((k : ℝ) + 1) * p := ⟨_, rfl⟩
    have h1 : V * Δ = bn p (k + 1) fun j => f j * Y j := by
      rw [hV, hΔ, hY]
      exact bn_shift p k f
    -- the variance
    have h2 : bn p (k + 1) (fun j => Y j * Y j) = V := by
      have h3 : V * (bn p k (fun j => Y (j + 1)) - bn p k Y) = bn p (k + 1) fun j => Y j * Y j := by
        rw [hV]
        have h4 := bn_shift p k Y
        rw [h4]
        rw [hY]
      have h4 : (fun j => Y (j + 1)) = fun j => Y j + 1 := by
        funext j
        rw [hY]
        change ((j + 1 : ℕ) : ℝ) - ((k : ℝ) + 1) * p = (j : ℝ) - ((k : ℝ) + 1) * p + 1
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have h5 : bn p k (fun j => Y j + 1) = bn p k Y + 1 := by
        rw [bn_add p k Y fun _ => 1, bn_const]
      rw [← h3, h4, h5]
      ring
    have h3 : bn p (k + 1) (fun j => Y j * Y j + s * s) = V + V := by
      rw [bn_add p (k + 1) (fun j => Y j * Y j) fun _ => s * s, bn_const, h2, hss]
    have h4 : 2 * s * (V * Δ) ≤ V + V := by
      rw [h1, ← bn_const_mul, ← h3]
      exact bn_mono hp.le hp1.le (k + 1) fun j => (two_mul_le (hf j).1 (hf j).2).1
    have h5 : -(2 * s) * (V * Δ) ≤ V + V := by
      rw [h1, ← bn_const_mul, ← h3]
      exact bn_mono hp.le hp1.le (k + 1) fun j => (two_mul_le (hf j).1 (hf j).2).2
    have h6 : s * Δ ≤ 1 := le_of_mul_le_mul_left (by linarith only [h4]) hV0
    have h7 : s * -Δ ≤ 1 := le_of_mul_le_mul_left (by linarith only [h5]) hV0
    rw [← hV, ← hs, le_div_iff₀ hs0]
    rcases abs_cases Δ with h8 | h8
    · rw [h8.1]
      linarith only [h6]
    · rw [h8.1]
      linarith only [h7]
  rw [hΔ] at hgoal
  exact hgoal

/-- The mean of `1/√(k + 1)` when `k` is the number of ones among `l` variables. -/
theorem bernEx_inv_sqrt_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (l : ℕ) :
    bernEx p l (fun ω => 1 / √((ones ω : ℝ) + 1)) ≤ 1 / √(p * (l + 1)) := by
  have hgoal : bn p l (fun j => 1 / √((j : ℝ) + 1)) ≤ 1 / √(p * (l + 1)) := by
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = p * ((l : ℝ) + 1) := ⟨_, rfl⟩
    have hV0 : 0 < V := by
      rw [hV]
      exact mul_pos hp (Nat.cast_add_one_pos l)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √V := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.2 hV0
    have hss : s * s = V := by
      rw [hs]
      exact Real.mul_self_sqrt hV0.le
    -- the mean of `1/(k + 1)`
    have h1 : V * bn p l (fun j => 1 / ((j : ℝ) + 1)) ≤ 1 := by
      have h2 : bn p (l + 1) (fun j => (j : ℝ) * (1 / (j : ℝ))) =
          ((l : ℝ) + 1) * p * bn p l fun j => 1 / ((j + 1 : ℕ) : ℝ) := bn_key p l fun j => 1 / (j : ℝ)
      have h3 : bn p (l + 1) (fun j => (j : ℝ) * (1 / (j : ℝ))) ≤ 1 := by
        refine (bn_mono hp.le hp1 (l + 1) (g := fun _ => 1) fun j => ?_).trans_eq (bn_const p (l + 1) 1)
        rcases Nat.eq_zero_or_pos j with h4 | h4
        · rw [h4, Nat.cast_zero, zero_mul]
          exact zero_le_one
        · have h5 : (0 : ℝ) < j := by exact_mod_cast h4
          rw [mul_one_div_cancel h5.ne']
      have h4 : (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ)) = fun j : ℕ => 1 / ((j : ℝ) + 1) := by
        funext j
        rw [Nat.cast_add, Nat.cast_one]
      rw [h2, h4] at h3
      rw [hV]
      linarith only [h3]
    have h2 : 2 * s * bn p l (fun j => 1 / √((j : ℝ) + 1)) ≤ V * bn p l (fun j => 1 / ((j : ℝ) + 1)) + 1 := by
      have h3 : bn p l (fun j => V * (1 / ((j : ℝ) + 1)) + 1) = V * bn p l (fun j => 1 / ((j : ℝ) + 1)) + 1 := by
        rw [bn_add p l (fun j => V * (1 / ((j : ℝ) + 1))) fun _ => 1, bn_const, bn_const_mul]
      rw [← bn_const_mul, ← h3]
      refine bn_mono hp.le hp1 l fun j => ?_
      have h4 : (0 : ℝ) < (j : ℝ) + 1 := Nat.cast_add_one_pos j
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / √((j : ℝ) + 1) := ⟨_, rfl⟩
      have h5 : x * x = 1 / ((j : ℝ) + 1) := by
        rw [hx, div_mul_div_comm, one_mul, Real.mul_self_sqrt h4.le]
      have h6 := mul_self_nonneg (s * x - 1)
      have h7 : V * (x * x) = s * x * (s * x) := by
        rw [← hss]
        ring
      change 2 * s * (1 / √((j : ℝ) + 1)) ≤ V * (1 / ((j : ℝ) + 1)) + 1
      rw [← hx, ← h5, h7]
      linarith only [h6]
    rw [← hV, ← hs, le_div_iff₀ hs0]
    linarith only [h1, h2]
  exact hgoal

/-! ## Means over the outcomes -/

private theorem markEx_add (q L : ℕ) (F G : (Fin L → Mark) → ℝ) :
    markEx q L (fun x => F x + G x) = markEx q L F + markEx q L G := by
  unfold markEx
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => mul_add _ _ _

private theorem markEx_sum {ι : Type*} (q L : ℕ) (I : Finset ι) (F : ι → (Fin L → Mark) → ℝ) :
    markEx q L (fun x => ∑ k ∈ I, F k x) = ∑ k ∈ I, markEx q L (F k) := by
  unfold markEx
  rw [sum_comm]
  exact sum_congr rfl fun x _ => mul_sum _ _ _

private theorem abs_markEx_le (hq : 1 ≤ q) {L : ℕ} {F B : (Fin L → Mark) → ℝ} (h : ∀ x, |F x| ≤ B x) :
    |markEx q L F| ≤ markEx q L B := by
  unfold markEx
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (wtSeq_nonneg hq x)]
  exact mul_le_mul_of_nonneg_left (h x) (wtSeq_nonneg hq x)

private theorem markEx_mem (hq : 1 ≤ q) {L : ℕ} {F : (Fin L → Mark) → ℝ} (h : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    0 ≤ markEx q L F ∧ markEx q L F ≤ 1 := by
  have h1 : markEx q L (fun _ => 0) ≤ markEx q L F := markEx_mono hq fun x => (h x).1
  have h2 : markEx q L F ≤ markEx q L fun _ => 1 := markEx_mono hq fun x => (h x).2
  rw [markEx_const] at h1 h2
  exact ⟨h1, h2⟩

/-- Exchange the outcomes `0` and `2`. -/
private def sw (a : Mark) : Mark := if a = 0 then 2 else if a = 2 then 0 else 1

private theorem sw_sw : ∀ a : Mark, sw (sw a) = a := by decide

private theorem sw_two : sw 2 = 0 := by decide

private theorem sw_ne_zero : ∀ a : Mark, a ≠ 2 → sw a ≠ 0 := by decide

/-- The outcomes `2` and `0` of one gate have the ratio `B : A` of probabilities. -/
private theorem markEx_flip (q L : ℕ) (k : Fin L) (F : (Fin L → Mark) → ℝ) :
    coefA q * markEx q L (fun x => if x k = 2 then F (Function.update x k 0) else 0) =
      coefB q * markEx q L (fun x => if x k = 0 then F x else 0) := by
  obtain ⟨t, ht⟩ : ∃ t : (Fin L → Mark) → Fin L → Mark, ∀ x, t x = Function.update x k (sw (x k)) :=
    ⟨fun x => Function.update x k (sw (x k)), fun _ => rfl⟩
  have hinv : Function.Involutive t := by
    intro x
    rw [ht (t x), ht x, Function.update_self, Function.update_idem, sw_sw, Function.update_eq_self]
  have hW : ∀ (x : Fin L → Mark) (a : Mark),
      wtSeq q (Function.update x k a) = wt q a * ∏ j ∈ univ.erase k, wt q (x j) := by
    intro x a
    unfold wtSeq
    rw [← mul_prod_erase univ (fun j => wt q (Function.update x k a j)) (mem_univ k), Function.update_self]
    refine congrArg (fun y : ℝ => wt q a * y) (prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hwA : wt q 0 = coefA q := rfl
  have hwB : wt q 2 = coefB q := rfl
  have h1 : ∑ x, coefB q * (wtSeq q (t x) * if t x k = 0 then F (t x) else 0) =
      ∑ x, coefB q * (wtSeq q x * if x k = 0 then F x else 0) :=
    Equiv.sum_comp (Function.Involutive.toPerm t hinv) fun x => coefB q * (wtSeq q x * if x k = 0 then F x else 0)
  unfold markEx
  rw [mul_sum, mul_sum, ← h1]
  refine sum_congr rfl fun x _ => ?_
  change coefA q * (wtSeq q x * if x k = 2 then F (Function.update x k 0) else 0) =
    coefB q * (wtSeq q (t x) * if t x k = 0 then F (t x) else 0)
  by_cases hx : x k = 2
  · have h2 : t x = Function.update x k 0 := by rw [ht x, hx, sw_two]
    have h3 : t x k = 0 := by rw [h2, Function.update_self]
    have h4 : wtSeq q x = coefB q * ∏ j ∈ univ.erase k, wt q (x j) := by
      have h5 := hW x (x k)
      rw [Function.update_eq_self, hx, hwB] at h5
      exact h5
    have h5 : wtSeq q (t x) = coefA q * ∏ j ∈ univ.erase k, wt q (x j) := by
      rw [h2, hW, hwA]
    rw [ite_eq_left hx, ite_eq_left h3, h4, h5, h2]
    ring
  · have h3 : ¬ t x k = 0 := by
      rw [ht x, Function.update_self]
      exact sw_ne_zero _ hx
    rw [ite_eq_right hx, ite_eq_right h3]
    simp only [mul_zero]

/-- The variance of a sum of independent variables with mean zero. -/
private theorem markEx_sq_sum (q : ℕ) (f : Mark → ℝ) (v : ℝ) (hf : ∑ mk, wt q mk * f mk = 0)
    (hv : ∑ mk, wt q mk * f mk ^ 2 = v) (L : ℕ) :
    ∀ c : Fin L → ℝ, markEx q L (fun x => (∑ k, c k * f (x k)) ^ 2) = (∑ k, c k ^ 2) * v := by
  induction L with
  | zero =>
    intro c
    have h2 : (fun x : Fin 0 → Mark => (∑ k, c k * f (x k)) ^ 2) = fun _ => (0 : ℝ) := by
      funext x
      rw [Fin.sum_univ_zero]
      norm_num
    rw [h2, markEx_const, Fin.sum_univ_zero, zero_mul]
  | succ L ih =>
    intro c
    obtain ⟨Y, hY⟩ : ∃ Y : (Fin L → Mark) → ℝ, Y = fun x => ∑ k : Fin L, c k.succ * f (x k) := ⟨_, rfl⟩
    have hY2 : markEx q L (fun x => Y x ^ 2) = (∑ k : Fin L, c k.succ ^ 2) * v := by
      rw [hY]
      exact ih fun k => c k.succ
    have h2 : ∀ mk : Mark, markEx q L (fun x => (∑ k, c k * f ((Fin.cons mk x : Fin (L + 1) → Mark) k)) ^ 2) =
        (c 0 * f mk) ^ 2 + (2 * (c 0 * f mk) * markEx q L Y + (∑ k : Fin L, c k.succ ^ 2) * v) := by
      intro mk
      have h3 : (fun x : Fin L → Mark => (∑ k, c k * f ((Fin.cons mk x : Fin (L + 1) → Mark) k)) ^ 2) =
          fun x => (c 0 * f mk) ^ 2 + (2 * (c 0 * f mk) * Y x + Y x ^ 2) := by
        funext x
        have h4 : (∑ k, c k * f ((Fin.cons mk x : Fin (L + 1) → Mark) k)) = c 0 * f mk + Y x := by
          rw [Fin.sum_univ_succ, hY]
          simp only [Fin.cons_zero, Fin.cons_succ]
        rw [h4]
        ring
      rw [h3, markEx_add q L (fun _ => (c 0 * f mk) ^ 2) fun x => 2 * (c 0 * f mk) * Y x + Y x ^ 2, markEx_const,
        markEx_add q L (fun x => 2 * (c 0 * f mk) * Y x) fun x => Y x ^ 2, markEx_const_mul, hY2]
    have h3 : markEx q (L + 1) (fun x => (∑ k, c k * f (x k)) ^ 2) =
        ∑ mk, wt q mk * ((c 0 * f mk) ^ 2 + (2 * (c 0 * f mk) * markEx q L Y + (∑ k : Fin L, c k.succ ^ 2) * v)) := by
      rw [markEx_succ]
      exact sum_congr rfl fun mk _ => congrArg (fun y : ℝ => wt q mk * y) (h2 mk)
    have h4 : ∑ mk, wt q mk * ((c 0 * f mk) ^ 2 + (2 * (c 0 * f mk) * markEx q L Y + (∑ k : Fin L, c k.succ ^ 2) * v)) =
        c 0 ^ 2 * (∑ mk, wt q mk * f mk ^ 2) + 2 * c 0 * markEx q L Y * (∑ mk, wt q mk * f mk) +
          (∑ k : Fin L, c k.succ ^ 2) * v * ∑ mk, wt q mk := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun mk _ => by ring
    rw [h3, h4, hf, hv, sum_wt, Fin.sum_univ_succ]
    ring

/-- The number of the gates of `I` with the outcome `j`, minus its mean. -/
private def dev (q : ℕ) {L : ℕ} (I : Finset (Fin L)) (j : Mark) (x : Fin L → Mark) : ℝ :=
  ∑ k ∈ I, ((if x k = j then 1 else 0) - wt q j)

private theorem markEx_dev_sq_le (hq : 1 ≤ q) {L : ℕ} (I : Finset (Fin L)) (j : Mark) :
    markEx q L (fun x => dev q I j x * dev q I j x) ≤ I.card := by
  obtain ⟨f, hf⟩ : ∃ f : Mark → ℝ, ∀ mk, f mk = (if mk = j then 1 else 0) - wt q j := ⟨_, fun _ => rfl⟩
  have hj0 := wt_nonneg hq j
  have hj1 : wt q j ≤ 1 := by
    rw [← sum_wt q]
    exact single_le_sum (f := wt q) (fun mk _ => wt_nonneg hq mk) (mem_univ j)
  have h0 : ∑ mk, wt q mk * f mk = 0 := by
    have h2 : ∀ mk, wt q mk * f mk = (if mk = j then wt q mk else 0) - wt q mk * wt q j := by
      intro mk
      rw [hf]
      by_cases h : mk = j
      · rw [ite_eq_left h, ite_eq_left h]
        ring
      · rw [ite_eq_right h, ite_eq_right h]
        ring
    rw [sum_congr rfl fun mk _ => h2 mk, sum_sub_distrib, ← sum_mul, sum_wt, sum_ite_eq' univ j, ite_eq_left (mem_univ j)]
    ring
  have h1 : ∑ mk, wt q mk * f mk ^ 2 ≤ 1 := by
    rw [← sum_wt q]
    refine sum_le_sum fun mk _ => mul_le_of_le_one_right (wt_nonneg hq mk) ?_
    have h2 : -1 ≤ f mk ∧ f mk ≤ 1 := by
      rw [hf]
      by_cases h : mk = j
      · rw [ite_eq_left h]
        constructor
        · linarith only [hj1]
        · linarith only [hj0]
      · rw [ite_eq_right h]
        constructor
        · linarith only [hj1]
        · linarith only [hj0]
    have h3 := mul_nonneg (sub_nonneg.2 h2.1) (sub_nonneg.2 h2.2)
    linarith only [h3]
  have h2 := markEx_sq_sum q f _ h0 rfl L fun k => if k ∈ I then 1 else 0
  have h3 : (fun x : Fin L → Mark => (∑ k, (if k ∈ I then (1 : ℝ) else 0) * f (x k)) ^ 2) =
      fun x => dev q I j x * dev q I j x := by
    funext x
    have h4 : (∑ k, (if k ∈ I then (1 : ℝ) else 0) * f (x k)) = dev q I j x := by
      unfold dev
      simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
      exact sum_congr rfl fun k _ => hf (x k)
    rw [h4, pow_two]
  have h4 : (∑ k : Fin L, (if k ∈ I then (1 : ℝ) else 0) ^ 2) = I.card := by
    have h5 : ∀ k : Fin L, (if k ∈ I then (1 : ℝ) else 0) ^ 2 = if k ∈ I then 1 else 0 := by
      intro k
      by_cases h : k ∈ I
      · rw [ite_eq_left h, one_pow]
      · rw [ite_eq_right h]
        norm_num
    rw [sum_congr rfl fun k _ => h5 k, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [h3, h4] at h2
  rw [h2]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1

private theorem abs_markEx_dev_le (hq : 1 ≤ q) {L : ℕ} (I : Finset (Fin L)) (j : Mark) {F : (Fin L → Mark) → ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) {s : ℝ} (hs : 0 < s) (hss : s * s = I.card) :
    |markEx q L fun x => F x * dev q I j x| ≤ s := by
  have h1 := markEx_dev_sq_le hq I j
  have h2 : markEx q L (fun x => dev q I j x * dev q I j x + s * s) ≤ s * s + s * s := by
    rw [markEx_add q L (fun x => dev q I j x * dev q I j x) fun _ => s * s, markEx_const]
    rw [← hss] at h1
    exact add_le_add h1 le_rfl
  have h3 : 2 * s * markEx q L (fun x => F x * dev q I j x) ≤ s * s + s * s := by
    rw [← markEx_const_mul]
    exact (markEx_mono hq fun x => (two_mul_le (hF x).1 (hF x).2).1).trans h2
  have h4 : -(2 * s) * markEx q L (fun x => F x * dev q I j x) ≤ s * s + s * s := by
    rw [← markEx_const_mul]
    exact (markEx_mono hq fun x => (two_mul_le (hF x).1 (hF x).2).2).trans h2
  refine abs_le.2 ⟨?_, ?_⟩
  · have h5 : s * -markEx q L (fun x => F x * dev q I j x) ≤ s * s := by linarith only [h4]
    have h6 := le_of_mul_le_mul_left h5 hs
    linarith only [h6]
  · exact le_of_mul_le_mul_left (by linarith only [h3]) hs

private theorem coefA_pos (hq : 2 ≤ q) : 0 < coefA q := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h3 : (2 : ℝ) * 2 ≤ q * q := mul_le_mul h2 h2 zero_le_two (by linarith only [h2])
  unfold coefA
  refine div_pos ?_ (by positivity)
  rw [pow_two]
  linarith only [h3]

private theorem coefB_pos (q : ℕ) : 0 < coefB q := by
  unfold coefB
  positivity

/-- **Independent outcomes hide a shift.** `Fp` is `F` with one of the outcomes `2` in `I` replaced by `0`. -/
private theorem noise_shift (hq : 2 ≤ q) {L : ℕ} (I : Finset (Fin L)) {F Fp : (Fin L → Mark) → ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hFp : ∀ x, 0 ≤ Fp x ∧ Fp x ≤ 1)
    (h : ∀ k ∈ I, ∀ x : Fin L → Mark, x k = 2 → Fp x = F (Function.update x k 0)) :
    |markEx q L Fp - markEx q L F| ≤ 2 / (coefA q * coefB q) / √((I.card : ℝ) + 1) := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  have hA := coefA_pos hq
  have hB := coefB_pos q
  have hAB1 : coefA q + coefB q ≤ 1 := by linarith only [coefA_add_two_coefB q, hB]
  have hAB : 0 < coefA q * coefB q := mul_pos hA hB
  have hr0 : 0 < √((I.card : ℝ) + 1) := Real.sqrt_pos.2 (Nat.cast_add_one_pos _)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = markEx q L Fp - markEx q L F := ⟨_, rfl⟩
  rw [← hΔ, le_div_iff₀ hr0, le_div_iff₀ hAB]
  rcases Nat.eq_zero_or_pos I.card with hn | hn
  · -- no gates
    have h1 : |Δ| ≤ 1 := by
      have h2 := markEx_mem hq1 hF
      have h3 := markEx_mem hq1 hFp
      rw [hΔ]
      exact abs_le.2 ⟨by linarith only [h2.2, h3.1], by linarith only [h2.1, h3.2]⟩
    have h2 : coefA q * coefB q ≤ 1 :=
      (mul_le_mul (by linarith only [hAB1, hB] : coefA q ≤ 1) (by linarith only [hAB1, hA] : coefB q ≤ 1) hB.le
        zero_le_one).trans_eq (one_mul 1)
    rw [hn, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
    have h3 : |Δ| * (coefA q * coefB q) ≤ 1 * 1 := mul_le_mul h1 h2 hAB.le zero_le_one
    linarith only [h3]
  · have hn1 : (1 : ℝ) ≤ I.card := by exact_mod_cast hn
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(I.card : ℝ) := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.2 (by linarith only [hn1])
    have hss : s * s = I.card := by
      rw [hs]
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    -- the identity of the two outcomes
    have hdev : ∀ (G : (Fin L → Mark) → ℝ) (j : Mark),
        markEx q L (fun x => ∑ k ∈ I, if x k = j then G x else 0) =
          markEx q L (fun x => G x * dev q I j x) + I.card * wt q j * markEx q L G := by
      intro G j
      rw [← markEx_const_mul, ← markEx_add]
      refine congrArg (markEx q L) (funext fun x => ?_)
      have h2 : dev q I j x = (∑ k ∈ I, if x k = j then (1 : ℝ) else 0) - I.card * wt q j := by
        unfold dev
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      have h3 : (∑ k ∈ I, if x k = j then G x else 0) = G x * ∑ k ∈ I, if x k = j then (1 : ℝ) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : x k = j
        · rw [ite_eq_left hk, ite_eq_left hk, mul_one]
        · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
      rw [h2, h3]
      ring
    have h1 : coefA q * markEx q L (fun x => ∑ k ∈ I, if x k = 2 then Fp x else 0) =
        coefB q * markEx q L (fun x => ∑ k ∈ I, if x k = 0 then F x else 0) := by
      rw [markEx_sum q L I fun k x => if x k = 2 then Fp x else 0,
        markEx_sum q L I fun k x => if x k = 0 then F x else 0, mul_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [← markEx_flip q L k F]
      refine congrArg (fun y : ℝ => coefA q * y) (congrArg (markEx q L) (funext fun x => ?_))
      by_cases hx : x k = 2
      · rw [ite_eq_left hx, ite_eq_left hx, h k hk x hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
    have hwA : wt q 0 = coefA q := rfl
    have hwB : wt q 2 = coefB q := rfl
    rw [hdev Fp 2, hdev F 0, hwA, hwB] at h1
    have h2 := abs_le.1 (abs_markEx_dev_le hq1 I 2 hFp hs0 hss)
    have h3 := abs_le.1 (abs_markEx_dev_le hq1 I 0 hF hs0 hss)
    rw [← hss] at h1
    -- the difference
    have a1 := mul_le_mul_of_nonneg_left h2.1 hA.le
    have a2 := mul_le_mul_of_nonneg_left h2.2 hA.le
    have a3 := mul_le_mul_of_nonneg_left h3.1 hB.le
    have a4 := mul_le_mul_of_nonneg_left h3.2 hB.le
    have a5 := mul_le_mul_of_nonneg_right hAB1 hs0.le
    have h4 : s * (s * (coefA q * coefB q) * Δ) = coefB q * markEx q L (fun x => F x * dev q I 0 x) -
        coefA q * markEx q L fun x => Fp x * dev q I 2 x := by
      rw [hΔ]
      linarith only [h1]
    have h5 : s * (coefA q * coefB q) * Δ ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hs0
      rw [h4]
      linarith only [a1, a4, a5]
    have h6 : s * (coefA q * coefB q) * -Δ ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hs0
      have h7 : s * (s * (coefA q * coefB q) * -Δ) = -(s * (s * (coefA q * coefB q) * Δ)) := by ring
      rw [h7, h4]
      linarith only [a2, a3, a5]
    have h7 : s * (coefA q * coefB q) * |Δ| ≤ 1 := by
      rcases abs_cases Δ with h8 | h8
      · rw [h8.1]
        exact h5
      · rw [h8.1]
        exact h6
    have h8 : √((I.card : ℝ) + 1) ≤ 2 * s := by
      refine Real.sqrt_le_iff.2 ⟨by linarith only [hs0], ?_⟩
      have h9 : (2 * s) ^ 2 = 4 * (s * s) := by ring
      rw [h9, hss]
      linarith only [hn1]
    have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg (abs_nonneg Δ) hAB.le)
    linarith only [h7, h9]

/-- Replace the outcomes in `J` by those of `x`. -/
private def mix {L : ℕ} (J : Finset (Fin L)) (y x : Fin L → Mark) : Fin L → Mark := fun k => if k ∈ J then x k else y k

private theorem mix_of_mem {L : ℕ} {J : Finset (Fin L)} (y x : Fin L → Mark) {k : Fin L} (h : k ∈ J) :
    mix J y x k = x k := ite_eq_left h

private theorem mix_of_notMem {L : ℕ} {J : Finset (Fin L)} (y x : Fin L → Mark) {k : Fin L} (h : k ∉ J) :
    mix J y x k = y k := ite_eq_right h

/-- The outcomes in `J` can be drawn again. -/
private theorem markEx_mix (q L : ℕ) (J : Finset (Fin L)) (F : (Fin L → Mark) → ℝ) :
    markEx q L F = markEx q L fun y => markEx q L fun x => F (mix J y x) := by
  have hW : ∀ y x : Fin L → Mark, wtSeq q (mix J y x) * wtSeq q (mix J x y) = wtSeq q y * wtSeq q x := by
    intro y x
    unfold wtSeq
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ J
    · rw [mix_of_mem y x hk, mix_of_mem x y hk, mul_comm]
    · rw [mix_of_notMem y x hk, mix_of_notMem x y hk]
  have hmm : ∀ y x : Fin L → Mark, mix J (mix J y x) (mix J x y) = y := by
    intro y x
    funext k
    by_cases hk : k ∈ J
    · rw [mix_of_mem _ _ hk, mix_of_mem _ _ hk]
    · rw [mix_of_notMem _ _ hk, mix_of_notMem _ _ hk]
  obtain ⟨t, ht⟩ : ∃ t : (Fin L → Mark) × (Fin L → Mark) → (Fin L → Mark) × (Fin L → Mark),
      t = fun p => (mix J p.1 p.2, mix J p.2 p.1) := ⟨_, rfl⟩
  have hinv : Function.Involutive t := by
    intro p
    rw [ht]
    exact Prod.ext (hmm p.1 p.2) (hmm p.2 p.1)
  have h1 : markEx q L (fun y => markEx q L fun x => F (mix J y x)) =
      ∑ p : (Fin L → Mark) × (Fin L → Mark), wtSeq q p.1 * wtSeq q p.2 * F (mix J p.1 p.2) := by
    unfold markEx
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  have h2 : ∑ p : (Fin L → Mark) × (Fin L → Mark), wtSeq q p.1 * wtSeq q p.2 * F p.1 = markEx q L F := by
    have h3 : (∑ x : Fin L → Mark, wtSeq q x * 1) = 1 := markEx_one q L
    unfold markEx
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    have h4 : ∀ x : Fin L → Mark, wtSeq q y * wtSeq q x * F y = wtSeq q y * F y * (wtSeq q x * 1) := fun x => by ring
    calc ∑ x : Fin L → Mark, wtSeq q y * wtSeq q x * F y
        = ∑ x : Fin L → Mark, wtSeq q y * F y * (wtSeq q x * 1) := sum_congr rfl fun x _ => h4 x
      _ = wtSeq q y * F y := by rw [← mul_sum, h3, mul_one]
  have h3 : ∑ p, wtSeq q (t p).1 * wtSeq q (t p).2 * F (t p).1 =
      ∑ p : (Fin L → Mark) × (Fin L → Mark), wtSeq q p.1 * wtSeq q p.2 * F p.1 :=
    Equiv.sum_comp (Function.Involutive.toPerm t hinv) fun p => wtSeq q p.1 * wtSeq q p.2 * F p.1
  rw [h1, ← h2, ← h3]
  refine sum_congr rfl fun p _ => ?_
  rw [ht]
  change wtSeq q (mix J p.1 p.2) * wtSeq q (mix J p.2 p.1) * F (mix J p.1 p.2) = _
  rw [hW]

/-! ## Gates that share no site with another gate -/

/-- The gate `k` shares no site with another gate. -/
private def Alone {L : ℕ} (S : Fin L → Edge N) (k : Fin L) : Prop :=
  ∀ j, j ≠ k → ¬ Ends (S k).1.1 (S j) ∧ ¬ Ends (S k).1.2 (S j)

private theorem suppMap_succ {L : ℕ} (S : Fin (L + 1) → Edge N) (y : Fin (L + 1) → Mark) (B : Finset (Fin N)) :
    suppMap S y B = gateS (S 0) (y 0) (suppMap (fun k => S k.succ) (fun k => y k.succ) B) := rfl

private theorem mem_gateS_of_not_ends {e : Edge N} (mk : Mark) (B : Finset (Fin N)) {z : Fin N} (h : ¬ Ends z e) :
    z ∈ gateS e mk B ↔ z ∈ B :=
  mem_setPair_of_ne e _ _ B (fun h2 => h (Or.inl h2.symm)) fun h2 => h (Or.inr h2.symm)

private theorem mem_gateS_fst (e : Edge N) (mk : Mark) (B : Finset (Fin N)) :
    e.1.1 ∈ gateS e mk B ↔ (suppOut mk (bits e B)).1 = true := mem_setPair_fst e _ _ B

private theorem mem_gateS_snd (e : Edge N) (mk : Mark) (B : Finset (Fin N)) :
    e.1.2 ∈ gateS e mk B ↔ (suppOut mk (bits e B)).2 = true := mem_setPair_snd e _ _ B

private theorem suppOut_fst : ∀ (mk : Mark) (t : Bool × Bool), (t.1 || t.2) = true →
    ((suppOut mk t).1 = true ↔ mk ≠ 2) := by
  decide

private theorem suppOut_snd : ∀ (mk : Mark) (t : Bool × Bool), (t.1 || t.2) = true →
    ((suppOut mk t).2 = true ↔ mk ≠ 1) := by
  decide

/-- A site that is not touched keeps its state. -/
private theorem mem_suppMap_untouched : ∀ {L : ℕ} (S : Fin L → Edge N) (y : Fin L → Mark) (B : Finset (Fin N)) (z : Fin N),
    (∀ k, ¬ Ends z (S k)) → (z ∈ suppMap S y B ↔ z ∈ B)
  | 0, _, _, _, _, _ => Iff.rfl
  | _ + 1, S, y, B, z, h => (mem_gateS_of_not_ends (y 0) _ (h 0)).trans
      (mem_suppMap_untouched (fun k => S k.succ) (fun k => y k.succ) B z fun k => h k.succ)

private theorem alone_succ {L : ℕ} {S : Fin (L + 1) → Edge N} {k : Fin L} (h : Alone S k.succ) :
    Alone (fun k => S k.succ) k := fun j hj => h j.succ fun h2 => hj (Fin.succ_injective _ h2)

/-- The outcome of a gate that shares no site with another gate affects the two sites of this gate only. -/
private theorem mem_suppMap_congr {L : ℕ} : ∀ (S : Fin L → Edge N) (y y' : Fin L → Mark) (B : Finset (Fin N)) (z : Fin N),
    (∀ k, y k ≠ y' k → Alone S k) → (∀ k, y k ≠ y' k → ¬ Ends z (S k)) →
      (z ∈ suppMap S y B ↔ z ∈ suppMap S y' B) := by
  induction L with
  | zero => exact fun _ _ _ _ _ _ _ => Iff.rfl
  | succ L ih =>
    intro S y y' B z h1 h2
    obtain ⟨T, hT⟩ : ∃ T, T = suppMap (fun k => S k.succ) (fun k => y k.succ) B := ⟨_, rfl⟩
    obtain ⟨T', hT'⟩ : ∃ T', T' = suppMap (fun k => S k.succ) (fun k => y' k.succ) B := ⟨_, rfl⟩
    have e1 : suppMap S y B = gateS (S 0) (y 0) T := by rw [hT, suppMap_succ]
    have e2 : suppMap S y' B = gateS (S 0) (y' 0) T' := by rw [hT', suppMap_succ]
    have htail : ∀ u : Fin N, (∀ k : Fin L, y k.succ ≠ y' k.succ → ¬ Ends u (S k.succ)) → (u ∈ T ↔ u ∈ T') := by
      intro u hu
      rw [hT, hT']
      exact ih (fun k => S k.succ) (fun k => y k.succ) (fun k => y' k.succ) B u (fun k hk => alone_succ (h1 k.succ hk)) hu
    rw [e1, e2]
    by_cases hz : Ends z (S 0)
    · have hy : y 0 = y' 0 := by
        by_contra h3
        exact h2 0 h3 hz
      have hbits : bits (S 0) T = bits (S 0) T' := by
        have h3 : (S 0).1.1 ∈ T ↔ (S 0).1.1 ∈ T' := htail _ fun k hk h4 => by
          have h5 := h1 k.succ hk 0 (Fin.succ_ne_zero k).symm
          exact h4.elim (fun h6 => h5.1 (Or.inl h6.symm)) fun h6 => h5.2 (Or.inl h6.symm)
        have h4 : (S 0).1.2 ∈ T ↔ (S 0).1.2 ∈ T' := htail _ fun k hk h4 => by
          have h5 := h1 k.succ hk 0 (Fin.succ_ne_zero k).symm
          exact h4.elim (fun h6 => h5.1 (Or.inr h6.symm)) fun h6 => h5.2 (Or.inr h6.symm)
        exact Prod.ext (decide_eq_decide.2 h3) (decide_eq_decide.2 h4)
      rcases hz with h3 | h3
      · rw [← h3, mem_gateS_fst, mem_gateS_fst, hy, hbits]
      · rw [← h3, mem_gateS_snd, mem_gateS_snd, hy, hbits]
    · rw [mem_gateS_of_not_ends _ _ hz, mem_gateS_of_not_ends _ _ hz]
      exact htail z fun k hk => h2 k.succ hk

/-- The final state of the two sites of a gate that shares no site with another gate, if one of them is in `B`. -/
private theorem mem_suppMap_alone {L : ℕ} : ∀ (S : Fin L → Edge N) (y : Fin L → Mark) (B : Finset (Fin N)) (k : Fin L),
    Alone S k → (S k).1.1 ∈ B ∨ (S k).1.2 ∈ B →
      ((S k).1.1 ∈ suppMap S y B ↔ y k ≠ 2) ∧ ((S k).1.2 ∈ suppMap S y B ↔ y k ≠ 1) := by
  induction L with
  | zero => exact fun _ _ _ k => k.elim0
  | succ L ih =>
    intro S y B k hk hB
    obtain ⟨T, hT⟩ : ∃ T, T = suppMap (fun k => S k.succ) (fun k => y k.succ) B := ⟨_, rfl⟩
    have e1 : suppMap S y B = gateS (S 0) (y 0) T := by rw [hT, suppMap_succ]
    rw [e1]
    induction k using Fin.cases with
    | zero =>
      have h1 : (S 0).1.1 ∈ T ↔ (S 0).1.1 ∈ B := by
        rw [hT]
        exact mem_suppMap_untouched _ _ B _ fun j => (hk j.succ (Fin.succ_ne_zero j)).1
      have h2 : (S 0).1.2 ∈ T ↔ (S 0).1.2 ∈ B := by
        rw [hT]
        exact mem_suppMap_untouched _ _ B _ fun j => (hk j.succ (Fin.succ_ne_zero j)).2
      have h3 : ((bits (S 0) T).1 || (bits (S 0) T).2) = true := by
        rw [Bool.or_eq_true]
        exact hB.imp (fun h4 => decide_eq_true (h1.2 h4)) fun h4 => decide_eq_true (h2.2 h4)
      exact ⟨(mem_gateS_fst _ _ _).trans (suppOut_fst _ _ h3), (mem_gateS_snd _ _ _).trans (suppOut_snd _ _ h3)⟩
    | succ k =>
      have h1 := hk 0 (Fin.succ_ne_zero k).symm
      have h2 := ih (fun k => S k.succ) (fun k => y k.succ) B k (alone_succ hk) hB
      rw [← hT] at h2
      exact ⟨(mem_gateS_of_not_ends _ _ h1.1).trans h2.1, (mem_gateS_of_not_ends _ _ h1.2).trans h2.2⟩

/-- Replace the outcome `2` of a gate that shares no site with another gate by `0`: the first site of the gate is added to the
final set. -/
private theorem suppMap_update {L : ℕ} {S : Fin L → Edge N} {y : Fin L → Mark} {A : Finset (Fin N)} {k : Fin L}
    (hk : Alone S k) (hA : (S k).1.1 ∈ A ∨ (S k).1.2 ∈ A) (hy : y k = 2) :
    (S k).1.1 ∉ suppMap S y A ∧ suppMap S (Function.update y k 0) A = insert (S k).1.1 (suppMap S y A) := by
  have h1 := mem_suppMap_alone S y A k hk hA
  have h2 := mem_suppMap_alone S (Function.update y k 0) A k hk hA
  rw [hy] at h1
  rw [Function.update_self] at h2
  have h3 : ∀ j, Function.update y k 0 j ≠ y j → j = k := by
    intro j hj
    by_contra h4
    exact hj (Function.update_of_ne h4 _ _)
  refine ⟨fun h4 => h1.1.1 h4 rfl, ?_⟩
  ext z
  rw [mem_insert]
  by_cases hz1 : z = (S k).1.1
  · rw [hz1]
    exact ⟨fun _ => Or.inl rfl, fun _ => h2.1.2 (by decide)⟩
  · by_cases hz2 : z = (S k).1.2
    · rw [hz2]
      exact ⟨fun _ => Or.inr (h1.2.2 (by decide)), fun _ => h2.2.2 (by decide)⟩
    · have h4 : z ∈ suppMap S (Function.update y k 0) A ↔ z ∈ suppMap S y A := by
        refine mem_suppMap_congr S _ y A z (fun j hj => ?_) fun j hj => ?_
        · rw [h3 j hj]
          exact hk
        · rw [h3 j hj]
          exact fun h5 => h5.elim (fun h6 => hz1 h6.symm) fun h6 => hz2 h6.symm
      exact ⟨fun h5 => Or.inr (h4.1 h5), fun h5 => h4.2 (h5.resolve_left hz1)⟩

/-! ## Counting in the blocks -/

variable {M : ℕ}

/-- The numbers of the sites of `B` in the blocks. -/
private def cnt (b : Fin N → Fin M) (B : Finset (Fin N)) : Fin M → ℕ := fun i => (B ∩ cell b i).card

/-- One more site in the block `i`. -/
private def bump (i : Fin M) : Fin M → ℕ := fun j => if j = i then 1 else 0

private theorem cnt_insert (b : Fin N → Fin M) {B : Finset (Fin N)} {x : Fin N} {i : Fin M} (hx : x ∉ B)
    (hi : x ∈ cell b i) : cnt b (insert x B) = cnt b B + bump i := by
  funext j
  change (insert x B ∩ cell b j).card = (B ∩ cell b j).card + if j = i then 1 else 0
  by_cases h : j = i
  · rw [ite_eq_left h, h, insert_inter_of_mem hi, card_insert_of_notMem fun h2 => hx (mem_inter.1 h2).1]
  · have h2 : x ∉ cell b j := fun h2 => h ((mem_filter.1 h2).2.symm.trans (mem_filter.1 hi).2)
    rw [ite_eq_right h, insert_inter_of_notMem h2, add_zero]

private theorem cnt_of_subset (b : Fin N → Fin M) {B B' : Finset (Fin N)} (h : B ⊆ B') :
    cnt b B' = cnt b B + cnt b (B' \ B) := by
  funext i
  change (B' ∩ cell b i).card = (B ∩ cell b i).card + ((B' \ B) ∩ cell b i).card
  have h1 := card_sdiff_add_card_inter (B' ∩ cell b i) B
  have h2 : (B' ∩ cell b i) \ B = (B' \ B) ∩ cell b i := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have h3 : B' ∩ cell b i ∩ B = B ∩ cell b i := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h4 => ⟨h4.2, h4.1.2⟩, fun h4 => ⟨⟨h h4.1, h4.2⟩, h4.1⟩⟩
  rw [h2, h3] at h1
  omega

/-- From steps of size one to any number of steps. -/
private theorem abs_sub_le_of_steps {Φ : (Fin M → ℕ) → ℝ} {κ : Fin M → ℝ} (h : ∀ s i, |Φ (s + bump i) - Φ s| ≤ κ i)
    (l : ℕ) : ∀ d : Fin M → ℕ, ∑ i, d i = l → |Φ d - Φ 0| ≤ ∑ i, (d i : ℝ) * κ i := by
  induction l with
  | zero =>
    intro d hd
    have h2 : d = 0 := funext fun i => (sum_eq_zero_iff.1 hd) i (mem_univ i)
    rw [h2, sub_self, abs_zero]
    refine le_of_eq (sum_eq_zero fun i _ => ?_).symm
    rw [Pi.zero_apply, Nat.cast_zero, zero_mul]
  | succ l ih =>
    intro d hd
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := d)
      (by rw [hd]; exact Nat.succ_ne_zero l)
    obtain ⟨d', hd'⟩ : ∃ d' : Fin M → ℕ, d = d' + bump i := by
      refine ⟨fun j => d j - bump i j, funext fun j => ?_⟩
      change d j = d j - bump i j + bump i j
      by_cases hj : j = i
      · have h2 : bump i j = 1 := ite_eq_left hj
        rw [h2]
        rw [← hj] at hi
        omega
      · have h2 : bump i j = 0 := ite_eq_right hj
        rw [h2]
        omega
    have hb : ∑ j, bump i j = 1 := by
      unfold bump
      rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
    have h2 : ∑ j, d' j = l := by
      have h3 : ∑ j, d j = ∑ j, d' j + ∑ j, bump i j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => congrFun hd' j
      omega
    have h3 := ih d' h2
    have h4 := h d' i
    rw [← hd'] at h4
    have h5 : ∑ j, (d j : ℝ) * κ j = ∑ j, (d' j : ℝ) * κ j + κ i := by
      have h6 : ∀ j, (d j : ℝ) * κ j = (d' j : ℝ) * κ j + if j = i then κ j else 0 := by
        intro j
        have h7 : d j = d' j + bump i j := congrFun hd' j
        rw [h7, Nat.cast_add, add_mul]
        by_cases hj : j = i
        · have h8 : bump i j = 1 := ite_eq_left hj
          rw [h8, ite_eq_left hj, Nat.cast_one, one_mul]
        · have h8 : bump i j = 0 := ite_eq_right hj
          rw [h8, ite_eq_right hj, Nat.cast_zero, zero_mul]
      rw [sum_congr rfl fun j _ => h6 j, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
    rw [h5]
    exact (abs_sub_le (Φ d) (Φ d') (Φ 0)).trans (by linarith only [h3, h4])

/-- A function of the numbers of sites in the blocks. -/
private theorem exists_count_fun (b : Fin N → Fin M) {g : Finset (Fin N) → ℝ} (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1)
    (hgc : ∀ A A' : Finset (Fin N), (∀ i, (A ∩ cell b i).card = (A' ∩ cell b i).card) → g A = g A') :
    ∃ G : (Fin M → ℕ) → ℝ, (∀ B, G (cnt b B) = g B) ∧ ∀ c, 0 ≤ G c ∧ G c ≤ 1 := by
  have h1 : ∀ c : Fin M → ℕ, ∃ a : ℝ, (∀ B, cnt b B = c → a = g B) ∧ 0 ≤ a ∧ a ≤ 1 := by
    intro c
    by_cases h : ∃ B, cnt b B = c
    · obtain ⟨B, hB⟩ := h
      exact ⟨g B, fun B' hB' => hgc B B' fun i => congrFun (hB.trans hB'.symm) i, hg B⟩
    · exact ⟨0, fun B hB => (h ⟨B, hB⟩).elim, le_rfl, zero_le_one⟩
  choose G hG using h1
  exact ⟨G, fun B => (hG _).1 B rfl, fun c => (hG c).2⟩

/-! ## The comparison of two supports -/

private theorem smooth_marks (hq : 2 ≤ q) (b : Fin N → Fin M) {g : Finset (Fin N) → ℝ} (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1)
    (hgc : ∀ A A' : Finset (Fin N), (∀ i, (A ∩ cell b i).card = (A' ∩ cell b i).card) → g A = g A')
    {L : ℕ} (S : Fin L → Edge N) {A A' : Finset (Fin N)} (hAA' : A ⊆ A') (I : Fin M → Finset (Fin L))
    (hI : ∀ i, ∀ k ∈ I i, Alone S k ∧ (S k).1.1 ∈ cell b i ∧ ((S k).1.1 ∈ A ∨ (S k).1.2 ∈ A)) :
    |markEx q L (fun y => g (suppMap S y A)) - markEx q L fun y => g (suppMap S y A')| ≤
      markEx q L fun y => min 1 (∑ i, 2 / (coefA q * coefB q) *
        (((suppMap S y A' \ suppMap S y A) ∩ cell b i).card : ℝ) / √(((I i).card : ℝ) + 1)) := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  obtain ⟨G, hG, hG01⟩ := exists_count_fun b hg hgc
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin L), ∀ k, k ∈ J ↔ ∃ i, k ∈ I i :=
    ⟨univ.biUnion I, fun k => by simp only [mem_biUnion, mem_univ, true_and]⟩
  have hJA : ∀ k ∈ J, Alone S k ∧ ((S k).1.1 ∈ A ∨ (S k).1.2 ∈ A) := by
    intro k hk
    obtain ⟨i, hi⟩ := (hJ k).1 hk
    exact ⟨(hI i k hi).1, (hI i k hi).2.2⟩
  rw [markEx_mix q L J fun y => g (suppMap S y A), markEx_mix q L J fun y => g (suppMap S y A'), ← markEx_sub]
  refine abs_markEx_le hq1 fun y => ?_
  -- the outcomes outside `J` are fixed
  obtain ⟨D, hD⟩ : ∃ D, D = suppMap S y A' \ suppMap S y A := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin M → ℕ) → ℝ, ∀ s, Φ s = markEx q L fun x => G (cnt b (suppMap S (mix J y x) A) + s) :=
    ⟨_, fun _ => rfl⟩
  have hdiff : ∀ x : Fin L → Mark, suppMap S (mix J y x) A' \ suppMap S (mix J y x) A = D := by
    intro x
    rw [hD]
    ext z
    rw [mem_sdiff, mem_sdiff]
    by_cases hz : ∃ k ∈ J, Ends z (S k)
    · obtain ⟨k, hk, hz⟩ := hz
      obtain ⟨h1, h2⟩ := hJA k hk
      have h3 : ∀ y' : Fin L → Mark, z ∈ suppMap S y' A' → z ∈ suppMap S y' A := by
        intro y' h4
        have h5 := mem_suppMap_alone S y' A k h1 h2
        have h6 := mem_suppMap_alone S y' A' k h1 (h2.imp (fun h7 => hAA' h7) fun h7 => hAA' h7)
        rcases hz with h7 | h7
        · rw [← h7] at h4 ⊢
          exact h5.1.2 (h6.1.1 h4)
        · rw [← h7] at h4 ⊢
          exact h5.2.2 (h6.2.1 h4)
      exact ⟨fun h4 => absurd (h3 _ h4.1) h4.2, fun h4 => absurd (h3 _ h4.1) h4.2⟩
    · have h1 : ∀ k, mix J y x k ≠ y k → k ∈ J := by
        intro k hk
        by_contra h2
        exact hk (mix_of_notMem y x h2)
      have h2 : ∀ B : Finset (Fin N), z ∈ suppMap S (mix J y x) B ↔ z ∈ suppMap S y B := fun B =>
        mem_suppMap_congr S (mix J y x) y B z (fun k hk => (hJA k (h1 k hk)).1) fun k hk h3 => hz ⟨k, h1 k hk, h3⟩
      rw [h2 A', h2 A]
  have hA0 : markEx q L (fun x => g (suppMap S (mix J y x) A)) = Φ 0 := by
    rw [hΦ]
    refine congrArg (markEx q L) (funext fun x => ?_)
    rw [add_zero, hG]
  have hA1 : markEx q L (fun x => g (suppMap S (mix J y x) A')) = Φ (cnt b D) := by
    rw [hΦ]
    refine congrArg (markEx q L) (funext fun x => ?_)
    rw [← hdiff x, ← cnt_of_subset b (suppMap_mono S (mix J y x) hAA'), hG]
  -- one more site in the block `i`
  have hstep : ∀ s i, |Φ (s + bump i) - Φ s| ≤ 2 / (coefA q * coefB q) / √(((I i).card : ℝ) + 1) := by
    intro s i
    rw [hΦ, hΦ]
    refine noise_shift hq (I i) (fun x => hG01 _) (fun x => hG01 _) fun k hk x hx => ?_
    have hkJ : k ∈ J := (hJ k).2 ⟨i, hk⟩
    obtain ⟨h1, h2, h3⟩ := hI i k hk
    have h4 : mix J y (Function.update x k 0) = Function.update (mix J y x) k 0 := by
      funext j
      by_cases hj : j = k
      · rw [hj, mix_of_mem _ _ hkJ, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj]
        by_cases hjJ : j ∈ J
        · rw [mix_of_mem _ _ hjJ, mix_of_mem _ _ hjJ, Function.update_of_ne hj]
        · rw [mix_of_notMem _ _ hjJ, mix_of_notMem _ _ hjJ]
    have h5 : mix J y x k = 2 := (mix_of_mem y x hkJ).trans hx
    obtain ⟨h6, h7⟩ := suppMap_update h1 h3 h5
    rw [h4, h7, cnt_insert b h6 h2, add_right_comm, add_assoc]
  have hgoal : |Φ 0 - Φ (cnt b D)| ≤ min 1 (∑ i, 2 / (coefA q * coefB q) * ((D ∩ cell b i).card : ℝ) /
      √(((I i).card : ℝ) + 1)) := by
    rw [abs_sub_comm]
    refine le_min ?_ ?_
    · have h1 : ∀ s, 0 ≤ Φ s ∧ Φ s ≤ 1 := by
        intro s
        rw [hΦ]
        exact markEx_mem hq1 fun x => hG01 _
      have h2 := h1 0
      have h3 := h1 (cnt b D)
      exact abs_le.2 ⟨by linarith only [h2.2, h3.1], by linarith only [h2.1, h3.2]⟩
    · refine (abs_sub_le_of_steps hstep _ (cnt b D) rfl).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      change ((D ∩ cell b i).card : ℝ) * _ = _
      ring
  rw [hA0, hA1, ← hD]
  exact hgoal

/-- **Few differences are invisible.** -/
theorem smoothList : SmoothList := by
  intro q hq
  refine ⟨2 / (coefA q * coefB q), div_pos two_pos (mul_pos (coefA_pos hq) (coefB_pos q)),
    fun N M b g hg hgc S A A' hAA' => ?_⟩
  refine smooth_marks hq b hg hgc S.get hAA' (fun i => noiseSet S A (cell b i)) fun i k hk => ?_
  obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hk).2
  exact ⟨h1, h2, h3⟩

end StrongDesign.HubGraph

end
