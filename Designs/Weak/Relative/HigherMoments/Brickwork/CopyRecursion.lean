import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-dimensional brickwork: recursion in the number of copies, `m` copies at a time

`F j P` stands for a normalised squared norm for `d` copies, after `j` steps of a circuit and averages over the blocks
of a partition described by the state `P`. Two bounds are available. One step turns the bound `exp (b + Z)` into
`exp (b + θ Z)`, where `Z P ≥ 0` is a weighted number of cuts of `P` and `θ < 1`. Removing `m` copies costs a factor
`exp (A Z P)`. This file combines them. It uses only real numbers.

## Main results

* `CutFamily`: the hypotheses, for families of functions indexed by the number `d` of copies;
* `CutFamily.le_decay`: for `d < (r + 1) m` copies, `S r + i` steps give the bound `exp (g₀ (1 - δ)^i W + Z P)`, where
  `4 A δ = 1 - θ` and `S` steps decrease `(1 - δ)^i` by a factor `4`;
* **`CutFamily.le_exp_add`**: `S r + N` steps give the bound `exp (W + Z P)`, if `log g₀ ≤ δ N`.

If `A` is of order `m` and `d ≤ m²`, then `S` is of order `m` and `r ≤ m`, so the number of steps is of order
`m² + m log g₀`.

## Proof idea

Let `x = g₀ (1 - δ)^i W`. If `(1 - θ) Z P ≥ δ x`, one step replaces `x` by `(1 - δ) x`. Otherwise `A Z P ≤ x / 4`, so
removing `m` copies costs at most `exp (x / 4)`, and the bound for the remaining copies, with the same number of steps,
has an exponent that is smaller by the factor `4`, because one unit of `r` is worth `S` steps. If fewer than `m` copies
are left, all of them are removed.
-/

noncomputable section

namespace StrongKDesign

variable {σ : Type*}

/-- Families of functions `F j P` of the number `j` of steps and a state `P`, for `d` copies. `Good j` is the set of
states that are considered after `j` steps. `Z` is the weight of the cuts, `W` the unit in which the start bound `g₀ W`
is measured. -/
structure CutFamily (m : ℕ) (θ A W g₀ : ℝ) (Z : σ → ℝ) (Good : ℕ → σ → Prop) (Fam : ℕ → (ℕ → σ → ℝ) → Prop) :
    Prop where
  nonneg : ∀ P, 0 ≤ Z P
  start : ∀ d F, Fam d F → ∀ P, Good 0 P → F 0 P ≤ Real.exp (g₀ * W + Z P)
  gain : ∀ d F, Fam d F → ∀ (j : ℕ) (b : ℝ), (∀ P, Good j P → F j P ≤ Real.exp (b + Z P)) →
    ∀ P, Good (j + 1) P → F (j + 1) P ≤ Real.exp (b + θ * Z P)
  lower : ∀ d F, Fam (d + m) F → ∃ F', Fam d F' ∧ ∀ j P, Good j P → F j P ≤ Real.exp (A * Z P) * F' j P
  lower_all : ∀ d < m, ∀ F, Fam d F → ∀ j P, Good j P → F j P ≤ Real.exp (A * Z P)

variable {m : ℕ} {θ A W g₀ δ : ℝ} {Z : σ → ℝ} {Good : ℕ → σ → Prop} {Fam : ℕ → (ℕ → σ → ℝ) → Prop}

/-- The start bound holds after any number of steps. -/
theorem CutFamily.le_start (h : CutFamily m θ A W g₀ Z Good Fam) (hθ : θ ≤ 1) {d : ℕ} {F : ℕ → σ → ℝ} (hF : Fam d F)
    (j : ℕ) : ∀ P, Good j P → F j P ≤ Real.exp (g₀ * W + Z P) := by
  induction j with
  | zero => exact h.start d F hF
  | succ j ih =>
    intro P hP
    refine (h.gain d F hF j (g₀ * W) ih P hP).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_of_le_one_left (h.nonneg P) hθ
    linarith only [h1]

/-- **One step.** The exponent `x` decreases by the factor `1 - δ`, if this is known in the case `A Z P ≤ x / 4`. -/
theorem CutFamily.step (h : CutFamily m θ A W g₀ Z Good Fam) (hδ : 0 < δ) (hAδ : 4 * A * δ = 1 - θ) {d : ℕ}
    {F : ℕ → σ → ℝ} (hF : Fam d F) {j : ℕ} {x : ℝ} (hprev : ∀ P, Good j P → F j P ≤ Real.exp (x + Z P)) {P : σ}
    (hP : Good (j + 1) P) (hlow : A * Z P ≤ x / 4 → F (j + 1) P ≤ Real.exp ((1 - δ) * x + Z P)) :
    F (j + 1) P ≤ Real.exp ((1 - δ) * x + Z P) := by
  rcases le_or_gt (δ * x) ((1 - θ) * Z P) with h1 | h1
  · refine (h.gain d F hF j x hprev P hP).trans (Real.exp_le_exp.2 ?_)
    linarith only [h1]
  · refine hlow ?_
    rw [← hAδ, show 4 * A * δ * Z P = δ * (4 * (A * Z P)) by ring] at h1
    have h2 := lt_of_mul_lt_mul_left h1 hδ.le
    linarith only [h2]

/-- **The bound for `d < (r + 1) m` copies after `S r + i` steps.** -/
theorem CutFamily.le_decay (h : CutFamily m θ A W g₀ Z Good Fam) (hW : 0 ≤ W) (hg : 0 ≤ g₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (hA : 0 ≤ A) (hAδ : 4 * A * δ = 1 - θ) {S : ℕ} (hS : (1 - δ) ^ S ≤ 1 / 4) (r : ℕ) :
    ∀ (d : ℕ) (F : ℕ → σ → ℝ), Fam d F → d < (r + 1) * m → ∀ (i : ℕ) (P : σ), Good (S * r + i) P →
      F (S * r + i) P ≤ Real.exp (g₀ * (1 - δ) ^ i * W + Z P) := by
  have hρ : 0 ≤ 1 - δ := by linarith only [hδ1]
  have hθ : θ ≤ 1 := by
    have h1 := mul_nonneg (mul_nonneg zero_le_four hA) hδ.le
    linarith only [h1, hAδ]
  have hx : ∀ i : ℕ, 0 ≤ g₀ * (1 - δ) ^ i * W := fun i => mul_nonneg (mul_nonneg hg (pow_nonneg hρ i)) hW
  have hsucc : ∀ i : ℕ, g₀ * (1 - δ) ^ (i + 1) * W = (1 - δ) * (g₀ * (1 - δ) ^ i * W) := fun i => by ring
  -- the exponent `x / 4` is small enough
  have hquarter : ∀ x : ℝ, 0 ≤ x → 1 / 4 * x + 1 / 4 * ((1 - δ) * x) ≤ (1 - δ) * x := fun x hx0 => by
    have h1 := mul_le_mul_of_nonneg_right hδ1 hx0
    linarith only [h1, hx0]
  -- fewer than `m` copies
  have hfew : ∀ d < m, ∀ F, Fam d F → ∀ (j : ℕ) (x : ℝ) (P : σ), 0 ≤ x → Good j P → A * Z P ≤ x / 4 →
      F j P ≤ Real.exp ((1 - δ) * x + Z P) := by
    intro d hd F hF j x P hx0 hP hAZ
    refine (h.lower_all d hd F hF j P hP).trans (Real.exp_le_exp.2 ?_)
    have h1 := hquarter x hx0
    have h2 := mul_nonneg hρ hx0
    linarith only [h1, h2, hAZ, h.nonneg P]
  induction r with
  | zero =>
    intro d F hF hd i
    induction i with
    | zero =>
      intro P hP
      rw [pow_zero, mul_one]
      exact h.le_start hθ hF _ P hP
    | succ i ih =>
      intro P hP
      rw [hsucc]
      exact h.step hδ hAδ hF ih hP (hfew d (by omega) F hF _ _ P (hx i) hP)
  | succ r ihr =>
    intro d F hF hd i
    induction i with
    | zero =>
      intro P hP
      rw [pow_zero, mul_one]
      exact h.le_start hθ hF _ P hP
    | succ i ih =>
      intro P hP
      rw [hsucc]
      refine h.step hδ hAδ hF ih hP fun hAZ => ?_
      rcases lt_or_ge d m with hdm | hdm
      · exact hfew d hdm F hF _ _ P (hx i) hP hAZ
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + m := ⟨d - m, by omega⟩
        obtain ⟨F', hF', hle⟩ := h.lower d' F hF
        have hd' : d' < (r + 1) * m := by
          have h1 : (r + 1 + 1) * m = (r + 1) * m + m := by ring
          omega
        have hidx : S * (r + 1) + (i + 1) = S * r + (S + (i + 1)) := by ring
        have h1 := ihr d' F' hF' hd' (S + (i + 1)) P (by rw [← hidx]; exact hP)
        rw [← hidx] at h1
        refine (hle _ P hP).trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_)
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 : g₀ * (1 - δ) ^ (S + (i + 1)) * W ≤ 1 / 4 * ((1 - δ) * (g₀ * (1 - δ) ^ i * W)) := by
          have h3 := mul_le_mul_of_nonneg_right hS (mul_nonneg hρ (hx i))
          have h4 : g₀ * (1 - δ) ^ (S + (i + 1)) * W = (1 - δ) ^ S * ((1 - δ) * (g₀ * (1 - δ) ^ i * W)) := by ring
          rw [h4]
          exact h3
        have h5 := hquarter _ (hx i)
        linarith only [h2, h5, hAZ]

/-- `(1 - δ)^N ≤ 1/x` if `log x ≤ δ N`. -/
theorem one_sub_pow_le_one_div {δ x : ℝ} (hδ : δ ≤ 1) (hx : 0 < x) {N : ℕ} (hN : Real.log x ≤ δ * N) :
    (1 - δ) ^ N ≤ 1 / x := by
  have h1 : (1 - δ) ^ N ≤ Real.exp (-δ) ^ N :=
    pow_le_pow_left₀ (sub_nonneg.2 hδ) (Real.one_sub_le_exp_neg δ) N
  have h2 : Real.exp (-δ) ^ N = Real.exp (-(δ * N)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : Real.exp (-(δ * N)) ≤ Real.exp (-Real.log x) := Real.exp_le_exp.2 (neg_le_neg hN)
  rw [Real.exp_neg (Real.log x), Real.exp_log hx, ← one_div] at h3
  exact h1.trans (h2.le.trans h3)

/-- **The bound `exp (W + Z P)`** for `d < (r + 1) m` copies after `S r + N` steps, if `log 4 ≤ δ S` and
`log g₀ ≤ δ N`. -/
theorem CutFamily.le_exp_add (h : CutFamily m θ A W g₀ Z Good Fam) (hW : 0 ≤ W) (hg : 0 < g₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (hA : 0 ≤ A) (hAδ : 4 * A * δ = 1 - θ) {S N r d : ℕ} (hS : Real.log 4 ≤ δ * S)
    (hN : Real.log g₀ ≤ δ * N) {F : ℕ → σ → ℝ} (hF : Fam d F) (hd : d < (r + 1) * m) {P : σ}
    (hP : Good (S * r + N) P) : F (S * r + N) P ≤ Real.exp (W + Z P) := by
  have hδ' : δ ≤ 1 := hδ1.trans (by norm_num)
  refine (h.le_decay hW hg.le hδ hδ1 hA hAδ (one_sub_pow_le_one_div hδ' four_pos hS) r d F hF hd N P hP).trans
    (Real.exp_le_exp.2 ?_)
  have h1 := mul_le_mul_of_nonneg_left (one_sub_pow_le_one_div hδ' hg hN) hg.le
  rw [mul_one_div_cancel hg.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hW
  linarith only [h2]

end StrongKDesign

end
