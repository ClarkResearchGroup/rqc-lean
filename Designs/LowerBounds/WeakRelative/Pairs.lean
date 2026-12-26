import Designs.LowerBounds.WeakRelative.Tools
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Results.LowerBounds.WeakRelativeError

/-!
# Weak relative error: random pairs need `(q² + 1)/(2 (q² − 1)) n log (n/ε)` gates

The statements are in `Results/LowerBounds/WeakRelativeError.lean`; circuits in general are in `Proof.lean`.

## Proof

Let `T` gates act on uniformly random pairs of sites. For a set `A` of sites let `H_T(A)` be the expected action
`E schedAct q S 1 A` of the circuit. By symmetry one number `x_T ∈ [1/q, 1]` is enough: `H_T(A) ≥ x_T^|A|`. It starts at
`x_0 = 1`, and `x_{T+1} = x_T − (2/n) (x_T − β (1 + x_T²))` with `β = q/(q² + 1)`. The step from `T` to `T + 1` uses
`(1 − y)^m ≤ 1 − m y + m (m − 1) y²/2`. The recursion gives `q x_T − 1 ≥ (q − 1) (1 − G/n)^T` with
`G = 2 (q² − 1)/(q² + 1)`. The sum of the `H_T(A)` over all `A` is `2^n` times the entry `(+, +)` of the mean sign
kernel, and the steps of `Tools.lean` turn it into a lower bound for the relative error. They are used twice: first to
show that `x_T ≤ 2q/(q² + 1)`, then for the bound itself.

## Main results

* `pow_pairVal_le`: `x_T^|A| ≤ H_T(A)`.
* `relativeDesignPairsLower`, `relativeDesignPairsLowerCount`.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakRelativeLower

open BlockEquilibration

variable {n : ℕ}

/-! ## One gate on a power -/

theorem crosses_iff_isConflict (A : Finset (Fin n)) (e : Edge n) : Crosses A (e.1.1, e.1.2) ↔ IsConflict A e := by
  change ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A) ↔ (e.1.1 ∈ A ∧ e.1.2 ∉ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∈ A)
  by_cases ha : e.1.1 ∈ A <;> by_cases hb : e.1.2 ∈ A <;> simp [ha, hb]

theorem cutW_eq_sum_crosses (w : Edge n → ℝ) (A : Finset (Fin n)) :
    cutW w A = ∑ e, if Crosses A (e.1.1, e.1.2) then w e else 0 := by
  unfold cutW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : Crosses A (e.1.1, e.1.2)
  · rw [ite_eq_left h, ite_eq_left ((crosses_iff_isConflict A e).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((crosses_iff_isConflict A e).2 h')]

/-- One gate acting on `B ↦ x^|B|`. -/
theorem mul_gateAct_pow (q x : ℝ) (e : Edge n) (A : Finset (Fin n)) :
    x * gateAct q e (fun B => x ^ B.card) A =
      x ^ A.card * (x - if Crosses A (e.1.1, e.1.2) then x - eta q / 2 * (1 + x ^ 2) else 0) := by
  have h1 : (fun B : Finset (Fin n) => x ^ B.card) = fun B => ∏ _i ∈ B, x :=
    funext fun B => (Finset.prod_const x).symm
  have h2 : x ^ A.card = ∏ _i ∈ A, x := (Finset.prod_const x).symm
  have h3 : ∏ _i ∈ A, x = (if e.1.1 ∈ A then x else 1) * (if e.1.2 ∈ A then x else 1) *
      ∏ _i ∈ (A.erase e.1.1).erase e.1.2, x := prod_split_two A (fun _ => x) e.2
  have h4 : gateAct q e (fun B => ∏ _i ∈ B, x) A = (if Crosses A (e.1.1, e.1.2) then eta q else 1) *
      (((if e.1.2 ∈ A then x * x else 1) + if e.1.1 ∈ A then x * x else 1) / 2) *
        ∏ _i ∈ (A.erase e.1.1).erase e.1.2, x := gateAct_prod q (fun _ => x) e A
  rw [h1, h2, h3, h4]
  by_cases ha : e.1.1 ∈ A <;> by_cases hb : e.1.2 ∈ A
  · have hc : ¬ Crosses A (e.1.1, e.1.2) := fun h => h (iff_of_true ha hb)
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left ha, ite_eq_left ha, ite_eq_left hb, ite_eq_left hb]
    ring
  · have hc : Crosses A (e.1.1, e.1.2) := fun h => hb (h.1 ha)
    rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left ha, ite_eq_left ha, ite_eq_right hb, ite_eq_right hb]
    ring
  · have hc : Crosses A (e.1.1, e.1.2) := fun h => ha (h.2 hb)
    rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right ha, ite_eq_right ha, ite_eq_left hb, ite_eq_left hb]
    ring
  · have hc : ¬ Crosses A (e.1.1, e.1.2) := fun h => h (iff_of_false ha hb)
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right ha, ite_eq_right ha, ite_eq_right hb, ite_eq_right hb]
    ring

/-! ## The mean over one random pair -/

theorem mul_sub_one_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, Nat.cast_zero, zero_mul]
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by linarith only [h1]) (by linarith only [h1])

/-- The second-order bound for a power. -/
theorem one_sub_pow_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (m : ℕ) :
    (1 - y) ^ m ≤ 1 - m * y + m * ((m : ℝ) - 1) / 2 * y ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 h1)
    have h2 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * y ^ 3 :=
      mul_nonneg (div_nonneg (mul_sub_one_nonneg m) zero_le_two) (pow_nonneg h0 3)
    have h3 : 1 - ((m + 1 : ℕ) : ℝ) * y + ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 * y ^ 2 =
        (1 - m * y + m * ((m : ℝ) - 1) / 2 * y ^ 2) * (1 - y) + (m : ℝ) * ((m : ℝ) - 1) / 2 * y ^ 3 := by
      push_cast
      ring
    rw [h3, pow_succ]
    exact h.trans (le_add_of_nonneg_right h2)

/-- The number `x` after one gate on a uniformly random pair. -/
def pairStep (q : ℝ) (n : ℕ) (x : ℝ) : ℝ := x - 2 / n * (x - eta q / 2 * (1 + x ^ 2))

/-- `β (1 + x²) ≤ x` for `1/q ≤ x ≤ 1`. -/
theorem half_eta_le {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ q * x) (hx1 : x ≤ 1) : eta q / 2 * (1 + x ^ 2) ≤ x := by
  have hD : 0 < q ^ 2 + 1 := by positivity
  rw [half_eta_mul, div_le_iff₀ hD]
  have h : 0 ≤ (q * x - 1) * (q - x) := mul_nonneg (by linarith only [hx]) (by linarith only [hq, hx1])
  linarith only [h]

/-- The arithmetic of the step: `m = |A|`, `N = n`, `y = 2 d/n`. -/
theorem one_sub_pow_le_cut {N d : ℝ} (hN : 2 ≤ N) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (m : ℕ) :
    (1 - 2 / N * d) ^ m ≤ 1 - d * (2 * (m : ℝ) * (N - m) / (N * (N - 1))) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 0 < N - 1 := by linarith only [hN]
  have hy0 : 0 ≤ 2 / N * d := mul_nonneg (div_nonneg zero_le_two hN0.le) hd0
  have hy1 : 2 / N * d ≤ 1 := (mul_le_of_le_one_right (div_nonneg zero_le_two hN0.le) hd1).trans
    ((div_le_one hN0).2 hN)
  refine (one_sub_pow_le hy0 hy1 m).trans ?_
  have e : (1 - d * (2 * (m : ℝ) * (N - m) / (N * (N - 1)))) -
      (1 - m * (2 / N * d) + m * ((m : ℝ) - 1) / 2 * (2 / N * d) ^ 2) =
        2 * ((m : ℝ) * ((m : ℝ) - 1)) * (d / N) * (1 / (N - 1) - d / N) := by
    have hb : (N - 1) * (N - 1)⁻¹ = 1 := mul_inv_cancel₀ hN1.ne'
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (-(2 * d * m * N⁻¹)) * hb
  have h1 : d / N ≤ 1 / (N - 1) :=
    (div_le_div_of_nonneg_right hd1 hN0.le).trans (one_div_le_one_div_of_le hN1 (sub_le_self N zero_le_one))
  have h2 : 0 ≤ 2 * ((m : ℝ) * ((m : ℝ) - 1)) * (d / N) * (1 / (N - 1) - d / N) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_sub_one_nonneg m)) (div_nonneg hd0 hN0.le)) (sub_nonneg.2 h1)
  rw [← sub_nonneg, e]
  exact h2

/-- **One gate on a uniformly random pair** acting on `B ↦ x^|B|`. -/
theorem pow_pairStep_le {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (h1 : ∑ e, StrongKDesign.unifW n e = 1) {x : ℝ}
    (hx : 1 ≤ q * x) (hx1 : x ≤ 1) (A : Finset (Fin n)) :
    pairStep q n x ^ A.card ≤ ∑ e, StrongKDesign.unifW n e * gateAct q e (fun B => x ^ B.card) A := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by
    rcases (nonneg_of_one_le_mul hq hx).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx
      exact absurd hx (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d * x = x - eta q / 2 * (1 + x ^ 2) := ⟨_, div_mul_cancel₀ _ hx0.ne'⟩
  have hd0 : 0 ≤ d := by
    refine le_of_mul_le_mul_right ?_ hx0
    rw [zero_mul, hd]
    exact sub_nonneg.2 (half_eta_le hq hx hx1)
  have hd1 : d ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hx0
    rw [one_mul, hd]
    have h2 : 0 ≤ eta q / 2 * (1 + x ^ 2) := mul_nonneg (half_pos (zero_lt_eta hq)).le (by positivity)
    linarith only [h2]
  have hstep : pairStep q n x = x * (1 - 2 / n * d) := by
    rw [pairStep, ← hd]
    ring
  have hsum : x * ∑ e, StrongKDesign.unifW n e * gateAct q e (fun B => x ^ B.card) A =
      x ^ A.card * (x - d * x * cutW (StrongKDesign.unifW n) A) := by
    calc x * ∑ e, StrongKDesign.unifW n e * gateAct q e (fun B => x ^ B.card) A
        = ∑ e : Edge n, (x ^ A.card * x * StrongKDesign.unifW n e -
            x ^ A.card * (d * x) * if Crosses A (e.1.1, e.1.2) then StrongKDesign.unifW n e else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          have h := mul_gateAct_pow q x e A
          rw [← hd] at h
          by_cases hc : Crosses A (e.1.1, e.1.2)
          · rw [ite_eq_left hc] at h
            rw [ite_eq_left hc]
            linear_combination StrongKDesign.unifW n e * h
          · rw [ite_eq_right hc] at h
            rw [ite_eq_right hc]
            linear_combination StrongKDesign.unifW n e * h
      _ = x ^ A.card * x * ∑ e, StrongKDesign.unifW n e - x ^ A.card * (d * x) *
            ∑ e : Edge n, if Crosses A (e.1.1, e.1.2) then StrongKDesign.unifW n e else 0 := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = _ := by
          rw [h1, ← cutW_eq_sum_crosses (StrongKDesign.unifW n) A]
          ring
  refine le_of_mul_le_mul_left ?_ hx0
  rw [hsum, hstep, mul_pow, TwoDesign.cutW_unifW hn]
  have h2 := mul_le_mul_of_nonneg_left (one_sub_pow_le_cut hn' hd0 hd1 A.card)
    (mul_nonneg (pow_nonneg hx0.le A.card) hx0.le)
  calc x * (x ^ A.card * (1 - 2 / n * d) ^ A.card) = x ^ A.card * x * (1 - 2 / n * d) ^ A.card := by ring
    _ ≤ x ^ A.card * x * (1 - d * (2 * (A.card : ℝ) * ((n : ℝ) - A.card) / ((n : ℝ) * ((n : ℝ) - 1)))) := h2
    _ = _ := by ring

/-! ## The recursion -/

/-- `x_T`: the number after `T` random pairs, from `x_0 = 1`. -/
def pairVal (q : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | T + 1 => pairStep q n (pairVal q n T)

/-- The recursion for `q x − 1`. -/
theorem mul_pairStep_sub (q : ℝ) (n : ℕ) (x : ℝ) :
    q * pairStep q n x - 1 = (1 - 2 * (q ^ 2 - 1) / ((q ^ 2 + 1) * n)) * (q * x - 1) +
      2 * (q * x - 1) ^ 2 / ((q ^ 2 + 1) * n) := by
  have hD : q ^ 2 + 1 ≠ 0 := by positivity
  have a : (q ^ 2 + 1) * (q ^ 2 + 1)⁻¹ = 1 := mul_inv_cancel₀ hD
  unfold pairStep eta
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination 2 * (n : ℝ)⁻¹ * q * x * a

theorem rate_nonneg {q : ℝ} (hn : 2 ≤ n) : 0 ≤ 1 - 2 * (q ^ 2 - 1) / ((q ^ 2 + 1) * n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < q ^ 2 + 1 := by positivity
  rw [sub_nonneg, div_le_one (mul_pos hD (by linarith only [hn']))]
  have h := mul_le_mul_of_nonneg_left hn' hD.le
  linarith only [h]

theorem pairVal_bounds {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (T : ℕ) :
    (q - 1) * (1 - 2 * (q ^ 2 - 1) / ((q ^ 2 + 1) * n)) ^ T ≤ q * pairVal q n T - 1 ∧ pairVal q n T ≤ 1 := by
  have hr : 0 ≤ 1 - 2 * (q ^ 2 - 1) / ((q ^ 2 + 1) * n) := rate_nonneg hn
  induction T with
  | zero =>
    change (q - 1) * (1 - 2 * (q ^ 2 - 1) / ((q ^ 2 + 1) * n)) ^ 0 ≤ q * 1 - 1 ∧ (1 : ℝ) ≤ 1
    rw [pow_zero, mul_one, mul_one]
    exact ⟨le_rfl, le_rfl⟩
  | succ T ih =>
    obtain ⟨h1, h2⟩ := ih
    have hx : 1 ≤ q * pairVal q n T := by
      have h3 := mul_nonneg (show 0 ≤ q - 1 by linarith only [hq]) (pow_nonneg hr T)
      linarith only [h1, h3]
    constructor
    · change _ ≤ q * pairStep q n (pairVal q n T) - 1
      have h7 : ∀ r : ℝ, (q - 1) * r ^ (T + 1) = r * ((q - 1) * r ^ T) := fun r => by ring
      rw [mul_pairStep_sub, h7]
      have h4 := mul_le_mul_of_nonneg_left h1 hr
      have h5 : 0 ≤ 2 * (q * pairVal q n T - 1) ^ 2 / ((q ^ 2 + 1) * n) := by positivity
      exact h4.trans (le_add_of_nonneg_right h5)
    · change pairStep q n (pairVal q n T) ≤ 1
      have h6 : 0 ≤ 2 / (n : ℝ) * (pairVal q n T - eta q / 2 * (1 + pairVal q n T ^ 2)) :=
        mul_nonneg (by positivity) (sub_nonneg.2 (half_eta_le hq hx h2))
      unfold pairStep
      linarith only [h2, h6]

theorem one_le_mul_pairVal {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (T : ℕ) : 1 ≤ q * pairVal q n T := by
  have h1 := (pairVal_bounds hq hn T).1
  have h2 := mul_nonneg (show 0 ≤ q - 1 by linarith only [hq]) (pow_nonneg (rate_nonneg (q := q) hn) T)
  linarith only [h1, h2]

/-- A gate commutes with the mean over a random schedule. -/
theorem mean_gateAct (X : RandomSchedule n) (q : ℝ) (e : Edge n) (Φ : List (Edge n) → Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) :
    X.mean (fun S => gateAct q e (Φ S) A) = gateAct q e (fun B => X.mean fun S => Φ S B) A := by
  unfold gateAct
  calc X.mean (fun S => (if Crosses A (e.1.1, e.1.2) then eta q else 1) *
        ((Φ S (pullback A e.1.1 e.1.2) + Φ S (pullback A e.1.2 e.1.1)) / 2))
      = X.mean (fun S => (if Crosses A (e.1.1, e.1.2) then eta q else 1) / 2 *
          (Φ S (pullback A e.1.1 e.1.2) + Φ S (pullback A e.1.2 e.1.1))) :=
        congrArg X.mean (funext fun S => by ring)
    _ = (if Crosses A (e.1.1, e.1.2) then eta q else 1) / 2 *
          ((X.mean fun S => Φ S (pullback A e.1.1 e.1.2)) + X.mean fun S => Φ S (pullback A e.1.2 e.1.1)) := by
        rw [X.mean_const_mul, X.mean_add]
    _ = _ := by ring

/-- **The mean action of `T` random pairs** is at least `x_T^|A|`. -/
theorem pow_pairVal_le {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (h0 : ∀ e, 0 ≤ StrongKDesign.unifW n e)
    (h1 : ∑ e, StrongKDesign.unifW n e = 1) (T : ℕ) (A : Finset (Fin n)) :
    pairVal q n T ^ A.card ≤
      (randomEdges (StrongKDesign.unifW n) h0 h1 T).mean fun S => schedAct q S (fun _ => 1) A := by
  induction T generalizing A with
  | zero =>
    refine le_of_eq ?_
    calc pairVal q n 0 ^ A.card = 1 := one_pow _
      _ = _ := (RandomSchedule.mean_concat_nil fun S => schedAct q S (fun _ => 1) A).symm
  | succ T ih =>
    have hlin : (randomEdges (StrongKDesign.unifW n) h0 h1 (T + 1)).mean (fun S => schedAct q S (fun _ => 1) A) =
        ∑ e, StrongKDesign.unifW n e * gateAct q e (fun B =>
          (randomEdges (StrongKDesign.unifW n) h0 h1 T).mean fun S => schedAct q S (fun _ => 1) B) A := by
      have hstep : ∀ e : Edge n, ((RandomSchedule.concat (List.replicate T
          (edgeBlock (StrongKDesign.unifW n) h0 h1))).mean fun S => schedAct q ([e] ++ S) (fun _ => 1) A) =
          gateAct q e (fun B => (randomEdges (StrongKDesign.unifW n) h0 h1 T).mean fun S =>
            schedAct q S (fun _ => 1) B) A :=
        fun e => mean_gateAct (randomEdges (StrongKDesign.unifW n) h0 h1 T) q e (fun S => schedAct q S fun _ => 1) A
      calc (randomEdges (StrongKDesign.unifW n) h0 h1 (T + 1)).mean (fun S => schedAct q S (fun _ => 1) A)
          = (edgeBlock (StrongKDesign.unifW n) h0 h1).mean fun S => (RandomSchedule.concat (List.replicate T
              (edgeBlock (StrongKDesign.unifW n) h0 h1))).mean fun S' => schedAct q (S ++ S') (fun _ => 1) A :=
            RandomSchedule.mean_concat_cons (edgeBlock (StrongKDesign.unifW n) h0 h1)
              (List.replicate T (edgeBlock (StrongKDesign.unifW n) h0 h1)) fun S => schedAct q S (fun _ => 1) A
        _ = _ := Finset.sum_congr rfl fun e _ => congrArg (fun t => StrongKDesign.unifW n e * t) (hstep e)
    rw [hlin]
    change pairStep q n (pairVal q n T) ^ A.card ≤ _
    refine (pow_pairStep_le hq hn h1 (one_le_mul_pairVal hq hn T) (pairVal_bounds hq hn T).2 A).trans ?_
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateAct_mono hq e ih A) (h0 e)

/-! ## The bound -/

/-- `x ≤ 2q/(q² + 1)` if `8 q (q x − 1) ≤ 3 (q + 1)`. -/
theorem le_eta_of_mul_le {q x : ℝ} (hq : 2 ≤ q) (h : 8 * q * (q * x - 1) ≤ 3 * (q + 1)) : x ≤ eta q := by
  have hD : 0 < q ^ 2 + 1 := by positivity
  have hq0 : 0 < q := by linarith only [hq]
  rw [eta, le_div_iff₀ hD]
  have h1 := mul_le_mul_of_nonneg_right h hD.le
  have h2 : 0 ≤ (q + 1) * (5 * q ^ 2 - 8 * q - 3) :=
    mul_nonneg (by linarith only [hq]) (by nlinarith only [hq, sq_nonneg (q - 2)])
  refine le_of_mul_le_mul_left ?_ (show 0 < 8 * q ^ 2 by positivity)
  linarith only [h1, h2]

/-- **The sum over the sets, for one number `x`.** -/
theorem mul_sub_one_div_le {q : ℝ} (hq : 2 ≤ q) (hn : 8 * q ≤ n) {x ε : ℝ} (hx : 1 ≤ q * x) (hx1 : x ≤ 1)
    (hε1 : ε ≤ 1) (hρ : Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ n ≤ ε) {H : Finset (Fin n) → ℝ}
    (hH1 : ∀ A, x ^ A.card ≤ H A) (hH2 : ∀ A, H Aᶜ = H A)
    (hH : ∑ A, H A ≤ (1 + ε) * (2 * ((q + 1) / q) ^ n)) : n * (q * x - 1) / (q + 1) ≤ 3 * ε := by
  have hq' : 1 < q := by linarith only [hq]
  have hq1 : 0 < q + 1 := by linarith only [hq]
  have hB : 0 < ((q + 1) / q) ^ n := pow_pos (div_pos hq1 (by linarith only [hq])) n
  have hx0 : 0 ≤ x := nonneg_of_one_le_mul hq' hx
  have hw : 0 ≤ q * x - 1 := by linarith only [hx]
  obtain ⟨hρ0, hρ1, hρ2⟩ := rho_spec hq'
  have hH1' : ∀ A : Finset (Fin n), ∏ _i ∈ A, x ≤ H A := fun A => (Finset.prod_const x).trans_le (hH1 A)
  have hP : ((q + 1) / q) ^ n * (1 + n * (q * x - 1) / (q + 1)) ≤ ∏ _i : Fin n, (1 + x) :=
    le_prod_one_add hq' (y := fun _ => x) (fun _ => hx) (le_of_eq (by
      change n * (q * x - 1) = ∑ _i : Fin n, (q * x - 1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  -- first use, with `r = 1`
  have s1 : (2 - 1 ^ n) * ∏ _i : Fin n, (1 + x) ≤ ∑ A, H A :=
    le_sum_of_le (y := fun _ => x) (r := 1) (fun _ => hx0) hH1' hH2 zero_le_one fun _ => by
      change 4 * x ≤ 1 ^ 2 * (1 + x) ^ 2
      linarith only [sq_nonneg (1 - x)]
  rw [one_pow] at s1
  have s2 : 1 + n * (q * x - 1) / (q + 1) ≤ 4 := by
    refine le_of_mul_le_mul_left ?_ hB
    have h1 : 0 ≤ (1 - ε) * ((q + 1) / q) ^ n := mul_nonneg (by linarith only [hε1]) hB.le
    calc ((q + 1) / q) ^ n * (1 + n * (q * x - 1) / (q + 1)) ≤ ∏ _i : Fin n, (1 + x) := hP
      _ = (2 - 1) * ∏ _i : Fin n, (1 + x) := by ring
      _ ≤ (1 + ε) * (2 * ((q + 1) / q) ^ n) := s1.trans hH
      _ ≤ ((q + 1) / q) ^ n * 4 := by linarith only [h1]
  have s3 : n * (q * x - 1) / (q + 1) ≤ 3 := by linarith only [s2]
  rw [div_le_iff₀ hq1] at s3
  have hxe : x ≤ eta q := le_eta_of_mul_le hq ((mul_le_mul_of_nonneg_right hn hw).trans s3)
  -- second use, with `r = ρ`
  have s4 : (2 - Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ n) * ∏ _i : Fin n, (1 + x) ≤ ∑ A, H A :=
    le_sum_of_le (y := fun _ => x) (fun _ => hx0) hH1' hH2 hρ0.le fun _ => by
      rw [hρ2]
      exact four_mul_le hq' hx0 hxe
  have h2 : 0 ≤ 2 - Real.sqrt (1 - ((q - 1) / (q + 1)) ^ 4) ^ n := by linarith only [hρ, hε1]
  exact le_three_mul hB hρ hε1 (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) hq1.le)
    (((mul_le_mul_of_nonneg_left hP h2).trans s4).trans hH)

/-- `G/n` times its inverse. -/
theorem rate_mul_inv {E D N : ℝ} (hE : E ≠ 0) (hD : D ≠ 0) (hN : N ≠ 0) :
    2 * E / (D * N) * (D / (2 * E) * N) = 1 := by
  have h : D / (2 * E) * (2 * E) = D := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hE)
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD hN)]
  linear_combination N * h

/-- `M log ((1 − a)⁻¹) ≤ 1` for `M = 1/a − 1`. -/
theorem mul_log_inv_le {a M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h : a * M = 1 - a) :
    0 ≤ M ∧ M * Real.log (1 - a)⁻¹ ≤ 1 := by
  have h1 : 0 < 1 - a := sub_pos.2 ha1
  have hM : 0 ≤ M := by
    refine le_of_mul_le_mul_left ?_ ha0
    rw [mul_zero, h]
    exact h1.le
  refine ⟨hM, ?_⟩
  have h2 : (1 - a) * (1 - a)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h1)) hM
  refine h3.trans (le_of_eq ?_)
  linear_combination (M + 1) * h2 + (1 - a)⁻¹ * h

end StrongDesign.WeakRelativeLower

namespace StrongKDesign

open StrongDesign StrongDesign.WeakRelativeLower

/-- **Uniformly random pairs of sites.** -/
theorem relativeDesignPairsLower : RelativeDesignPairsLower := by
  intro n q k T ε h0 h1 hq hn hk hε1 hρ h
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1 : ℝ) < q := by linarith only [hq2]
  have hq1 : (0 : ℝ) < q + 1 := by linarith only [hq2]
  have hn2 : 2 ≤ n := by omega
  have hn' : 8 * (q : ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : 0 < ε := eps_pos hq' hρ
  have hH := mean_sum_schedAct_le (by omega) hq hk hε0.le h
  rw [RandomSchedule.mean_sum] at hH
  have h3 := mul_sub_one_div_le hq2 hn' (one_le_mul_pairVal hq' hn2 T) (pairVal_bounds hq' hn2 T).2 hε1 hρ
    (pow_pairVal_le hq' hn2 h0 h1 T)
    (fun A => congrArg (randomEdges (unifW n) h0 h1 T).mean (funext fun S => schedAct_compl (q : ℝ) S A)) hH
  have h4 := (pairVal_bounds hq' hn2 T).1
  obtain ⟨p, hp⟩ : ∃ p, p = (1 - 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n)) ^ T := ⟨_, rfl⟩
  rw [← hp] at h4 ⊢
  calc ((q : ℝ) - 1) / (q + 1) * n * p = n * (((q : ℝ) - 1) * p) / (q + 1) := by ring
    _ ≤ n * ((q : ℝ) * pairVal q n T - 1) / (q + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)) hq1.le
    _ ≤ 3 * ε := h3

/-- **Uniformly random pairs of sites, number of gates.** -/
theorem relativeDesignPairsLowerCount : RelativeDesignPairsLowerCount := by
  intro n q k T ε h0 h1 hq hn hk hε1 hρ h
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1 : ℝ) < q := by linarith only [hq2]
  have hn2 : 2 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hE : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith only [hq2]
  have hD : 0 < (q : ℝ) ^ 2 + 1 := by linarith only [hE]
  have h2 := relativeDesignPairsLower n q k T ε h0 h1 hq hn hk hε1 hρ h
  have hinv := rate_mul_inv hE.ne' hD.ne' hn0.ne'
  have ha0 : 0 < 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n) :=
    div_pos (mul_pos two_pos hE) (mul_pos hD hn0)
  have ha1 : 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n) < 1 := by
    refine (div_lt_one (mul_pos hD hn0)).2 ?_
    have h3 := mul_le_mul_of_nonneg_left hn' hD.le
    linarith only [h3]
  generalize 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n) = a at h2 hinv ha0 ha1
  obtain ⟨hM, hM1⟩ := mul_log_inv_le (M := ((q : ℝ) ^ 2 + 1) / (2 * ((q : ℝ) ^ 2 - 1)) * n - 1) ha0 ha1
    (by linear_combination hinv)
  have hv : 0 < ((1 - a)⁻¹) ^ T := pow_pos (inv_pos.2 (sub_pos.2 ha1)) T
  have h4 := log_sub_log_le hq' hn0 (eps_pos hq' hρ) hv (by
    rw [inv_pow, inv_inv]
    exact h2)
  rw [Real.log_pow] at h4
  have h5 := mul_le_mul_of_nonneg_left hM1 (Nat.cast_nonneg (α := ℝ) T)
  exact (mul_le_mul_of_nonneg_left h4 hM).trans
    ((le_of_eq (mul_left_comm _ _ _)).trans (h5.trans_eq (mul_one _)))

end StrongKDesign

end
