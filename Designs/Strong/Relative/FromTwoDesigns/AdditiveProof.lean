import Designs.Strong.Relative.FromTwoDesigns.Blocks
import Designs.Strong.Relative.FromTwoDesigns.Statement
import Designs.Strong.Relative.FromTwoDesigns.TraceBound

/-!
# Strong `k`-designs from 2-designs with an additive error: proof

The proof of `StrongRelOfTwoDesigns`. Write `Φ` for the average over a random circuit and `E` for the one over Haar.

1. On two copies, `Φ - E` of one block sends every state to a matrix of trace norm at most `a`: this is the hypothesis,
   without a reference system (`traceBound_schedDiff`).
2. For blocks run one after the other, `Φ - E` is the product of the differences of the blocks (`schedDiff_append`), and the
   bounds multiply: `T` blocks have the bound `a^T` (`traceBound_concat`).
3. In the Hilbert–Schmidt norm this is `‖Φ - E‖ ≤ δ` with `δ = 2 q^n a^T` on two copies (`TraceBound.hsN_le`).
4. Two copies control all others: `‖Φ - E‖ ≤ δ^(1/3)` for every choice of `k` queries to `U` and `Ū`
   (`hsN_schedCE_le_of_decay`, `hsN_schedCE_le_of_decay_qubit`).
5. A Hilbert–Schmidt bound `δ^(1/3)` gives the relative error `q^(2nk) δ^(1/3)` (`isStrongRelativeDesign_of_hsN`).

Step 4 is where the gates have to be Haar random.

## Main result

* **`strongRelOfTwoDesigns : StrongRelOfTwoDesigns`**.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (DiamondLe moment scheduleLaw fwdEquiv traceNorm)

variable {n q : ℕ}

/-! ## The difference to Haar -/

section Difference

variable (t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `Φ - E` for a random circuit. -/
def schedDiff (S : RandomSchedule n) : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ :=
  schedCE t t' α S - haarCE t t' α

theorem schedDiff_append (A B : RandomSchedule n) :
    schedDiff (q := q) t t' α (A.append B) = schedDiff t t' α B ∘ₗ schedDiff t t' α A := by
  refine LinearMap.ext fun Z => ?_
  simp only [schedDiff, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, schedCE_append, schedCE_haarCE,
    haarCE_schedCE, (isCondExp_haarCE (n := n) (q := q) t t' α).idem, sub_self, sub_zero]

theorem schedDiff_concat_singleton (B : RandomSchedule n) :
    schedDiff (q := q) t t' α (RandomSchedule.concat [B]) = schedDiff t t' α B := by
  refine LinearMap.ext fun Z => ?_
  have h := schedCE_append t t' α B (RandomSchedule.fixed []) Z
  rw [schedCE_fixed_nil] at h
  exact congrArg (· - haarCE t t' α Z) h

end Difference

/-! ## Two copies -/

/-- The hypothesis of the theorem is a bound for `Φ - E` on two copies, in the trace norm. -/
theorem traceBound_schedDiff {S : RandomSchedule n} {a : ℝ}
    (h : DiamondLe (scheduleLaw q S) (fun _ : Fin 2 => .fwd) a) : TraceBound (schedDiff (q := q) 2 0 Unit S) a := by
  intro X hX h1
  have hH : (schedDiff 2 0 Unit S X).IsHermitian := by
    rw [schedDiff, LinearMap.sub_apply, ← groupTwirl_scheduleLaw_parRepA, haarCE]
    refine IsHermitian.sub ?_ ?_
    · rw [IsHermitian, Rqc.conjTranspose_groupTwirl, hX.1.eq]
    · rw [IsHermitian, Rqc.conjTranspose_groupTwirl, hX.1.eq]
  have h2 := h Unit (X.submatrix (fwdEquiv n q 2 Unit) (fwdEquiv n q 2 Unit)) (hX.submatrix _)
    ((Rqc.trace_submatrix_equiv _ _).trans h1)
  change traceNorm (moment (scheduleLaw q S) 2 _ - moment (haar (Reg n q)) 2 _) ≤ a at h2
  rw [moment_submatrix_fwdEquiv, moment_submatrix_fwdEquiv, groupTwirl_scheduleLaw_parRepA] at h2
  exact ⟨hH, (traceNorm_le_submatrix (fwdEquiv n q 2 Unit) hH).trans h2⟩

/-- `T ≥ 1` blocks have the bound `a^T`. -/
theorem traceBound_concat {a : ℝ} (ha : 0 ≤ a) : ∀ Bs : List (RandomSchedule n), Bs ≠ [] →
    (∀ B ∈ Bs, TraceBound (schedDiff (q := q) 2 0 Unit B) a) →
    TraceBound (schedDiff (q := q) 2 0 Unit (RandomSchedule.concat Bs)) (a ^ Bs.length)
  | [], h, _ => absurd rfl h
  | [B], _, hB => by
    rw [schedDiff_concat_singleton, List.length_singleton, pow_one]
    exact hB B (List.mem_singleton_self B)
  | B :: C :: Cs, _, hB => by
    have h := traceBound_concat ha (C :: Cs) (List.cons_ne_nil _ _) fun X hX => hB X (List.mem_cons_of_mem _ hX)
    have e : schedDiff (q := q) 2 0 Unit (RandomSchedule.concat (B :: C :: Cs)) =
        schedDiff 2 0 Unit (RandomSchedule.concat (C :: Cs)) ∘ₗ schedDiff 2 0 Unit B := schedDiff_append 2 0 Unit B _
    rw [e, List.length_cons, pow_succ]
    exact h.comp (pow_nonneg ha _) (hB B List.mem_cons_self)

/-- The bound in the Hilbert–Schmidt norm on two copies: `‖Φ - E‖ ≤ 2 q^n b`. -/
theorem hsN_schedCE_le_of_traceBound (hq : 1 ≤ q) {S : RandomSchedule n} {b : ℝ} (hb : 0 ≤ b)
    (h : TraceBound (schedDiff (q := q) 2 0 Unit S) b) (Z : TwoMat n q) (hZ : haarCE 2 0 Unit Z = 0) :
    hsN (schedCE 2 0 Unit S Z) ≤ (2 * b * (q : ℝ) ^ n) ^ 2 * hsN Z := by
  have h1 := h.hsN_le hb Z
  rw [schedDiff, LinearMap.sub_apply, hZ, sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg Z))
  have hc : (Fintype.card (PReg n q 2 0 × Unit) : ℝ) ≤ ((q : ℝ) ^ n) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_unit, mul_one, ← pow_mul, mul_comm n 2]
    exact card_preg_le hq le_rfl
  calc 4 * b ^ 2 * (Fintype.card (PReg n q 2 0 × Unit) : ℝ) ≤ 4 * b ^ 2 * ((q : ℝ) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (2 * b * (q : ℝ) ^ n) ^ 2 := by ring

/-! ## The theorem -/

/-- The number of blocks of the theorem: `a^T q^(8m) ≤ ε³`. -/
theorem pow_mul_pow_le_of_div_log_le (hq : 1 ≤ q) {a ε : ℝ} {m T : ℕ} (ha : 0 < a) (ha1 : a < 1) (hε : 0 < ε)
    (hT : (8 * (m * Real.log q) + 3 * Real.log (1 / ε)) / Real.log (1 / a) ≤ T) :
    a ^ T * (q : ℝ) ^ (8 * m) ≤ ε ^ 3 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ (Real.log_pos (one_lt_one_div ha ha1))] at hT
  simp only [one_div, Real.log_inv] at hT
  have e1 : a ^ T = Real.exp (T * Real.log a) := by rw [Real.exp_nat_mul, Real.exp_log ha]
  have e2 : (q : ℝ) ^ (8 * m) = Real.exp ((8 * m : ℕ) * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log hq0]
  have e3 : ε ^ 3 = Real.exp ((3 : ℕ) * Real.log ε) := by rw [Real.exp_nat_mul, Real.exp_log hε]
  rw [e1, e2, e3, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith only [hT]

/-- **Approximate 2-designs form a strong `k`-design with relative error**: the proof of `StrongRelOfTwoDesigns`. -/
theorem strongRelOfTwoDesigns : StrongRelOfTwoDesigns := by
  intro q n k Bs a ε hq hn hk ha ha1 hε hε1 hB hT
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hnk : 1 ≤ n * k := Nat.mul_pos (by omega) hk
  have hkey : a ^ Bs.length * (q : ℝ) ^ (8 * (n * k)) ≤ ε ^ 3 :=
    pow_mul_pow_le_of_div_log_le (m := n * k) (by omega) ha ha1 hε (by rw [Nat.cast_mul]; exact hT)
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
  have hne : Bs ≠ [] := by
    rintro rfl
    rw [List.length_nil, pow_zero, one_mul] at hkey
    exact absurd (hkey.trans hε3) (not_le.2 (one_lt_pow₀ hq1 (by omega)))
  have hD := traceBound_concat ha.le Bs hne fun B h => traceBound_schedDiff (hB B h)
  have hA : 0 < a ^ Bs.length := pow_pos ha _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = a ^ Bs.length := ⟨_, rfl⟩
  rw [← hAdef] at hkey hD hA
  have h2 := hsN_schedCE_le_of_traceBound (by omega) hA.le hD
  have hQ : (q : ℝ) ^ (k * n) = (q : ℝ) ^ (n * k) := by rw [mul_comm]
  have hQ1 : (q : ℝ) ≤ (q : ℝ) ^ (n * k) := le_self_pow₀ hq1.le (by omega)
  have hQn : (q : ℝ) ^ n ≤ (q : ℝ) ^ (n * k) := pow_le_pow_right₀ hq1.le (Nat.le_mul_of_pos_right n hk)
  rw [mul_comm 8, pow_mul] at hkey
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (n * k) := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 2 * A * (q : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hQdef] at hkey hQ hQ1 hQn
  rw [← hδdef] at h2
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : 1 ≤ Q := hq1.le.trans hQ1
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have h3 : 2 * (q : ℝ) ^ n ≤ Q * Q := mul_le_mul (hq2.trans hQ1) hQn (by positivity) (by linarith only [hQ0])
  have h4 : δ * Q ^ 6 ≤ ε ^ 3 := by
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h3 (show 0 ≤ A * Q ^ 6 by positivity)))
      (le_of_eq_of_le ?_ hkey)
    · rw [hδdef]; ring
    · ring
  have hδ1 : δ ≤ 1 := (le_mul_of_one_le_right hδ0 (one_le_pow₀ hQ0)).trans (h4.trans hε3)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.rpow_nonneg hδ0 _
  have hx1 : x ≤ 1 := hx ▸ Real.rpow_le_one hδ0 hδ1 (by norm_num)
  have hx3 : x ^ 3 = δ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hδ0, show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  refine isStrongRelativeDesign_scheduleLaw_of_decay hq hn hx0 hx1 (hx3 ▸ purityDecay_of_hsN hq hδ0 h2) ?_
  rw [hQ]
  refine (pow_le_pow_iff_left₀ (by positivity) hε.le three_ne_zero).1 (le_of_eq_of_le ?_ h4)
  rw [← hx3]
  ring

end StrongKDesign

end
