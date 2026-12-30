import Designs.Strong.Relative.FromTwoDesigns.Blocks
import Designs.Strong.Relative.FromTwoDesigns.Statement
import Designs.Strong.Relative.FromTwoDesigns.TraceBound

/-!
# Strong `k`-designs from 2-designs with an additive error: proof

The proof of `StrongRelOfTwoDesigns`. Write `Φ` for the average over a random circuit and `E` for the one over Haar.

1. On two copies, `Φ - E` of one block sends every state to a matrix of trace norm at most `a`: this is the hypothesis,
   without a reference system (`traceBound_schedDiff`).
2. For blocks run one after the other, `Φ - E` is the product of the differences of the blocks (`schedDiff_append`), and
   the bounds multiply: `T` blocks have the bound `a^T` (`traceBound_concat`).
3. In the Hilbert–Schmidt norm this is `‖Φ - E‖ ≤ δ` with `δ = 2 q^n a^T` on two copies (`TraceBound.hsN_le`).
4. Two copies control all others: `‖Φ - E‖ ≤ δ^0.42` for every choice of `k` queries to `U` and `Ū`
   (`hsN_schedCE_le_of_decay`, `hsN_schedCE_le_of_decay_qubit`).
5. A Hilbert–Schmidt bound `δ^0.42` gives the relative error `q^(2nk) δ^0.42` (`isStrongRelativeDesign_of_hsN`). It is
   at most `ε` if `δ q^(4.8nk) ≤ ε^2.4`, because `0.42 · 2.4 ≥ 1` (`pow_mul_rpow_le_of_log_le`). Because of
   `2 q^n ≤ q^(2nk)` this follows from `a^T q^(6.8nk) ≤ ε^2.4`, the condition on `T` in the statement.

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

/-- **Approximate 2-designs form a strong `k`-design with relative error**: the proof of `StrongRelOfTwoDesigns`. -/
theorem strongRelOfTwoDesigns : StrongRelOfTwoDesigns := by
  intro q n k Bs a ε hq hn hk ha ha1 hε hε1 hB hT
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := one_pos.trans hq1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε hε1)
  have hL : 0 < Real.log q := Real.log_pos hq1
  have hl2 : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hL1 : Real.log q ≤ n * Real.log q := le_mul_of_one_le_left hL.le hn1
  have hL2 : n * Real.log q ≤ n * k * Real.log q :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hn1]) hk1) hL.le
  rw [div_le_iff₀ (Real.log_pos (one_lt_one_div ha ha1)), one_div a, Real.log_inv,
    show (6.8 : ℝ) = 34 / 5 by norm_num, show (2.4 : ℝ) = 12 / 5 by norm_num] at hT
  have hne : Bs ≠ [] := by
    rintro rfl
    rw [List.length_nil, Nat.cast_zero, zero_mul] at hT
    linarith only [hT, hε0, hL, hL1, hL2]
  have hA : 0 < a ^ Bs.length := pow_pos ha _
  have h2 := hsN_schedCE_le_of_traceBound (by omega) hA.le
    (traceBound_concat ha.le Bs hne fun B h => traceBound_schedDiff (hB B h))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * a ^ Bs.length * (q : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hδ] at h2
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hlog : Real.log δ = Real.log 2 + Bs.length * Real.log a + n * Real.log q := by
    rw [hδ, Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero hA.ne', Real.log_pow, Real.log_pow]
  have hδ1 : δ ≤ 1 := by
    by_contra h
    have h3 := Real.log_pos (not_le.1 h)
    linarith only [h3, hlog, hT, hl2, hε0, hL, hL1, hL2]
  refine isStrongRelativeDesign_scheduleLaw_of_decay hq hn hδ0.le hδ1 (purityDecay_of_hsN hq hδ0.le h2)
    (pow_mul_rpow_le_of_log_le (by omega) hδ0 hδ1 hε ?_)
  rw [one_div δ, Real.log_inv, hlog, show (2.4 : ℝ) = 12 / 5 by norm_num]
  linarith only [hT, hl2, hL1, hL2]

end StrongKDesign

end
