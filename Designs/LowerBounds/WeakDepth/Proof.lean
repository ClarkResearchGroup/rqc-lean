import Designs.LowerBounds.AdditiveInK.Proof
import Designs.LowerBounds.GateCount.Proof
import Designs.LowerBounds.WeakDepth.Statement
import Designs.Operational.Strong
import Results.LowerBounds.GateCount

/-!
# Depth lower bound for weak `k`-designs: proofs

Statements in `Designs/LowerBounds/WeakDepth/Statement.lean`. Paper: "Weak unitary designs on bounded-degree graphs"
(4 Dec 2026), Theorem 8.1.

## Proof

The test is the site swap test of `Designs/LowerBounds/GateCount/Proof.lean`, with the outcomes merged into "accept" and
"reject". A schedule of depth `t` has at most `n t / 2` gates, so for `t ≥ 1` the error is at least `1 − 3 e^{−E}` with
`E = n (q−1)³ (2/(q²+1))^{2t} / (16 q (q²+1))`. For `t = 0` the sum of the signs is `n` with certainty, and the same
bound holds with `E = n (q−1)²/(8 q²)`. In both cases `E ≥ (9/5) x`, `x = weakLowerExp n q t`. If `x ≤ log 2`, then
`weakLowerBound n q t` is not positive; if `x > log 2`, then `3 e^{−E} ≤ 2 e^{−x}`.

## Main results

`weakDepthLower`, `weakDepthLowerErr`, `weakDepthLowerQubit`, `weakDepthNecessary`. The versions with the error against
parallel queries are `not_weakErrLe_of_isLayered`, `not_weakErrLe_of_isLayered_two`, `depthNecessary_of_weakErrLe`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.WeakLower

open StrongDesign ScaleChain GateCount

variable {n q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The error of a test is nonnegative. -/
theorem parErr_nonneg {μ : Avg n q} {p p' : ℕ} {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
    (t : ParTest n q p p' α Ω) : 0 ≤ parErr μ t := by
  unfold parErr tv
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The site swap test with the outcomes in `A` merged into one and the others into another. -/
theorem exists_boolTest {L : ℕ} (S : Fin L → Edge n) (A : Finset (Fin n → Bool)) :
    ∃ test : ParTest n q 2 0 Unit Bool, ∑ s ∈ A, signLaw (listState q (List.ofFn S)) s -
      ∑ s ∈ A, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤ parErr (lawAvg (q := q) S) test := by
  let test : ParTest n q 2 0 Unit Bool :=
    { ρ := pure (zeroTwo n q)
      ρ_psd := posSemidef_pure _
      ρ_trace := trace_pure _
      M := fun b => ∑ s ∈ cond b A Aᶜ, Rqc.patProj (siteAnti q) s
      M_psd := fun b => posSemidef_sum _ fun s _ => posSemidef_patProj s
      M_sum := by
        rw [Fintype.sum_bool]
        exact (sum_add_sum_compl A _).trans (Rqc.sum_patProj _) }
  have h : ∀ (ρ : Matrix (Two n q) (Two n q) ℂ) (b : Bool),
      (test.M b * ρ).trace.re = ∑ s ∈ cond b A Aᶜ, signLaw ρ s := by
    intro ρ b
    change ((∑ s ∈ cond b A Aᶜ, Rqc.patProj (siteAnti q) s) * ρ).trace.re = _
    rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
    rfl
  have h1 : ∀ ρ : Matrix (Two n q) (Two n q) ℂ, ρ.trace = 1 → ∑ b, (test.M b * ρ).trace.re = 1 := by
    intro ρ hρ
    rw [Fintype.sum_bool, h, h]
    exact (sum_add_sum_compl A _).trans (sum_signLaw hρ)
  have h2 := sum_sub_le_tv (h1 _ (trace_listState (List.ofFn S)))
    (h1 (haarCE 2 0 Unit (pure (zeroTwo n q))) (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])) {true}
  rw [sum_singleton, sum_singleton, h, h] at h2
  have h3 : parErr (lawAvg (q := q) S) test = tv (fun b => (test.M b * listState q (List.ofFn S)).trace.re)
      fun b => (test.M b * haarCE 2 0 Unit (pure (zeroTwo n q))).trace.re :=
    congrArg₂ tv (funext fun b => (lawAvg_parProb 2 0 S test b).trans
      (congrArg (fun X => (test.M b * X).trace.re) (circChan_eq_chanList 2 0 Unit S _)))
      (funext fun b => haarLaw_parProb 2 0 test b)
  exact ⟨test, h2.trans h3.ge⟩

/-- **The test for a schedule of depth `t`**, with an exponent `E ≥ (9/5) weakLowerExp n q t`. -/
theorem exists_accept_of_isLayered (hq : 2 ≤ q) (hn : 1 ≤ n) {L t : ℕ} {S : Fin L → Edge n} (hS : IsLayered S t) :
    ∃ (A : Finset (Fin n → Bool)) (E : ℝ), 9 / 5 * weakLowerExp n q t ≤ E ∧
      ∑ s ∈ A, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤ 2 * Real.exp (-E) ∧
      1 - Real.exp (-E) ≤ ∑ s ∈ A, signLaw (listState q (List.ofFn S)) s := by
  have hL := OrderLower.two_mul_card_le_of_isLayered hS
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hq1 : 0 < (q : ℝ) - 1 := by linarith only [hqr]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · -- no gates: the sum of the signs is `n`
    obtain rfl : L = 0 := by omega
    have hqn : (n : ℝ) / q * q = n := div_mul_cancel₀ _ hq0.ne'
    have hg : 0 ≤ (n : ℝ) - n / q := sub_nonneg.2 (div_le_self hn0.le (by linarith only [hqr]))
    have he : evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (List.ofFn S).reverse siteSum = n := by
      rw [List.ofFn_zero]
      change siteSum (∅ : Finset (Fin n)) = n
      simp [siteSum, chiB_empty_right]
    have ha : 0 ≤ 1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) := by
      rw [sub_nonneg, ← mul_div_assoc, div_le_one hD]
      nlinarith only [sq_nonneg ((q : ℝ) - 1)]
    refine ⟨accept n q (n - n / q), (n - n / q) ^ 2 / (16 * (n / 2)), ?_,
      sum_accept_haar_le hq hn hg (by linarith only), le_sum_accept hq _ hg (half_pos hn0) ?_ ?_⟩
    · have h1 : ((n : ℝ) - n / q) ^ 2 / (16 * (n / 2)) = n * ((q : ℝ) - 1) ^ 2 / (8 * (q : ℝ) ^ 2) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (-8 * (2 * n * q - n / q * q - n)) * hqn
      have h2 : (72 : ℝ) ≤ 10 * ((q : ℝ) + 1) ^ 2 := by nlinarith only [hqr]
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ (n : ℝ) * ((q : ℝ) - 1) ^ 2 * (q : ℝ) ^ 2 by positivity)
      rw [h1, weakLowerExp, mul_zero, pow_zero, mul_one, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h3]
    · rw [he, add_sub_cancel]
    · rw [he, sub_self]
      exact mul_nonneg (half_pos hn0).le ha
  · have hlam : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := Real.log_pos (by nlinarith only [hqr])
    obtain ⟨A, hA1, hA2⟩ := exists_accept (n := n) (q := q) hq hn (2 * t * Real.log (((q : ℝ) ^ 2 + 1) / 2))
    refine ⟨A, _, ?_, hA1, hA2 _ ?_⟩
    · -- `4/(q²+1)^{2t} ≤ (2/(q²+1))^{2t}`
      have h1 : 4 / ((q : ℝ) ^ 2 + 1) ^ (2 * t) ≤ Real.exp (-(2 * t * Real.log (((q : ℝ) ^ 2 + 1) / 2))) := by
        have h2 : -(2 * t * Real.log (((q : ℝ) ^ 2 + 1) / 2)) =
            ((2 * t : ℕ) : ℝ) * -Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
          push_cast
          ring
        rw [h2, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (half_pos hD), inv_div, div_pow]
        refine div_le_div_of_nonneg_right ?_ (pow_pos hD _).le
        have h3 : (2 : ℝ) ^ 2 ≤ 2 ^ (2 * t) := pow_le_pow_right₀ one_le_two (by omega)
        linarith only [h3]
      have hc : 0 ≤ (n : ℝ) * ((q : ℝ) - 1) ^ 3 / (16 * q * ((q : ℝ) ^ 2 + 1)) :=
        div_nonneg (mul_nonneg hn0.le (pow_pos hq1 3).le) (by positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hc)
      have h4 : 36 * ((q : ℝ) ^ 2 + 1) ≤ 10 * (((q : ℝ) - 1) * q * ((q : ℝ) + 1) ^ 2) := by
        obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ (q : ℝ) = u + 2 := ⟨q - 2, by linarith only [hqr], by ring⟩
        have h5 : 0 ≤ 10 * u ^ 4 + 90 * u ^ 3 + 254 * u ^ 2 + 246 * u := by positivity
        rw [hu]
        linarith only [h5]
      have hY : 0 < ((q : ℝ) ^ 2 + 1) ^ (2 * t) := pow_pos hD _
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * (n : ℝ) * ((q : ℝ) - 1) ^ 2 * q *
        ((q : ℝ) ^ 2 + 1) ^ (2 * t) by positivity)
      rw [weakLowerExp, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      generalize ((q : ℝ) ^ 2 + 1) ^ (2 * t) = Y at *
      linarith only [h6]
    · have h : 2 * (L : ℝ) ≤ t * n := by exact_mod_cast hL
      rw [List.length_ofFn]
      have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg zero_le_two hlam.le)
      linarith only [h1]

end StrongKDesign.WeakLower

namespace StrongKDesign

open StrongDesign WeakLower

/-- **Theorem 8.1** (half norm, general `q`). -/
theorem weakDepthLower : WeakDepthLower := by
  intro n q L t S hq hS
  have : NeZero q := ⟨by omega⟩
  have hN : 0 ≤ 1 / ((q : ℝ) ^ n + 1) := by positivity
  rcases le_or_gt (weakLowerExp n q t) (Real.log 2) with hx | hx
  · -- the bound is not positive
    obtain ⟨test, -⟩ := exists_boolTest (q := q) S ∅
    refine ⟨test, le_trans ?_ (parErr_nonneg _)⟩
    have h := Real.exp_le_exp.2 (neg_le_neg hx)
    rw [Real.exp_neg, Real.exp_log two_pos] at h
    rw [weakLowerBound]
    linarith only [h, hN]
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [weakLowerExp, Nat.cast_zero, zero_mul, zero_div] at hx
      exact absurd hx (not_lt.2 (Real.log_nonneg one_le_two))
    · exact h
  obtain ⟨A, E, hE, hA1, hA2⟩ := exists_accept_of_isLayered hq hn hS
  obtain ⟨test, ht⟩ := exists_boolTest (q := q) S A
  refine ⟨test, le_trans ?_ ht⟩
  rw [weakLowerBound]
  set x := weakLowerExp n q t
  -- `3 e^{−E} ≤ 2 e^{−x}`
  have h1 : Real.exp (-E) ≤ Real.exp (-(4 / 5 * x)) * Real.exp (-x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hE])
  have h2 : Real.exp (-(4 / 5 * x)) ≤ 2 / 3 := by
    have h3 : 3 / 2 ≤ Real.exp (4 / 5 * x) := by
      linarith only [Real.add_one_le_exp (4 / 5 * x), hx, Real.log_two_gt_d9]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-x)).le
  linarith only [h1, h4, hA1, hA2, hN]

/-- **Theorem 8.1 for the error against parallel queries.** For `k ≥ 2` and `ε < weakLowerBound n q t`, the weak
`k`-error `WeakErrLe` of a schedule of depth `t` is not at most `ε`. -/
theorem not_weakErrLe_of_isLayered (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hS : IsLayered S t) (hε : ε < weakLowerBound n q t) : ¬ WeakErrLe (lawAvg (q := q) S) k ε := by
  intro hW
  obtain ⟨test, hb⟩ := weakDepthLower n q L t S hq hS
  have := hW 2 hk Unit Bool test
  linarith

/-- **Theorem 8.1 for weak designs.** -/
theorem weakDepthLowerErr : WeakDepthLowerErr := fun n q L t k S ε hq hk hS hε hW =>
  not_weakErrLe_of_isLayered n q L t k S ε hq hk hS hε (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) hW)

/-- The exponent at `q = 2`. -/
theorem weakLowerExp_two (n t : ℕ) : weakLowerExp n 2 t = (n : ℝ) / (72 * 25 ^ t) := by
  unfold weakLowerExp
  rw [pow_mul]
  norm_num

/-- **Theorem 8.1, qubits, for the error against parallel queries.** -/
theorem not_weakErrLe_of_isLayered_two (n L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hk : 2 ≤ k) (hS : IsLayered S t)
    (hε : ε < 1 - 2 * Real.exp (-((n : ℝ) / (72 * 25 ^ t))) - 1 / (2 ^ n + 1)) :
    ¬ WeakErrLe (lawAvg (q := 2) S) k ε := by
  apply not_weakErrLe_of_isLayered n 2 L t k S ε le_rfl hk hS
  unfold weakLowerBound
  rw [weakLowerExp_two]
  push_cast
  exact hε

/-- **Theorem 8.1, qubits.** -/
theorem weakDepthLowerQubit : WeakDepthLowerQubit := fun n L t k S ε hk hS hε hW =>
  not_weakErrLe_of_isLayered_two n L t k S ε hk hS hε (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) hW)

/-- **Depth needed**, from the error against parallel queries. -/
theorem depthNecessary_of_weakErrLe (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hS : IsLayered S t) (hε1 : ε < 1) (hN : 2 / (1 - ε) ≤ (q : ℝ) ^ n + 1) (hW : WeakErrLe (lawAvg (q := q) S) k ε) :
    Real.log n - Real.log (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 * Real.log (4 / (1 - ε))) ≤
      2 * t * Real.log ((q : ℝ) ^ 2 + 1) := by
  obtain ⟨test, hb⟩ := weakDepthLower n q L t S hq hS
  have hle := hW 2 hk Unit Bool test
  have h0 := WeakLower.parErr_nonneg (μ := lawAvg (q := q) S) test
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set γ : ℝ := 1 - ε with hγ
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ ≤ 1 := by linarith
  have hNpos : 0 < (q : ℝ) ^ n + 1 := by positivity
  have hinv : 1 / ((q : ℝ) ^ n + 1) ≤ γ / 2 := by
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ hγ0] at hN
    nlinarith
  set X := weakLowerExp n q t with hX
  have hexp : γ / 4 ≤ Real.exp (-X) := by
    unfold weakLowerBound at hb
    rw [← hX] at hb
    linarith
  have hlog4 : 0 < Real.log (4 / γ) := Real.log_pos (by rw [lt_div_iff₀ hγ0]; linarith)
  have hXle : X ≤ Real.log (4 / γ) := by
    have := Real.log_le_log (by positivity) hexp
    rw [Real.log_exp] at this
    rw [show (4 : ℝ) / γ = (γ / 4)⁻¹ by field_simp, Real.log_inv]
    linarith
  set A : ℝ := ((q : ℝ) ^ 2 + 1) ^ (2 * t) with hA
  have hA0 : 0 < A := by positivity
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  set C : ℝ := 2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  have hn' : (n : ℝ) ≤ C * Real.log (4 / γ) * A := by
    rw [hX, weakLowerExp, div_le_iff₀ (by positivity)] at hXle
    rw [hC, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hXle]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_le_log hnpos hn'
  rw [Real.log_mul (by positivity) (by positivity), hA, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Depth needed.** -/
theorem weakDepthNecessary : WeakDepthNecessary := fun n q L t k S ε hq hk hn hS hε1 hN hW =>
  depthNecessary_of_weakErrLe n q L t k S ε hq hk hn hS hε1 hN
    (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) hW)

end StrongKDesign
