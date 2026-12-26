import Designs.CutBounds.ManyCuts
import Designs.LowerBounds.GateCount.Sign
import Designs.Model.MatchingStatement
import Designs.Model.RandomSchedule
import Designs.Model.RandomScheduleStatement
import Designs.Model.WeakStatement
import Designs.Operational.Graph
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw
import Results.LowerBounds.GateCount

/-!
# Every random circuit needs order `n log n` gates to be a weak `k`-design

The test: input `|0…0⟩` on two copies, measure the swap of the two copies of every site, accept if the sum of the `n`
signs exceeds its Haar mean by `5√n`. It does not depend on the schedule. If every schedule has fewer than
`n (log n − 9) / (4 log (q² + 1))` gates, each schedule is accepted with probability at least `3/5` and the Haar
ensemble with probability at most `1/5`.

## Main results

* `tv_siteTest_le`: the error against parallel queries bounds the distance of the outcome laws of the site swap test.
* `gateCount_of_weakErrLe`, `matchingDepth_of_weakErrLe`: the bounds from the error against parallel queries.
* `gateCountLower : GateCountLower`.
* `matchingDepthLower : MatchingDepthLower`.
-/

open Matrix StrongDesign Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open ScaleChain GateCount

variable {n q : ℕ}

namespace GateCount

/-! ## Two facts about finite laws -/

/-- Chebyshev's inequality for a finite law. -/
theorem sum_filter_le_of_variance {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (f : Ω → ℝ) {m V t : ℝ} (hm : ∑ x, f x * P x = m) (hV : ∑ x, f x ^ 2 * P x - m ^ 2 ≤ V) (ht : 0 < t)
    (A : Finset Ω) (hA : ∀ x ∈ A, t ≤ |f x - m|) : ∑ x ∈ A, P x ≤ V / t ^ 2 := by
  have h1 : ∑ x, (f x - m) ^ 2 * P x = ∑ x, f x ^ 2 * P x - m ^ 2 := by
    have h : ∀ x, (f x - m) ^ 2 * P x = f x ^ 2 * P x - 2 * m * (f x * P x) + m ^ 2 * P x := fun x => by ring
    rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm, hP1]
    ring
  have h2 : t ^ 2 * ∑ x ∈ A, P x ≤ ∑ x, (f x - m) ^ 2 * P x := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hP x))
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => mul_nonneg (sq_nonneg _) (hP x))
    rw [← sq_abs (f x - m)]
    exact pow_le_pow_left₀ ht.le (hA x hx) 2
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith

/-- The probabilities of an event differ by at most the total variation distance. -/
theorem sum_sub_le_tv {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P Q : Ω → ℝ} (hP1 : ∑ x, P x = 1)
    (hQ1 : ∑ x, Q x = 1) (A : Finset Ω) : ∑ x ∈ A, P x - ∑ x ∈ A, Q x ≤ tv P Q := by
  have h1 : ∑ x ∈ A, (P x - Q x) + ∑ x ∈ Aᶜ, (P x - Q x) = 0 := by
    rw [sum_add_sum_compl, sum_sub_distrib, hP1, hQ1, sub_self]
  have h2 : ∑ x ∈ A, (P x - Q x) ≤ ∑ x ∈ A, |P x - Q x| := sum_le_sum fun x _ => le_abs_self _
  have h3 : -∑ x ∈ Aᶜ, (P x - Q x) ≤ ∑ x ∈ Aᶜ, |P x - Q x| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun x _ => neg_le_abs _
  have h4 := sum_add_sum_compl A fun x => |P x - Q x|
  rw [← sum_sub_distrib]
  unfold tv
  linarith

/-! ## The outcome law of a fixed list of gates -/

variable [NeZero q]

/-- The averaged two-copy state after the gates of `l`, from `|0…0⟩`. -/
def listState (q : ℕ) [NeZero q] (l : List (Edge n)) : Matrix (Two n q) (Two n q) ℂ :=
  chanList 2 0 Unit l (pure (zeroTwo n q))

theorem posSemidef_listState (l : List (Edge n)) : (listState q l).PosSemidef :=
  posSemidef_chanList 2 0 Unit l (posSemidef_pure _)

theorem trace_listState (l : List (Edge n)) : (listState q l).trace = 1 := by
  rw [listState, trace_chanList, trace_pure]

theorem trace_wallOp_listState (hq : 2 ≤ q) (r : List (Edge n)) (B : Finset (Fin n)) :
    (wallOp Bᶜ * listState q r.reverse).trace.re = pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r B := by
  induction r generalizing B with
  | nil =>
    show (wallOp Bᶜ * pure (zeroTwo n q)).trace.re = 1
    rw [trace_wallOp_zero, Complex.one_re]
  | cons e r ih =>
    have h : listState q (e :: r).reverse = gateCE 2 0 Unit e (listState q r.reverse) := by
      rw [listState, List.reverse_cons, chanList_append]
      rfl
    rw [h, trace_mul_gateCE_wallOp hq, pull, gateOp]
    simp only [ih]

theorem sum_siteSum_signLaw (hq : 2 ≤ q) (r : List (Edge n)) :
    ∑ s, siteSum (patSet s) * signLaw (listState q r.reverse) s =
      evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r siteSum := by
  have h : (siteSum : Finset (Fin n) → ℝ) = ∑ i, chiB {i} := by
    funext D
    rw [Finset.sum_apply]
    rfl
  conv_rhs => rw [h, map_sum]
  simp only [siteSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_chiB_signLaw, trace_wallOp_listState hq, evL_chiB]

theorem sum_siteSum_sq_signLaw (hq : 2 ≤ q) (r : List (Edge n)) :
    ∑ s, siteSum (patSet s) ^ 2 * signLaw (listState q r.reverse) s =
      evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r (siteSum ^ 2) := by
  have h : (siteSum : Finset (Fin n) → ℝ) ^ 2 = ∑ p : Fin n × Fin n, chiB (symmDiff {p.1} {p.2}) := by
    funext D
    rw [Finset.sum_apply, Pi.pow_apply]
    exact sq_sum_chiB (fun i => ({i} : Finset (Fin n))) D
  conv_rhs => rw [h, map_sum]
  simp only [siteSum, sq_sum_chiB, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_chiB_signLaw, trace_wallOp_listState hq, evL_chiB]

/-- **The site swap test.** If the two-copy error of the circuit with random schedule `X` against parallel queries is at
most `ε`, then the outcome law of the test, averaged over the schedule, is within `ε` of its law under Haar in total
variation distance. -/
theorem tv_siteTest_le (X : RandomSchedule n) {ε : ℝ} (herr : ParErrLe (randLaw q X) 2 0 ε) :
    tv (fun s => X.mean fun l => signLaw (listState q l) s)
      (signLaw (haarCE 2 0 Unit (pure (zeroTwo n q)))) ≤ ε := by
  have hlaw : ∀ s, randLaw q X (fun U => parProb (siteTest n q) U s) =
      X.mean fun l => signLaw (listState q l) s := by
    intro s
    have h : ∀ l : List (Edge n), lawAvg (q := q) l.get (fun U => parProb (siteTest n q) U s) =
        signLaw (listState q l) s := by
      intro l
      rw [lawAvg_parProb, circChan_eq_chanList, List.ofFn_get]
      rfl
    unfold randLaw
    simp only [h]
  have h := herr Unit (Fin n → Bool) (siteTest n q)
  unfold parErr at h
  simp only [hlaw, haarLaw_parProb] at h
  exact h

/-! ## The two acceptance probabilities -/

/-- The Haar mean of the sum of the signs. -/
def haarSum (n q : ℕ) : ℝ := ∑ _i : Fin n, haarSwap n q 1

/-- The accepted outcomes: the sum of the signs is at least its Haar mean plus `5√n`. -/
def accept (n q : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun s => haarSum n q + 5 * Real.sqrt n ≤ siteSum (patSet s)

omit [NeZero q] in
theorem haarSum_le (hq : 2 ≤ q) (hn : 1 ≤ n) : haarSum n q ≤ n / q + 1 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnq : (n : ℝ) * q ≤ (q : ℝ) ^ n := by
    have h1 : n ≤ q ^ (n - 1) := by
      have h2 := Nat.lt_two_pow_self (n := n - 1)
      have h3 := Nat.pow_le_pow_left hq (n - 1)
      omega
    have h4 : n * q ≤ q ^ n := by
      calc n * q ≤ q ^ (n - 1) * q := Nat.mul_le_mul_right _ h1
        _ = q ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    exact_mod_cast h4
  have h : haarSwap n q 1 ≤ 1 / q + 1 / n := by
    unfold haarSwap
    rw [pow_one]
    generalize (q : ℝ) ^ n = N at *
    generalize (q : ℝ) = Q at *
    have hN : 0 < N := lt_of_lt_of_le (by positivity) hnq
    have h1 : (Q + N / Q) / (N + 1) = 1 / Q + (Q - 1 / Q) / (N + 1) := by
      field_simp
      ring
    have h2 : (Q - 1 / Q) / (N + 1) ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h3 : 0 ≤ 1 / Q * n := by positivity
      nlinarith only [h3, hnq]
    rw [h1]
    linarith
  unfold haarSum
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem sum_accept_haar_le (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∑ s ∈ accept n q, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤ 1 / 5 := by
  set Q := signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) with hQ
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by positivity)
  have hmean : ∑ s, siteSum (patSet s) * Q s = haarSum n q := by
    simp only [siteSum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hQ, haar_mean hq hn, card_singleton]
  have hsec : ∑ s, siteSum (patSet s) ^ 2 * Q s =
      ∑ p : Fin n × Fin n, haarSwap n q (symmDiff ({p.1} : Finset (Fin n)) {p.2}).card := by
    simp only [siteSum, sq_sum_chiB, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => haar_mean hq hn _
  have hvar : ∑ s, siteSum (patSet s) ^ 2 * Q s - haarSum n q ^ 2 ≤ 5 * n := by
    have h := haar_variance_aux (n := n) (q := q) (ι := Fin n) hq (B := fun i => {i})
      (fun i => singleton_nonempty i) (fun i j hij => disjoint_singleton.2 hij)
    simp only [card_singleton, Fintype.card_fin] at h
    rw [hsec]
    simpa only [haarSum, card_singleton] using h
  have h := sum_filter_le_of_variance (P := Q)
    (signLaw_nonneg ((isCondExp_haarCE 2 0 Unit).posSemidef _ (posSemidef_pure (zeroTwo n q))))
    (sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure]))
    (fun s => siteSum (patSet s)) hmean hvar (t := 5 * Real.sqrt n) (by positivity) (accept n q) fun s hs => by
      have h1 := (mem_filter.1 hs).2
      exact le_trans (by linarith) (le_abs_self _)
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, hsq]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- A list of gates for which the one-site bounds `(q² + 1)^(−t_v)` add up to at least `22√n` is accepted with
probability at least `3/5`. -/
theorem le_sum_accept (hq : 2 ≤ q) (hn : 1 ≤ n) (l : List (Edge n))
    (hX : 22 * Real.sqrt n ≤ ∑ v, (((q : ℝ) ^ 2 + 1)⁻¹) ^ siteDeg l v) :
    3 / 5 ≤ ∑ s ∈ accept n q, signLaw (listState q l) s := by
  obtain ⟨r, rfl⟩ : ∃ r : List (Edge n), l = r.reverse := ⟨l.reverse, (List.reverse_reverse l).symm⟩
  simp only [siteDeg_reverse] at hX
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hnr
  set a : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 2 / 5 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hqr]
  set P := signLaw (listState q r.reverse) with hP
  set m := evL a r siteSum with hm
  have hmean : ∑ s, siteSum (patSet s) * P s = m := sum_siteSum_signLaw hq r
  have hgap : haarSum n q + 10 * Real.sqrt n ≤ m := by
    have h1 : ∑ v, gval q (siteDeg r v) ≤ m := by
      have h : (siteSum : Finset (Fin n) → ℝ) = ∑ i, chiB {i} := by
        funext D
        rw [Finset.sum_apply]
        rfl
      rw [hm, h, map_sum]
      refine sum_le_sum fun v _ => ?_
      rw [evL_chiB]
      simpa using prod_le_pull hq r {v}
    have h2 : ∑ v, gval q (siteDeg r v) =
        n / q + (1 - 1 / q) * ∑ v, (((q : ℝ) ^ 2 + 1)⁻¹) ^ siteDeg r v := by
      unfold gval
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, mul_one_div]
    have h3 : (1 : ℝ) / 2 ≤ 1 - 1 / q := by
      have : (1 : ℝ) / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqr
      linarith
    have h4 := mul_le_mul h3 hX (by positivity) (le_trans (by norm_num) h3)
    have h5 := haarSum_le hq hn
    linarith
  have hvar : ∑ s, siteSum (patSet s) ^ 2 * P s - m ^ 2 ≤ 10 * n := by
    rw [hP, sum_siteSum_sq_signLaw hq]
    exact variance_sites_le ha0 ha1 r
  have hP1 : ∑ s, P s = 1 := sum_signLaw (trace_listState _)
  have h := sum_filter_le_of_variance (P := P) (signLaw_nonneg (posSemidef_listState _)) hP1
    (fun s => siteSum (patSet s)) hmean hvar (t := 5 * Real.sqrt n) (by positivity) (accept n q)ᶜ fun s hs => by
      have h1 : siteSum (patSet s) < haarSum n q + 5 * Real.sqrt n := by
        simpa [accept] using hs
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have h6 : 10 * (n : ℝ) / (5 * Real.sqrt n) ^ 2 = 2 / 5 := by
    rw [mul_pow, hsq]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  have h7 := sum_add_sum_compl (accept n q) P
  linarith

/-! ## Few gates give few gates per site -/

omit [NeZero q] in
/-- If `L` is below the bound, a list of at most `L` gates has `∑_v (q² + 1)^(−t_v) ≥ 22√n`. -/
theorem le_sum_pow_siteDeg (hq : 2 ≤ q) (hn : 1 ≤ n) (l : List (Edge n)) {L : ℕ} (hl : l.length ≤ L)
    (hL : (L : ℝ) < n * (Real.log n - 9) / (4 * Real.log ((q : ℝ) ^ 2 + 1))) :
    22 * Real.sqrt n ≤ ∑ v, (((q : ℝ) ^ 2 + 1)⁻¹) ^ siteDeg l v := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := Real.log ((q : ℝ) ^ 2 + 1) with hlam
  have hlam0 : 0 < lam := Real.log_pos (by nlinarith only [hqr])
  set m : ℝ := 2 * L / n with hm
  have hpow : ∀ t : ℕ, (((q : ℝ) ^ 2 + 1)⁻¹) ^ t = Real.exp (-(t * lam)) := by
    intro t
    rw [Real.exp_neg, Real.exp_nat_mul, hlam, Real.exp_log (by positivity), inv_pow]
  have htan : ∀ t : ℕ, Real.exp (-(m * lam)) * (1 + (m - t) * lam) ≤ (((q : ℝ) ^ 2 + 1)⁻¹) ^ t := by
    intro t
    have h1 := Real.add_one_le_exp ((m - t) * lam)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(m * lam))).le
    rw [← Real.exp_add, show -(m * lam) + (m - t) * lam = -(t * lam) by ring, ← hpow, add_comm] at h2
    exact h2
  have hdeg : ∑ v, (siteDeg l v : ℝ) ≤ 2 * L := by
    rw [← Nat.cast_sum, sum_siteDeg]
    exact_mod_cast Nat.mul_le_mul_left 2 hl
  have hsum : (n : ℝ) * Real.exp (-(m * lam)) ≤ ∑ v, (((q : ℝ) ^ 2 + 1)⁻¹) ^ siteDeg l v := by
    refine le_trans ?_ (sum_le_sum fun v _ => htan (siteDeg l v))
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 : ∑ v, (1 + (m - (siteDeg l v : ℝ)) * lam) = n + (2 * L - ∑ v, (siteDeg l v : ℝ)) * lam := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hm]
      rw [mul_div_cancel₀ _ hnr.ne']
    rw [h1]
    have h2 := mul_nonneg (sub_nonneg.2 hdeg) hlam0.le
    linarith
  have hml : m * lam ≤ Real.log n / 2 - 9 / 2 := by
    have h1 := (lt_div_iff₀ (by positivity)).1 hL
    rw [hm, div_mul_eq_mul_div, div_le_iff₀ hnr]
    linarith
  have h22 : (22 : ℝ) ≤ Real.exp (9 / 2) := by
    have h1 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 4
    rw [← Real.exp_nat_mul] at h1
    have h2 : Real.exp ((4 : ℕ) * 1) ≤ Real.exp (9 / 2) := Real.exp_le_exp.2 (by norm_num)
    exact le_trans (by norm_num) (h1.trans h2)
  have hsqrt : (n : ℝ) * Real.exp (-(Real.log n / 2)) = Real.sqrt n := by
    have h1 : Real.sqrt n = Real.exp (Real.log n / 2) := by
      rw [← Real.log_sqrt hnr.le, Real.exp_log (Real.sqrt_pos.2 hnr)]
    rw [Real.exp_neg, ← h1, ← div_eq_mul_inv, Real.div_sqrt]
  refine le_trans ?_ hsum
  have h3 : Real.exp (-(Real.log n / 2)) * Real.exp (9 / 2) ≤ Real.exp (-(m * lam)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 hnr.le
  rw [← mul_assoc, hsqrt] at h4
  refine le_trans ?_ h4
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h22 (Real.sqrt_nonneg _)

end GateCount

/-! ## The theorems -/

/-- **Gate count from the error against parallel queries.** A random circuit whose schedules all have at most `L` gates
and whose weak `k`-error `WeakErrLe` is at most `1/4` (`k ≥ 2`) has `L ≥ n (log n − 9) / (4 log (q² + 1))`. -/
theorem gateCount_of_weakErrLe (n q k L : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (X : RandomSchedule n)
    (hlen : ∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) (hweak : WeakErrLe (randLaw q X) k (1 / 4)) :
    (n : ℝ) * (Real.log n - 9) / (4 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ L := by
  have : NeZero q := ⟨by omega⟩
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlam0 : 0 < Real.log ((q : ℝ) ^ 2 + 1) := Real.log_pos (by nlinarith only [hqr])
  by_cases hlog : Real.log n ≤ 9
  · refine le_trans ?_ (Nat.cast_nonneg L)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
      (by positivity)
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd (show Real.log n ≤ 9 by rw [h]; simp) hlog
    · exact h
  by_contra hcon
  rw [not_le] at hcon
  set P : (Fin n → Bool) → ℝ := fun s => X.mean fun l => signLaw (listState q l) s with hP
  set Q := signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) with hQ
  have htv : tv P Q ≤ 1 / 4 := tv_siteTest_le X (hweak 2 hk)
  have hsumP : ∀ A : Finset (Fin n → Bool), ∑ s ∈ A, P s = X.mean fun l => ∑ s ∈ A, signLaw (listState q l) s := by
    intro A
    simp only [hP, StrongDesign.RandomSchedule.mean, mul_sum]
    rw [sum_comm]
  have hP1 : ∑ s, P s = 1 := by
    rw [hsumP]
    exact RandomSchedule.mean_eq_const X fun _ _ => sum_signLaw (trace_listState _)
  have hQ1 : ∑ s, Q s = 1 := sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])
  have hPacc : 3 / 5 ≤ ∑ s ∈ accept n q, P s := by
    rw [hsumP]
    have h : ∀ ω, X.prob ω * (3 / 5) ≤ X.prob ω * ∑ s ∈ accept n q, signLaw (listState q (X.sched ω)) s := by
      intro ω
      by_cases h0 : X.prob ω = 0
      · rw [h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          (le_sum_accept hq hn _ (le_sum_pow_siteDeg hq hn _ (hlen ω h0) hcon)) (X.prob_nonneg ω)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun ω _ => h ω)
    rw [← sum_mul, X.sum_prob, one_mul]
  have h1 := sum_sub_le_tv hP1 hQ1 (accept n q)
  have h2 := sum_accept_haar_le (q := q) hq hn
  rw [← hQ] at h2
  linarith

/-- **Gate count.** A random circuit whose schedules all have at most `L` gates and that is a weak `1/4`-approximate
`k`-design (`k ≥ 2`) has `L ≥ n (log n − 9) / (4 log (q² + 1))`. -/
theorem gateCountLower : GateCountLower := fun n q k L hq hk X hlen hweak =>
  gateCount_of_weakErrLe n q k L hq hk X hlen (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) hweak)

/-- **Depth of random matchings from the error against parallel queries.** `T` layers of independent random maximum
matchings with weak `k`-error `WeakErrLe` at most `1/4` (`k ≥ 2`) have `T ≥ (log n − 9) / (2 log (q² + 1))`. -/
theorem matchingDepth_of_weakErrLe (n q k T : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hweak : WeakErrLe (matchLaw n q T) k (1 / 4)) : (Real.log n - 9) / (2 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ T := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlam0 : 0 < Real.log ((q : ℝ) ^ 2 + 1) := Real.log_pos (by nlinarith only [hqr])
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine le_trans ?_ (Nat.cast_nonneg T)
    rw [hn]
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  have hlen : ∀ σ : Fin T → Equiv.Perm (Fin n), (matchSched σ).length = T * (n / 2) := by
    intro σ
    simp [matchSched, matchLayer, List.length_flatten, Function.comp_def]
  rw [← randLaw_matchingSchedule] at hweak
  have h := gateCount_of_weakErrLe n q k (T * (n / 2)) hq hk (matchingSchedule n T) (fun σ _ => (hlen σ).le) hweak
  have h2 : ((T * (n / 2) : ℕ) : ℝ) ≤ T * n / 2 := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.cast_div_le) (Nat.cast_nonneg _)
  have h3 := h.trans h2
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)] at h3 ⊢
  refine le_of_mul_le_mul_left ?_ hnr
  linarith

/-- **Depth of random matchings.** `T` layers of independent random maximum matchings that form a weak
`1/4`-approximate `k`-design (`k ≥ 2`) have `T ≥ (log n − 9) / (2 log (q² + 1))`. -/
theorem matchingDepthLower : MatchingDepthLower := fun n q k T hq hk hweak =>
  matchingDepth_of_weakErrLe n q k T hq hk (ApproxDesign.weakErrLe_matchLaw_of_isWeakDesign (by omega) hweak)

end StrongKDesign

end
