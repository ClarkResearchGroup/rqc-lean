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

The test: input `|0…0⟩` on two copies, measure the swap of the two copies of every site, accept if the sum `X` of the
`n` signs is at least `n/q + g/2`. Here `g = n (1 − 1/q) e^{−x/2}`, and `x` is any number with
`4 L log((q²+1)/2) ≤ n x`, `L` the number of gates.

* A list of `L` gates has `𝔼X ≥ n/q + g` and `𝔼 e^{θX} ≤ exp(θ 𝔼X + θ² V)` with `V = n (q²+1)/(q (q−1))`
  (`Sign.lean`), so it is rejected with probability at most `e^{−g²/(16V)}`.
* Under Haar `𝔼 e^{θX} ≤ 2 exp(n (θ/q + θ²/2))` for `θ ≥ 0`, so the test accepts with probability at most
  `2 e^{−g²/(16V)}`.

Hence `1 − ε ≤ 3 e^{−g²/(16V)}`. This holds for every error `ε < 1` and also for a random schedule, because the test
does not depend on the schedule.

## Main results

* `tv_siteTest_le`: the error against parallel queries bounds the distance of the outcome laws of the site swap test.
* `le_sum_accept`, `sum_accept_haar_le`: the two acceptance probabilities.
* `one_sub_le_of_parErrLe`: `1 − ε ≤ 3 exp(−n (q−1)³ e^{−x} / (16 q (q²+1)))`.
* `gateCount_general`: `log n − log(16 q (q²+1) (q−1)⁻³ log(3/(1−ε))) ≤ (4L/n) log((q²+1)/2)`, for every error `ε < 1`
  and every fixed or random schedule with at most `L` gates.
* `gateCount_of_weakErrLe`, `matchingDepth_of_weakErrLe`: the case `ε = 1/4`, from the error against parallel queries.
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

/-! ## Three facts about finite laws -/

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

/-- The exponential Markov inequality for a finite law. -/
theorem sum_filter_le_exp {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (f : Ω → ℝ) {θ u : ℝ}
    (A : Finset Ω) (hA : ∀ x ∈ A, u ≤ θ * f x) :
    ∑ x ∈ A, P x ≤ Real.exp (-u) * ∑ x, Real.exp (θ * f x) * P x := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hP x)))
  have h0 : 0 ≤ -u + θ * f x := by linarith only [hA x hx]
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp h0) (hP x)
  rwa [one_mul, Real.exp_add, mul_assoc] at h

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

theorem sum_chiB_listState (hq : 2 ≤ q) (l : List (Edge n)) (B : Finset (Fin n)) :
    ∑ s, chiB B (patSet s) * signLaw (listState q l) s = pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse B := by
  have h := trace_wallOp_listState hq l.reverse B
  rw [List.reverse_reverse] at h
  rw [sum_chiB_signLaw]
  exact h

/-- The exponential moment of the sum of the signs is a combination of the means of the products of signs. -/
theorem sum_exp_siteSum (P : (Fin n → Bool) → ℝ) (θ : ℝ) :
    ∑ s, Real.exp (θ * siteSum (patSet s)) * P s = ∑ A : Finset (Fin n),
      Real.sinh θ ^ A.card * Real.cosh θ ^ (n - A.card) * ∑ s, chiB A (patSet s) * P s := by
  simp only [exp_siteSum, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => sum_congr rfl fun s _ => mul_assoc _ _ _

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

/-! ## The exponential moment under Haar -/

omit [NeZero q] in
theorem cosh_add_sinh_div_le (hq : 2 ≤ q) (θ : ℝ) :
    Real.cosh θ + Real.sinh θ / q ≤ Real.exp (θ / q + θ ^ 2 / 2) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 ≤ 1 / (q : ℝ) := by positivity
  have h1 : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith only [hqr])).2 (by linarith only [hqr])
  have h2 := Rqc.bernoulli_mgf_le (p := (1 + 1 / (q : ℝ)) / 2) (by linarith only [h0]) (by linarith only [h1]) (2 * θ)
  have h3 : Real.exp (-θ) * Real.exp (2 * θ) = Real.exp θ := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.cosh θ + Real.sinh θ / q
      = Real.exp (-θ) * (1 - (1 + 1 / (q : ℝ)) / 2 + (1 + 1 / (q : ℝ)) / 2 * Real.exp (2 * θ)) := by
        rw [Real.cosh_eq, Real.sinh_eq]
        linear_combination (-((1 + 1 / (q : ℝ)) / 2)) * h3
    _ ≤ Real.exp (-θ) * Real.exp (2 * θ * ((1 + 1 / (q : ℝ)) / 2) + (2 * θ) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (θ / q + θ ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **The exponential moment of the sum of the signs under Haar.** -/
theorem haar_exp_siteSum_le (hq : 2 ≤ q) (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ s, Real.exp (θ * siteSum (patSet s)) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤
      2 * Real.exp (n * (θ / q + θ ^ 2 / 2)) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hN : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq0 n
  rw [sum_exp_siteSum]
  simp only [haar_mean hq hn]
  have hS : 0 ≤ Real.sinh θ := Real.sinh_nonneg_iff.2 hθ
  have hC : 0 < Real.cosh θ := Real.cosh_pos θ
  have hCS : 0 ≤ Real.cosh θ - Real.sinh θ := by
    have h : Real.cosh θ - Real.sinh θ = Real.exp (-θ) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    rw [h]
    exact (Real.exp_pos _).le
  have hK := cosh_add_sinh_div_le hq θ
  generalize Real.sinh θ = S at *
  generalize Real.cosh θ = C at *
  -- the sum over all sets
  have h1 : ∑ A : Finset (Fin n), S ^ A.card * C ^ (n - A.card) * haarSwap n q A.card =
      ((q * S + C) ^ n + (S + q * C) ^ n) / ((q : ℝ) ^ n + 1) := by
    have h2 : ∀ A : Finset (Fin n), S ^ A.card * C ^ (n - A.card) * haarSwap n q A.card =
        ((q * S) ^ A.card * C ^ (n - A.card) + S ^ A.card * (q * C) ^ (n - A.card)) / ((q : ℝ) ^ n + 1) := by
      intro A
      have hA : A.card ≤ n := by simpa using card_le_univ A
      have h3 : (q : ℝ) ^ n / (q : ℝ) ^ A.card = (q : ℝ) ^ (n - A.card) := by
        rw [pow_sub₀ _ hq0.ne' hA, div_eq_mul_inv]
      rw [haarSwap, h3, mul_pow, mul_pow]
      ring
    simp only [h2]
    rw [← sum_div, sum_add_distrib, Fin.sum_pow_mul_eq_add_pow, Fin.sum_pow_mul_eq_add_pow]
  -- both terms are at most `(q K)^n`, `K = cosh θ + sinh θ / q`
  have h4 : S + q * C = q * (C + S / q) := by
    have h : S / q * q = S := div_mul_cancel₀ _ hq0.ne'
    linear_combination (-1 : ℝ) * h
  have h5 : q * S + C ≤ S + q * C := by
    have h := mul_nonneg (show 0 ≤ (q : ℝ) - 1 by linarith only [hqr]) hCS
    linarith only [h]
  have h6 : (q * S + C) ^ n ≤ (S + q * C) ^ n :=
    pow_le_pow_left₀ (add_nonneg (mul_nonneg hq0.le hS) hC.le) h5 n
  have h7 : 0 ≤ (C + S / q) ^ n := pow_nonneg (add_nonneg hC.le (div_nonneg hS hq0.le)) n
  have h8 : (S + q * C) ^ n = (q : ℝ) ^ n * (C + S / q) ^ n := by rw [h4, mul_pow]
  have h9 : (C + S / q) ^ n ≤ Real.exp (n * (θ / q + θ ^ 2 / 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (add_nonneg hC.le (div_nonneg hS hq0.le)) hK n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 zero_le_two)
  rw [h1, div_le_iff₀ (add_pos hN one_pos)]
  rw [h8] at h6 ⊢
  linarith only [h6, h7]

/-! ## The two acceptance probabilities -/

/-- The accepted outcomes: the sum of the signs is at least `n/q + g/2`. -/
def accept (n q : ℕ) (g : ℝ) : Finset (Fin n → Bool) :=
  univ.filter fun s => n / q + g / 2 ≤ siteSum (patSet s)

/-- Under Haar the test accepts with probability at most `2 e^{−g²/(16V)}`, for every `V ≥ n/2`. -/
theorem sum_accept_haar_le (hq : 2 ≤ q) (hn : 1 ≤ n) {g V : ℝ} (hg : 0 ≤ g) (hV : (n : ℝ) ≤ 2 * V) :
    ∑ s ∈ accept n q g, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤ 2 * Real.exp (-(g ^ 2 / (16 * V))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ : 0 ≤ g / (2 * n) := by positivity
  have h1 := sum_filter_le_exp (P := signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))))
    (signLaw_nonneg ((isCondExp_haarCE 2 0 Unit).posSemidef _ (posSemidef_pure (zeroTwo n q))))
    (fun s => siteSum (patSet s)) (θ := g / (2 * n)) (u := g / (2 * n) * (n / q + g / 2)) (accept n q g)
    fun s hs => mul_le_mul_of_nonneg_left (mem_filter.1 hs).2 hθ
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (haar_exp_siteSum_le hq hn hθ) (Real.exp_pos _).le)
  refine h2.trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  have h3 : -(g / (2 * n) * (n / q + g / 2)) + n * (g / (2 * n) / q + (g / (2 * n)) ^ 2 / 2) = -(g ^ 2 / (8 * n)) := by
    linear_combination (g ^ 2 * (n : ℝ)⁻¹ / 8) * mul_inv_cancel₀ hn0.ne'
  have h4 : g ^ 2 / (16 * V) ≤ g ^ 2 / (8 * n) :=
    div_le_div_of_nonneg_left (sq_nonneg g) (by linarith only [hn0]) (by linarith only [hV])
  rw [h3]
  linarith only [h4]

/-- A list of gates for which the mean `m` of the sum of the signs has `m ≥ n/q + g` and `n − m ≤ (1 − 2a) V` is
accepted with probability at least `1 − e^{−g²/(16V)}`. -/
theorem le_sum_accept (hq : 2 ≤ q) (l : List (Edge n)) {g V : ℝ} (hg : 0 ≤ g) (hV : 0 < V)
    (hm : n / q + g ≤ evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse siteSum)
    (hW : n - evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse siteSum ≤ V * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)))) :
    1 - Real.exp (-(g ^ 2 / (16 * V))) ≤ ∑ s ∈ accept n q g, signLaw (listState q l) s := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set a : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 / 2 := by
    rw [ha, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hqr]
  set m := evL a l.reverse siteSum with hmdef
  set θ : ℝ := g / (4 * V) with hθdef
  have hθ : 0 ≤ θ := div_nonneg hg (by linarith only [hV])
  -- the exponential moment
  have hmgf : ∑ s, Real.exp (-θ * siteSum (patSet s)) * signLaw (listState q l) s ≤
      Real.exp (-θ * m + θ ^ 2 * V) := by
    rw [sum_exp_siteSum]
    simp only [sum_chiB_listState hq]
    rw [← ha, ← evL_exp_siteSum_eq]
    refine (evL_exp_siteSum_le ha0 ha1 (-θ) l.reverse).trans (Real.exp_le_exp.2 ?_)
    have h1 : (n - m) / (1 - 2 * a) ≤ V := (div_le_iff₀ (by linarith only [ha1])).2 hW
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg θ)
    rw [neg_sq, ← hmdef]
    linarith only [h2]
  -- Markov's inequality for the rejected outcomes
  have h3 := sum_filter_le_exp (P := signLaw (listState q l)) (signLaw_nonneg (posSemidef_listState _))
    (fun s => siteSum (patSet s)) (θ := -θ) (u := -θ * (n / q + g / 2)) (accept n q g)ᶜ fun s hs => by
      have h : siteSum (patSet s) < n / q + g / 2 := by simpa [accept] using hs
      exact mul_le_mul_of_nonpos_left h.le (neg_nonpos.2 hθ)
  have h4 := h3.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
  rw [← Real.exp_add] at h4
  have h5 : -(-θ * (n / q + g / 2)) + (-θ * m + θ ^ 2 * V) ≤ -(g ^ 2 / (16 * V)) := by
    have h6 := mul_le_mul_of_nonneg_left hm hθ
    have h7 : θ * g / 2 - θ ^ 2 * V = g ^ 2 / (16 * V) := by
      rw [hθdef]
      linear_combination (-(g ^ 2 * V⁻¹ / 16)) * mul_inv_cancel₀ hV.ne'
    linarith only [h6, h7]
  have h8 := h4.trans (Real.exp_le_exp.2 h5)
  have h9 := sum_add_sum_compl (accept n q g) (signLaw (listState q l))
  rw [sum_signLaw (trace_listState l)] at h9
  linarith only [h8, h9]

/-! ## Few gates -/

/-- The exponent `n (q−1)³ e^{−x} / (16 q (q²+1))` in the bound for the error. -/
def gateExp (n q : ℕ) (x : ℝ) : ℝ :=
  n * ((q : ℝ) - 1) ^ 3 / (16 * q * ((q : ℝ) ^ 2 + 1)) * Real.exp (-x)

private theorem gateExp_arith {n q : ℝ} (hn : n ≠ 0) (hq : q ≠ 0) (p D X : ℝ) :
    (n * (p / q)) ^ 2 * X / (16 * (n * D / (q * p))) = n * p ^ 3 / (16 * q * D) * X := by
  have h : 16 * (n * D / (q * p)) = 16 * (n * D) / (q * p) := (mul_div_assoc _ _ _).symm
  rw [h, div_div_eq_mul_div]
  linear_combination (n * p ^ 3 * q⁻¹ * D⁻¹ * X / 16 * (q * q⁻¹)) * mul_inv_cancel₀ hn +
    (n * p ^ 3 * q⁻¹ * D⁻¹ * X / 16) * mul_inv_cancel₀ hq

/-- **The test separates few gates from Haar.** One set of outcomes has probability at most `2 e^{−E}` under Haar, and
at least `1 − e^{−E}` for every list of `L` gates with `4 L log((q²+1)/2) ≤ n x`; here `E = gateExp n q x`. -/
theorem exists_accept (hq : 2 ≤ q) (hn : 1 ≤ n) (x : ℝ) : ∃ A : Finset (Fin n → Bool),
    ∑ s ∈ A, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤ 2 * Real.exp (-gateExp n q x) ∧
    ∀ l : List (Edge n), 4 * l.length * Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ n * x →
      1 - Real.exp (-gateExp n q x) ≤ ∑ s ∈ A, signLaw (listState q l) s := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hq1 : 0 < (q : ℝ) - 1 := by linarith only [hqr]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  have hinv : 1 / (q : ℝ) ≤ 1 := (div_le_one hq0).2 (by linarith only [hqr])
  set g : ℝ := n * (1 - 1 / q) * Real.exp (-(x / 2)) with hgdef
  set V : ℝ := n * ((q : ℝ) ^ 2 + 1) / (q * ((q : ℝ) - 1)) with hVdef
  have hg : 0 ≤ g := mul_nonneg (mul_nonneg hn0.le (sub_nonneg.2 hinv)) (Real.exp_pos _).le
  have hV : 0 < V := div_pos (mul_pos hn0 hD) (mul_pos hq0 hq1)
  have hnV : (n : ℝ) ≤ 2 * V := by
    have h : (n : ℝ) ≤ V := by
      rw [hVdef, le_div_iff₀ (mul_pos hq0 hq1)]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hq0]) hn0.le
    linarith only [h, hV]
  have hE : g ^ 2 / (16 * V) = gateExp n q x := by
    have h1 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 : (1 : ℝ) - 1 / q = (q - 1) / q := by rw [sub_div, div_self hq0.ne']
    rw [hgdef, hVdef, gateExp, mul_pow, h1, h2]
    exact gateExp_arith hn0.ne' hq0.ne' _ _ _
  rw [← hE]
  refine ⟨accept n q g, sum_accept_haar_le hq hn hg hnV, fun l hl => ?_⟩
  have hm : n / q + g ≤ evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse siteSum :=
    le_evL_siteSum hqr hn l.reverse (x := x) (by rwa [List.length_reverse])
  refine le_sum_accept hq l hg hV hm ?_
  have h3 : V * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) = n - n / q := by
    have h4 : ((q : ℝ) ^ 2 + 1) * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) = ((q : ℝ) - 1) ^ 2 := by
      linear_combination (-2 : ℝ) * mul_div_cancel₀ (q : ℝ) hD.ne'
    rw [hVdef, div_mul_eq_mul_div, mul_assoc, h4, div_eq_iff (mul_pos hq0 hq1).ne']
    linear_combination ((q : ℝ) - 1) * div_mul_cancel₀ (n : ℝ) hq0.ne'
  rw [h3]
  linarith only [hm, hg]

/-- **The error after few gates.** If the schedules of a random circuit have at most `n x / (4 log((q²+1)/2))` gates,
its error `ε` against two parallel queries satisfies `1 − ε ≤ 3 e^{−E}`, `E = gateExp n q x`. -/
theorem one_sub_le_of_parErrLe (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n) {x ε : ℝ}
    (hlen : ∀ ω, X.prob ω ≠ 0 → 4 * (X.sched ω).length * Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ n * x)
    (herr : ParErrLe (randLaw q X) 2 0 ε) : 1 - ε ≤ 3 * Real.exp (-gateExp n q x) := by
  obtain ⟨A, hA1, hA2⟩ := exists_accept (n := n) (q := q) hq hn x
  set P : (Fin n → Bool) → ℝ := fun s => X.mean fun l => signLaw (listState q l) s with hP
  set Q := signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) with hQ
  have htv : tv P Q ≤ ε := tv_siteTest_le X herr
  have hsumP : ∀ A : Finset (Fin n → Bool), ∑ s ∈ A, P s = X.mean fun l => ∑ s ∈ A, signLaw (listState q l) s := by
    intro A
    simp only [hP, StrongDesign.RandomSchedule.mean, mul_sum]
    rw [sum_comm]
  have hP1 : ∑ s, P s = 1 := by
    rw [hsumP]
    exact RandomSchedule.mean_eq_const X fun _ _ => sum_signLaw (trace_listState _)
  have hQ1 : ∑ s, Q s = 1 := sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])
  have hPacc : 1 - Real.exp (-gateExp n q x) ≤ ∑ s ∈ A, P s := by
    rw [hsumP]
    have h : ∀ ω, X.prob ω * (1 - Real.exp (-gateExp n q x)) ≤
        X.prob ω * ∑ s ∈ A, signLaw (listState q (X.sched ω)) s := by
      intro ω
      by_cases h0 : X.prob ω = 0
      · rw [h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hA2 _ (hlen ω h0)) (X.prob_nonneg ω)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun ω _ => h ω)
    rw [← sum_mul, X.sum_prob, one_mul]
  have h1 := sum_sub_le_tv hP1 hQ1 A
  linarith only [h1, htv, hPacc, hA1]

end GateCount

/-! ## The theorems -/

/-- **Gate count for every error below `1`.** A random circuit whose schedules all have at most `L` gates and whose
error against two parallel queries is at most `ε < 1` has
`log n − log(16 q (q² + 1) (q − 1)⁻³ log(3/(1 − ε))) ≤ (4L/n) log((q² + 1)/2)`. -/
theorem gateCount_general (n q L : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n) {ε : ℝ} (hε : ε < 1)
    (hlen : ∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) (herr : ParErrLe (randLaw q X) 2 0 ε) :
    Real.log n - Real.log (16 * q * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 3 * Real.log (3 / (1 - ε))) ≤
      4 * L / n * Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
  have : NeZero q := ⟨by omega⟩
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hq1 : 0 < ((q : ℝ) - 1) ^ 3 := pow_pos (by linarith only [hqr]) 3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := Real.log_pos (by nlinarith only [hqr])
  set lam := Real.log (((q : ℝ) ^ 2 + 1) / 2)
  set x : ℝ := 4 * L / n * lam with hx
  have hnx : (n : ℝ) * x = 4 * L * lam := by
    rw [hx, ← mul_assoc, mul_div_cancel₀ _ hn0.ne']
  have h1 : 1 - ε ≤ 3 * Real.exp (-GateCount.gateExp n q x) := by
    refine one_sub_le_of_parErrLe hq hn X (fun ω h0 => ?_) herr
    rw [hnx]
    have h : ((X.sched ω).length : ℝ) ≤ L := by exact_mod_cast hlen ω h0
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) hlam.le
  have hγ : 0 < 1 - ε := sub_pos.2 hε
  set C : ℝ := 16 * q * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 3 with hC
  have hC0 : 0 < C := div_pos (by positivity) hq1
  -- the exponent is at most `log (3/(1-ε))`
  have h2 : GateCount.gateExp n q x ≤ Real.log (3 / (1 - ε)) := by
    have h := Real.log_le_log hγ h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    rw [Real.log_div (by norm_num) hγ.ne']
    linarith only [h]
  have h3 : GateCount.gateExp n q x = n / C * Real.exp (-x) := by
    rw [GateCount.gateExp, hC, div_div_eq_mul_div]
  have h4 : 0 < GateCount.gateExp n q x := by
    rw [h3]
    exact mul_pos (div_pos hn0 hC0) (Real.exp_pos _)
  have h5 : (n : ℝ) ≤ C * Real.log (3 / (1 - ε)) * Real.exp x := by
    have h6 : (n : ℝ) = C * GateCount.gateExp n q x * Real.exp x := by
      have h7 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h8 : C * (n / C) = n := mul_div_cancel₀ _ hC0.ne'
      rw [h3]
      linear_combination (-(C * (n / C))) * h7 - h8
    refine h6.le.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0.le) (Real.exp_pos _).le
  have h9 := Real.log_le_log hn0 h5
  rw [Real.log_mul (mul_pos hC0 (h4.trans_le h2)).ne' (Real.exp_pos _).ne', Real.log_exp] at h9
  linarith only [h9]

/-- **Gate count from the error against parallel queries.** A random circuit whose schedules all have at most `L` gates
and whose weak `k`-error `WeakErrLe` is at most `1/4` (`k ≥ 2`) has `L ≥ n (log n − 9) / (4 log((q² + 1)/2))`. -/
theorem gateCount_of_weakErrLe (n q k L : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (X : RandomSchedule n)
    (hlen : ∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) (hweak : WeakErrLe (randLaw q X) k (1 / 4)) :
    (n : ℝ) * (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ L := by
  rcases Nat.eq_zero_or_pos n with h | hn
  · rw [h, Nat.cast_zero, zero_mul, zero_div]
    exact Nat.cast_nonneg L
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := Real.log_pos (by nlinarith only [hqr])
  have hq1 : 0 < ((q : ℝ) - 1) ^ 3 := pow_pos (by linarith only [hqr]) 3
  have h1 := gateCount_general n q L hq hn X (by norm_num) hlen (hweak 2 hk)
  -- the constant is at most `e⁹`
  have h2 : 16 * q * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 3 ≤ 160 := by
    rw [div_le_iff₀ hq1]
    obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ (q : ℝ) = u + 2 := ⟨q - 2, by linarith only [hqr], by ring⟩
    rw [hu]
    have h : 160 * (u + 2 - 1) ^ 3 - 16 * (u + 2) * ((u + 2) ^ 2 + 1) = 144 * u ^ 3 + 384 * u ^ 2 + 272 * u := by ring
    have h' : 0 ≤ 144 * u ^ 3 + 384 * u ^ 2 + 272 * u := by positivity
    linarith only [h, h']
  have h3 : Real.log (3 / (1 - 1 / 4)) ≤ 3 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (le_of_eq (by norm_num))
  have h4 : 0 < Real.log (3 / (1 - 1 / 4)) := Real.log_pos (by norm_num)
  have h5 : 0 < 16 * q * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 3 := div_pos (by positivity) hq1
  have h6 : Real.log (16 * q * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 3 * Real.log (3 / (1 - 1 / 4))) ≤ 9 := by
    have h7 : 16 * q * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 3 * Real.log (3 / (1 - 1 / 4)) ≤ Real.exp 9 := by
      have h8 : (2.7 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 :=
        pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 9
      have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h9]
      refine le_trans (mul_le_mul h2 h3 h4.le (by norm_num)) (le_trans (by norm_num) h8)
    exact (Real.log_le_log (mul_pos h5 h4) h7).trans_eq (Real.log_exp 9)
  rw [div_le_iff₀ (mul_pos (by norm_num) hlam)]
  have h10 : Real.log n - 9 ≤ 4 * L / n * Real.log (((q : ℝ) ^ 2 + 1) / 2) := by linarith only [h1, h6]
  have h11 := mul_le_mul_of_nonneg_left h10 hn0.le
  rw [← mul_assoc, mul_div_cancel₀ _ hn0.ne'] at h11
  linarith only [h11]

/-- **Gate count.** A random circuit whose schedules all have at most `L` gates and that is a weak `1/4`-approximate
`k`-design (`k ≥ 2`) has `L ≥ n (log n − 9) / (4 log((q² + 1)/2))`. -/
theorem gateCountLower : GateCountLower := fun n q k L hq hk X hlen hweak =>
  gateCount_of_weakErrLe n q k L hq hk X hlen (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) hweak)

/-- **Depth of random matchings from the error against parallel queries.** `T` layers of independent random maximum
matchings with weak `k`-error `WeakErrLe` at most `1/4` (`k ≥ 2`) have `T ≥ (log n − 9) / (2 log((q² + 1)/2))`. -/
theorem matchingDepth_of_weakErrLe (n q k T : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hweak : WeakErrLe (matchLaw n q T) k (1 / 4)) :
    (Real.log n - 9) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlam0 : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := Real.log_pos (by nlinarith only [hqr])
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
`1/4`-approximate `k`-design (`k ≥ 2`) have `T ≥ (log n − 9) / (2 log((q² + 1)/2))`. -/
theorem matchingDepthLower : MatchingDepthLower := fun n q k T hq hk hweak =>
  matchingDepth_of_weakErrLe n q k T hq hk (ApproxDesign.weakErrLe_matchLaw_of_isWeakDesign (by omega) hweak)

end StrongKDesign

end
