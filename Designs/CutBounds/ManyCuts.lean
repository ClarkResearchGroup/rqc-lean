import Designs.CutBounds.OneCut
import Designs.CutBounds.SiteTest
import Designs.Graphs.CutClasses

/-!
# Lower bound for `k = 2` designs from many disjoint cuts

Input `|0…0⟩` on two copies of the register, measurement of the swaps of the two copies of every single site, outcome a
set `D` of sites with sign `−1` (`SiteTest.lean`). The statistic is `X = ∑ᵢ chiB (B i) D` for `r` disjoint nonempty
proper sets `B i`; accept if `X ≥ H + 4√r`, where `H` is the mean of `X` under Haar.

* Under Haar the variance of `X` is at most `5r`, so the test accepts with probability at most `5/16`.
* Condition on the gates, and let `N` be the number of sets `B i` that no gate crosses. No gate changes the swap on such
  a set, so its mean is `1`, while the Haar mean is at most `4/5`; the means of the other sets are at least the Haar
  means. Hence `𝔼X ≥ H + N/5`. If `N ≥ 50√r`, then `𝔼X ≥ H + 10√r`, and by the exponential tail bound for a fixed list
  of gates the test rejects with probability at most `e^{−9/5} ≤ 5/14`.
* So an error of at most `1/4` forces `P(N ≥ 50√r) ≤ 7/8` (`sum_prob_uncrossed_le`, for every random schedule).
* For independent random edges `𝔼N = ∑ᵢ (1 − |∂B i|/E)^T`, and the variance of `N` is at most `2r`, because an edge
  crosses at most two of the sets (`sum_prob_few_le`). So `𝔼N ≤ 60√r`.

## Main results

* `manyCuts_lower`: if `T` gates on random edges of `G` have sector-`(2, 0)` error at most `1/4` and
  there are `r` disjoint nonempty proper sets of sites with at most `b` boundary edges each, then
  `T ≥ (E/(4b)) (log r − 9)`.
* `lowDegree_lower`: the case of one-site sets. If every site of `F` has degree at most `d`, then
  `T ≥ (E/(4d)) (log |F| − 9)`; `lowDegree_lower_maxDeg` for `F` the set of all sites.
* `classes_log_le`: `(E/κ) log r_κ ≤ 16 T + 10 E/κ` for the number `r_κ` of classes at cut level `κ`.
-/

open Matrix StrongDesign
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open ScaleChain SetChain

variable {n q : ℕ}

/-! ## The variance under Haar -/

theorem chiB_mul_chiB (A B D : Finset (Fin n)) : chiB A D * chiB B D = chiB (symmDiff A B) D := by
  have h : ∀ A : Finset (Fin n), chiB A D = ∏ x, if x ∈ A then sgn D x else 1 := fun A => by
    rw [Finset.prod_ite_mem, Finset.univ_inter, chiB]
  rw [h, h, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, sgn_mul_self]

theorem sq_sum_chiB {ι : Type*} [Fintype ι] (B : ι → Finset (Fin n)) (D : Finset (Fin n)) :
    (∑ i, chiB (B i) D) ^ 2 = ∑ p : ι × ι, chiB (symmDiff (B p.1) (B p.2)) D := by
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => chiB_mul_chiB _ _ _

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem haarSwap_zero : haarSwap n q 0 = 1 := by
  have : (q : ℝ) ^ n + 1 ≠ 0 := by positivity
  rw [haarSwap, pow_zero, div_one, add_comm, div_self this]

/-- The covariance of two disjoint sets. -/
theorem haarSwap_cov_le (hq : 2 ≤ q) (a b : ℕ) :
    haarSwap n q (a + b) - haarSwap n q a * haarSwap n q b ≤ (q : ℝ) ^ (a + b) / (q : ℝ) ^ n := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hu : (1 : ℝ) ≤ (q : ℝ) ^ a := one_le_pow₀ hq1
  have hv : (1 : ℝ) ≤ (q : ℝ) ^ b := one_le_pow₀ hq1
  have hN : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ hq1
  rw [haarSwap, haarSwap, haarSwap, pow_add]
  generalize (q : ℝ) ^ a = u at *
  generalize (q : ℝ) ^ b = v at *
  generalize (q : ℝ) ^ n = N at *
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : (u * v + N / (u * v)) / (N + 1) - (u + N / u) / (N + 1) * ((v + N / v) / (N + 1)) =
      N * ((u - 1 / u) * (v - 1 / v)) / (N + 1) ^ 2 := by
    field_simp
    ring
  have hu1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu
  have hv1 : 1 / v ≤ 1 := by rw [div_le_one hv0]; exact hv
  have hu2 : 0 < 1 / u := by positivity
  have hv2 : 0 < 1 / v := by positivity
  have h2 : (u - 1 / u) * (v - 1 / v) ≤ u * v :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hu0.le
  rw [h1, div_le_div_iff₀ (by positivity) hN0]
  have h3 : N * N ≤ (N + 1) ^ 2 := by nlinarith only [hN0]
  calc N * ((u - 1 / u) * (v - 1 / v)) * N = (u - 1 / u) * (v - 1 / v) * (N * N) := by ring
    _ ≤ u * v * (N * N) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ u * v * (N + 1) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Two of `r` disjoint nonempty sets have at most `n − r + 2` sites together. -/
theorem card_add_card_add_le {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)} (hne : ∀ i, (B i).Nonempty)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {i j : ι} (hij : i ≠ j) :
    (B i).card + (B j).card + Fintype.card ι ≤ n + 2 := by
  classical
  have h1 : ∑ k, (B k).card ≤ n := by
    rw [← Finset.card_biUnion fun i _ j _ hij => hB i j hij]
    simpa using Finset.card_le_univ (Finset.univ.biUnion B)
  have h2 : ∀ k, (if k = i then (B i).card - 1 else 0) + (if k = j then (B j).card - 1 else 0) + 1 ≤ (B k).card := by
    intro k
    have h3 := (hne k).card_pos
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, ite_eq_right hij]
      omega
    · by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_right hki, ite_eq_left rfl]
        omega
      · rw [ite_eq_right hki, ite_eq_right hkj]
        omega
  have h3 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k).trans h1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at h3
  have h4 := (hne i).card_pos
  have h5 := (hne j).card_pos
  omega

/-- The variance under Haar is at most `5 r`. -/
theorem haar_variance_aux {ι : Type*} [Fintype ι] (hq : 2 ≤ q) {B : ι → Finset (Fin n)}
    (hne : ∀ i, (B i).Nonempty) (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∑ p : ι × ι, haarSwap n q (symmDiff (B p.1) (B p.2)).card - (∑ i, haarSwap n q (B i).card) ^ 2 ≤
      5 * Fintype.card ι := by
  classical
  set r := Fintype.card ι with hr
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : ∀ p : ι × ι, haarSwap n q (symmDiff (B p.1) (B p.2)).card -
      haarSwap n q (B p.1).card * haarSwap n q (B p.2).card ≤ (if p.1 = p.2 then 1 else 0) + 4 / (2 : ℝ) ^ r := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, haarSwap_zero, ite_eq_left rfl]
      have h2 := mul_self_nonneg (haarSwap n q (B i).card)
      have h3 : (0 : ℝ) ≤ 4 / 2 ^ r := by positivity
      dsimp only
      linarith
    · dsimp only
      rw [(hB i j hij).symmDiff_eq_sup, Finset.sup_eq_union, Finset.card_union_of_disjoint (hB i j hij),
        ite_eq_right hij, zero_add]
      refine (haarSwap_cov_le hq _ _).trans ?_
      have hc := card_add_card_add_le hne hB hij
      have hr2 : 2 ≤ r := by
        rw [hr]
        exact Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr2
      rw [div_le_div_iff₀ (by positivity) (by positivity), hm, pow_add (2 : ℝ) 2 m]
      have h2 : (2 : ℝ) ^ m ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hqr m
      have h3 : (q : ℝ) ^ ((B i).card + (B j).card + m) ≤ (q : ℝ) ^ n :=
        pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_add _ _ m] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (q : ℝ) ^ ((B i).card + (B j).card) by positivity)
      linarith
  have h2 : (∑ i, haarSwap n q (B i).card) ^ 2 =
      ∑ p : ι × ι, haarSwap n q (B p.1).card * haarSwap n q (B p.2).card := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [h2, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  have h3 : ∑ p : ι × ι, (if p.1 = p.2 then (1 : ℝ) else 0) = r := by
    rw [Fintype.sum_prod_type]
    simp [hr]
  have h4 : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [Finset.sum_add_distrib, h3, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, ← hr]
  push_cast
  have h5 : (r : ℝ) * r * (4 / 2 ^ r) ≤ 4 * r := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) r)
    linarith
  linarith

/-! ## The sets that no gate crosses -/

section Uncrossed

open Finset GateCount

/-- `1` if the edge `e` crosses the set `A`, else `0`. -/
def crossI (A : Finset (Fin n)) (e : Edge n) : ℝ := if IsConflict A e then 1 else 0

theorem crossI_nonneg (A : Finset (Fin n)) (e : Edge n) : 0 ≤ crossI A e := by
  unfold crossI
  split_ifs <;> norm_num

theorem crossI_le_one (A : Finset (Fin n)) (e : Edge n) : crossI A e ≤ 1 := by
  unfold crossI
  split_ifs <;> norm_num

/-- An edge crosses at most two of the disjoint sets. -/
theorem sum_crossI_le {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)}
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (e : Edge n) : ∑ i, crossI (B i) e ≤ 2 := by
  have h : ∀ i, crossI (B i) e ≤ (if e.1.1 ∈ B i then (1 : ℝ) else 0) + (if e.1.2 ∈ B i then (1 : ℝ) else 0) := by
    intro i
    unfold crossI IsConflict
    by_cases h1 : e.1.1 ∈ B i <;> by_cases h2 : e.1.2 ∈ B i <;> norm_num [h1, h2]
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib]
  linarith only [sum_ite_mem_le_one hB e.1.1, sum_ite_mem_le_one hB e.1.2]

/-- `1` if no gate of `l` crosses the set `A`, else `0`. -/
def uncrossed (l : List (Edge n)) (A : Finset (Fin n)) : ℝ := (l.map fun e => 1 - crossI A e).prod

theorem uncrossed_ofFn {T : ℕ} (S : Fin T → Edge n) (A : Finset (Fin n)) :
    uncrossed (List.ofFn S) A = ∏ t, (1 - crossI A (S t)) := by
  rw [uncrossed, List.map_ofFn, List.prod_ofFn]
  rfl

theorem uncrossed_reverse (l : List (Edge n)) (A : Finset (Fin n)) : uncrossed l.reverse A = uncrossed l A := by
  unfold uncrossed
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ih]
    exact mul_comm _ _

/-- For every list of gates the mean of the swap on `A` exceeds the Haar mean by at least `1 − 2a`, `a = q/(q²+1)`, if
no gate crosses `A`, and by at least `0` otherwise. -/
theorem uncrossed_mul_le (hq : 2 ≤ q) (hn : 1 ≤ n) {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ univ)
    (r : List (Edge n)) : (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) * uncrossed r A ≤
      pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r A - haarSwap n q A.card := by
  induction r with
  | nil =>
    have hAn : A.card < n := by simpa using (Finset.card_lt_iff_ne_univ A).2 hA'
    have h := haarSwap_le hq hA.card_pos hAn
    rw [mul_div_assoc] at h
    have h1 : uncrossed ([] : List (Edge n)) A = 1 := by simp [uncrossed]
    rw [h1]
    show _ ≤ 1 - haarSwap n q A.card
    linarith only [h]
  | cons e r ih =>
    have h1 : uncrossed (e :: r) A = (1 - crossI A e) * uncrossed r A := by
      simp only [uncrossed, List.map_cons, List.prod_cons]
    have h2 : ∀ C : Finset (Fin n), 0 ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r C - haarSwap n q C.card :=
      fun C => sub_nonneg.2 (haarSwap_le_pull hq hn r C)
    rw [h1, pull_cons_sub hq hn, gateOp, crossI]
    by_cases hc : IsConflict A e
    · rw [ite_eq_left hc, ite_eq_left hc, sub_self, zero_mul, mul_zero]
      exact mul_nonneg (by positivity) (add_nonneg (h2 _) (h2 _))
    · rw [ite_eq_right hc, ite_eq_right hc, sub_zero, one_mul]
      exact ih

/-! ## The number of uncrossed sets for independent edges -/

theorem sum_prod_mul_prod {E : Type*} [Fintype E] (w f : E → ℝ) (T : ℕ) :
    ∑ S : Fin T → E, (∏ t, f (S t)) * ∏ t, w (S t) = (∑ e, f e * w e) ^ T := by
  rw [Fintype.sum_pow]
  exact sum_congr rfl fun S _ => prod_mul_distrib.symm

theorem pow_sub_pow_le_geom {a b M z : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (haM : a ≤ M) (hb : b ≤ 1) (hz : 0 ≤ z)
    (hab : a - b ≤ z) (T : ℕ) : a ^ T - b ^ T ≤ z * ∑ s ∈ range T, M ^ s := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 : z * ∑ s ∈ range (T + 1), M ^ s = M * (z * ∑ s ∈ range T, M ^ s) + z := by
      rw [sum_range_succ', sum_congr rfl fun s _ => pow_succ M s, ← sum_mul, pow_zero]
      ring
    have h2 : a ^ (T + 1) - b ^ (T + 1) = a * (a ^ T - b ^ T) + b ^ T * (a - b) := by ring
    have hG : 0 ≤ z * ∑ s ∈ range T, M ^ s :=
      mul_nonneg hz (sum_nonneg fun s _ => pow_nonneg (ha.trans haM) s)
    have h3 := (mul_le_mul_of_nonneg_left ih ha).trans (mul_le_mul_of_nonneg_right haM hG)
    have h4 := (mul_le_mul_of_nonneg_left hab (pow_nonneg hb0 T)).trans
      (mul_le_of_le_one_left hz (pow_le_one₀ hb0 hb))
    rw [h1, h2]
    linarith only [h3, h4]

/-- **The number of uncrossed sets is close to its mean.** Take `T` independent samples from the law `w` on `E`;
`k i e ∈ [0, 1]` says whether the sample `e` hits `i`, and `∑ᵢ k i e ≤ 2`. The number of indices without a hit has mean
`∑ᵢ (1 − x i)^T`, `x i` the probability of a hit of `i`, and variance at most `2 |ι|`. So it is at most its mean minus
`u` with probability at most `2 |ι|/u²`. -/
theorem sum_prob_few_le {E ι : Type*} [Fintype E] [Fintype ι] {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {k : ι → E → ℝ} (hk0 : ∀ i e, 0 ≤ k i e) (hk1 : ∀ i e, k i e ≤ 1) (hk2 : ∀ e, ∑ i, k i e ≤ 2) {x : ι → ℝ}
    (hx : ∀ i, ∑ e, k i e * w e = x i) {T : ℕ} {u : ℝ} (hu : 0 < u) (A : Finset (Fin T → E))
    (hA : ∀ S ∈ A, ∑ i, ∏ t, (1 - k i (S t)) ≤ ∑ i, (1 - x i) ^ T - u) :
    ∑ S ∈ A, ∏ t, w (S t) ≤ 2 * Fintype.card ι / u ^ 2 := by
  have h1 : ∀ i, ∑ e, (1 - k i e) * w e = 1 - x i := by
    intro i
    simp only [sub_mul, one_mul]
    rw [sum_sub_distrib, hw1, hx i]
  have h2 : ∀ i j, ∑ e, (1 - k i e) * (1 - k j e) * w e = 1 - x i - x j + ∑ e, k i e * k j e * w e := by
    intro i j
    have h : ∀ e, (1 - k i e) * (1 - k j e) * w e = w e - k i e * w e - k j e * w e + k i e * k j e * w e :=
      fun e => by ring
    rw [sum_congr rfl fun e _ => h e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hw1, hx i, hx j]
  have hx0 : ∀ i, 0 ≤ x i := fun i => (sum_nonneg fun e _ => mul_nonneg (hk0 i e) (hw0 e)).trans_eq (hx i)
  have hx1 : ∀ i, x i ≤ 1 := by
    intro i
    have h : ∑ e, k i e * w e ≤ ∑ e, w e := sum_le_sum fun e _ => mul_le_of_le_one_left (hw0 e) (hk1 i e)
    rwa [hx i, hw1] at h
  -- the probability that one sample hits both `i` and `j`
  have hz0 : ∀ i j, 0 ≤ ∑ e, k i e * k j e * w e := fun i j =>
    sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hk0 i e) (hk0 j e)) (hw0 e)
  have hz1 : ∀ i j, ∑ e, k i e * k j e * w e ≤ x j := by
    intro i j
    rw [← hx j]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hk0 j e) (hk1 i e)) (hw0 e)
  have hz2 : ∀ i, ∑ j, ∑ e, k i e * k j e * w e ≤ 2 * x i := by
    intro i
    rw [← hx i, mul_sum, sum_comm]
    refine sum_le_sum fun e _ => ?_
    have h : ∑ j, k i e * k j e * w e = k i e * w e * ∑ j, k j e := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h' := mul_le_mul_of_nonneg_left (hk2 e) (mul_nonneg (hk0 i e) (hw0 e))
    rw [h]
    linarith only [h']
  -- one row of the covariance matrix
  have hrow : ∀ i, ∑ j, (∑ e, (1 - k i e) * (1 - k j e) * w e) ^ T - ∑ j, (1 - x i) ^ T * (1 - x j) ^ T ≤ 2 := by
    intro i
    have hi := sub_nonneg.2 (hx1 i)
    have hg0 : 0 ≤ ∑ s ∈ range T, (1 - x i) ^ s := sum_nonneg fun s _ => pow_nonneg hi s
    have hg1 : x i * ∑ s ∈ range T, (1 - x i) ^ s ≤ 1 := by
      have h := geom_sum_mul_neg (1 - x i) T
      rw [sub_sub_cancel] at h
      have h' := pow_nonneg hi T
      linarith only [h, h']
    have h3 : ∀ j, (∑ e, (1 - k i e) * (1 - k j e) * w e) ^ T - (1 - x i) ^ T * (1 - x j) ^ T ≤
        (∑ e, k i e * k j e * w e) * ∑ s ∈ range T, (1 - x i) ^ s := by
      intro j
      have hj := sub_nonneg.2 (hx1 j)
      rw [← mul_pow]
      refine pow_sub_pow_le_geom (sum_nonneg fun e _ => mul_nonneg (mul_nonneg (sub_nonneg.2 (hk1 i e))
        (sub_nonneg.2 (hk1 j e))) (hw0 e)) (mul_nonneg hi hj) ?_ ?_ (hz0 i j) ?_ T
      · rw [h2]
        linarith only [hz1 i j]
      · exact (mul_le_of_le_one_left hj (sub_le_self 1 (hx0 i))).trans (sub_le_self 1 (hx0 j))
      · rw [h2]
        linarith only [mul_nonneg (hx0 i) (hx0 j)]
    rw [← sum_sub_distrib]
    refine (sum_le_sum fun j _ => h3 j).trans ?_
    rw [← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right (hz2 i) hg0, hg1]
  -- mean and variance
  have hm : ∑ S : Fin T → E, (∑ i, ∏ t, (1 - k i (S t))) * ∏ t, w (S t) = ∑ i, (1 - x i) ^ T := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_prod_mul_prod w (fun e => 1 - k i e) T).trans (congrArg (· ^ T) (h1 i))
  have hsq : ∑ S : Fin T → E, (∑ i, ∏ t, (1 - k i (S t))) ^ 2 * ∏ t, w (S t) =
      ∑ i, ∑ j, (∑ e, (1 - k i e) * (1 - k j e) * w e) ^ T := by
    have h : ∀ S : Fin T → E, (∑ i, ∏ t, (1 - k i (S t))) ^ 2 * ∏ t, w (S t) =
        ∑ i, ∑ j, (∏ t, (1 - k i (S t)) * (1 - k j (S t))) * ∏ t, w (S t) := by
      intro S
      rw [sq, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [prod_mul_distrib]
    rw [sum_congr rfl fun S _ => h S, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_prod_mul_prod w (fun e => (1 - k i e) * (1 - k j e)) T
  have hV : ∑ S : Fin T → E, (∑ i, ∏ t, (1 - k i (S t))) ^ 2 * ∏ t, w (S t) - (∑ i, (1 - x i) ^ T) ^ 2 ≤
      2 * Fintype.card ι := by
    rw [hsq, sq, sum_mul_sum, ← sum_sub_distrib]
    refine (sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hP1 : ∑ S : Fin T → E, ∏ t, w (S t) = 1 := (Fintype.sum_pow w T).symm.trans (by rw [hw1, one_pow])
  refine sum_filter_le_of_variance (fun S => prod_nonneg fun t _ => hw0 (S t)) hP1
    (fun S => ∑ i, ∏ t, (1 - k i (S t))) hm hV hu A fun S hS => ?_
  show u ≤ |∑ i, ∏ t, (1 - k i (S t)) - ∑ i, (1 - x i) ^ T|
  linarith only [hA S hS, neg_le_abs (∑ i, ∏ t, (1 - k i (S t)) - ∑ i, (1 - x i) ^ T)]

/-! ## The test -/

/-- **Many uncrossed sets are unlikely.** If a random circuit has sector-`(2, 0)` error at most `1/4`, then for every
family of `r = d²` disjoint nonempty proper sets the probability that no gate crosses `50 d` or more of them is at most
`7/8`. -/
theorem sum_prob_uncrossed_le [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)}
    (hne : ∀ i, (B i).Nonempty) (hnu : ∀ i, B i ≠ univ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {d : ℝ}
    (hd0 : 0 < d) (hd : d ^ 2 = Fintype.card ι) (X : RandomSchedule n) (h : ParErrLe (randLaw q X) 2 0 (1 / 4))
    (A : Finset X.Ω) (hA : ∀ ω ∈ A, 50 * d ≤ ∑ i, uncrossed (X.sched ω) (B i)) : ∑ ω ∈ A, X.prob ω ≤ 7 / 8 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : 1 / 5 ≤ 1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) := by
    have h1 : (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hqr]
    linarith only [h1]
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ i, haarSwap n q (B i).card := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hH]
    refine sum_nonneg fun i _ => ?_
    unfold haarSwap
    positivity
  -- the accepted outcomes
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n → Bool), ∀ s, s ∈ C ↔ H + 4 * d ≤ ∑ i, chiB (B i) (patSet s) :=
    ⟨univ.filter fun s => H + 4 * d ≤ ∑ i, chiB (B i) (patSet s), fun s =>
      mem_filter.trans (and_iff_right (mem_univ s))⟩
  -- the test accepts under Haar with probability at most `5/16`
  have hQ : ∑ s ∈ C, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤ 5 / 16 := by
    have hm : ∑ s, (∑ i, chiB (B i) (patSet s)) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s = H := by
      simp only [sum_mul]
      rw [sum_comm, hH]
      exact sum_congr rfl fun i _ => haar_mean hq hn (B i)
    have hsq : ∑ s, (∑ i, chiB (B i) (patSet s)) ^ 2 * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s =
        ∑ p : ι × ι, haarSwap n q (symmDiff (B p.1) (B p.2)).card := by
      simp only [sq_sum_chiB, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => haar_mean hq hn _
    have hV : ∑ s, (∑ i, chiB (B i) (patSet s)) ^ 2 * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s - H ^ 2 ≤
        5 * d ^ 2 := by
      rw [hsq, hd, hH]
      exact haar_variance_aux hq hne hdis
    have h1 := sum_filter_le_of_variance
      (signLaw_nonneg ((isCondExp_haarCE 2 0 Unit).posSemidef _ (posSemidef_pure (zeroTwo n q))))
      (sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure]))
      (fun s => ∑ i, chiB (B i) (patSet s)) hm hV (show 0 < 4 * d by positivity) C fun s hs => by
        show 4 * d ≤ |∑ i, chiB (B i) (patSet s) - H|
        linarith only [(hC s).1 hs, le_abs_self (∑ i, chiB (B i) (patSet s) - H)]
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hd0.ne')]
    norm_num
  -- it accepts after a list of gates with many uncrossed sets with probability at least `9/14`
  have hP : ∀ l : List (Edge n), 50 * d ≤ ∑ i, uncrossed l (B i) →
      9 / 14 ≤ ∑ s ∈ C, signLaw (listState q l) s := by
    intro l hl
    have hmean : H + 10 * d ≤
        evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse (fun D => ∑ i, chiB (B i) D) := by
      have h1 : ∀ i, (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1))) * uncrossed l (B i) ≤
          pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse (B i) - haarSwap n q (B i).card := fun i => by
        have h2 := uncrossed_mul_le hq hn (hne i) (hnu i) l.reverse
        rwa [uncrossed_reverse] at h2
      have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
      rw [← mul_sum, sum_sub_distrib, ← hH] at h2
      have h3 := mul_le_mul ha hl (by positivity) ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans ha)
      rw [evL_sum_chiB]
      linarith only [h2, h3]
    have hrej : ∑ s ∈ Cᶜ, signLaw (listState q l) s ≤ Real.exp (-((6 * d) ^ 2 / (4 * (5 * d ^ 2)))) := by
      refine sum_signLaw_le_exp hq hdis l (by positivity) (by positivity) ?_ _ fun s hs => ?_
      · have h4 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 5 * d ^ 2 by positivity)
        rw [← hd]
        linarith only [h4, hmean, hH0, hd0]
      · have h5 : ∑ i, chiB (B i) (patSet s) < H + 4 * d := not_le.1 fun h6 => mem_compl.1 hs ((hC s).2 h6)
        linarith only [h5, hmean]
    have h6 : (6 * d) ^ 2 / (4 * (5 * d ^ 2)) = 9 / 5 := by
      rw [mul_pow, ← mul_assoc (4 : ℝ) 5, mul_div_mul_right _ _ (pow_ne_zero 2 hd0.ne')]
      norm_num
    have h7 : Real.exp (-(9 / 5)) ≤ 5 / 14 := by
      have h8 : (14 / 5 : ℝ) ≤ Real.exp (9 / 5) := by linarith only [Real.add_one_le_exp (9 / 5 : ℝ)]
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) h8).trans (by norm_num)
    rw [h6] at hrej
    have h9 := sum_add_sum_compl C (signLaw (listState q l))
    rw [sum_signLaw (trace_listState l)] at h9
    linarith only [hrej, h7, h9]
  have hPA : 9 / 14 * ∑ ω ∈ A, X.prob ω ≤ X.mean fun l => ∑ s ∈ C, signLaw (listState q l) s := by
    show _ ≤ ∑ ω, X.prob ω * ∑ s ∈ C, signLaw (listState q (X.sched ω)) s
    rw [mul_sum]
    exact (sum_le_sum fun ω hω => (mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left (hP _ (hA ω hω)) (X.prob_nonneg ω))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ω _ _ => mul_nonneg (X.prob_nonneg ω)
        (sum_nonneg fun s _ => signLaw_nonneg (posSemidef_listState _) s))
  linarith only [hPA, mean_accept_sub_le X h C, hQ]

/-- The number of sets, if no gate crosses a given one of them with probability at least `ρ`. -/
theorem card_le_of_parErrLe {ι : Type*} [Fintype ι] (hq : 2 ≤ q) (hn : 1 ≤ n) (hE : 0 < reE G) {T : ℕ}
    {B : ι → Finset (Fin n)} (hne : ∀ i, (B i).Nonempty) (hnu : ∀ i, B i ≠ Finset.univ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ∀ i, ρ ≤ (1 - ((bd G (B i)).card : ℝ) / reE G) ^ T)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 (1 / 4)) : (Fintype.card ι : ℝ) * ρ ^ 2 ≤ 3600 := by
  have : NeZero q := ⟨by omega⟩
  refine not_lt.1 fun hcon => ?_
  obtain h0 | h0 := (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt
  · rw [← h0, zero_mul] at hcon
    norm_num at hcon
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ d ^ 2 = Fintype.card ι :=
    ⟨Real.sqrt (Fintype.card ι), Real.sqrt_pos.2 h0, Real.sq_sqrt h0.le⟩
  have h1 : 60 * d < Fintype.card ι * ρ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, hd]
    linarith only [mul_lt_mul_of_pos_left hcon h0]
  have hx : ∀ i, ∑ e, crossI (B i) e * reW G e = ((bd G (B i)).card : ℝ) / reE G := by
    intro i
    refine Eq.trans ?_ (cutW_reW_eq_bd (G := G) (B i))
    rw [cutW, sum_filter]
    exact sum_congr rfl fun e _ => by by_cases hc : IsConflict (B i) e <;> simp [crossI, hc]
  -- the schedules with at least `50 d` uncrossed sets
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin T → Edge n), ∀ S, S ∈ A ↔ 50 * d ≤ ∑ i, uncrossed (List.ofFn S) (B i) :=
    ⟨univ.filter fun S => 50 * d ≤ ∑ i, uncrossed (List.ofFn S) (B i), fun S =>
      mem_filter.trans (and_iff_right (mem_univ S))⟩
  have h2 : ∑ S ∈ A, ∏ t, reW G (S t) ≤ 7 / 8 :=
    sum_prob_uncrossed_le hq hn hne hnu hdis hd0 hd (iidSchedule (reW G) (reW_nonneg G) (sum_reW hE) T)
      (by rw [randLaw_iidSchedule]; exact h) A fun S hS => (hA S).1 hS
  have h3 : ∑ S ∈ Aᶜ, ∏ t, reW G (S t) ≤ 2 * Fintype.card ι / (10 * d) ^ 2 := by
    refine sum_prob_few_le (reW_nonneg G) (sum_reW hE) (k := fun i => crossI (B i)) (fun i => crossI_nonneg (B i))
      (fun i => crossI_le_one (B i)) (sum_crossI_le hdis) hx (by positivity) Aᶜ fun S hS => ?_
    have h4 : ∑ i, uncrossed (List.ofFn S) (B i) < 50 * d := not_le.1 fun h5 => mem_compl.1 hS ((hA S).2 h5)
    simp only [uncrossed_ofFn] at h4
    have h5 : Fintype.card ι * ρ ≤ ∑ i, (1 - ((bd G (B i)).card : ℝ) / reE G) ^ T := by
      refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => hρ i)
      rw [sum_const, card_univ, nsmul_eq_mul]
    show ∑ i, ∏ t, (1 - crossI (B i) (S t)) ≤ ∑ i, (1 - ((bd G (B i)).card : ℝ) / reE G) ^ T - 10 * d
    linarith only [h1, h4, h5]
  have h4 : 2 * (Fintype.card ι : ℝ) / (10 * d) ^ 2 = 1 / 50 := by
    rw [mul_pow, ← hd, mul_div_mul_right _ _ (pow_ne_zero 2 hd0.ne')]
    norm_num
  have h5 := sum_add_sum_compl A fun S : Fin T → Edge n => ∏ t, reW G (S t)
  have h6 : ∑ S : Fin T → Edge n, ∏ t, reW G (S t) = 1 := sum_schedWeight (reW G) T (sum_reW hE)
  rw [h6] at h5
  linarith only [h2, h3, h4, h5]

end Uncrossed

/-! ## The lower bound from disjoint sets -/

/-- The sum of the degrees is twice the number of edges. -/
theorem sum_deg_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ x, (deg G x : ℝ) = 2 * G.edgeFinset.card := by
  have h : ∀ x, deg G x = G.degree x := fun x => by
    rw [deg, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [mem_nbr]
  simp only [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Disjoint sets have at most `2E` boundary edges together. -/
theorem sum_card_bd_le {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)}
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) : ∑ i, ((bd G (B i)).card : ℝ) ≤ 2 * G.edgeFinset.card := by
  have h1 : ∀ A : Finset (Fin n), ((bd G A).card : ℝ) ≤ ∑ x ∈ A, (deg G x : ℝ) := by
    intro A
    have h := sum_bd G A fun _ _ => 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [deg, nbr, Finset.card_filter]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun i _ => h1 (B i)).trans ?_
  rw [← Finset.sum_biUnion fun i _ j _ hij => hdis i j hij, ← sum_deg_eq G]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => Nat.cast_nonneg _

/-- At most three of the sets have more than half of the edges on their boundary. -/
theorem card_filter_big_le {ι : Type*} [Fintype ι] (hE : 0 < reE G) {B : ι → Finset (Fin n)}
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    (Finset.univ.filter fun i => ¬ 2 * (bd G (B i)).card ≤ reE G).card ≤ 3 := by
  by_contra hcon
  have h1 := sum_card_bd_le (G := G) hdis
  rw [← reE_eq_card_edgeFinset] at h1
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  set S := Finset.univ.filter fun i => ¬ 2 * (bd G (B i)).card ≤ reE G with hS
  have h2 : ∑ _i ∈ S, (reE G : ℝ) / 2 < ∑ i ∈ S, ((bd G (B i)).card : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by omega)) fun i hi => ?_
    have h3 := not_le.1 (Finset.mem_filter.1 hi).2
    have h4 : (reE G : ℝ) < 2 * (bd G (B i)).card := by exact_mod_cast h3
    linarith
  have h3 : ∑ i ∈ S, ((bd G (B i)).card : ℝ) ≤ ∑ i, ((bd G (B i)).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h4 : (4 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
  nlinarith only [h1, h2, h3, h4, hEr]

theorem exp_neg_two_mul_le {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 2 / 3) : Real.exp (-(2 * w)) ≤ 1 - w := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg zero_le_two hw0)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith only [hw0, mul_nonneg hw0 (sub_nonneg.2 hw), mul_nonneg (mul_nonneg hw0 hw0) (sub_nonneg.2 hw)]

/-- **Lower bound from disjoint sets.** If `T` gates have sector-`(2, 0)` error at most `1/4` and there are `r` disjoint
nonempty proper sets of sites with at most `b` boundary edges each, then `T ≥ (E/(4b)) (log r − 9)`. -/
theorem manyCuts_lower (hq : 2 ≤ q) (hn : 2 ≤ n) (hE : 0 < reE G) {r b T : ℕ} (hb : 0 < b)
    {B : Fin r → Finset (Fin n)} (hne : ∀ i, (B i).Nonempty) (hnu : ∀ i, B i ≠ Finset.univ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hbd : ∀ i, (bd G (B i)).card ≤ b)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 (1 / 4)) :
    (reE G : ℝ) / (4 * b) * (Real.log r - 9) ≤ T := by
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  set y : ℝ := 2 * (b / reE G) * T with hy
  have hy0 : 0 ≤ y := by positivity
  -- the sets with at most half of the edges on their boundary
  set S := Finset.univ.filter fun i => 2 * (bd G (B i)).card ≤ reE G with hS
  have hcard : r ≤ S.card + 3 := by
    have h1 : S.card + (Finset.univ.filter fun i => ¬ 2 * (bd G (B i)).card ≤ reE G).card = r :=
      (Finset.card_filter_add_card_filter_not _).trans (by simp)
    have h2 := card_filter_big_le hE hdis
    omega
  have h1 := card_le_of_parErrLe (ι := S) hq (by omega) hE (B := fun i => B i) (fun i => hne i) (fun i => hnu i)
    (fun i j hij => hdis i j fun h => hij (Subtype.ext h)) (Real.exp_pos (-y)) (fun i => by
      have h2 : 2 * ((bd G (B i)).card : ℝ) ≤ reE G := by exact_mod_cast (Finset.mem_filter.1 i.2).2
      have h3 : ((bd G (B i)).card : ℝ) ≤ b := by exact_mod_cast hbd i
      have h4 : ((bd G (B i)).card : ℝ) / reE G ≤ 1 / 2 := by
        rw [div_le_iff₀ hEr]
        linarith
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le (by positivity) (by linarith)) T)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 hEr.le) (Nat.cast_nonneg (α := ℝ) T)
      rw [hy]
      linarith) h
  rw [Fintype.card_coe] at h1
  -- `r ≤ 3603 e^{2y}`
  have h2 : (r : ℝ) ≤ 3603 * Real.exp (2 * y) := by
    have h3 : Real.exp (-y) ^ 2 * Real.exp (2 * y) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * y)).le
    rw [mul_assoc, h3, mul_one] at h4
    have h5 : (1 : ℝ) ≤ Real.exp (2 * y) := Real.one_le_exp (by positivity)
    have h6 : (r : ℝ) ≤ S.card + 3 := by exact_mod_cast hcard
    linarith
  have h3 : Real.log r ≤ 9 + 2 * y := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    have h4 : (3603 : ℝ) ≤ Real.exp 9 := by
      have h5 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      refine le_trans (by norm_num) (pow_le_pow_left₀ (show (0 : ℝ) ≤ 5 / 2 by norm_num) ?_ 9)
      linarith [Real.exp_one_gt_d9]
    rw [Real.log_le_iff_le_exp (by exact_mod_cast h0), Real.exp_add]
    exact h2.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
  calc (reE G : ℝ) / (4 * b) * (Real.log r - 9) ≤ (reE G : ℝ) / (4 * b) * (2 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = T := by
        rw [hy]
        field_simp
        norm_num

/-! ## The lower bound from sites of low degree -/

/-- At most `deg v` edges leave the set `{v}`. -/
theorem card_bd_singleton_le (v : Fin n) :
    (bd G {v}).card ≤ (Finset.univ.filter fun u => G.Adj v u).card := by
  refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) fun p hp p' hp' h => ?_
  · obtain ⟨h1, -, h3⟩ := mem_bd.1 (Finset.mem_coe.1 hp)
    rw [Finset.mem_singleton.1 h1] at h3
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
  · have h1 := Finset.mem_singleton.1 (mem_bd.1 (Finset.mem_coe.1 hp)).1
    have h2 := Finset.mem_singleton.1 (mem_bd.1 (Finset.mem_coe.1 hp')).1
    exact Prod.ext (h1.trans h2.symm) h

/-- **Lower bound from sites of low degree.** If `T` gates have sector-`(2, 0)` error at most `ε ≤ 1/4` and every site
of `F` has degree at most `d`, then `T ≥ (E/(4d)) (log |F| − 9)`: `manyCuts_lower` for the one-site subsets of `F`. -/
theorem lowDegree_lower (hq : 2 ≤ q) (hn : 2 ≤ n) {T d : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 ε) (F : Finset (Fin n))
    (hd : ∀ v ∈ F, (Finset.univ.filter fun u => G.Adj v u).card ≤ d) :
    (reE G : ℝ) / (4 * d) * (Real.log F.card - 9) ≤ T := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · simp [hd0]
  rcases Nat.eq_zero_or_pos (reE G) with hE | hE
  · simp [hE]
  refine manyCuts_lower (B := fun i : Fin F.card => {((F.equivFin.symm i : F) : Fin n)}) hq hn hE hd0
    (fun i => Finset.singleton_nonempty _) (fun i h0 => ?_) (fun i j hij => ?_)
    (fun i => (card_bd_singleton_le _).trans (hd _ (F.equivFin.symm i).2)) (parErrLe_mono h hε)
  · have h1 := congrArg Finset.card h0
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega
  · rw [Finset.disjoint_singleton]
    exact fun h0 => hij (F.equivFin.symm.injective (Subtype.ext h0))

/-- Maximum degree at most `D`: `T ≥ (E/(4D)) (log n − 9)`. -/
theorem lowDegree_lower_maxDeg (hq : 2 ≤ q) (hn : 2 ≤ n) {T D : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 ε) (hD : MaxDegLe G D) :
    (reE G : ℝ) / (4 * D) * (Real.log n - 9) ≤ T := by
  have h1 := lowDegree_lower hq hn hε h Finset.univ fun v _ => hD v
  rwa [Finset.card_univ, Fintype.card_fin] at h1

/-! ## The lower bound from the classes -/

/-- At least half of the classes at cut level `κ` have at most `4κ` boundary edges. -/
theorem card_classes_le_two_mul (hn : 1 ≤ n) {κ : ℕ} (hκ : 1 ≤ κ) :
    (classes G κ).card ≤ 2 * ((classes G κ).filter fun S => (bd G S).card ≤ 4 * κ).card := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 := (sum_card_bd_classes_le G κ).trans (Nat.mul_le_mul_left 2 (card_crossEdges_le G κ))
  have h2 := Finset.card_filter_add_card_filter_not (s := classes G κ) fun S => (bd G S).card ≤ 4 * κ
  have h3 : ((classes G κ).filter fun S => ¬ (bd G S).card ≤ 4 * κ).card * (4 * κ) ≤
      ∑ S ∈ classes G κ, (bd G S).card := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (Finset.filter_subset (fun S => ¬ (bd G S).card ≤ 4 * κ) (classes G κ)))
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ (fun S => (bd G S).card) _ fun S hS => ?_
    exact (not_le.1 (Finset.mem_filter.1 hS).2).le
  set m := ((classes G κ).filter fun S => ¬ (bd G S).card ≤ 4 * κ).card
  set c := (classes G κ).card
  have h4 : m * (4 * κ) ≤ 2 * (κ * c) := h3.trans (h1.trans (by gcongr; omega))
  have h5 : 2 * m ≤ c := by
    refine Nat.le_of_mul_le_mul_left (c := 2 * κ) ?_ (by omega)
    calc 2 * κ * (2 * m) = m * (4 * κ) := by ring
      _ ≤ 2 * (κ * c) := h4
      _ = 2 * κ * c := by ring
  omega

/-- **Lower bound from the classes.** If `T` gates have sector-`(2, 0)` error at most `1/4`, then
`(E/κ) log r_κ ≤ 16 T + 10 E/κ` for the number `r_κ` of classes at cut level `κ`. -/
theorem classes_log_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hE : 0 < reE G) {κ T : ℕ} (hκ : 1 ≤ κ)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 (1 / 4)) :
    (reE G : ℝ) / κ * Real.log (classes G κ).card ≤ 16 * T + 10 * ((reE G : ℝ) / κ) := by
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hκr : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hD : 0 ≤ (reE G : ℝ) / κ := by positivity
  rcases le_or_gt (classes G κ).card 1 with h1 | h1
  · have h2 : Real.log (classes G κ).card ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h1)
    have h3 := mul_nonpos_of_nonneg_of_nonpos hD h2
    have h4 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  set F := (classes G κ).filter fun S => (bd G S).card ≤ 4 * κ with hF
  have hhalf : (classes G κ).card ≤ 2 * F.card := card_classes_le_two_mul (by omega) hκ
  have hmem : ∀ i : Fin F.card, ((F.equivFin.symm i : F) : Finset (Fin n)) ∈ classes G κ := fun i =>
    (Finset.mem_filter.1 (F.equivFin.symm i).2).1
  have hdisj : ∀ S ∈ classes G κ, ∀ S' ∈ classes G κ, S ≠ S' → Disjoint S S' := by
    intro S hS S' hS' hne
    obtain ⟨x, rfl⟩ := mem_classes.1 hS
    obtain ⟨y, rfl⟩ := mem_classes.1 hS'
    rw [Finset.disjoint_left]
    exact fun z hz hz' => hne ((cls_eq_of_mem hz).symm.trans (cls_eq_of_mem hz'))
  have hne : ∀ S ∈ classes G κ, S.Nonempty := by
    intro S hS
    obtain ⟨x, rfl⟩ := mem_classes.1 hS
    exact ⟨x, self_mem_cls κ x⟩
  have hnu : ∀ S ∈ classes G κ, S ≠ Finset.univ := by
    rintro S hS rfl
    obtain ⟨S', hS', hne'⟩ := Finset.exists_mem_ne h1 Finset.univ
    obtain ⟨x, hx⟩ := hne S' hS'
    exact Finset.disjoint_left.1 (hdisj _ hS' _ hS hne') hx (Finset.mem_univ x)
  have h2 := manyCuts_lower (r := F.card) (b := 4 * κ) hq hn hE (by omega)
    (B := fun i => ((F.equivFin.symm i : F) : Finset (Fin n))) (fun i => hne _ (hmem i)) (fun i => hnu _ (hmem i))
    (fun i j hij => hdisj _ (hmem i) _ (hmem j) fun h => hij (F.equivFin.symm.injective (Subtype.ext h)))
    (fun i => (Finset.mem_filter.1 (F.equivFin.symm i).2).2) h
  have hF0 : (0 : ℝ) < F.card := by exact_mod_cast (by omega : 0 < F.card)
  have h3 : Real.log (classes G κ).card ≤ 1 + Real.log F.card := by
    have h4 : ((classes G κ).card : ℝ) ≤ 2 * F.card := by exact_mod_cast hhalf
    refine (Real.log_le_log (by exact_mod_cast (by omega : 0 < (classes G κ).card)) h4).trans ?_
    rw [Real.log_mul (by norm_num) hF0.ne']
    linarith [Real.log_two_lt_d9]
  have h4 : (reE G : ℝ) / (4 * ((4 * κ : ℕ) : ℝ)) * (Real.log F.card - 9) =
      1 / 16 * ((reE G : ℝ) / κ * (Real.log F.card - 9)) := by
    push_cast
    field_simp
    ring
  rw [h4] at h2
  have h5 := mul_le_mul_of_nonneg_left h3 hD
  linarith

end StrongKDesign

end
