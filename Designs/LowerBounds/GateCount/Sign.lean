import Designs.CutBounds.SignChain
import Designs.LowerBounds.WeakRelative.Characters
import Designs.Model.TwoQueries.RandomEdgeStatement
import RqcLean.Probability.Bernoulli

/-!
# The swap signs of a fixed list of gates

Input `|0…0⟩` on two copies of the register, then a fixed list of two-site gates, each Haar averaged, then the swap of
the two copies of every site is measured; `D` is the set of sites with sign `−1`. A gate list is written here latest
gate first (`r`). With `a = q/(q²+1)`, one gate maps the means `f B` of the products of signs over the sets `B` by
`gateOp a e`, and the outcome `D` evolves by a Markov chain (`stepL a e`) that flips both signs of the edge or neither.

## The exponential moment

Let `X` be a sum of products of signs `∑_B c_B χ_B` with `c_B ≥ 0` in which the sets that contain a given site have
total weight at most `1`; the sum of all signs is an example. Take off the last gate, and let `κ ≤ 2` be the weight of
the sets that it splits. Given the signs before it, `X` takes one of two values, which differ by at most `2κ`. By
Hoeffding's lemma the conditional mean of `e^{θX}` is at most `e^{θ²κ}` times `e^{θX'}`, `X'` the conditional mean of `X`. Now `X'`
is again such a sum, and its total weight is smaller by `(1 − 2a) κ`. So the sum of all `κ` is `(∑ c_B − 𝔼X)/(1 − 2a)`.

## Main results

* `evL_chiB`: the chain reproduces the means `pull a r B` of the products of signs.
* `le_evL_siteSum`: after `L` gates the mean of the sum of the `n` signs is at least
  `n/q + n (1 − 1/q) (2/(q²+1))^{2L/n}`.
* `evL_exp_siteSum_le`: `𝔼 e^{θX} ≤ exp(θ 𝔼X + θ² (n − 𝔼X)/(1 − 2a))` for the sum `X` of the `n` signs, for every list
  of gates and every real `θ`.
* `exp_siteSum`: `e^{θX}` as a combination of products of signs.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign.GateCount

open StrongKDesign.ScaleChain

variable {n : ℕ}

/-! ## Gates at a site -/

/-- The number of gates of `l` that act on the site `v`. -/
def siteDeg (l : List (Edge n)) (v : Fin n) : ℕ := l.countP fun e => decide (v = e.1.1 ∨ v = e.1.2)

theorem siteDeg_cons (e : Edge n) (l : List (Edge n)) (v : Fin n) :
    siteDeg (e :: l) v = siteDeg l v + if v = e.1.1 ∨ v = e.1.2 then 1 else 0 := by
  simp [siteDeg, List.countP_cons]

theorem siteDeg_reverse (l : List (Edge n)) (v : Fin n) : siteDeg l.reverse v = siteDeg l v := by
  simp [siteDeg]

/-! ## The means -/

/-- One gate on the means of the products of signs: a set that the edge does not split is kept, a split set `B` goes
to `a` times the sum of the values at `B` without the edge and `B` with the edge. -/
def gateOp (a : ℝ) (e : Edge n) (f : Finset (Fin n) → ℝ) (B : Finset (Fin n)) : ℝ :=
  if IsConflict B e then a * (f (B \ {e.1.1, e.1.2}) + f (B ∪ {e.1.1, e.1.2})) else f B

/-- The means after the gates of `r` (latest gate first) on the input `|0…0⟩`. -/
def pull (a : ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [] => fun _ => 1
  | e :: r => gateOp a e (pull a r)

/-! ## The mean of the sum of the signs -/

theorem sdiff_pair_of_notMem {B : Finset (Fin n)} {x y : Fin n} (hy : y ∉ B) : B \ {x, y} = B.erase x := by
  ext v
  simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => h.elim h1 fun h => hy (h ▸ h2)⟩

theorem union_pair_of_mem {B : Finset (Fin n)} {x y : Fin n} (hx : x ∈ B) : B ∪ {x, y} = insert y B := by
  ext v
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h)
    exacts [Or.inr h, Or.inr (h ▸ hx), Or.inl h]
  · tauto

section Mean

open StrongDesign.WeakRelativeLower

theorem mem_pullback_iff (B : Finset (Fin n)) (u v i : Fin n) :
    i ∈ BlockEquilibration.pullback B u v ↔ BlockEquilibration.relabel u v i ∈ B :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

theorem pullback_of_mem {B : Finset (Fin n)} {u v : Fin n} (hv : v ∈ B) :
    BlockEquilibration.pullback B u v = insert u B := by
  ext i
  rw [mem_pullback_iff]
  by_cases h : i = u
  · subst h
    rw [BlockEquilibration.relabel, Function.update_self]
    exact iff_of_true hv (mem_insert_self _ _)
  · rw [BlockEquilibration.relabel, Function.update_of_ne h, id, mem_insert]
    exact (or_iff_right h).symm

theorem pullback_of_notMem {B : Finset (Fin n)} {u v : Fin n} (hv : v ∉ B) :
    BlockEquilibration.pullback B u v = B.erase u := by
  ext i
  rw [mem_pullback_iff]
  by_cases h : i = u
  · subst h
    rw [BlockEquilibration.relabel, Function.update_self]
    exact iff_of_false hv (notMem_erase _ _)
  · rw [BlockEquilibration.relabel, Function.update_of_ne h, id, mem_erase]
    exact (and_iff_right h).symm

/-- `gateOp` is the action of a gate on functions of a set of `WeakRelative/Characters.lean`. -/
theorem gateOp_eq_gateAct (q : ℝ) (e : Edge n) (F : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    gateOp (q / (q ^ 2 + 1)) e F B = gateAct q e F B := by
  unfold gateOp gateAct
  by_cases hx : e.1.1 ∈ B <;> by_cases hy : e.1.2 ∈ B
  · rw [ite_eq_right (show ¬IsConflict B e from fun h => h.elim (fun h => h.2 hy) fun h => h.1 hx),
      ite_eq_right (show ¬BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => h (iff_of_true hx hy)),
      pullback_of_mem hy, pullback_of_mem hx, insert_eq_of_mem hx, insert_eq_of_mem hy]
    ring
  · rw [ite_eq_left (show IsConflict B e from Or.inl ⟨hx, hy⟩),
      ite_eq_left (show BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => hy (h.1 hx)),
      pullback_of_notMem hy, pullback_of_mem hx, sdiff_pair_of_notMem hy, union_pair_of_mem hx, BlockEquilibration.eta]
    ring
  · rw [ite_eq_left (show IsConflict B e from Or.inr ⟨hx, hy⟩),
      ite_eq_left (show BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => hx (h.2 hy)),
      pullback_of_mem hy, pullback_of_notMem hx, pair_comm, sdiff_pair_of_notMem hx,
      union_pair_of_mem hy, BlockEquilibration.eta]
    ring
  · rw [ite_eq_right (show ¬IsConflict B e from fun h => h.elim (fun h => hx h.1) fun h => hy h.2),
      ite_eq_right (show ¬BlockEquilibration.Crosses B (e.1.1, e.1.2) from fun h => h (iff_of_false hx hy)),
      pullback_of_notMem hy, pullback_of_notMem hx, erase_eq_of_notMem hx, erase_eq_of_notMem hy]
    ring

theorem pull_eq_schedAct (q : ℝ) (r : List (Edge n)) :
    pull (q / (q ^ 2 + 1)) r = schedAct q r fun _ => 1 := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    funext B
    rw [schedAct_cons, ← ih]
    exact gateOp_eq_gateAct q e _ B

/-- The arithmetic and geometric mean, with the geometric mean written as an exponential. -/
theorem card_mul_exp_le_sum {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) {s : ℝ} (h : Real.exp (n * s) ≤ ∏ i, z i) :
    n * Real.exp s ≤ ∑ i, z i := by
  have h1 : n * s ≤ ∑ i, Real.log (z i) := by
    have h2 := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp, Real.log_prod fun i _ => (hz i).ne'] at h2
  have h3 : ∀ i, Real.exp s * (1 + (Real.log (z i) - s)) ≤ z i := by
    intro i
    have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (z i) - s)) (Real.exp_pos s).le
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log (hz i), add_comm] at h4
    exact h4
  have h5 : ∑ i, Real.exp s * (1 + (Real.log (z i) - s)) =
      Real.exp s * (n + (∑ i, Real.log (z i) - n * s)) := by
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h6 : ∑ i, Real.exp s * (1 + (Real.log (z i) - s)) ≤ ∑ i, z i := sum_le_sum fun i _ => h3 i
  have h7 := mul_nonneg (Real.exp_pos s).le (sub_nonneg.2 h1)
  rw [h5, mul_add] at h6
  linarith only [h6, h7]

/-- The numbers of `chainVal` add up to at least `n/q + n (1 − 1/q) (2/(q²+1))^{2L/n}` after `L` gates. -/
theorem le_sum_chainVal {q : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (r : List (Edge n)) {x : ℝ}
    (hx : 4 * r.length * Real.log ((q ^ 2 + 1) / 2) ≤ n * x) :
    n / q + n * (1 - 1 / q) * Real.exp (-(x / 2)) ≤ ∑ i, chainVal q r i := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q - 1 := by linarith only [hq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := Real.log ((q ^ 2 + 1) / 2) with hlam
  set s : ℝ := Real.log (q - 1) - 2 * r.length / n * lam with hs
  have hns : (n : ℝ) * (2 * r.length / n) = 2 * r.length := mul_div_cancel₀ _ hn0.ne'
  have hprod : Real.exp (n * s) ≤ ∏ i, (q * chainVal q r i - 1) := by
    refine le_trans (le_of_eq ?_) (le_prod_chainVal_sub (by linarith only [hq]) r)
    have h1 : 2 / (q ^ 2 + 1) = Real.exp (-lam) := by
      rw [Real.exp_neg, hlam, Real.exp_log (by positivity), inv_div]
    have h2 : (q - 1) ^ n = Real.exp (n * Real.log (q - 1)) := by rw [Real.exp_nat_mul, Real.exp_log hq1]
    have h3 : ((2 / (q ^ 2 + 1)) ^ 2) ^ r.length = Real.exp (-(2 * r.length * lam)) := by
      rw [h1, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h2, h3, ← Real.exp_add]
    congr 1
    rw [hs]
    linear_combination (-lam) * hns
  have hz : ∀ i, 0 < q * chainVal q r i - 1 := by
    intro i
    refine lt_of_le_of_ne (sub_nonneg.2 (chainVal_bounds (by linarith only [hq]) r i).1) fun h => ?_
    have h1 := (Real.exp_pos _).trans_le hprod
    rw [prod_eq_zero (mem_univ i) h.symm] at h1
    exact lt_irrefl _ h1
  have h4 := card_mul_exp_le_sum hz hprod
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h4
  have h5 : (q - 1) * Real.exp (-(x / 2)) ≤ Real.exp s := by
    have h6 : 2 * r.length / n * lam ≤ x / 2 := by
      refine le_of_mul_le_mul_left ?_ hn0
      rw [← mul_assoc, hns]
      linarith only [hx]
    calc (q - 1) * Real.exp (-(x / 2)) = Real.exp (Real.log (q - 1) + -(x / 2)) := by
          rw [Real.exp_add, Real.exp_log hq1]
      _ ≤ Real.exp s := Real.exp_le_exp.2 (by rw [hs]; linarith only [h6])
  have h7 := mul_le_mul_of_nonneg_left h5 hn0.le
  have h8 : n / q + n * (1 - 1 / q) * Real.exp (-(x / 2)) = (n + n * ((q - 1) * Real.exp (-(x / 2)))) / q := by
    rw [eq_div_iff hq0.ne']
    linear_combination (n - n * Real.exp (-(x / 2))) * one_div_mul_cancel hq0.ne'
  rw [h8, div_le_iff₀ hq0]
  linarith only [h4, h7]

end Mean

/-! ## The chain of outcomes -/

/-- The probability that the gate on `e` flips both signs of the outcome `D`. -/
def flipP (a : ℝ) (e : Edge n) (D : Finset (Fin n)) : ℝ := (1 - a * (sgn D e.1.1 + sgn D e.1.2)) / 2

/-- One gate of the outcome chain, on functions of the outcome. -/
def stepL (a : ℝ) (e : Edge n) : (Finset (Fin n) → ℝ) →ₗ[ℝ] (Finset (Fin n) → ℝ) where
  toFun g D := (1 - flipP a e D) * g D + flipP a e D * g (symmDiff D {e.1.1, e.1.2})
  map_add' g h := by
    funext D
    simp only [Pi.add_apply]
    ring
  map_smul' c g := by
    funext D
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem stepL_apply (a : ℝ) (e : Edge n) (g : Finset (Fin n) → ℝ) (D : Finset (Fin n)) :
    stepL a e g D = (1 - flipP a e D) * g D + flipP a e D * g (symmDiff D {e.1.1, e.1.2}) := rfl

/-- The expectation of a function of the outcome after the gates of `r` (latest gate first), from all signs `+`. -/
def evL (a : ℝ) : List (Edge n) → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ
  | [] => LinearMap.proj ∅
  | e :: r => (evL a r).comp (stepL a e)

theorem flipP_mem {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (e : Edge n) (D : Finset (Fin n)) :
    0 ≤ flipP a e D ∧ flipP a e D ≤ 1 := by
  unfold flipP sgn
  split_ifs <;> constructor <;> linarith

theorem evL_mono {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (r : List (Edge n)) : Monotone (evL a r) := by
  induction r with
  | nil => exact fun f g h => h ∅
  | cons e r ih =>
    refine fun f g h => ih fun D => ?_
    have hp := flipP_mem ha0 ha e D
    rw [stepL_apply, stepL_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (h D) (sub_nonneg.2 hp.2))
      (mul_le_mul_of_nonneg_left (h _) hp.1)

theorem evL_const (a c : ℝ) (r : List (Edge n)) : evL a r (fun _ => c) = c := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    have h : stepL a e (fun _ => c) = fun _ => c := by
      funext D
      rw [stepL_apply]
      ring
    rw [evL, LinearMap.comp_apply, h, ih]

/-- One gate of the chain on a product of signs. -/
theorem stepL_chiB (a : ℝ) (e : Edge n) (B : Finset (Fin n)) :
    stepL a e (chiB B) = if IsConflict B e then
      a • (chiB (B \ {e.1.1, e.1.2}) + chiB (B ∪ {e.1.1, e.1.2})) else chiB B := by
  have key : ∀ x y : Fin n, x ∈ B → y ∉ B → ∀ D : Finset (Fin n),
      chiB (B \ {x, y}) D = sgn D x * chiB B D ∧ chiB (B ∪ {x, y}) D = sgn D y * chiB B D := by
    intro x y hx hy D
    rw [sdiff_pair_of_notMem hy, union_pair_of_mem hx]
    exact ⟨chiB_erase hx D, chiB_insert hy D⟩
  split_ifs with hc
  · funext D
    have hiff : ¬(e.1.1 ∈ B ↔ e.1.2 ∈ B) := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => h2 (h.1 h1)
      · exact fun h => h1 (h.2 h2)
    have hsum : chiB (B \ {e.1.1, e.1.2}) D + chiB (B ∪ {e.1.1, e.1.2}) D =
        (sgn D e.1.1 + sgn D e.1.2) * chiB B D := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [(key _ _ h1 h2 D).1, (key _ _ h1 h2 D).2]
        ring
      · rw [pair_comm, (key _ _ h2 h1 D).1, (key _ _ h2 h1 D).2]
        ring
    rw [stepL_apply, chiB_symmDiff B D e.2, ite_eq_right hiff, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hsum]
    unfold flipP
    ring
  · funext D
    have hiff : (e.1.1 ∈ B ↔ e.1.2 ∈ B) := by
      unfold IsConflict at hc
      tauto
    rw [stepL_apply, chiB_symmDiff B D e.2, ite_eq_left hiff]
    ring

theorem evL_chiB (a : ℝ) (r : List (Edge n)) (B : Finset (Fin n)) : evL a r (chiB B) = pull a r B := by
  induction r generalizing B with
  | nil => exact chiB_empty_right B
  | cons e r ih =>
    rw [evL, LinearMap.comp_apply, stepL_chiB, pull, gateOp]
    split_ifs
    · rw [map_smul, map_add, ih, ih, smul_eq_mul]
    · exact ih B

/-! ## The exponential moment -/

/-- The sum of the products of signs with the coefficients `c`. -/
def char (c : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ := ∑ B, c B • chiB B

/-- The coefficients after pulling a sum of products of signs back through the gate on `e`. -/
def back (a : ℝ) (e : Edge n) (c : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  ∑ B, c B • if IsConflict B e then
    a • (Pi.single (B \ {e.1.1, e.1.2}) 1 + Pi.single (B ∪ {e.1.1, e.1.2}) 1) else Pi.single B 1

/-- The sum of the coefficients of the sets that the edge splits. -/
def cross (e : Edge n) (c : Finset (Fin n) → ℝ) : ℝ := ∑ B, c B * if IsConflict B e then 1 else 0

theorem sum_back_mul (a : ℝ) (e : Edge n) (c w : Finset (Fin n) → ℝ) :
    ∑ A, back a e c A * w A = ∑ B, c B *
      if IsConflict B e then a * (w (B \ {e.1.1, e.1.2}) + w (B ∪ {e.1.1, e.1.2})) else w B := by
  have hs : ∀ C : Finset (Fin n), ∑ A, (Pi.single C (1 : ℝ) : Finset (Fin n) → ℝ) A * w A = w C := by
    intro C
    simp [Pi.single_apply]
  simp only [back, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  split_ifs
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc, add_mul, ← mul_sum, sum_add_distrib, hs]
  · exact hs B

theorem back_nonneg {a : ℝ} (ha0 : 0 ≤ a) (e : Edge n) {c : Finset (Fin n) → ℝ} (hc : ∀ B, 0 ≤ c B)
    (A : Finset (Fin n)) : 0 ≤ back a e c A := by
  have hs : ∀ C : Finset (Fin n), 0 ≤ (Pi.single C (1 : ℝ) : Finset (Fin n) → ℝ) A := by
    intro C
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  simp only [back, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_nonneg fun B _ => mul_nonneg (hc B) ?_
  split_ifs
  · exact mul_nonneg ha0 (add_nonneg (hs _) (hs _))
  · exact hs _

theorem stepL_char (a : ℝ) (e : Edge n) (c : Finset (Fin n) → ℝ) : stepL a e (char c) = char (back a e c) := by
  funext D
  have h : char (back a e c) D = ∑ A, back a e c A * chiB A D := by
    simp [char, Finset.sum_apply]
  rw [h, sum_back_mul, char, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun B _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, stepL_chiB]
  split_ifs <;> simp

theorem sum_back (a : ℝ) (e : Edge n) (c : Finset (Fin n) → ℝ) :
    ∑ A, back a e c A = ∑ B, c B - (1 - 2 * a) * cross e c := by
  have h := sum_back_mul a e c fun _ => 1
  simp only [mul_one] at h
  rw [h, cross, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

/-- Every site keeps total weight at most `1`. -/
theorem sum_back_site_le {a : ℝ} (ha : a ≤ 1 / 2) (e : Edge n) {c : Finset (Fin n) → ℝ}
    (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) (z : Fin n) :
    ∑ A, back a e c A * (if z ∈ A then 1 else 0) ≤ 1 := by
  rw [sum_back_mul a e c fun A => if z ∈ A then 1 else 0]
  by_cases hz : z = e.1.1 ∨ z = e.1.2
  · have h : ∀ B : Finset (Fin n), (c B * if IsConflict B e then
          a * ((if z ∈ B \ {e.1.1, e.1.2} then 1 else 0) + if z ∈ B ∪ {e.1.1, e.1.2} then 1 else 0)
        else if z ∈ B then 1 else 0) ≤
        (c B * (if e.1.1 ∈ B then 1 else 0) + c B * (if e.1.2 ∈ B then 1 else 0)) / 2 := by
      intro B
      have hz1 : z ∉ B \ {e.1.1, e.1.2} := by rcases hz with rfl | rfl <;> simp
      have hz2 : z ∈ B ∪ {e.1.1, e.1.2} := by rcases hz with rfl | rfl <;> simp
      rw [ite_eq_right hz1, ite_eq_left hz2, zero_add, mul_one, ← mul_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hc B)
      unfold IsConflict
      by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B <;> rcases hz with rfl | rfl <;>
        simp [h1, h2] <;> linarith
    refine (sum_le_sum fun B _ => h B).trans ?_
    rw [← sum_div, sum_add_distrib]
    linarith [hphi e.1.1, hphi e.1.2]
  · refine le_trans (sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (hc B)) (hphi z)
    rw [not_or] at hz
    have h1 : z ∈ B \ {e.1.1, e.1.2} ↔ z ∈ B := by simp [hz.1, hz.2]
    have h2 : z ∈ B ∪ {e.1.1, e.1.2} ↔ z ∈ B := by simp [hz.1, hz.2]
    simp only [h1, h2]
    split_ifs <;> linarith

theorem cross_le_two (e : Edge n) {c : Finset (Fin n) → ℝ} (hc : ∀ B, 0 ≤ c B)
    (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) : cross e c ≤ 2 := by
  have h : ∀ B : Finset (Fin n), (c B * if IsConflict B e then 1 else 0) ≤
      c B * (if e.1.1 ∈ B then 1 else 0) + c B * (if e.1.2 ∈ B then 1 else 0) := by
    intro B
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hc B)
    unfold IsConflict
    by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B <;> simp [h1, h2]
  refine (sum_le_sum fun B _ => h B).trans ?_
  rw [sum_add_distrib]
  linarith [hphi e.1.1, hphi e.1.2]

/-- A gate changes a sum of products of signs by at most twice the weight of the sets that it splits. -/
theorem abs_char_symmDiff_sub_le (e : Edge n) {c : Finset (Fin n) → ℝ} (hc : ∀ B, 0 ≤ c B) (D : Finset (Fin n)) :
    |char c (symmDiff D {e.1.1, e.1.2}) - char c D| ≤ 2 * cross e c := by
  simp only [char, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib, cross, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hc B), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hc B)
  rw [chiB_symmDiff B D e.2]
  have hiff : IsConflict B e ↔ ¬(e.1.1 ∈ B ↔ e.1.2 ∈ B) := by
    unfold IsConflict
    tauto
  by_cases h : (e.1.1 ∈ B ↔ e.1.2 ∈ B)
  · rw [ite_eq_left h, ite_eq_right fun h' => hiff.1 h' h]
    simp
  · rw [ite_eq_right h, ite_eq_left (hiff.2 h),
      show -1 * chiB B D - chiB B D = -(2 * chiB B D) by ring, abs_neg, abs_mul, abs_chiB]
    norm_num

/-- Hoeffding's lemma for two values at distance at most `2κ ≤ 4`. -/
theorem two_point_exp_le {p x y κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hd : |y - x| ≤ 2 * κ) (θ : ℝ) :
    (1 - p) * Real.exp (θ * x) + p * Real.exp (θ * y) ≤
      Real.exp (θ ^ 2 * κ) * Real.exp (θ * ((1 - p) * x + p * y)) := by
  have hd2 : (y - x) ^ 2 ≤ 8 * κ := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at h
    have h2 := mul_le_mul_of_nonneg_left hκ2 hκ0
    linarith only [h, h2]
  have h1 := Rqc.bernoulli_mgf_le hp0 hp1 (θ * (y - x))
  have h2 : Real.exp (θ * y) = Real.exp (θ * x) * Real.exp (θ * (y - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg θ)
  calc (1 - p) * Real.exp (θ * x) + p * Real.exp (θ * y)
      = Real.exp (θ * x) * (1 - p + p * Real.exp (θ * (y - x))) := by
        rw [h2]
        ring
    _ ≤ Real.exp (θ * x) * Real.exp (θ * (y - x) * p + (θ * (y - x)) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (θ * x + (θ * (y - x) * p + (θ * (y - x)) ^ 2 / 8)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (θ ^ 2 * κ + θ * ((1 - p) * x + p * y)) := Real.exp_le_exp.2 (by linarith only [h3])
    _ = _ := Real.exp_add _ _

/-- One gate of the chain on the exponential of a sum of products of signs. -/
theorem stepL_exp_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (e : Edge n) {c : Finset (Fin n) → ℝ}
    (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) (θ : ℝ) (D : Finset (Fin n)) :
    stepL a e (fun D => Real.exp (θ * char c D)) D ≤
      Real.exp (θ ^ 2 * cross e c) * Real.exp (θ * stepL a e (char c) D) := by
  have hp := flipP_mem ha0 ha e D
  have hx0 : 0 ≤ cross e c := sum_nonneg fun B _ => mul_nonneg (hc B) (by split_ifs <;> norm_num)
  have h := two_point_exp_le hp.1 hp.2 hx0 (cross_le_two e hc hphi) (abs_char_symmDiff_sub_le e hc D) θ
  rw [stepL_apply, stepL_apply]
  exact h

/-- **The exponential moment of a sum of products of signs**, for every list of gates. -/
theorem evL_exp_char_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2) (θ : ℝ) (r : List (Edge n))
    (c : Finset (Fin n) → ℝ) (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) :
    evL a r (fun D => Real.exp (θ * char c D)) ≤
      Real.exp (θ * evL a r (char c) + θ ^ 2 * ((∑ B, c B - evL a r (char c)) / (1 - 2 * a))) := by
  have hκ : 0 < 1 - 2 * a := by linarith only [ha]
  induction r generalizing c with
  | nil =>
    have h : char c ∅ = ∑ B, c B := by simp [char, Finset.sum_apply, chiB_empty_right]
    change Real.exp (θ * char c ∅) ≤
      Real.exp (θ * char c ∅ + θ ^ 2 * ((∑ B, c B - char c ∅) / (1 - 2 * a)))
    rw [h, sub_self, zero_div, mul_zero, add_zero]
  | cons e r ih =>
    have h1 := ih (back a e c) (back_nonneg ha0 e hc) (sum_back_site_le ha.le e hc hphi)
    rw [← stepL_char, sum_back] at h1
    have hle : stepL a e (fun D => Real.exp (θ * char c D)) ≤
        Real.exp (θ ^ 2 * cross e c) • fun D => Real.exp (θ * stepL a e (char c) D) :=
      fun D => stepL_exp_le ha0 ha.le e hc hphi θ D
    have h2 := evL_mono ha0 ha.le r hle
    rw [map_smul, smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θ ^ 2 * cross e c)).le
    simp only [evL, LinearMap.comp_apply]
    refine (h2.trans h3).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    rw [sub_right_comm, sub_div, mul_div_cancel_left₀ _ hκ.ne']
    ring

/-! ## The sum of the `n` signs -/

/-- The sum of the signs of the `n` sites. -/
def siteSum (D : Finset (Fin n)) : ℝ := ∑ i, chiB {i} D

theorem siteSum_eq_sum : (siteSum : Finset (Fin n) → ℝ) = ∑ i, chiB {i} := by
  funext D
  rw [Finset.sum_apply]
  rfl

/-- **The mean after few gates.** If the list has `L` gates with `4 L log((q²+1)/2) ≤ n x`, the mean of the sum of the
signs is at least `n/q + n (1 − 1/q) e^{−x/2}`. -/
theorem le_evL_siteSum {q : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (r : List (Edge n)) {x : ℝ}
    (hx : 4 * r.length * Real.log ((q ^ 2 + 1) / 2) ≤ n * x) :
    n / q + n * (1 - 1 / q) * Real.exp (-(x / 2)) ≤ evL (q / (q ^ 2 + 1)) r siteSum := by
  refine (le_sum_chainVal hq hn r hx).trans ?_
  rw [siteSum_eq_sum, map_sum]
  refine sum_le_sum fun i _ => ?_
  rw [evL_chiB, pull_eq_schedAct]
  have h := StrongDesign.WeakRelativeLower.prod_chainVal_le (show 1 < q by linarith only [hq]) r {i}
  rwa [prod_singleton] at h

/-- **The exponential moment of the sum of the signs**, for every list of gates. -/
theorem evL_exp_siteSum_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2) (θ : ℝ) (r : List (Edge n)) :
    evL a r (fun D => Real.exp (θ * siteSum D)) ≤
      Real.exp (θ * evL a r siteSum + θ ^ 2 * ((n - evL a r siteSum) / (1 - 2 * a))) := by
  set c : Finset (Fin n) → ℝ := ∑ i : Fin n, Pi.single {i} 1 with hc
  have hw : ∀ w : Finset (Fin n) → ℝ, ∑ B, c B * w B = ∑ i, w {i} := by
    intro w
    simp only [hc, Finset.sum_apply, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp [Pi.single_apply]
  have hchar : char c = siteSum := by
    funext D
    simp only [char, siteSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hw fun B => chiB B D
  have hc0 : ∀ B, 0 ≤ c B := by
    intro B
    simp only [hc, Finset.sum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hphi : ∀ z : Fin n, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1 := by
    intro z
    rw [hw fun B => if z ∈ B then 1 else 0]
    simp
  have hsum : ∑ B, c B = n := by
    have h := hw fun _ => 1
    simpa using h
  have h := evL_exp_char_le ha0 ha θ r c hc0 hphi
  rwa [hchar, hsum] at h

/-- The exponential of the sum of the signs as a combination of products of signs. -/
theorem exp_siteSum (θ : ℝ) (D : Finset (Fin n)) :
    Real.exp (θ * siteSum D) =
      ∑ A : Finset (Fin n), Real.sinh θ ^ A.card * Real.cosh θ ^ (n - A.card) * chiB A D := by
  have h1 : ∀ i : Fin n, Real.exp (θ * chiB {i} D) = Real.sinh θ * sgn D i + Real.cosh θ := by
    intro i
    rw [chiB, prod_singleton, Real.sinh_eq, Real.cosh_eq, sgn]
    split_ifs
    · rw [mul_neg_one]
      ring
    · rw [mul_one]
      ring
  rw [siteSum, mul_sum, Real.exp_sum, prod_congr rfl fun i _ => h1 i, prod_add, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_mul_distrib, prod_const, prod_const, card_univ_diff, Fintype.card_fin, chiB]
  ring

theorem evL_exp_siteSum_eq (a θ : ℝ) (r : List (Edge n)) :
    evL a r (fun D => Real.exp (θ * siteSum D)) =
      ∑ A : Finset (Fin n), Real.sinh θ ^ A.card * Real.cosh θ ^ (n - A.card) * pull a r A := by
  have h : (fun D : Finset (Fin n) => Real.exp (θ * siteSum D)) =
      ∑ A : Finset (Fin n), (Real.sinh θ ^ A.card * Real.cosh θ ^ (n - A.card)) • chiB A := by
    funext D
    simp only [exp_siteSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, map_sum]
  exact sum_congr rfl fun A _ => by rw [map_smul, evL_chiB, smul_eq_mul]

end StrongKDesign.GateCount

end
