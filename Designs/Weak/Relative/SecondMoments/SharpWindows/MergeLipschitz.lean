import Designs.Weak.Relative.SecondMoments.SharpWindows.SwapDecay

/-!
# The effect of one merger on the future swap functions

Let `X'` be the signed partition `X` with the parts `a` and `b` merged. For every set `S` the expectations of the swap
on `S` in `X` and `X'` differ by at most `(9/4) (|S ∩ a|/|a| + |S ∩ b|/|b|)`, and by nothing if `S` is the whole
register (`swapW_merge_le`). With the decay of `SwapDecay.lean`, the expected value of `swapSum` after a list with `j`
disjoint windows differs by at most `(9/2) η^j` between the two initial states (`mergeLip_swapSum`).

## Main definitions

* `MergeLip q G c`: merging two parts changes `G/h` by at most `c`.
* `partMean F S`: the fraction of the sites of `F` that lie in `S`, or `0` if `S` is the whole register.
-/

open private tilt tilt_const_mul tilt_add from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

open Finset

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

variable {n : ℕ} {q : ℝ}

/-! ## Two parts -/

/-- `|1 + s x| |1 + t y| |1 + s t x y| ≥ (1 - x)(1 - y)` for signs `s`, `t` and `x, y ∈ [0, 1]`. -/
private theorem denom_ge {s t x y : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - x) * (1 - y) ≤ (1 + s * x) * (1 + t * y) * (1 + s * t * (x * y)) := by
  have h1 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have h2 : (1 - x) * (1 - y) ≤ 1 - x := mul_le_of_le_one_right (by linarith) (by linarith)
  have h3 : (1 - x) * (1 - y) ≤ 1 - y := mul_le_of_le_one_left (by linarith) (by linarith)
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxy1 : x * y ≤ y := mul_le_of_le_one_left hy0 hx1
  have hxy2 : x * y ≤ x := mul_le_of_le_one_right hx0 hy1
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have a1 : 1 ≤ (1 + 1 * x) * (1 + 1 * y) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have a2 := one_le_mul_of_one_le_of_one_le a1 (by linarith : 1 ≤ 1 + 1 * 1 * (x * y))
    linarith
  · have a1 : (1 - y) ≤ (1 + 1 * x) * (1 + -1 * y) := by nlinarith
    have a2 : (1 - y) * (1 - x) ≤ (1 + 1 * x) * (1 + -1 * y) * (1 + 1 * -1 * (x * y)) :=
      mul_le_mul a1 (by linarith) (by linarith) (by nlinarith)
    linarith
  · have a1 : (1 - x) ≤ (1 + -1 * x) * (1 + 1 * y) := by nlinarith
    have a2 : (1 - x) * (1 - y) ≤ (1 + -1 * x) * (1 + 1 * y) * (1 + -1 * 1 * (x * y)) :=
      mul_le_mul a1 (by linarith) (by linarith) (by nlinarith)
    linarith
  · have a1 : (1 - x) * (1 - y) = (1 + -1 * x) * (1 + -1 * y) := by ring
    rw [← a1]
    exact le_mul_of_one_le_right h1 (by linarith)

/-- One of the two terms of the difference. -/
private theorem term_le {u u' v v' α : ℝ} (hu0 : 0 ≤ u) (hu'0 : 0 ≤ u') (hu'1 : u' ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hv'0 : 0 ≤ v') (hv'1 : v' ≤ 1) (hy : v * v' ≤ 1 / 2) (hα : 0 ≤ α)
    (h : u = 1 ∨ (u ≤ 1 / 2 ∧ u' ≤ α)) :
    u' * v * (1 - u ^ 2) * (1 - v' ^ 2) ≤ 9 / 4 * α * ((1 - u * u') * (1 - v * v')) := by
  have hx : u * u' ≤ u ∨ u = 1 := Or.inl (mul_le_of_le_one_right hu0 hu'1)
  have hyv : v * v' ≤ v' := mul_le_of_le_one_left hv'0 hv1
  have hy0 : 0 ≤ 1 - v * v' := by linarith
  rcases h with rfl | ⟨h1, h2⟩
  · have : 0 ≤ (1 - 1 * u') * (1 - v * v') := mul_nonneg (by linarith) hy0
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) hα) this
    simpa using this
  · have hxu : u * u' ≤ u := mul_le_of_le_one_right hu0 hu'1
    have a1 : u' * (1 + u) ≤ 3 / 2 * α := by nlinarith
    have a2 : v * (1 + v') ≤ 3 / 2 := by nlinarith
    have a3 : 1 - u ≤ 1 - u * u' := by linarith
    have a4 : 1 - v' ≤ 1 - v * v' := by linarith
    have b1 : u' * (1 + u) * (v * (1 + v')) ≤ 3 / 2 * α * (3 / 2) :=
      mul_le_mul a1 a2 (mul_nonneg hv0 (by linarith)) (by linarith)
    have b2 : (1 - u) * (1 - v') ≤ (1 - u * u') * (1 - v * v') :=
      mul_le_mul a3 a4 (by linarith) (by linarith)
    calc u' * v * (1 - u ^ 2) * (1 - v' ^ 2) = u' * (1 + u) * (v * (1 + v')) * ((1 - u) * (1 - v')) := by ring
      _ ≤ 3 / 2 * α * (3 / 2) * ((1 - u * u') * (1 - v * v')) :=
          mul_le_mul b1 b2 (mul_nonneg (by linarith) (by linarith)) (by linarith)
      _ = _ := by ring

/-- **Two parts.** `u = q^(-|S ∩ A|)`, `u' = q^(-|A \ S|)` and `v`, `v'` the same for `B`; `s`, `t` are the signs. -/
private theorem two_parts_le {s t u u' v v' α β : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hu'0 : 0 ≤ u') (hu'1 : u' ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hv'0 : 0 ≤ v') (hv'1 : v' ≤ 1)
    (hx : u * u' ≤ 1 / 2) (hy : v * v' ≤ 1 / 2) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : u = 1 ∨ (u ≤ 1 / 2 ∧ u' ≤ α))
    (h2 : v = 1 ∨ (v ≤ 1 / 2 ∧ v' ≤ β)) :
    |(u + s * u') * (v + t * v') / ((1 + s * (u * u')) * (1 + t * (v * v'))) -
        (u * v + s * t * (u' * v')) / (1 + s * t * (u * u' * (v * v')))| ≤ 9 / 4 * (α + β) := by
  have hx0 : 0 ≤ u * u' := mul_nonneg hu0 hu'0
  have hy0 : 0 ≤ v * v' := mul_nonneg hv0 hv'0
  have hd := denom_ge hs ht hx0 (by linarith) hy0 (by linarith)
  have hd0 : 0 < (1 - u * u') * (1 - v * v') := mul_pos (by linarith) (by linarith)
  have pos : ∀ {s x : ℝ}, (s = 1 ∨ s = -1) → 0 ≤ x → x ≤ 1 / 2 → 0 < 1 + s * x := by
    rintro s x (rfl | rfl) h0 h1 <;> linarith
  have hst : s * t = 1 ∨ s * t = -1 := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have hxy : u * u' * (v * v') ≤ 1 / 2 := by nlinarith
  have p1 := pos hs hx0 hx
  have p2 := pos ht hy0 hy
  have p3 := pos hst (mul_nonneg hx0 hy0) hxy
  have e : (u + s * u') * (v + t * v') / ((1 + s * (u * u')) * (1 + t * (v * v'))) -
      (u * v + s * t * (u' * v')) / (1 + s * t * (u * u' * (v * v'))) =
      (t * (v' * u * (1 - v ^ 2) * (1 - u' ^ 2)) + s * (u' * v * (1 - u ^ 2) * (1 - v' ^ 2))) /
        ((1 + s * (u * u')) * (1 + t * (v * v')) * (1 + s * t * (u * u' * (v * v')))) := by
    rw [div_sub_div _ _ (mul_pos p1 p2).ne' p3.ne']
    congr 1
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> ring
  rw [e, abs_div, abs_of_pos (mul_pos (mul_pos p1 p2) p3), div_le_iff₀ (mul_pos (mul_pos p1 p2) p3)]
  have b1 := term_le hu0 hu'0 hu'1 hv0 hv1 hv'0 hv'1 hy hα h1
  have b2 := term_le hv0 hv'0 hv'1 hu0 hu1 hu'0 hu'1 hx hβ h2
  have n1 : 0 ≤ u' * v * (1 - u ^ 2) * (1 - v' ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hu'0 hv0) (by nlinarith)) (by nlinarith)
  have n2 : 0 ≤ v' * u * (1 - v ^ 2) * (1 - u' ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hv'0 hu0) (by nlinarith)) (by nlinarith)
  have b3 : |t * (v' * u * (1 - v ^ 2) * (1 - u' ^ 2)) + s * (u' * v * (1 - u ^ 2) * (1 - v' ^ 2))| ≤
      v' * u * (1 - v ^ 2) * (1 - u' ^ 2) + u' * v * (1 - u ^ 2) * (1 - v' ^ 2) := by
    rw [abs_le]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> constructor <;> linarith
  have b4 := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 9 / 4 * (α + β))
  have b5 : 9 / 4 * β * ((1 - v * v') * (1 - u * u')) = 9 / 4 * β * ((1 - u * u') * (1 - v * v')) := by ring
  rw [b5] at b2
  linarith

/-! ## All sets of swaps -/

/-- The fraction of the sites of `F` that lie in `S`, or `0` if `S` is the whole register. -/
def partMean (F S : Finset (Fin n)) : ℝ := (∑ i ∈ F, siteInd i S) / F.card

theorem partMean_nonneg (F S : Finset (Fin n)) : 0 ≤ partMean F S :=
  div_nonneg (sum_nonneg fun i _ => siteInd_nonneg i S) (Nat.cast_nonneg _)

theorem partMean_eq {S : Finset (Fin n)} (hS : S ≠ univ) (F : Finset (Fin n)) :
    partMean F S = (F ∩ S).card / F.card := by
  unfold partMean siteInd
  congr 1
  simp only [hS, ne_eq, not_false_eq_true, and_true]
  rw [sum_boole, filter_mem_eq_inter]

theorem inP_mul_outP (q : ℝ) (S F : Finset (Fin n)) : inP q S F * outP q S F = q⁻¹ ^ F.card := by
  rw [inP, outP, ← pow_add, card_inter_add_card_sdiff]

/-- `(1/2)^m ≤ d/(d + m)` for `d ≥ 1`. -/
private theorem half_pow_le {d m : ℕ} (hd : 1 ≤ d) : (1 / 2 : ℝ) ^ m ≤ d / ((d : ℝ) + m) := by
  have h1 : (1 : ℝ) + m ≤ 2 ^ m := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) m
    norm_num at this
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [one_div, inv_pow, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (by positivity)]
  nlinarith

private theorem inv_le_half (hq : 2 ≤ q) : 0 < q⁻¹ ∧ q⁻¹ ≤ 1 / 2 := by
  constructor
  · positivity
  · rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith

/-- The hypotheses of `two_parts_le` for the part `F` and the set `S`. -/
private theorem part_facts (hq : 2 ≤ q) {S F : Finset (Fin n)} (hS : S ≠ univ) (hF : F.Nonempty) :
    0 ≤ inP q S F ∧ inP q S F ≤ 1 ∧ 0 ≤ outP q S F ∧ outP q S F ≤ 1 ∧ inP q S F * outP q S F ≤ 1 / 2 ∧
      (inP q S F = 1 ∨ (inP q S F ≤ 1 / 2 ∧ outP q S F ≤ partMean F S)) := by
  obtain ⟨h0, h1⟩ := inv_le_half hq
  have hle : ∀ {m : ℕ}, 1 ≤ m → q⁻¹ ^ m ≤ 1 / 2 := fun hm =>
    (pow_le_pow_of_le_one h0.le (by linarith) hm).trans (by rw [pow_one]; exact h1)
  refine ⟨pow_nonneg h0.le _, pow_le_one₀ h0.le (by linarith), pow_nonneg h0.le _, pow_le_one₀ h0.le (by linarith), ?_,
    ?_⟩
  · rw [inP_mul_outP]
    exact hle (card_pos.2 hF)
  · rcases Nat.eq_zero_or_pos (F ∩ S).card with h | h
    · exact Or.inl (by rw [inP, h, pow_zero])
    · refine Or.inr ⟨hle h, ?_⟩
      have h2 : (F.card : ℝ) = (F ∩ S).card + (F \ S).card := by
        exact_mod_cast (card_inter_add_card_sdiff F S).symm
      rw [partMean_eq hS, h2]
      exact (pow_le_pow_left₀ h0.le h1 _).trans (half_pow_le h)

theorem swapF_empty_set (q : ℝ) (t : Bool) (F : Finset (Fin n)) :
    swapF q ∅ t F = 1 + spin t * (inP q ∅ F * outP q ∅ F) := by
  simp [swapF, inP, outP]

/-- The factor of one part is largest for the empty set of swaps. -/
theorem abs_swapF_le (hq : 1 ≤ q) (S : Finset (Fin n)) (t : Bool) (F : Finset (Fin n)) :
    |swapF q S t F| ≤ swapF q ∅ t F := by
  have h0 : 0 < q⁻¹ := by positivity
  have h1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  rw [swapF_empty_set, inP_mul_outP, ← inP_mul_outP q S F]
  have a0 : 0 ≤ inP q S F := pow_nonneg h0.le _
  have a1 : inP q S F ≤ 1 := pow_le_one₀ h0.le h1
  have b0 : 0 ≤ outP q S F := pow_nonneg h0.le _
  have b1 : outP q S F ≤ 1 := pow_le_one₀ h0.le h1
  unfold swapF
  rw [abs_le]
  cases t <;> simp only [spin, Bool.false_eq_true, ite_true, ite_false] <;> constructor <;>
    nlinarith [mul_nonneg a0 b0, mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1), mul_nonneg a0 (sub_nonneg.2 b1),
      mul_nonneg b0 (sub_nonneg.2 a1)]

theorem swapW_univ (q : ℝ) (X : SLab n) : swapW q X univ = X.sgn * X.h q := by
  unfold swapW labelProd SLab.h SLab.sgn
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  have hk : X.fib k \ univ = ∅ := by
    ext i
    simp
  simp only [swapF, inP, outP, inter_univ, hk, card_empty, pow_zero]
  rcases spin_cases (X.t k) with h | h <;> rw [h] <;> ring

theorem h_eq_swapW (q : ℝ) (X : SLab n) : X.h q = labelProd (swapF q ∅) X := (swapW_empty q X).symm

private theorem swapF_true_empty (q : ℝ) (S : Finset (Fin n)) : swapF q S true ∅ = 2 := by
  simp [swapF, inP, outP, spin]
  norm_num

/-- A label without sites has sign `+` if the weight is positive. -/
private theorem sign_of_empty {X : SLab n} (hX : 0 < X.h q) {a : Fin n} (ha : X.fib a = ∅) : X.t a = true := by
  by_contra h
  have h' : X.t a = false := by simpa using h
  refine hX.ne' (prod_eq_zero (mem_univ a) ?_)
  rw [ha, h']
  simp [spin]

/-- **One merger, one set of swaps.** Merging the parts `a` and `b` changes the expectation of the swap on `S` by at
most `(9/4) (|S ∩ a|/|a| + |S ∩ b|/|b|)`, and by nothing if `S` is the whole register. One of the parts may be empty. -/
theorem swapW_merge_le (hq : 2 ≤ q) (X : SLab n) {a b : Fin n} (hab : a ≠ b)
    (hne : (X.fib a ∪ X.fib b).Nonempty) (hX : 0 < X.h q) (S : Finset (Fin n)) :
    |swapW q X S / X.h q - swapW q (X.merge a b) S / (X.merge a b).h q| ≤
      9 / 4 * (partMean (X.fib a) S + partMean (X.fib b) S) := by
  have hq1 : 1 < q := by linarith
  have hrhs : 0 ≤ 9 / 4 * (partMean (X.fib a) S + partMean (X.fib b) S) :=
    mul_nonneg (by norm_num) (add_nonneg (partMean_nonneg _ _) (partMean_nonneg _ _))
  -- the common factor
  have hR1 : |labelRest (swapF q S) X a b| ≤ labelRest (swapF q ∅) X a b := by
    unfold labelRest
    rw [abs_prod]
    exact prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => abs_swapF_le hq1.le S _ _
  have hXs := labelProd_split (swapF q ∅) X hab
  rw [← h_eq_swapW] at hXs
  have hR0 : 0 < labelRest (swapF q ∅) X a b := by
    refine lt_of_le_of_ne ((abs_nonneg _).trans hR1) fun h => ?_
    rw [← h, mul_zero] at hXs
    exact hX.ne' hXs
  have hMs := labelProd_merge (swapF q ∅) X hab
  rw [← h_eq_swapW] at hMs
  have hXS : swapW q X S = _ := labelProd_split (swapF q S) X hab
  have hMS : swapW q (X.merge a b) S = _ := labelProd_merge (swapF q S) X hab
  -- the whole register
  by_cases hS : S = univ
  · have h1 : X.h q ≠ 0 := hX.ne'
    by_cases h2 : (X.merge a b).h q = 0
    · exfalso
      rw [hMs, swapF_true_empty] at h2
      have h3 : swapF q ∅ (X.t a == X.t b) (X.fib a ∪ X.fib b) = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · norm_num at h
          · exact h
        · exact absurd h hR0.ne'
      have h4 := inv_le_half hq
      have h5 : q⁻¹ ^ (X.fib a ∪ X.fib b).card ≤ 1 / 2 :=
        (pow_le_pow_of_le_one h4.1.le (by linarith) (card_pos.2 hne)).trans (by rw [pow_one]; exact h4.2)
      have h6 : 0 ≤ q⁻¹ ^ (X.fib a ∪ X.fib b).card := pow_nonneg h4.1.le _
      rw [swapF_empty_set, inP_mul_outP] at h3
      rcases spin_cases (X.t a == X.t b) with h | h <;> rw [h] at h3 <;> linarith
    · rw [hS, swapW_univ, swapW_univ, SLab.sgn_merge X hab, mul_div_cancel_right₀ _ h1, mul_div_cancel_right₀ _ h2,
        sub_self, abs_zero]
      rw [hS] at hrhs
      exact hrhs
  rw [hXS, hMS, hXs, hMs, swapF_true_empty, swapF_true_empty]
  generalize labelRest (swapF q S) X a b = R' at *
  generalize labelRest (swapF q ∅) X a b = R at *
  rcases (X.fib a).eq_empty_or_nonempty with ha | ha
  · -- the part `a` is empty
    rw [sign_of_empty hX ha, ha, swapF_true_empty, swapF_true_empty, empty_union, Bool.true_beq, sub_self, abs_zero]
    rw [ha] at hrhs
    exact hrhs
  rcases (X.fib b).eq_empty_or_nonempty with hb | hb
  · have ht : (X.t a == true) = X.t a := by cases X.t a <;> rfl
    rw [sign_of_empty hX hb, hb, swapF_true_empty, swapF_true_empty, union_empty, ht,
      mul_comm (swapF q S _ _) 2, mul_comm (swapF q ∅ _ _) 2, sub_self, abs_zero]
    rw [hb] at hrhs
    exact hrhs
  -- both parts have sites
  obtain ⟨u0, u1, u'0, u'1, hx, h1⟩ := part_facts hq hS ha
  obtain ⟨v0, v1, v'0, v'1, hy, h2⟩ := part_facts hq hS hb
  have hdisj : Disjoint (X.fib a) (X.fib b) :=
    disjoint_left.2 fun s h1 h2 => hab ((SLab.mem_fib.1 h1).symm.trans (SLab.mem_fib.1 h2))
  have key := two_parts_le (spin_cases (X.t a)) (spin_cases (X.t b)) u0 u1 u'0 u'1 v0 v1 v'0 v'1 hx hy
    (partMean_nonneg (X.fib a) S) (partMean_nonneg (X.fib b) S) h1 h2
  have e1 : swapF q ∅ (X.t a) (X.fib a) = 1 + spin (X.t a) * (inP q S (X.fib a) * outP q S (X.fib a)) := by
    rw [swapF_empty_set, inP_mul_outP, inP_mul_outP]
  have e2 : swapF q ∅ (X.t b) (X.fib b) = 1 + spin (X.t b) * (inP q S (X.fib b) * outP q S (X.fib b)) := by
    rw [swapF_empty_set, inP_mul_outP, inP_mul_outP]
  have e3 : swapF q ∅ (X.t a == X.t b) (X.fib a ∪ X.fib b) = 1 + spin (X.t a) * spin (X.t b) *
      (inP q S (X.fib a) * outP q S (X.fib a) * (inP q S (X.fib b) * outP q S (X.fib b))) := by
    rw [swapF_empty_set, SLab.spin_beq, inP_mul_outP, inP_mul_outP, inP_mul_outP, card_union_of_disjoint hdisj, pow_add]
  have e4 : swapF q S (X.t a == X.t b) (X.fib a ∪ X.fib b) = inP q S (X.fib a) * inP q S (X.fib b) +
      spin (X.t a) * spin (X.t b) * (outP q S (X.fib a) * outP q S (X.fib b)) := by
    rw [swapF, SLab.spin_beq, inP_union q S hdisj, outP_union q S hdisj]
  have e5 : swapF q S (X.t a) (X.fib a) = inP q S (X.fib a) + spin (X.t a) * outP q S (X.fib a) := rfl
  have e6 : swapF q S (X.t b) (X.fib b) = inP q S (X.fib b) + spin (X.t b) * outP q S (X.fib b) := rfl
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6] at key
  have hfac : ∀ x y z w : ℝ, x * y * R' / (z * w * R) = x * y / (z * w) * (R' / R) := fun x y z w => by
    rw [mul_div_mul_comm]
  have hfac2 : ∀ x z : ℝ, 2 * x * R' / (2 * z * R) = x / z * (R' / R) := fun x z => by
    rw [mul_div_mul_comm, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hfac, hfac2, ← sub_mul, abs_mul]
  have hRR : |R' / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR0, div_le_one hR0]
    exact hR1
  exact (mul_le_of_le_one_right (abs_nonneg _) hRR).trans key

/-! ## The future of `swapSum` -/

/-- Merging two parts changes `G/h` by at most `c`. One of the two parts may have no site. -/
def MergeLip (q : ℝ) (G : SLab n → ℝ) (c : ℝ) : Prop :=
  ∀ (X : SLab n) (a b : Fin n), a ≠ b → (X.fib a ∪ X.fib b).Nonempty → 0 < X.h q →
    |G X / X.h q - G (X.merge a b) / (X.merge a b).h q| ≤ c

theorem MergeLip.add {G G' : SLab n → ℝ} {c c' : ℝ} (h : MergeLip q G c) (h' : MergeLip q G' c') :
    MergeLip q (fun X => G X + G' X) (c + c') := by
  intro X a b hab hne hX
  have h1 := h X a b hab hne hX
  have h2 := h' X a b hab hne hX
  rw [add_div, add_div, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem MergeLip.const_mul {G : SLab n → ℝ} {c : ℝ} (h : MergeLip q G c) (r : ℝ) :
    MergeLip q (fun X => r * G X) (|r| * c) := by
  intro X a b hab hne hX
  have h1 := h X a b hab hne hX
  rw [mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg r)

theorem MergeLip.mono {G : SLab n → ℝ} {c c' : ℝ} (h : MergeLip q G c) (hc : c ≤ c') : MergeLip q G c' :=
  fun X a b hab hne hX => (h X a b hab hne hX).trans hc

theorem tilt_sum (q : ℝ) {ι : Type*} (s : Finset ι) (G : ι → SLab n → ℝ) (L : List (Edge n)) : ∀ X : SLab n,
    tilt q (fun Y => ∑ i ∈ s, G i Y) L X = ∑ i ∈ s, tilt q (G i) L X := by
  induction L with
  | nil => exact fun X => rfl
  | cons e L ih =>
    intro X
    simp only [tilt, ih]
    split_ifs
    · rfl
    · simp only [sum_add_distrib, mul_sum]

/-- The mean of `swapSum` over the final states, through the action on functions of sets. -/
theorem tilt_swapSum (hq : 1 < q) (L : List (Edge n)) (X : SLab n) :
    tilt q (swapSum q) L X = ∑ x, swapList q L (swapW q X) {x} := by
  have h : swapSum (n := n) q = fun Y => ∑ x, swapW q Y {x} := rfl
  rw [h, tilt_sum]
  exact sum_congr rfl fun x _ => tilt_swapW hq {x} L X

/-- **One merger changes the future of `swapSum` by at most `(9/2) η^j`**, if the future gates lower the weight of the
sets of swaps by `η^j`. -/
theorem mergeLip_swapSum (hq : 2 ≤ q) {L : List (Edge n)} {j : ℕ} (hL : Decays q L j) :
    MergeLip q (tilt q (swapSum q) L) (9 / 2 * eta q ^ j) := by
  intro X a b hab hne hX
  have hq1 : 1 < q := by linarith
  have hη := (zero_lt_eta hq1).le
  have hΦ : PosFun fun f : Finset (Fin n) → ℝ => ∑ x, swapList q L f {x} := posFun_sites.comp_swapList hq1 L
  set Φ : (Finset (Fin n) → ℝ) → ℝ := fun f => ∑ x, swapList q L f {x} with hΦdef
  have hmean : ∀ F : Finset (Fin n), Φ (partMean F) ≤ eta q ^ j := fun F => by
    have h1 : partMean F = fun S => (F.card : ℝ)⁻¹ * ∑ i ∈ F, siteInd i S := by
      funext S
      rw [partMean, div_eq_inv_mul]
    rw [h1, hΦ.smul, hΦ.sum]
    have h2 : ∑ i ∈ F, Φ (siteInd i) ≤ F.card * eta q ^ j := by
      refine (sum_le_sum fun i _ => sum_swapList_siteInd_le hL i).trans ?_
      rw [sum_const, nsmul_eq_mul]
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp only [card_empty, Nat.cast_zero, inv_zero, zero_mul]
      exact pow_nonneg hη j
    · have h3 : (0 : ℝ) < F.card := by exact_mod_cast card_pos.2 hF
      rw [inv_mul_le_iff₀ h3]
      exact h2
  rw [tilt_swapSum hq1, tilt_swapSum hq1]
  change |Φ (swapW q X) / X.h q - Φ (swapW q (X.merge a b)) / (X.merge a b).h q| ≤ _
  -- the difference as one value of the functional
  have hdiff : Φ (swapW q X) / X.h q - Φ (swapW q (X.merge a b)) / (X.merge a b).h q =
      Φ (fun S => (X.h q)⁻¹ * swapW q X S + -((X.merge a b).h q)⁻¹ * swapW q (X.merge a b) S + 0 * 0) := by
    have := hΦ.linear (X.h q)⁻¹ (-((X.merge a b).h q)⁻¹) 0 (swapW q X) (swapW q (X.merge a b)) fun _ => 0
    rw [this]
    ring
  have hB : ∀ c : ℝ, Φ (fun S => c * partMean (X.fib a) S + c * partMean (X.fib b) S + 0 * 0) =
      c * (Φ (partMean (X.fib a)) + Φ (partMean (X.fib b))) := fun c => by
    have := hΦ.linear c c 0 (partMean (X.fib a)) (partMean (X.fib b)) fun _ => 0
    rw [this]
    ring
  set f : Finset (Fin n) → ℝ := fun S =>
    (X.h q)⁻¹ * swapW q X S + -((X.merge a b).h q)⁻¹ * swapW q (X.merge a b) S + 0 * 0 with hf
  have hpt : ∀ S, |f S| ≤
      9 / 4 * (partMean (X.fib a) S + partMean (X.fib b) S) := fun S => by
    have e : (X.h q)⁻¹ * swapW q X S + -((X.merge a b).h q)⁻¹ * swapW q (X.merge a b) S + 0 * 0 =
        swapW q X S / X.h q - swapW q (X.merge a b) S / (X.merge a b).h q := by ring
    simp only [hf]
    rw [e]
    exact swapW_merge_le hq X hab hne hX S
  have hup := hΦ.mono f (fun S => 9 / 4 * partMean (X.fib a) S + 9 / 4 * partMean (X.fib b) S + 0 * 0) fun S => by
    have := (abs_le.1 (hpt S)).2
    linarith
  have hlo := hΦ.mono (fun S => -(9 / 4) * partMean (X.fib a) S + -(9 / 4) * partMean (X.fib b) S + 0 * 0) f fun S => by
    have := (abs_le.1 (hpt S)).1
    linarith
  rw [hB] at hup hlo
  have h1 := hmean (X.fib a)
  have h2 := hmean (X.fib b)
  rw [hdiff, abs_le]
  constructor <;> linarith

end StrongDesign.SharpWindows
