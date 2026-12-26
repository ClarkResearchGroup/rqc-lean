import Designs.TwoCopies.SupportCoupling.Criterion
import Misc.Designs.Sharpenings.PairsStrong.OneGate

/-!
# Uniformly random pairs of sites: two queries in the same direction, sharp rate

Two label strings differ at two sites. If the two labels are different (type S) the potential is
`boundS q n k = (q + 1) N/((q - 1) N + 2 k)`, where `N = n - 2` and `k` is the number of labels `false` at the other
sites; if they are equal (type P) it is `boundP = √n · boundS²`. One gate on a uniformly random pair of sites reduces
both by the factor `pairSameRate n q = 1 - G/n + 8/(n √n)`, `G = 2 (1 - u) = 2 (q² - 1)/(q² + 1)`, `u = oneSiteProb q`.

With `y = (q - 1) N + 2 k` and `x = 4/y`, a flip of two of the other labels changes `y` by `± 4`. To first order in `x`
the change of the mean of the potential is exactly `- G N` (`drift_le`), and the remaining terms are bounded by a
constant. The type S strings that a difference of type P can turn into cost `O(N/√n)`, because `boundS ≤ boundP/√n`.

## Main results

* `stepP_le`, `stepS_le`: one gate.
* `edgeLe_iterate`: `T` gates.
* `pairSameDirection`: the advantage is at most `(9/2) n √n · pairSameRate n q ^ T`, plus the probability that some site
  is untouched.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign

open StrongKDesign BlockEquilibration

variable {n q : ℕ}

/-- The potential for two strings that differ at two sites with different labels. -/
def boundS (q n k : ℕ) : ℝ := ((q : ℝ) + 1) * (n - 2) / (((q : ℝ) - 1) * (n - 2) + 2 * k)

/-- The potential for two strings that differ at two sites with equal labels. -/
def boundP (q n k : ℕ) : ℝ := √n * boundS q n k ^ 2

/-- The factor of one gate. -/
def pairSameRate (n q : ℕ) : ℝ := 1 - 2 * (1 - oneSiteProb q) / n + 8 / (n * √n)

/-! ## The drift -/

private theorem coin_eq (q : ℕ) : upCoin q = ((q : ℝ) + 1) ^ 2 * (oneSiteProb q / 4) ∧
    dnCoin q = ((q : ℝ) - 1) ^ 2 * (oneSiteProb q / 4) ∧ ((q : ℝ) ^ 2 + 1) * oneSiteProb q = 2 := by
  have h0 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h : ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1)⁻¹ = 1 := mul_inv_cancel₀ h0
  unfold upCoin dnCoin eta oneSiteProb
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-1 / 2) * h
  · linear_combination (-1 / 2) * h
  · linear_combination 2 * h

private theorem coin_mem (q : ℕ) : 0 ≤ upCoin q ∧ 0 ≤ dnCoin q ∧ upCoin q + dnCoin q = 1 := by
  obtain ⟨hA, hB, hu⟩ := coin_eq q
  have h0 : 0 ≤ oneSiteProb q / 4 := by linarith only [oneSiteProb_pos q]
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    exact mul_nonneg (sq_nonneg _) h0
  · rw [hB]
    exact mul_nonneg (sq_nonneg _) h0
  · linear_combination hA + hB + 1 / 2 * hu

/-- The change of the potentials, relative to their values, for the gates away from the difference (first two terms) and
on one of its sites. Here `p`, `k` are the numbers of labels `true` and `false`, and `A`, `B` are `upCoin`, `dnCoin`.
The first inequality is for type P, the second for type S. -/
private theorem drift_le {r u A B p k x : ℝ} (hr : 2 ≤ r) (hu0 : 0 ≤ u) (hu1 : u ≤ 2 / 5) (hu : (r ^ 2 + 1) * u = 2)
    (hA : A = (r + 1) ^ 2 * (u / 4)) (hB : B = (r - 1) ^ 2 * (u / 4)) (hp : 0 ≤ p) (hk : 0 ≤ k) (hx0 : 0 ≤ x)
    (hx : x * ((r - 1) * (p + k) + 2 * k) = 4) :
    p * (p - 1) * B * (-2 * x + 3 * x ^ 2) + k * (k - 1) * A * (2 * x + 6 * x ^ 2) - 4 * p * B - 4 * k * A ≤
        -(2 * (1 - u) * (p + k)) + 30 ∧
      p * (p - 1) * B * (-x + x ^ 2) + k * (k - 1) * A * (x + 2 * x ^ 2) - p * (1 + 2 * B) - k * (1 + 2 * A) ≤
        -(2 * (1 - u) * (p + k)) + 30 := by
  have hu4 : 0 ≤ u / 4 := by linarith only [hu0]
  -- the two coins
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (sq_nonneg _) hu4
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (sq_nonneg _) hu4
  have hAB : A + B = 1 := by linear_combination hA + hB + 1 / 2 * hu
  have hBA : B ≤ A := by
    have h1 : 0 ≤ r * u := mul_nonneg (by linarith only [hr]) hu0
    have h2 : A - B = r * u := by linear_combination hA - hB
    linarith only [h1, h2]
  have hA1 : A ≤ 1 := by linarith only [hAB, hB0]
  have hB2 : B ≤ 1 / 2 := by linarith only [hAB, hBA]
  -- the terms of first order
  have e1 : x * (A * k ^ 2 - B * p ^ 2) = (2 * r * k - (r - 1) * (p + k)) * u := by
    rw [hA, hB]
    linear_combination ((2 * r * k - (r - 1) * (p + k)) * (u / 4)) * hx
  have e2 : 2 * (x * (A * k ^ 2 - B * p ^ 2)) - 4 * p * B - 4 * k * A = -(2 * (1 - u) * (p + k)) := by
    rw [e1, hA, hB]
    linear_combination (-(p + k)) * hu
  -- the sizes of `x p` and `x k`
  have ha0 : 0 ≤ x * p := mul_nonneg hx0 hp
  have hb0 : 0 ≤ x * k := mul_nonneg hx0 hk
  have ha : x * p * (r - 1) ≤ 4 := by
    have h1 : 0 ≤ x * k * (r + 1) := mul_nonneg hb0 (by linarith only [hr])
    linarith only [h1, hx]
  have ha4 : x * p ≤ 4 := by
    have h1 : 0 ≤ x * p * (r - 2) := mul_nonneg ha0 (by linarith only [hr])
    linarith only [h1, ha]
  have hb : x * k ≤ 4 / 3 := by
    have h1 : 0 ≤ x * k * (r - 2) := mul_nonneg hb0 (by linarith only [hr])
    have h2 : 0 ≤ x * p * (r - 1) := mul_nonneg ha0 (by linarith only [hr])
    linarith only [h1, h2, hx]
  -- the other terms
  have q1 : x * p * B ≤ 4 * (1 / 2) := mul_le_mul ha4 hB2 hB0 (by norm_num)
  have q2 : (x * p) ^ 2 * B ≤ 4 ^ 2 * (u / 4) := by
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg ha0 (show 0 ≤ r - 1 by linarith only [hr])) ha 2) hu4
    have h2 : (x * p) ^ 2 * B = (x * p * (r - 1)) ^ 2 * (u / 4) := by
      rw [hB]
      ring
    linarith only [h1, h2]
  have q3 : (x * k) ^ 2 * A ≤ (4 / 3) ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _) hA1).trans (pow_le_pow_left₀ hb0 hb 2)
  have n1 : 0 ≤ x * k * A := mul_nonneg hb0 hA0
  have n2 : 0 ≤ x * (x * p * B) := mul_nonneg hx0 (mul_nonneg ha0 hB0)
  have n3 : 0 ≤ x * (x * k * A) := mul_nonneg hx0 n1
  have n4 : 0 ≤ u * (p + k) := mul_nonneg hu0 (add_nonneg hp hk)
  constructor
  · have e : p * (p - 1) * B * (-2 * x + 3 * x ^ 2) + k * (k - 1) * A * (2 * x + 6 * x ^ 2) - 4 * p * B - 4 * k * A =
        (2 * (x * (A * k ^ 2 - B * p ^ 2)) - 4 * p * B - 4 * k * A) + 2 * (x * p * B) - 2 * (x * k * A) +
          3 * ((x * p) ^ 2 * B) - 3 * (x * (x * p * B)) + 6 * ((x * k) ^ 2 * A) - 6 * (x * (x * k * A)) := by ring
    rw [e, e2]
    linarith only [q1, q2, q3, n1, n2, n3, hu1]
  · have e : p * (p - 1) * B * (-x + x ^ 2) + k * (k - 1) * A * (x + 2 * x ^ 2) - p * (1 + 2 * B) - k * (1 + 2 * A) =
        1 / 2 * (2 * (x * (A * k ^ 2 - B * p ^ 2)) - 4 * p * B - 4 * k * A) - (p + k) + x * p * B - x * k * A +
          (x * p) ^ 2 * B - x * (x * p * B) + 2 * ((x * k) ^ 2 * A) - 2 * (x * (x * k * A)) := by ring
    rw [e, e2]
    linarith only [q1, q2, q3, n1, n2, n3, n4, hu1]

/-! ## One gate, as an inequality of real numbers -/

/-- Type P. `W`, `Pp`, `Pm` are the values of the potential for type P at `k`, `k + 2`, `k - 2`, and `Sp`, `Sm` those
for type S at `k + 1`, `k - 1`. -/
private theorem stepP_real {u A B p k x W Z Pp Pm Sp Sm : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAB : A + B = 1) (hu0 : 0 ≤ u)
    (hp : 0 ≤ p) (hk : 0 ≤ k) (hpp : 0 ≤ p * (p - 1)) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hWZ : 30 * W ≤ 3 * (p + k) * Z)
    (hd : p * (p - 1) * B * (-2 * x + 3 * x ^ 2) + k * (k - 1) * A * (2 * x + 6 * x ^ 2) - 4 * p * B - 4 * k * A ≤
      -(2 * (1 - u) * (p + k)) + 30)
    (h1 : Pp ≤ W * (1 - 2 * x + 3 * x ^ 2))
    (h2 : k * (k - 1) * Pm ≤ k * (k - 1) * (W * (1 + 2 * x + 6 * x ^ 2))) (h3 : Sp ≤ Z)
    (h4 : k * Sm ≤ k * (5 / 4 * Z)) :
    p * (p - 1) * (A * W + B * Pp) + k * (k - 1) * (B * W + A * Pm) + 2 * p * k * W + 4 * p * (A * W + B * Sp) +
        4 * k * (B * W + A * Sm) ≤
      ((p + k + 2) * (p + k + 1) - 2 * (1 - u) * (p + k + 1)) * W + 8 * (p + k + 1) * Z := by
  have t1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hpp hB0)
  have t2 := mul_le_mul_of_nonneg_left h2 hA0
  have t3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hp hB0)
  have t4 := mul_le_mul_of_nonneg_left h4 hA0
  have t5 := mul_le_mul_of_nonneg_right hd hW
  have t6 : 0 ≤ p * Z * A := mul_nonneg (mul_nonneg hp hZ) hA0
  have t7 : 0 ≤ k * Z * B := mul_nonneg (mul_nonneg hk hZ) hB0
  have t8 : 0 ≤ u * W := mul_nonneg hu0 hW
  have t9 : 0 ≤ p * Z := mul_nonneg hp hZ
  obtain rfl : A = 1 - B := by linarith only [hAB]
  linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, hWZ, hZ]

/-- Type S. `W`, `Sp`, `Sm` are the values of the potential for type S at `k`, `k + 2`, `k - 2`. -/
private theorem stepS_real {u A B p k x W Z Sp Sm : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAB : A + B = 1) (hu0 : 0 ≤ u)
    (hp : 0 ≤ p) (hk : 0 ≤ k) (hpp : 0 ≤ p * (p - 1)) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hWZ : 30 * W ≤ 3 * (p + k) * Z)
    (hd : p * (p - 1) * B * (-x + x ^ 2) + k * (k - 1) * A * (x + 2 * x ^ 2) - p * (1 + 2 * B) - k * (1 + 2 * A) ≤
      -(2 * (1 - u) * (p + k)) + 30)
    (h1 : Sp ≤ W * (1 - x + x ^ 2)) (h2 : k * (k - 1) * Sm ≤ k * (k - 1) * (W * (1 + x + 2 * x ^ 2))) :
    p * (p - 1) * (A * W + B * Sp) + k * (k - 1) * (B * W + A * Sm) + 2 * p * k * W + p * (2 * A + 1) * W +
        k * (2 * B + 1) * W + 2 * W ≤
      ((p + k + 2) * (p + k + 1) - 2 * (1 - u) * (p + k + 1)) * W + 8 * (p + k + 1) * Z := by
  have t1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hpp hB0)
  have t2 := mul_le_mul_of_nonneg_left h2 hA0
  have t5 := mul_le_mul_of_nonneg_right hd hW
  have t6 : 0 ≤ p * Z := mul_nonneg hp hZ
  have t7 : 0 ≤ k * Z := mul_nonneg hk hZ
  have t8 : 0 ≤ u * W := mul_nonneg hu0 hW
  obtain rfl : A = 1 - B := by linarith only [hAB]
  linarith only [t1, t2, t5, t6, t7, t8, hWZ, hZ]

/-! ## The potentials at neighbouring values of `k` -/

private theorem boundS_eq {j : ℕ} {y : ℝ} (h : ((q : ℝ) - 1) * (n - 2) + 2 * j = y) :
    boundS q n j = ((q : ℝ) + 1) * (n - 2) / y := by
  subst h
  rfl

private theorem boundS_nonneg (hq : 2 ≤ q) (hn : 10000 ≤ n) (j : ℕ) : 0 ≤ boundS q n j := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) ≤ n - 2 := by linarith only [hn']
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact div_nonneg (mul_nonneg (by linarith only [hq']) h2)
    (add_nonneg (mul_nonneg (by linarith only [hq']) h2) (by linarith only [hj]))

private theorem div_add_four_le {c y x : ℝ} (hc : 0 ≤ c) (hy : 0 < y) (hx0 : 0 ≤ x) (hx : x * y = 4) :
    c / (y + 4) ≤ c / y * (1 - x + x ^ 2) := by
  obtain ⟨S, hS⟩ : ∃ S, S = c / y := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact div_nonneg hc hy.le
  have hcS : c = S * y := by rw [hS, div_mul_cancel₀ _ hy.ne']
  have h1 : 0 ≤ S * y * x ^ 3 := mul_nonneg (mul_nonneg hS0 hy.le) (pow_nonneg hx0 3)
  have e : S * (1 - x + x ^ 2) * (y + 4) = S * y + S * y * x ^ 3 := by
    linear_combination (-(S * (1 - x + x ^ 2))) * hx
  rw [← hS, div_le_iff₀ (by linarith only [hy]), e]
  linarith only [h1, hcS]

private theorem div_sub_four_le {c y x : ℝ} (hc : 0 ≤ c) (hy : 4 < y) (hx1 : x ≤ 1 / 1000) (hx : x * y = 4) :
    c / (y - 4) ≤ c / y * (1 + x + 2 * x ^ 2) := by
  have hy0 : 0 < y := by linarith only [hy]
  obtain ⟨S, hS⟩ : ∃ S, S = c / y := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact div_nonneg hc hy0.le
  have hcS : c = S * y := by rw [hS, div_mul_cancel₀ _ hy0.ne']
  have h1 : 0 ≤ S * y * (x ^ 2 * (1 - 2 * x)) :=
    mul_nonneg (mul_nonneg hS0 hy0.le) (mul_nonneg (sq_nonneg x) (by linarith only [hx1]))
  have e : S * (1 + x + 2 * x ^ 2) * (y - 4) = S * y + S * y * (x ^ 2 * (1 - 2 * x)) := by
    linear_combination (S * (1 + x + 2 * x ^ 2)) * hx
  rw [← hS, div_le_iff₀ (by linarith only [hy]), e]
  linarith only [h1, hcS]

private theorem sq_up_le {s S S' x : ℝ} (hs : 0 ≤ s) (hS' : 0 ≤ S') (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 1000)
    (h : S' ≤ S * (1 - x + x ^ 2)) : s * S' ^ 2 ≤ s * S ^ 2 * (1 - 2 * x + 3 * x ^ 2) := by
  have h1 := pow_le_pow_left₀ hS' h 2
  have h2 : 0 ≤ S ^ 2 * (x ^ 3 * (2 - x)) :=
    mul_nonneg (sq_nonneg S) (mul_nonneg (pow_nonneg hx0 3) (by linarith only [hx1]))
  have h3 : (S * (1 - x + x ^ 2)) ^ 2 + S ^ 2 * (x ^ 3 * (2 - x)) = S ^ 2 * (1 - 2 * x + 3 * x ^ 2) := by ring
  have h4 : S' ^ 2 ≤ S ^ 2 * (1 - 2 * x + 3 * x ^ 2) := by
    rw [← h3]
    exact h1.trans (le_add_of_nonneg_right h2)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 hs

private theorem sq_down_le {s S S' x : ℝ} (hs : 0 ≤ s) (hS' : 0 ≤ S') (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 1000)
    (h : S' ≤ S * (1 + x + 2 * x ^ 2)) : s * S' ^ 2 ≤ s * S ^ 2 * (1 + 2 * x + 6 * x ^ 2) := by
  have h1 := pow_le_pow_left₀ hS' h 2
  have h0 : x ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have h2 : 0 ≤ S ^ 2 * (x ^ 2 * (1 - 4 * x - 4 * x ^ 2)) :=
    mul_nonneg (sq_nonneg S) (mul_nonneg (sq_nonneg x) (by linarith only [hx1, h0]))
  have h3 : (S * (1 + x + 2 * x ^ 2)) ^ 2 + S ^ 2 * (x ^ 2 * (1 - 4 * x - 4 * x ^ 2)) =
      S ^ 2 * (1 + 2 * x + 6 * x ^ 2) := by ring
  have h4 : S' ^ 2 ≤ S ^ 2 * (1 + 2 * x + 6 * x ^ 2) := by
    rw [← h3]
    exact h1.trans (le_add_of_nonneg_right h2)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 hs

/-- The values of `boundS` around `k`, in terms of the value at `k` and `x = 4/((q - 1) (n - 2) + 2 k)`. -/
private theorem boundS_near (hq : 2 ≤ q) (hn : 10000 ≤ n) {k : ℕ} (hk : k + 2 ≤ n) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 / 1000 ∧ x * (((q : ℝ) - 1) * (n - 2) + 2 * k) = 4 ∧ 1 ≤ boundS q n k ∧
      boundS q n (k + 2) ≤ boundS q n k * (1 - x + x ^ 2) ∧ boundS q n (k + 1) ≤ boundS q n k ∧
      (2 ≤ k → boundS q n (k - 2) ≤ boundS q n k * (1 + x + 2 * x ^ 2)) ∧
      (1 ≤ k → boundS q n (k - 1) ≤ 5 / 4 * boundS q n k) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) + 2 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ((q : ℝ) - 1) * (n - 2) + 2 * k = y := ⟨_, rfl⟩
  have hy1 : 9998 ≤ y := by
    have h1 : (n : ℝ) - 2 ≤ ((q : ℝ) - 1) * (n - 2) :=
      le_mul_of_one_le_left (by linarith only [hn']) (by linarith only [hq'])
    linarith only [h1, hy, hn', hk0]
  have hy0 : 0 < y := by linarith only [hy1]
  have hc : 0 ≤ ((q : ℝ) + 1) * (n - 2) := mul_nonneg (by linarith only [hq']) (by linarith only [hn'])
  have hyc : y ≤ ((q : ℝ) + 1) * (n - 2) := by linarith only [hy, hk']
  have hx : 4 / y * y = 4 := div_mul_cancel₀ _ hy0.ne'
  have hx0 : 0 ≤ 4 / y := div_nonneg (by norm_num) hy0.le
  have hx1 : 4 / y ≤ 1 / 1000 := by
    rw [div_le_iff₀ hy0]
    linarith only [hy1]
  have e0 : boundS q n k = ((q : ℝ) + 1) * (n - 2) / y := boundS_eq hy
  have e1 : boundS q n (k + 1) = ((q : ℝ) + 1) * (n - 2) / (y + 2) := boundS_eq (by
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination hy)
  have e2 : boundS q n (k + 2) = ((q : ℝ) + 1) * (n - 2) / (y + 4) := boundS_eq (by
    rw [Nat.cast_add, Nat.cast_ofNat]
    linear_combination hy)
  refine ⟨4 / y, hx0, hx1, by rw [hy, hx], ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [e0, le_div_iff₀ hy0, one_mul]
    exact hyc
  · rw [e0, e2]
    exact div_add_four_le hc hy0 hx0 hx
  · rw [e0, e1]
    exact div_le_div_of_nonneg_left hc hy0 (by linarith only)
  · have e3 : boundS q n (k - 2) = ((q : ℝ) + 1) * (n - 2) / (y - 4) := boundS_eq (by
      rw [Nat.cast_sub h, Nat.cast_ofNat]
      linear_combination hy)
    rw [e0, e3]
    exact div_sub_four_le hc (by linarith only [hy1]) hx1 hx
  · have e4 : boundS q n (k - 1) = ((q : ℝ) + 1) * (n - 2) / (y - 2) := boundS_eq (by
      rw [Nat.cast_sub h, Nat.cast_one]
      linear_combination hy)
    rw [e0, e4]
    generalize ((q : ℝ) + 1) * (n - 2) = c at hc ⊢
    have hcS : c / y * y = c := div_mul_cancel₀ _ hy0.ne'
    have hS0 : 0 ≤ c / y := div_nonneg hc hy0.le
    generalize c / y = S at hcS hS0 ⊢
    have h1 : 0 ≤ S * (y - 10) := mul_nonneg hS0 (by linarith only [hy1])
    rw [div_le_iff₀ (by linarith only [hy1])]
    linarith only [h1, hcS]

/-! ## One gate -/

private theorem cast_mul_pred_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 h1)

private theorem cast_mul_pred_mul_le (k : ℕ) {a b : ℝ} (h : 2 ≤ k → a ≤ b) :
    (k : ℝ) * ((k : ℝ) - 1) * a ≤ k * ((k : ℝ) - 1) * b := by
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · have h3 : (k : ℝ) * ((k : ℝ) - 1) = 0 := by
      rcases (show k = 0 ∨ k = 1 by omega) with h4 | h4 <;> simp [h4]
    rw [h3, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h h2) (cast_mul_pred_nonneg k)

private theorem cast_mul_le (k : ℕ) {a b : ℝ} (h : 1 ≤ k → a ≤ b) : (k : ℝ) * a ≤ k * b := by
  rcases Nat.eq_zero_or_pos k with h1 | h1
  · rw [h1, Nat.cast_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h h1) (Nat.cast_nonneg k)

/-- The numbers of labels `true` and `false` away from the difference. -/
private theorem rest_nonneg {k : ℕ} (hk : k + 2 ≤ n) :
    0 ≤ (n : ℝ) - 2 - k ∧ 0 ≤ ((n : ℝ) - 2 - k) * ((n : ℝ) - 2 - k - 1) := by
  have h : ((n - (k + 2) : ℕ) : ℝ) = (n : ℝ) - 2 - k := by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [← h]
  exact ⟨Nat.cast_nonneg _, cast_mul_pred_nonneg _⟩

private theorem sqrt_sites_mem (hn : 10000 ≤ n) : 100 ≤ √(n : ℝ) ∧ 30 * √(n : ℝ) ≤ 3 * ((n : ℝ) - 2) := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 100 ≤ √(n : ℝ) := (Real.le_sqrt' (by norm_num)).2 (by linarith only [hn'])
  have h2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h3 : 100 * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  exact ⟨h1, by linarith only [h2, h3, hn']⟩

private theorem mul_pairSameRate (hn : 10000 ≤ n) {W Z : ℝ} (hW : W = √n * Z) :
    (n : ℝ) * (n - 1) * (pairSameRate n q * W) =
      ((n : ℝ) * (n - 1) - 2 * (1 - oneSiteProb q) * (n - 1)) * W + 8 * ((n : ℝ) - 1) * Z := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (show (0 : ℝ) < n by linarith only [hn']).ne'
  have hs0 : √(n : ℝ) ≠ 0 := (show 0 < √(n : ℝ) by linarith only [(sqrt_sites_mem hn).1]).ne'
  have h1 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0
  have h2 : √(n : ℝ) * (√(n : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hs0
  rw [hW]
  unfold pairSameRate
  linear_combination (-2 * (1 - oneSiteProb q) * ((n : ℝ) - 1) * (√(n : ℝ) * Z) +
    8 * ((n : ℝ) - 1) * Z * (√(n : ℝ) * (√(n : ℝ))⁻¹)) * h1 + (8 * ((n : ℝ) - 1) * Z) * h2

/-- **One gate, type P.** -/
theorem stepP_le (hq : 2 ≤ q) (hn : 10000 ≤ n) {k : ℕ} (hk : k + 2 ≤ n) :
    stepP q n (boundP q n) (boundS q n) k ≤ n * (n - 1) * (pairSameRate n q * boundP q n k) := by
  obtain ⟨x, hx0, hx1, hx, hS1, hu2, hu1, hd2, hd1⟩ := boundS_near hq hn hk
  obtain ⟨hA, hB, hu⟩ := coin_eq q
  obtain ⟨hA0, hB0, hAB⟩ := coin_mem q
  obtain ⟨hp, hpp⟩ := rest_nonneg hk
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hZ : 0 ≤ boundS q n k ^ 2 := sq_nonneg _
  have hSZ : boundS q n k ≤ boundS q n k ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hS1 (zero_le_one.trans hS1)
    linarith only [h1]
  have hdr := (drift_le hq' (oneSiteProb_pos q).le (oneSiteProb_le hq) hu hA hB hp (Nat.cast_nonneg k) hx0
    (by linear_combination hx)).1
  have hWZ : 30 * boundP q n k ≤ 3 * ((n : ℝ) - 2 - k + k) * boundS q n k ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (sqrt_sites_mem hn).2 hZ
    unfold boundP
    linarith only [h1]
  have key := stepP_real (W := boundP q n k) (Pp := boundP q n (k + 2)) (Pm := boundP q n (k - 2))
    (Sp := boundS q n (k + 1)) (Sm := boundS q n (k - 1)) hA0 hB0 hAB (oneSiteProb_pos q).le hp (Nat.cast_nonneg k) hpp
    (mul_nonneg hs hZ : 0 ≤ boundP q n k) hZ hWZ hdr (sq_up_le hs (boundS_nonneg hq hn _) hx0 hx1 hu2)
    (cast_mul_pred_mul_le k fun h => sq_down_le hs (boundS_nonneg hq hn _) hx0 hx1 (hd2 h)) (hu1.trans hSZ)
    (cast_mul_le k fun h => (hd1 h).trans (by linarith only [hSZ]))
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · unfold stepP
    ring
  · rw [mul_pairSameRate hn (show boundP q n k = √n * boundS q n k ^ 2 from rfl)]
    ring

/-- **One gate, type S.** -/
theorem stepS_le (hq : 2 ≤ q) (hn : 10000 ≤ n) {k : ℕ} (hk : k + 2 ≤ n) :
    stepS q n (boundS q n) k ≤ n * (n - 1) * (pairSameRate n q * boundS q n k) := by
  obtain ⟨x, hx0, -, hx, hS1, hu2, -, hd2, -⟩ := boundS_near hq hn hk
  obtain ⟨hA, hB, hu⟩ := coin_eq q
  obtain ⟨hA0, hB0, hAB⟩ := coin_mem q
  obtain ⟨hp, hpp⟩ := rest_nonneg hk
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hS0 : 0 ≤ boundS q n k := zero_le_one.trans hS1
  have hs0 : √(n : ℝ) ≠ 0 := (show 0 < √(n : ℝ) by linarith only [(sqrt_sites_mem hn).1]).ne'
  have hW : boundS q n k = √n * (boundS q n k / √n) := by
    have h1 : √(n : ℝ) * (√(n : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hs0
    linear_combination (-boundS q n k) * h1
  have hZ : 0 ≤ boundS q n k / √n := div_nonneg hS0 (Real.sqrt_nonneg _)
  have hdr := (drift_le hq' (oneSiteProb_pos q).le (oneSiteProb_le hq) hu hA hB hp (Nat.cast_nonneg k) hx0
    (by linear_combination hx)).2
  have hWZ : 30 * boundS q n k ≤ 3 * ((n : ℝ) - 2 - k + k) * (boundS q n k / √n) := by
    have h1 := mul_le_mul_of_nonneg_right (sqrt_sites_mem hn).2 hZ
    generalize boundS q n k / √(n : ℝ) = D at h1 hW ⊢
    linarith only [h1, hW]
  have key := stepS_real (Sp := boundS q n (k + 2)) (Sm := boundS q n (k - 2)) hA0 hB0 hAB (oneSiteProb_pos q).le hp
    (Nat.cast_nonneg k) hpp hS0 hZ hWZ hdr hu2 (cast_mul_pred_mul_le k hd2)
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · unfold stepS
    ring
  · rw [mul_pairSameRate hn hW]
    ring

/-! ## `T` gates -/

private theorem pairSameRate_nonneg (hn : 10000 ≤ n) : 0 ≤ pairSameRate n q := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have h1 : 2 * (1 - oneSiteProb q) / n ≤ 1 := by
    rw [div_le_one hn0]
    linarith only [hn', oneSiteProb_pos q]
  have h2 : 0 ≤ 8 / ((n : ℝ) * √n) := div_nonneg (by norm_num) (mul_nonneg hn0.le (Real.sqrt_nonneg _))
  unfold pairSameRate
  linarith only [h1, h2]

private theorem stepP_smul (c : ℝ) (bP bS : ℕ → ℝ) (k : ℕ) :
    stepP q n (fun j => c * bP j) (fun j => c * bS j) k = c * stepP q n bP bS k := by
  simp only [stepP]
  ring

private theorem stepS_smul (c : ℝ) (bS : ℕ → ℝ) (k : ℕ) :
    stepS q n (fun j => c * bS j) k = c * stepS q n bS k := by
  simp only [stepS]
  ring

theorem falseOut_add_two_le (z : Config n) (e : Gate n) : falseOut z e + 2 ≤ n := by
  have h1 : (0 : ℝ) ≤ (n : ℝ) - 2 - falseOut z e := by
    rw [← card_class_out_true e z]
    exact Nat.cast_nonneg _
  have h2 : ((falseOut z e + 2 : ℕ) : ℝ) ≤ n := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [h1]
  exact_mod_cast h2

/-- `T` gates. -/
theorem edgeLe_iterate (hq : 2 ≤ q) (hn : 10000 ≤ n) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1)
    {f : Config n → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (T : ℕ) :
    EdgeLe (fun k => pairSameRate n q ^ T * boundP q n k) (fun k => pairSameRate n q ^ T * boundS q n k)
      (labelKernel q (edgeBlock (unifW n) h0 h1) ^ T *ᵥ f) := by
  induction T with
  | zero =>
    intro e z
    have hk := falseOut_add_two_le z e
    obtain ⟨_, _, _, _, hS1, _⟩ := boundS_near hq hn hk
    have hP1 : 1 ≤ boundP q n (falseOut z e) := by
      have h7 : 1 ≤ √(n : ℝ) := by linarith only [(sqrt_sites_mem hn).1]
      unfold boundP
      exact one_le_mul_of_one_le_of_one_le h7 (one_le_pow₀ hS1)
    obtain ⟨h2, h3⟩ := hf z
    obtain ⟨h4, h5⟩ := hf (e.flip z)
    have h6 : |f z - f (e.flip z)| ≤ 1 := abs_le.2 ⟨by linarith only [h2, h5], by linarith only [h3, h4]⟩
    simp only [pow_zero, Matrix.one_mulVec, one_mul]
    split_ifs
    · exact h6.trans hP1
    · exact h6.trans hS1
  | succ T ih =>
    intro e z
    have hk := falseOut_add_two_le z e
    have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : (0 : ℝ) < n * (n - 1) := mul_pos (by linarith only [hn']) (by linarith only [hn'])
    have hr : 0 ≤ pairSameRate n q ^ T := pow_nonneg (pairSameRate_nonneg hn) T
    have e1 : labelKernel q (edgeBlock (unifW n) h0 h1) ^ (T + 1) *ᵥ f =
        labelKernel q (edgeBlock (unifW n) h0 h1) *ᵥ (labelKernel q (edgeBlock (unifW n) h0 h1) ^ T *ᵥ f) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [e1]
    refine (abs_edgeBlock_sub_flip_le hq h0 h1 ih e z).trans ?_
    rw [div_le_iff₀ hD]
    split_ifs
    · refine (le_of_eq (stepP_smul (pairSameRate n q ^ T) (boundP q n) (boundS q n) _)).trans ?_
      refine (mul_le_mul_of_nonneg_left (stepP_le hq hn hk) hr).trans (le_of_eq ?_)
      change _ = pairSameRate n q ^ (T + 1) * boundP q n (falseOut z e) * ((n : ℝ) * (n - 1))
      ring
    · refine (le_of_eq (stepS_smul (pairSameRate n q ^ T) (boundS q n) _)).trans ?_
      refine (mul_le_mul_of_nonneg_left (stepS_le hq hn hk) hr).trans (le_of_eq ?_)
      change _ = pairSameRate n q ^ (T + 1) * boundS q n (falseOut z e) * ((n : ℝ) * (n - 1))
      ring

private theorem boundS_le_three (hq : 2 ≤ q) (hn : 10000 ≤ n) (k : ℕ) : boundS q n k ≤ 3 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < ((q : ℝ) - 1) * (n - 2) := mul_pos (by linarith only [hq']) (by linarith only [hn'])
  have h2 : 0 ≤ ((q : ℝ) - 2) * (n - 2) := mul_nonneg (by linarith only [hq']) (by linarith only [hn'])
  unfold boundS
  rw [div_le_iff₀ (by linarith only [h1, hk0])]
  linarith only [h2, hk0]

/-! ## The advantage -/

theorem labelKernel_randomEdges (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) :
    labelKernel q (randomEdges w h0 h1 T) = labelKernel q (edgeBlock w h0 h1) ^ T :=
  labelKernel_concat_replicate q (edgeBlock w h0 h1) T

private theorem labelKernel_edgeBlock_rev (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) :
    labelKernel q (edgeBlock w h0 h1).rev = labelKernel q (edgeBlock w h0 h1) := by
  ext x y
  rw [labelKernel_apply, labelKernel_apply, RandomSchedule.mean_rev]
  refine Finset.sum_congr rfl fun (d : Edge n) _ => ?_
  change w d * schedKernel (q : ℝ) ([d].reverse.map toGate) x y = w d * schedKernel (q : ℝ) ([d].map toGate) x y
  rw [List.reverse_singleton]

theorem labelKernel_randomEdges_rev (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) :
    labelKernel q (randomEdges w h0 h1 T).rev = labelKernel q (edgeBlock w h0 h1) ^ T := by
  rw [← labelKernel_edgeBlock_rev w h0 h1, ← labelKernel_concat_replicate]
  ext x y
  rw [labelKernel_apply, labelKernel_apply]
  have h := RandomSchedule.mean_rev_concat (List.replicate T (edgeBlock w h0 h1))
    fun S => schedKernel (q : ℝ) (S.map toGate) x y
  rw [List.map_replicate, List.reverse_replicate] at h
  exact h

/-- The total variation distance to the sector projection after `T` gates. -/
theorem sum_pos_sector_sub_pairs_le (hq : 2 ≤ q) (hn : 10000 ≤ n) (h0 : ∀ e, 0 ≤ unifW n e)
    (h1 : ∑ e, unifW n e = 1) (T : ℕ) (σ : Config n) :
    ∑ τ, max (sectorKernel (q : ℝ) σ τ - (labelKernel q (edgeBlock (unifW n) h0 h1) ^ T) σ τ) 0 ≤
      9 / 2 * (n * √n) * pairSameRate n q ^ T := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hr : 0 ≤ pairSameRate n q ^ T := pow_nonneg (pairSameRate_nonneg hn) T
  have hs := (sqrt_sites_mem hn).1
  refine sum_pos_sector_sub_le_of_osc hq1 _ ?_ ?_ (fun f hf x y hxy => ?_) σ
  · rw [← labelKernel_concat_replicate]
    exact labelKernel_stationary hq _
  · rw [← labelKernel_concat_replicate]
    exact fun _ _ => labelKernel_parity hq _
  have hB : 0 ≤ pairSameRate n q ^ T * (√(n : ℝ) * 3 ^ 2) :=
    mul_nonneg hr (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))
  have hedge : ∀ (e : Gate n) (z : Config n), |(labelKernel q (edgeBlock (unifW n) h0 h1) ^ T *ᵥ f) z -
      (labelKernel q (edgeBlock (unifW n) h0 h1) ^ T *ᵥ f) (e.flip z)| ≤
        pairSameRate n q ^ T * (√(n : ℝ) * 3 ^ 2) := by
    intro e z
    have hS := boundS_le_three hq hn (falseOut z e)
    refine (edgeLe_iterate hq hn h0 h1 hf T e z).trans ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (boundS_nonneg hq hn _) hS 2) (Real.sqrt_nonneg _)) hr
    · exact mul_le_mul_of_nonneg_left (hS.trans (by linarith only [hs])) hr
  have h := abs_sub_le_of_parity hB hedge y x hxy.symm
  refine (le_abs_self _).trans (h.trans_eq ?_)
  ring

/-- **Two queries in the same direction**, uniformly random pairs of sites. -/
theorem pairSameDirection [NeZero q] (hq : 2 ≤ q) (hn : 10000 ≤ n) (h0 : ∀ e, 0 ≤ unifW n e)
    (h1 : ∑ e, unifW n e = 1) (T : ℕ) {Q₁ Q₂ : Query} (hQ : Q₁.forward = Q₂.forward) {α : Type} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) :
    (randomEdges (unifW n) h0 h1 T).advantage Q₁ Q₂ x ≤
      9 / 2 * (n * √n) * pairSameRate n q ^ T + (randomEdges (unifW n) h0 h1 T).mean untouchedInd :=
  advantage_same_le_labelKernel hq (by omega) (randomEdges (unifW n) h0 h1 T) Q₁ Q₂ hQ x
    (δ := 9 / 2 * (n * √n) * pairSameRate n q ^ T)
    (by
      rw [labelKernel_randomEdges]
      exact sum_pos_sector_sub_pairs_le hq hn h0 h1 T)
    (by
      rw [labelKernel_randomEdges_rev]
      exact sum_pos_sector_sub_pairs_le hq hn h0 h1 T)

end StrongDesign

end
