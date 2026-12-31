import Mathlib

/-!
# The recursion for the coefficients under random pairs of sites

`c t w` bounds the part of an operator that is traceless on `w` given sites, after `t` gates on uniformly random pairs of the
`N` sites. One gate meets the `w` sites in one site with probability `p₁ = 2w(N-w)/(N(N-1))` and in two with probability
`p₂ = w(w-1)/(N(N-1))`, and gives the inequality `PairRec`. Here `u = 1 - r` and `a² = u/2`.

The explicit function `(X_t + y w/N)^(w/2)` satisfies the opposite inequality, where `X_{t+1} = X_t (1 - (4/N)(r - (9/2) a √X_t))`.
The second term `y w/N` is the effect of the pairs that lie inside the set. As `∑_t √X_t/N` is bounded, `X_t` decays at the
exact rate `4r/N`.

## Main results

* `pairStep_le`: the inequality for one gate;
* **`pairRec_le`**: `c t w ≤ (X_t + y w/N)^(w/2) + z^J`;
* **`pairX_le`**: `X_t ≤ e⁴ z² exp(-4 r t/N)`;
* **`sum_choose_mul_sq_le`**: the squares, summed over all sets of at most `J` sites.
-/

noncomputable section

namespace StrongKDesign

namespace UnifAdd

/-- The probability that a random pair has exactly one site in a set of `w` sites. -/
def pairOne (N w : ℝ) : ℝ := 2 * w * (N - w) / (N * (N - 1))

/-- The probability that a random pair lies inside a set of `w` sites. -/
def pairTwo (N w : ℝ) : ℝ := w * (w - 1) / (N * (N - 1))

/-- The recursion of the coefficients for one random pair, on sets of fewer than `J` sites. -/
def PairRec (r a : ℝ) (n J : ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ t w : ℕ, 1 ≤ w → w < J → c (t + 1) w ≤ (1 - pairOne n w - pairTwo n w) * c t w +
    pairOne n w * ((1 - r) * c t w + a * c t (w + 1)) + pairTwo n w * (2 * a * c t (w - 1) + c t w)

theorem pairOne_ge {N w : ℝ} (hN : 1 < N) (hw : 0 ≤ w) (hwN : w ≤ N) : 2 * w / N * (1 - w / N) ≤ pairOne N w := by
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have e : 2 * w / N * (1 - w / N) = 2 * w * (N - w) / (N * N) := by field_simp
  rw [e, pairOne]
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) h0.le)

theorem pairOne_nonneg {N w : ℝ} (hN : 1 < N) (hw : 0 ≤ w) (hwN : w ≤ N) : 0 ≤ pairOne N w :=
  div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))

theorem pairTwo_nonneg {N w : ℝ} (hN : 1 < N) (hw : 1 ≤ w) : 0 ≤ pairTwo N w :=
  div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))

theorem pairTwo_le {N w : ℝ} (hN : 1 < N) (hw : 1 ≤ w) (hwN : w ≤ N) : pairTwo N w ≤ w / N * (w / N) := by
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  rw [pairTwo, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (w - 1) * N ≤ w * (N - 1) := by nlinarith only [hwN]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ w * N by positivity)
  nlinarith only [h3]

theorem pairOne_add_pairTwo_le_one {N w : ℝ} (hN : 1 < N) (_hwN : w ≤ N) (hw : w ≤ N - 1 ∨ w = N) :
    pairOne N w + pairTwo N w ≤ 1 := by
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  rw [pairOne, pairTwo, ← add_div, div_le_one (by positivity)]
  have e : N * (N - 1) - (2 * w * (N - w) + w * (w - 1)) = (N - w) * (N - 1 - w) := by ring
  have h2 : 0 ≤ (N - w) * (N - 1 - w) := by
    rcases hw with hw | hw
    · exact mul_nonneg (by linarith) (by linarith)
    · rw [hw]; simp
  linarith only [e, h2]

/-! ## One gate -/

/-- The cubic inequality behind the step: `s² = x² + β`. -/
theorem cubic_le {x s β : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hβ : 0 ≤ β) (h : s ^ 2 = x ^ 2 + β) :
    s ^ 3 ≤ 3 / 2 * x ^ 3 + 5 / 2 * (β * s) := by
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ^ 2 = β := ⟨√β, Real.sqrt_nonneg _, Real.sq_sqrt hβ⟩
  have hsx : x ≤ s := by nlinarith only [h, hβ, hs, hx]
  have hsb : b ≤ s := by nlinarith only [h, hb, hs, hb0, sq_nonneg x]
  have hsum : s ≤ x + b := by nlinarith only [h, hb, hs, hb0, hx, mul_nonneg hx hb0]
  have e : s ^ 3 = s * (x ^ 2 + β) := by rw [← h]; ring
  have h1 : s * (x ^ 2 + β) ≤ (x + b) * (x ^ 2 + β) := mul_le_mul_of_nonneg_right hsum (by positivity)
  have h2 : b * x ^ 2 ≤ x * (x ^ 2 + β) / 2 := by
    have := mul_nonneg hx (sq_nonneg (x - b))
    rw [← hb]
    nlinarith only [this]
  have h3 : x * β ≤ s * β := mul_le_mul_of_nonneg_right hsx hβ
  have h4 : b * β ≤ s * β := mul_le_mul_of_nonneg_right hsb hβ
  rw [e]
  nlinarith only [h1, h2, h3, h4]

/-- The inequality for one gate, divided by `s^w`. The left side is `w` times the relative decrease of the square root of
`s² - (4/N)(r - (9/2) a x) x²`. -/
theorem pairStep_core {N w r a x s y : ℝ} (hN : 1 < N) (hw : 1 ≤ w) (hwN : w ≤ N) (hr0 : 0 < r) (_hr1 : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) (hx : 0 ≤ x) (hs : 0 < s) (h : s ^ 2 = x ^ 2 + y * (w / N)) (hs1 : 30 * a * s ≤ r)
    (hs2 : 4 * s ^ 2 ≤ y) (hs3 : 4 * a * s ≤ r * y) (hs4 : 16 * r * x ^ 2 ≤ y) {v : ℝ}
    (hv : v = 4 / N * (r - 9 / 2 * a * x) * (x ^ 2 / s ^ 2)) :
    w * (v / 2 + v ^ 2 / 2) ≤ pairOne N w * (r - 3 * a * s) - 2 * a * pairTwo N w / s := by
  have h0 : 0 < N := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = w / N := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hs20 : 0 < s ^ 2 := by positivity
  have hxs : x ≤ s := by nlinarith only [h, hs, hx, mul_pos hy (hm ▸ hm0 : 0 < w / N)]
  have hax : 0 ≤ r - 9 / 2 * a * x := by nlinarith only [mul_le_mul_of_nonneg_left hxs ha.le, hs1, mul_pos ha hs]
  have hax1 : r - 9 / 2 * a * x ≤ r := by nlinarith only [mul_nonneg ha.le hx]
  have hras : 0 ≤ r - 3 * a * s := by nlinarith only [hs1, mul_pos ha hs]
  have hxx : x ^ 2 / s ^ 2 ≤ 1 := by rw [div_le_one hs20]; exact pow_le_pow_left₀ hx hxs 2
  have hxx0 : 0 ≤ x ^ 2 / s ^ 2 := by positivity
  -- the square of `v`
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv1 : v ≤ 4 / N * r * (x ^ 2 / s ^ 2) := by
    rw [hv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax1 (by positivity)) hxx0
  have hv2 : v ^ 2 ≤ (4 / N) ^ 2 * r ^ 2 * (x ^ 2 / s ^ 2) := by
    refine (pow_le_pow_left₀ hv0 hv1 2).trans ?_
    have e : (4 / N * r * (x ^ 2 / s ^ 2)) ^ 2 = (4 / N) ^ 2 * r ^ 2 * (x ^ 2 / s ^ 2) * (x ^ 2 / s ^ 2) := by ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hxx
  -- the probabilities
  have h1 := mul_le_mul_of_nonneg_right (pairOne_ge hN (by linarith : (0 : ℝ) ≤ w) hwN) hras
  have h2 : 2 * a * pairTwo N w / s ≤ 2 * a * (m * m) / s := by
    have := pairTwo_le hN hw hwN
    rw [← hm] at this
    gcongr
  -- the polynomial inequality
  have hcub := cubic_le hx hs.le (mul_pos hy hm0).le (hm ▸ h)
  have hpoly : (r - 9 / 2 * a * x) * x ^ 2 + 4 / N * r ^ 2 * x ^ 2 ≤
      (1 - m) * (r - 3 * a * s) * s ^ 2 - a * m * s := by
    have e1 : s ^ 2 = x ^ 2 + y * m := by rw [hm]; exact h
    have t1 : 3 * a * s ^ 3 ≤ 9 / 2 * a * x ^ 3 + y * m * r / 4 := by
      have := mul_le_mul_of_nonneg_left hcub (by positivity : (0 : ℝ) ≤ 3 * a)
      have h5 := mul_le_mul_of_nonneg_left hs1 (mul_pos hy hm0).le
      nlinarith only [this, h5]
    have t2 : m * r * s ^ 2 ≤ y * m * r / 4 := by
      have := mul_le_mul_of_nonneg_left hs2 (mul_pos hm0 hr0).le
      nlinarith only [this]
    have t3 : a * m * s ≤ y * m * r / 4 := by
      have := mul_le_mul_of_nonneg_left hs3 hm0.le
      nlinarith only [this]
    have t4 : 4 / N * r ^ 2 * x ^ 2 ≤ y * m * r / 4 := by
      have h6 : 1 / N ≤ m := by rw [hm]; exact div_le_div_of_nonneg_right hw h0.le
      have h7 := mul_le_mul_of_nonneg_left hs4 (by positivity : (0 : ℝ) ≤ 1 / N * r / 4)
      have h8 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ y * r / 4)
      have e : 4 / N * r ^ 2 * x ^ 2 = 1 / N * r / 4 * (16 * r * x ^ 2) := by ring
      rw [e]
      nlinarith only [h7, h8]
    have t5 : 0 ≤ m * (3 * a * s) * s ^ 2 := by positivity
    have e2 : (1 - m) * (r - 3 * a * s) * s ^ 2 =
        r * s ^ 2 - 3 * a * s ^ 3 - m * r * s ^ 2 + m * (3 * a * s) * s ^ 2 := by ring
    have e3 : r * s ^ 2 = r * x ^ 2 + y * m * r := by rw [e1]; ring
    rw [e2, e3]
    nlinarith only [t1, t2, t3, t4, t5]
  -- divide by `s²` and multiply by `2 w/N`
  have hdiv : (r - 9 / 2 * a * x) * (x ^ 2 / s ^ 2) + 4 / N * r ^ 2 * (x ^ 2 / s ^ 2) ≤
      (1 - m) * (r - 3 * a * s) - a * m / s := by
    have h9 := div_le_div_of_nonneg_right hpoly hs20.le
    have e4 : ((r - 9 / 2 * a * x) * x ^ 2 + 4 / N * r ^ 2 * x ^ 2) / s ^ 2 =
        (r - 9 / 2 * a * x) * (x ^ 2 / s ^ 2) + 4 / N * r ^ 2 * (x ^ 2 / s ^ 2) := by ring
    have e5 : ((1 - m) * (r - 3 * a * s) * s ^ 2 - a * m * s) / s ^ 2 = (1 - m) * (r - 3 * a * s) - a * m / s := by
      field_simp
    rwa [e4, e5] at h9
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * m)
  have e6 : 2 * m * ((r - 9 / 2 * a * x) * (x ^ 2 / s ^ 2) + 4 / N * r ^ 2 * (x ^ 2 / s ^ 2)) =
      w * (v / 2) + w * ((4 / N) ^ 2 * r ^ 2 * (x ^ 2 / s ^ 2) / 2) := by
    rw [hv, hm]; ring
  have e7 : 2 * m * ((1 - m) * (r - 3 * a * s) - a * m / s) =
      2 * w / N * (1 - w / N) * (r - 3 * a * s) - 2 * a * (m * m) / s := by
    rw [hm]; ring
  rw [e6, e7] at hmul
  have h10 : w * (v ^ 2 / 2) ≤ w * ((4 / N) ^ 2 * r ^ 2 * (x ^ 2 / s ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith only [hmul, h1, h2, h10]

/-- `(1 + 1/w)^(w+1) ≤ 9`. -/
theorem one_add_inv_pow_le {w : ℕ} (hw : 1 ≤ w) : (1 + 1 / (w : ℝ)) ^ (w + 1) ≤ 9 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have h1 : 1 + 1 / (w : ℝ) ≤ Real.exp (1 / w) := by linarith [Real.add_one_le_exp (1 / (w : ℝ))]
  have h2 : (1 + 1 / (w : ℝ)) ^ (w + 1) ≤ Real.exp (1 / w) ^ (w + 1) := pow_le_pow_left₀ (by positivity) h1 _
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((w + 1 : ℕ) : ℝ) * (1 / w) ≤ 2 := by
    push_cast
    rw [mul_one_div, div_le_iff₀ hw0]
    linarith
  have h4 : Real.exp 2 ≤ 9 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    have := Real.exp_one_lt_d9
    nlinarith only [this, Real.exp_pos 1]
  exact h2.trans ((Real.exp_le_exp.2 h3).trans h4)

/-- `(X + y w/N)^(w/2)`. -/
def pairG (y N X : ℝ) (w : ℕ) : ℝ := √(X + y * (w / N)) ^ w

theorem pairG_nonneg (y N X : ℝ) (w : ℕ) : 0 ≤ pairG y N X w := pow_nonneg (Real.sqrt_nonneg _) _

theorem pairG_succ_le {y N X : ℝ} (hy : 0 < y) (hN : 0 < N) (hX : 0 ≤ X) {w : ℕ} (hw : 1 ≤ w) :
    pairG y N X (w + 1) ≤ 3 * √(X + y * (w / N)) * pairG y N X w := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = X + y * (w / N) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have h1 : X + y * (((w + 1 : ℕ) : ℝ) / N) ≤ A * (1 + 1 / w) := by
    have e : A * (1 + 1 / w) = X + y * (w / N) + X / w + y / N := by rw [hA]; field_simp; ring
    have e2 : X + y * (((w + 1 : ℕ) : ℝ) / N) = X + y * (w / N) + y / N := by push_cast; ring
    rw [e, e2]
    have : 0 ≤ X / w := by positivity
    linarith
  have h2 : pairG y N X (w + 1) ≤ √(A * (1 + 1 / w)) ^ (w + 1) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1) _
  have h3 : √(1 + 1 / (w : ℝ)) ^ (w + 1) ≤ 3 := by
    have h4 : (√(1 + 1 / (w : ℝ)) ^ (w + 1)) ^ 2 ≤ 3 ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
      exact (one_add_inv_pow_le hw).trans (by norm_num)
    exact le_of_sq_le_sq h4 (by norm_num)
  have e3 : √(A * (1 + 1 / w)) ^ (w + 1) = √A ^ (w + 1) * √(1 + 1 / (w : ℝ)) ^ (w + 1) := by
    rw [Real.sqrt_mul hA0.le, mul_pow]
  rw [e3] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
  rw [pairG, ← hA, pow_succ]
  ring

theorem pairG_pred_le {y N X : ℝ} (hy : 0 < y) (hN : 0 < N) (hX : 0 ≤ X) {w : ℕ} (hw : 1 ≤ w) :
    pairG y N X (w - 1) ≤ pairG y N X w / √(X + y * (w / N)) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hA0 : 0 < X + y * (w / N) := by positivity
  have hs : 0 < √(X + y * (w / N)) := Real.sqrt_pos.2 hA0
  rw [le_div_iff₀ hs]
  have h1 : pairG y N X (w - 1) ≤ √(X + y * (w / N)) ^ (w - 1) := by
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) _
    have : ((w - 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast Nat.sub_le w 1
    gcongr
  refine (mul_le_mul_of_nonneg_right h1 hs.le).trans (le_of_eq ?_)
  rw [pairG, ← pow_succ, Nat.sub_add_cancel hw]

/-- One step of the main term. -/
def pairXStep (r a N X : ℝ) : ℝ := X * (1 - 4 / N * (r - 9 / 2 * a * √X))

/-- **One gate**: the explicit function satisfies the opposite of the recursion. -/
theorem pairStep_le {n w : ℕ} {r a X y : ℝ} (hn : 5 ≤ n) (hw : 1 ≤ w) (hwn : w ≤ n) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ha : 0 < a) (hy : 0 < y) (hX : 0 ≤ X) (hs1 : 30 * a * √(X + y * (w / n)) ≤ r) (hs2 : 4 * (X + y * (w / n)) ≤ y)
    (hs3 : 4 * a * √(X + y * (w / n)) ≤ r * y) (hs4 : 16 * r * X ≤ y) :
    (1 - pairOne n w - pairTwo n w) * pairG y n X w +
      pairOne n w * ((1 - r) * pairG y n X w + a * pairG y n X (w + 1)) +
        pairTwo n w * (2 * a * pairG y n X (w - 1) + pairG y n X w) ≤ pairG y n (pairXStep r a n X) w := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (1 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwN : (w : ℝ) ≤ n := by exact_mod_cast hwn
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = X + y * (w / n) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √A := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hA0
  have hsA : s ^ 2 = A := by rw [hs]; exact Real.sq_sqrt hA0.le
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = √X := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hxdef]; exact Real.sqrt_nonneg _
  have hxX : x ^ 2 = X := by rw [hxdef]; exact Real.sq_sqrt hX
  rw [← hA, ← hs] at hs1 hs3
  rw [← hA, ← hsA] at hs2
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 4 / (n : ℝ) * (r - 9 / 2 * a * x) * (x ^ 2 / s ^ 2) := ⟨_, rfl⟩
  have hcore := pairStep_core hN hw1 hwN hr0 hr1 ha hy hx0 hs0 (by rw [hsA, hA, hxX]) hs1 hs2 hs3
    (by rw [hxX]; exact hs4) hv
  have hG : pairG y n X w = s ^ w := by rw [pairG, ← hA, ← hs]
  have hG0 : 0 < s ^ w := by positivity
  have hP := pairOne_nonneg hN (by linarith : (0 : ℝ) ≤ w) hwN
  have hP2 := pairTwo_nonneg hN hw1
  -- the left side
  have h1 : pairG y n X (w + 1) ≤ 3 * s * s ^ w := by
    have := pairG_succ_le hy hN0 hX hw
    rwa [← hA, ← hs, hG] at this
  have h2 : pairG y n X (w - 1) ≤ s ^ w / s := by
    have := pairG_pred_le hy hN0 hX hw
    rwa [← hA, ← hs, hG] at this
  have hleft : (1 - pairOne n w - pairTwo n w) * s ^ w + pairOne n w * ((1 - r) * s ^ w + a * pairG y n X (w + 1)) +
      pairTwo n w * (2 * a * pairG y n X (w - 1) + s ^ w) ≤
        s ^ w * (1 - (pairOne n w * (r - 3 * a * s) - 2 * a * pairTwo n w / s)) := by
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hP ha.le)
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hP2 (by positivity : (0 : ℝ) ≤ 2 * a))
    have e : s ^ w * (1 - (pairOne n w * (r - 3 * a * s) - 2 * a * pairTwo n w / s)) =
        (1 - pairOne n w - pairTwo n w) * s ^ w + pairOne n w * ((1 - r) * s ^ w) + pairOne n w * a * (3 * s * s ^ w) +
          pairTwo n w * (2 * a) * (s ^ w / s) + pairTwo n w * s ^ w := by ring
    rw [e]
    linarith only [h3, h4]
  rw [hG]
  refine hleft.trans ?_
  -- the right side
  have hxs : x ^ 2 / s ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), hsA, hA, hxX]
    have : 0 ≤ y * (w / n) := by positivity
    linarith
  have hxs' : x ≤ s := by
    rw [hxdef, hs, hA]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hax : 0 ≤ r - 9 / 2 * a * x := by nlinarith only [mul_le_mul_of_nonneg_left hxs' ha.le, hs1, mul_pos ha hs0]
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv1 : v ≤ 4 / 5 := by
    have h5 : 4 / (n : ℝ) ≤ 4 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn5
    have h6 : r - 9 / 2 * a * x ≤ 1 := by nlinarith only [mul_nonneg ha.le hx0, hr1]
    rw [hv]
    calc 4 / (n : ℝ) * (r - 9 / 2 * a * x) * (x ^ 2 / s ^ 2) ≤ 4 / 5 * 1 * 1 := by gcongr
      _ = 4 / 5 := by norm_num
  have e8 : pairXStep r a n X + y * (w / n) = A * (1 - v) := by
    have : A * v = 4 / (n : ℝ) * (r - 9 / 2 * a * x) * x ^ 2 := by
      rw [hv, ← hsA]; field_simp
    rw [mul_sub, this, pairXStep, ← hxdef, hA, ← hxX]
    ring
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = v / 2 + v ^ 2 / 2 := ⟨_, rfl⟩
  have hd1 : d ≤ 1 := by rw [hd]; nlinarith only [hv0, hv1]
  have hroot : 1 - d ≤ √(1 - v) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e : 1 - v - (1 - d) ^ 2 = v ^ 2 * (3 - 2 * v - v ^ 2) / 4 := by rw [hd]; ring
    have h7 : 0 ≤ v ^ 2 * (3 - 2 * v - v ^ 2) / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg v) (by nlinarith only [hv0, hv1])) (by norm_num)
    linarith only [e, h7]
  have hright : s ^ w * (1 - d) ^ w ≤ pairG y n (pairXStep r a n X) w := by
    rw [pairG, e8, Real.sqrt_mul hA0.le, ← hs, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hd1]) hroot w) hG0.le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hG0.le) hright
  have hbern := one_add_mul_le_pow (a := -d) (by linarith only [hd1]) w
  have e9 : (1 : ℝ) + -d = 1 - d := by ring
  rw [e9] at hbern
  rw [← hd] at hcore
  linarith only [hbern, hcore]

/-! ## All gates -/

/-- The main term after `t` gates. -/
def pairX (r a N z : ℝ) : ℕ → ℝ
  | 0 => z ^ 2
  | t + 1 => pairXStep r a N (pairX r a N z t)

theorem pairX_nonneg_le {r a N z : ℝ} (hN : 5 ≤ N) (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 < a) (hz : 0 ≤ z)
    (hz1 : 9 * a * z ≤ r) (t : ℕ) :
    0 ≤ pairX r a N z t ∧ pairX r a N z t ≤ (z * Real.exp (-(r / N) * t)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  induction t with
  | zero => simp [pairX, sq_nonneg]
  | succ t ih =>
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = pairX r a N z t := ⟨_, rfl⟩
    rw [← hX] at ih
    have hle1 : Real.exp (-(r / N) * t) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ r / N * t := by positivity
      linarith)
    have hxz : √X ≤ z := Real.sqrt_le_iff.2 ⟨hz, ih.2.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hz hle1) 2)⟩
    have h1 : r / 2 ≤ r - 9 / 2 * a * √X := by nlinarith only [mul_le_mul_of_nonneg_left hxz ha.le, hz1]
    have h2 : r - 9 / 2 * a * √X ≤ 1 := by nlinarith only [mul_nonneg ha.le (Real.sqrt_nonneg X), hr1]
    have h3 : 4 / N ≤ 4 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
    have h4 : 0 ≤ 1 - 4 / N * (r - 9 / 2 * a * √X) := by
      have : 4 / N * (r - 9 / 2 * a * √X) ≤ 4 / 5 * 1 := mul_le_mul h3 h2 (by linarith) (by norm_num)
      linarith
    have h5 : 1 - 4 / N * (r - 9 / 2 * a * √X) ≤ Real.exp (-(r / N)) ^ 2 := by
      have h6 : 4 / N * (r / 2) ≤ 4 / N * (r - 9 / 2 * a * √X) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h7 := Real.add_one_le_exp (2 * -(r / N))
      have e : Real.exp (-(r / N)) ^ 2 = Real.exp (2 * -(r / N)) := by rw [← Real.exp_nat_mul]; norm_num
      have e2 : 4 / N * (r / 2) = 2 * (r / N) := by ring
      rw [e]
      linarith
    have e3 : pairX r a N z (t + 1) = X * (1 - 4 / N * (r - 9 / 2 * a * √X)) := by rw [pairX, ← hX, pairXStep]
    have e4 : (z * Real.exp (-(r / N) * ((t + 1 : ℕ) : ℝ))) ^ 2 =
        (z * Real.exp (-(r / N) * t)) ^ 2 * Real.exp (-(r / N)) ^ 2 := by
      rw [← mul_pow, mul_assoc, ← Real.exp_add]
      push_cast
      ring_nf
    rw [e3, e4]
    exact ⟨mul_nonneg ih.1 h4, mul_le_mul ih.2 h5 h4 (sq_nonneg _)⟩

/-- **The main term decays at the exact rate** `4 r/N` per gate. -/
theorem pairX_le {r a N z : ℝ} (hN : 5 ≤ N) (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 < a) (hz : 0 ≤ z)
    (hz1 : 9 * a * z ≤ r) (t : ℕ) : pairX r a N z t ≤ Real.exp 4 * z ^ 2 * Real.exp (-(4 * r / N) * t) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (-(r / N)) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact Real.exp_pos _
  have hrN : 0 < r / N := by positivity
  have hrN1 : r / N ≤ 1 := by rw [div_le_one hN0]; linarith
  -- `1 - g ≥ r/(2N)`
  have hg1 : r / N / 2 ≤ 1 - g := by
    have h1 := Real.add_one_le_exp (r / N)
    have h2 : g * Real.exp (r / N) = 1 := by rw [hg, ← Real.exp_add]; simp
    have h3 : g * (r / N + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h1 hg0.le).trans h2.le
    nlinarith only [h3, hrN, hrN1, hg0]
  -- the sum of the corrections
  have key : ∀ t : ℕ, pairX r a N z t ≤ z ^ 2 *
      Real.exp (-(4 * r / N) * t + 18 * a / N * (z * ∑ i ∈ Finset.range t, g ^ i)) := by
    intro t
    induction t with
    | zero => simp [pairX]
    | succ t ih =>
      obtain ⟨h0, h1⟩ := pairX_nonneg_le hN hr0 hr1 ha hz hz1 t
      have h2 : √(pairX r a N z t) ≤ z * g ^ t := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans (le_of_eq ?_)⟩
        rw [hg, ← Real.exp_nat_mul]
        congr 3
        ring
      have h3 : 1 - 4 / N * (r - 9 / 2 * a * √(pairX r a N z t)) ≤
          Real.exp (-(4 * r / N) + 18 * a / N * (z * g ^ t)) := by
        have h4 := Real.add_one_le_exp (-(4 * r / N) + 18 * a / N * (z * g ^ t))
        have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 18 * a / N)
        have e : 1 - 4 / N * (r - 9 / 2 * a * √(pairX r a N z t)) =
            -(4 * r / N) + 18 * a / N * √(pairX r a N z t) + 1 := by ring
        rw [e]
        linarith
      have e1 : pairX r a N z (t + 1) =
          pairX r a N z t * (1 - 4 / N * (r - 9 / 2 * a * √(pairX r a N z t))) := rfl
      rw [e1]
      refine (mul_le_mul_of_nonneg_left h3 h0).trans ((mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans
        (le_of_eq ?_))
      rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
      congr 2
      push_cast
      ring
  have hgeom : ∑ i ∈ Finset.range t, g ^ i ≤ 2 * N / r := by
    have h6 : (∑ i ∈ Finset.range t, g ^ i) * (1 - g) ≤ 1 := by
      rw [geom_sum_mul_neg]
      have : 0 ≤ g ^ t := by positivity
      linarith
    have h7 : 0 ≤ ∑ i ∈ Finset.range t, g ^ i := Finset.sum_nonneg fun _ _ => by positivity
    have h8 := (mul_le_mul_of_nonneg_left hg1 h7).trans h6
    rw [le_div_iff₀ hr0]
    have e : (∑ i ∈ Finset.range t, g ^ i) * r = (∑ i ∈ Finset.range t, g ^ i) * (r / N / 2) * (2 * N) := by
      field_simp
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℝ) ≤ 2 * N)]
  refine (key t).trans ?_
  have h9 : 18 * a / N * (z * ∑ i ∈ Finset.range t, g ^ i) ≤ 4 := by
    have h10 := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ 18 * a / N * z)
    have e : 18 * a / N * z * (2 * N / r) = 4 * (9 * a * z / r) := by field_simp; ring
    have h11 : 9 * a * z / r ≤ 1 := (div_le_one hr0).2 hz1
    rw [e] at h10
    linarith
  have h12 : Real.exp (-(4 * r / N) * t + 18 * a / N * (z * ∑ i ∈ Finset.range t, g ^ i)) ≤
      Real.exp 4 * Real.exp (-(4 * r / N) * t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine (mul_le_mul_of_nonneg_left h12 (sq_nonneg z)).trans (le_of_eq (by ring))

/-- **All gates.** If the coefficients on at most `J` sites are at most `z^w` at all times, they are at most
`(X_t + y w/n)^(w/2) + z^J`. -/
theorem pairRec_le {n J : ℕ} {r a z y : ℝ} {c : ℕ → ℕ → ℝ} (hn : 5 ≤ n) (hJn : 2 * J ≤ n) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ha : 0 < a) (hra : a ≤ r) (hJa : 2 * a * J ≤ (r - a) * n) (hy : 0 < y) (hz : 0 ≤ z)
    (hc : ∀ t w, 1 ≤ w → w ≤ J → c t w ≤ z ^ w) (hrec : PairRec r a n J c)
    (hz1 : 30 * a * √(z ^ 2 + y * (J / n)) ≤ r) (hz2 : 4 * (z ^ 2 + y * (J / n)) ≤ y)
    (hz3 : 4 * a * √(z ^ 2 + y * (J / n)) ≤ r * y) (hz4 : 16 * r * z ^ 2 ≤ y) (t : ℕ) :
    ∀ w, 1 ≤ w → w ≤ J → c t w ≤ pairG y n (pairX r a n z t) w + z ^ J := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (1 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  have hzJ : 0 ≤ z ^ J := pow_nonneg hz J
  have hz9 : 9 * a * z ≤ r := by
    have h1 : z ≤ √(z ^ 2 + y * (J / n)) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left h1 ha.le, hz1, mul_nonneg ha.le hz]
  induction t with
  | zero =>
    intro w hw hwJ
    refine (hc 0 w hw hwJ).trans (le_add_of_le_of_nonneg ?_ hzJ)
    refine pow_le_pow_left₀ hz (Real.le_sqrt_of_sq_le ?_) w
    exact le_add_of_nonneg_right (by positivity)
  | succ t ih =>
    intro w hw hwJ
    rcases hwJ.eq_or_lt with rfl | hlt
    · exact (hc (t + 1) w hw le_rfl).trans (le_add_of_nonneg_left (pairG_nonneg _ _ _ _))
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hwJR : (w : ℝ) ≤ J := by exact_mod_cast hwJ
    have hwn : w ≤ n := by omega
    have hwnR : (w : ℝ) ≤ n := by exact_mod_cast hwn
    have hw2 : (w : ℝ) ≤ n - 1 := by
      have : ((w + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : w + 1 ≤ n)
      push_cast at this
      linarith
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = pairX r a n z t := ⟨_, rfl⟩
    obtain ⟨h0, h1⟩ := pairX_nonneg_le hn5 hr0 hr1 ha hz hz9 t
    rw [← hX] at h0 h1 ih
    have hXz : X ≤ z ^ 2 := h1.trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hz
      (Real.exp_le_one_iff.2 (by
        have : 0 ≤ r / (n : ℝ) * t := by positivity
        linarith))) 2)
    have hA : X + y * (w / n) ≤ z ^ 2 + y * (J / n) := by gcongr
    have hsq := Real.sqrt_le_sqrt hA
    have hstep := pairStep_le (y := y) hn hw hwn hr0 hr1 ha hy h0
      ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans hz1) ((mul_le_mul_of_nonneg_left hA (by norm_num)).trans hz2)
      ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans hz3)
      ((mul_le_mul_of_nonneg_left hXz (by positivity)).trans hz4)
    have hP := pairOne_nonneg hN (by linarith : (0 : ℝ) ≤ w) hwnR
    have hP2 := pairTwo_nonneg hN hw1
    have hP3 : 0 ≤ 1 - pairOne n w - pairTwo n w := by
      have := pairOne_add_pairTwo_le_one hN hwnR (Or.inl hw2)
      linarith
    -- the additive error does not grow
    have herr : 2 * a * pairTwo n w ≤ pairOne n w * (r - a) := by
      have h2 : pairOne n w * (r - a) - 2 * a * pairTwo n w =
          2 * w * ((n - w) * (r - a) - a * (w - 1)) / (n * (n - 1)) := by
        rw [pairOne, pairTwo]; ring
      have h3 : 0 ≤ (n - w) * (r - a) - a * (w - 1) := by
        have h4 : (J : ℝ) ≤ n / 2 := by
          have : (2 * J : ℝ) ≤ n := by exact_mod_cast hJn
          linarith
        have h5 : (n : ℝ) / 2 * (r - a) ≤ (n - w) * (r - a) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h6 := mul_le_mul_of_nonneg_left hwJR ha.le
        nlinarith only [h5, h6, hJa, ha]
      have h7 : 0 ≤ 2 * w * ((n - w) * (r - a) - a * (w - 1)) / ((n : ℝ) * (n - 1)) :=
        div_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg hN0.le (by linarith))
      linarith only [h2, h7]
    have hu : c t w ≤ pairG y n X w + z ^ J := ih w hw hwJ
    have hu1 : c t (w + 1) ≤ pairG y n X (w + 1) + z ^ J := ih (w + 1) (by omega) hlt
    have hu2 : pairTwo n w * (2 * a * c t (w - 1)) ≤ pairTwo n w * (2 * a * (pairG y n X (w - 1) + z ^ J)) := by
      rcases Nat.lt_or_ge 1 w with h1w | h1w
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (w - 1) (by omega) (by omega))
          (by positivity)) hP2
      · have : w = 1 := by omega
        subst this
        simp [pairTwo]
    have hr' : 0 ≤ 1 - r := by linarith
    have m1 := mul_le_mul_of_nonneg_left hu hP3
    have m2 := mul_le_mul_of_nonneg_left hu (mul_nonneg hP hr')
    have m3 := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hP ha.le)
    have m4 := mul_le_mul_of_nonneg_left hu hP2
    have m5 := mul_le_mul_of_nonneg_right herr hzJ
    have hX' : pairX r a n z (t + 1) = pairXStep r a n X := by rw [hX]; rfl
    rw [hX']
    refine (hrec t w hw hlt).trans ?_
    nlinarith only [hstep, hu2, m1, m2, m3, m4, m5]

/-! ## The sum over all sets -/

/-- **The squares, summed over all sets of `1 ≤ w ≤ J` sites.** -/
theorem sum_choose_mul_sq_le {n J : ℕ} {X y : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X) (hy : 0 ≤ y) (hy1 : 4 * Real.exp 1 * y ≤ 1) :
    ∑ w ∈ Finset.Icc 1 J, (n.choose w : ℝ) * pairG y n X w ^ 2 ≤ Real.exp (2 * n * X) + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ w ∈ Finset.Icc 1 J, (n.choose w : ℝ) * pairG y n X w ^ 2 ≤
      (2 * n * X) ^ w / w.factorial + (1 / 2) ^ w := by
    intro w _
    have hf : (0 : ℝ) < w.factorial := by exact_mod_cast w.factorial_pos
    have e1 : pairG y n X w ^ 2 = (X + y * (w / n)) ^ w := by
      rw [pairG, ← pow_mul, mul_comm w 2, pow_mul, Real.sq_sqrt (by positivity)]
    have h1 : (X + y * (w / n)) ^ w ≤ 2 ^ w * (X ^ w + (y * (w / n)) ^ w) := by
      have hm : X + y * (w / n) ≤ 2 * max X (y * (w / n)) := by
        linarith [le_max_left X (y * (w / n)), le_max_right X (y * (w / n))]
      refine (pow_le_pow_left₀ (by positivity) hm w).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice X (y * (w / n)) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    have h2 : (n.choose w : ℝ) ≤ n ^ w / w.factorial := Nat.choose_le_pow_div w n
    have h3 : (w : ℝ) ^ w / w.factorial ≤ Real.exp 1 ^ w := by
      have := Real.pow_div_factorial_le_exp (x := (w : ℝ)) (Nat.cast_nonneg w) w
      rwa [← Real.exp_one_pow] at this
    rw [e1]
    calc (n.choose w : ℝ) * (X + y * (w / n)) ^ w
        ≤ n ^ w / w.factorial * (2 ^ w * (X ^ w + (y * (w / n)) ^ w)) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (2 * n * X) ^ w / w.factorial + (2 * y) ^ w * ((w : ℝ) ^ w / w.factorial) := by
          rw [mul_pow (2 * (n : ℝ)) X, mul_pow 2 (n : ℝ), mul_pow 2 y, mul_pow y, div_pow]
          field_simp
      _ ≤ (2 * n * X) ^ w / w.factorial + (2 * y) ^ w * Real.exp 1 ^ w := by gcongr
      _ ≤ (2 * n * X) ^ w / w.factorial + (1 / 2) ^ w := by
          rw [← mul_pow]
          gcongr
          linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (J + 1)) ?_ fun _ _ _ => by positivity)
      (Real.sum_le_exp_of_nonneg (by positivity) (J + 1))
    intro w hw
    rw [Finset.mem_Icc] at hw
    exact Finset.mem_range.2 (by omega)
  · have h4 : ∑ w ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ w = 1 - (1 / 2) ^ J := by
      clear hterm
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        ring
    rw [h4]
    have : (0 : ℝ) ≤ (1 / 2) ^ J := by positivity
    linarith

end UnifAdd

end StrongKDesign

end
