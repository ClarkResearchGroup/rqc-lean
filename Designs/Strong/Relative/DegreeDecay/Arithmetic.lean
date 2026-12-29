import Designs.Strong.Relative.DegreeDecay.Statement

/-!
# From the decay with the number of copies to the number of layers: arithmetic

Suppose that two brickwork layers have norm at most `b j` on traceless operators on `j` copies, where
`b j ≤ exp (-g)` and `b j ≤ C (1 + j)^(-c)` with `g, c > 0` and `C ≥ 1`. The relative error of a circuit after `M + 1`
layers is at most `∑_{j = 1}^k q^(4 n j) (b j)^M`. This file shows that the sum is at most `ε` as soon as
`M ≥ 5 n k log q / (a log (1 + k)) + log (1/ε) / g`, where `a = c g / (g + log C)`. Everything here is about real numbers.

## Proof

Multiply `c log (1 + j) - log C ≤ log (1 / b j)` by `g` and `g ≤ log (1 / b j)` by `log C`, and add:
`log (1 / b j) ≥ a log (1 + j)`. The function `j / log (1 + j)` is nondecreasing, so `M log (1 / b j)` is at least
`5 n j log q + log (1/ε)` for every `j ≤ k`. Since `n log q ≥ log 2`, the term of index `j` is at most `ε 2^(-j)`.

## Main results

* `decayRate g C c = c g / (g + log C)`: the rate `a`;
* `decayRate_mul_log_le_log_inv`: `a log (1 + x) ≤ log (1 / b)` for `b > 0`; `le_exp_neg_decayRate_mul_log` is the same
  bound in the form `b ≤ exp (-a log (1 + x))`, which holds for `b = 0` as well;
* `div_log_one_add_mono`: `x / log (1 + x)` is nondecreasing on `x > 0`;
* `pow_mul_pow_le_of_count`: the term of index `j` is at most `ε 2^(-j)`;
* **`sum_pow_mul_pow_le_of_count`**, **`sum_pow_mul_pow_le_of_depth`**: the sum is at most `ε`, with the count in terms of
  `a`, and with the number of layers of `StrongRelOfDegreeDecay`;
* **`exists_depth_const`**: for fixed `q`, `C` and `c`, a multiple of `n k / log (1 + k) + log (1/ε)` is at least the
  number of layers of `StrongRelOfDegreeDecay`;
* `strongRelBrickworkOrder_of_theorem19`: `Theorem19` and `StrongRelOfDegreeDecay` imply `StrongRelBrickworkOrder`.
-/

noncomputable section

namespace StrongKDesign

/-! ## The rate -/

/-- The rate `a = c g / (g + log C)`. If `b ≤ exp (-g)` and `b ≤ C (1 + j)^(-c)`, then `b ≤ (1 + j)^(-a)`. -/
def decayRate (g C c : ℝ) : ℝ := c * g / (g + Real.log C)

/-- The rate is positive for `g, c > 0` and `C ≥ 1`. -/
theorem decayRate_pos {g C c : ℝ} (hg : 0 < g) (hC : 1 ≤ C) (hc : 0 < c) : 0 < decayRate g C c :=
  div_pos (mul_pos hc hg) (add_pos_of_pos_of_nonneg hg (Real.log_nonneg hC))

/-- **The two bounds combined.** If `0 < b ≤ exp (-g)` and `b ≤ C (1 + x)^(-c)`, then `a log (1 + x) ≤ log (1 / b)` for the
rate `a = c g / (g + log C)`. For `b = 0` use `le_exp_neg_decayRate_mul_log`. -/
theorem decayRate_mul_log_le_log_inv {g C c x b : ℝ} (hg : 0 < g) (hC : 1 ≤ C) (hx : 0 ≤ x) (hb : 0 < b)
    (h1 : b ≤ Real.exp (-g)) (h2 : b ≤ C * (1 + x) ^ (-c)) : decayRate g C c * Real.log (1 + x) ≤ Real.log (1 / b) := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have hx0 : 0 < 1 + x := by linarith only [hx]
  have hL : 0 ≤ Real.log C := Real.log_nonneg hC
  have e1 : Real.log b ≤ -g := (Real.log_le_iff_le_exp hb).2 h1
  have e2 : Real.log b ≤ Real.log C + -c * Real.log (1 + x) := by
    have h := Real.log_le_log hb h2
    rwa [Real.log_mul hC0.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h
  rw [one_div, Real.log_inv, decayRate, div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hg, hL])]
  have h3 := mul_le_mul_of_nonneg_left e1 hL
  have h4 := mul_le_mul_of_nonneg_left e2 hg.le
  linarith only [h3, h4]

/-- The bound of `decayRate_mul_log_le_log_inv` in exponential form. It holds for every real `b`, also for `b = 0`. -/
theorem le_exp_neg_decayRate_mul_log {g C c x b : ℝ} (hg : 0 < g) (hC : 1 ≤ C) (hx : 0 ≤ x)
    (h1 : b ≤ Real.exp (-g)) (h2 : b ≤ C * (1 + x) ^ (-c)) : b ≤ Real.exp (-(decayRate g C c * Real.log (1 + x))) := by
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (Real.exp_pos _).le
  · have h := decayRate_mul_log_le_log_inv hg hC hx hb h1 h2
    rw [one_div, Real.log_inv] at h
    exact (Real.log_le_iff_le_exp hb).1 (by linarith only [h])

/-! ## Monotonicity of `x / log (1 + x)` -/

/-- `x log (1 + y) ≤ y log (1 + x)` for `0 < x ≤ y`. -/
theorem mul_log_one_add_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * Real.log (1 + y) ≤ y * Real.log (1 + x) := by
  have h := one_add_mul_self_le_rpow_one_add (s := x) (by linarith only [hx]) ((one_le_div hx).2 hxy)
  rw [div_mul_cancel₀ y hx.ne'] at h
  have h' := Real.log_le_log (by linarith only [hx, hxy]) h
  rw [Real.log_rpow (by linarith only [hx]), div_mul_eq_mul_div, le_div_iff₀ hx] at h'
  linarith only [h']

/-- `x / log (1 + x)` is nondecreasing on `x > 0`. -/
theorem div_log_one_add_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x / Real.log (1 + x) ≤ y / Real.log (1 + y) := by
  rw [div_le_div_iff₀ (Real.log_pos (by linarith only [hx])) (Real.log_pos (by linarith only [hx, hxy]))]
  exact mul_log_one_add_le hx hxy

/-! ## The sum over the number of copies -/

/-- **One term, general form.** Let `0 ≤ b ≤ exp (-g)`, `b ≤ C (1 + x)^(-c)` and `j L ≤ k log (1 + x)` with `L > 0`. If
`M ≥ 5 n k log q / (a L) + log (1/ε) / g` with `a = c g / (g + log C)`, then `q^(4 n j) b^M ≤ ε 2^(-j)`. -/
theorem pow_mul_pow_le_of_log_le {q n k j M : ℕ} {g C c b ε x L : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hx : 0 ≤ x) (hL : 0 < L) (hjL : j * L ≤ k * Real.log (1 + x))
    (hg : 0 < g) (hC : 1 ≤ C) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) (h1 : b ≤ Real.exp (-g))
    (h2 : b ≤ C * (1 + x) ^ (-c))
    (hM : 5 * (n * k * Real.log q) / (decayRate g C c * L) + Real.log (1 / ε) / g ≤ M) :
    (q : ℝ) ^ (4 * n * j) * b ^ M ≤ ε * (1 / 2) ^ j := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hj1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < decayRate g C c := decayRate_pos hg hC hc
  have hQ : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hq2
  have hQ0 : 0 < Real.log q := (Real.log_pos one_lt_two).trans_le hQ
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  -- the bound on `b` as one exponential
  obtain ⟨m, hm⟩ : ∃ m, m = max g (decayRate g C c * Real.log (1 + x)) := ⟨_, rfl⟩
  have hmg : g ≤ m := hm ▸ le_max_left _ _
  have hma : decayRate g C c * Real.log (1 + x) ≤ m := hm ▸ le_max_right _ _
  have hbm : b ≤ Real.exp (-m) := by
    rcases max_choice g (decayRate g C c * Real.log (1 + x)) with h | h <;> rw [hm, h]
    · exact h1
    · exact le_exp_neg_decayRate_mul_log hg hC hx h1 h2
  have hm0 : 0 ≤ m := hg.le.trans hmg
  -- the exponent `M m` is at least `5 n j log q + log (1/ε)`
  have hA : 5 * (n * j * Real.log q) ≤ 5 * (n * k * Real.log q) / (decayRate g C c * L) * m := by
    have h4 : 5 * (n * k * Real.log q) / (decayRate g C c * L) *
        (decayRate g C c * Real.log (1 + x)) ≤
        5 * (n * k * Real.log q) / (decayRate g C c * L) * m :=
      mul_le_mul_of_nonneg_left hma (by positivity)
    refine le_trans ?_ h4
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha hL)]
    have h5 := mul_le_mul_of_nonneg_left hjL (by positivity : 0 ≤ 5 * (n * Real.log q) * decayRate g C c)
    linarith only [h5]
  have hB : Real.log (1 / ε) ≤ Real.log (1 / ε) / g * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    exact mul_le_mul_of_nonneg_left hmg hE
  have hMm : 5 * (n * j * Real.log q) + Real.log (1 / ε) ≤ M * m := by
    have h3 := mul_le_mul_of_nonneg_right hM hm0
    linarith only [h3, hA, hB]
  have hjQ : (j : ℝ) * Real.log 2 ≤ n * j * Real.log q := by
    have h3 : Real.log 2 ≤ n * Real.log q := hQ.trans (le_mul_of_one_le_left hQ0.le hn1)
    have h4 := mul_le_mul_of_nonneg_left h3 hj1
    linarith only [h4]
  have hεe : ε = Real.exp (-Real.log (1 / ε)) := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  have hhalf : ((1 : ℝ) / 2) ^ j = Real.exp (j * -Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
  have hqe : (q : ℝ) ^ (4 * n * j) = Real.exp (((4 * n * j : ℕ) : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq0]
  calc (q : ℝ) ^ (4 * n * j) * b ^ M
      ≤ (q : ℝ) ^ (4 * n * j) * Real.exp (-m) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbm M) (by positivity)
    _ = Real.exp (((4 * n * j : ℕ) : ℝ) * Real.log q + M * -m) := by
        rw [hqe, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (-Real.log (1 / ε) + j * -Real.log 2) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith only [hMm, hjQ]
    _ = ε * (1 / 2) ^ j := by rw [Real.exp_add, ← hεe, hhalf]

/-- **One term.** Let `0 ≤ b ≤ exp (-g)`, `b ≤ C (1 + j)^(-c)` and `1 ≤ j ≤ k`. If
`M ≥ 5 n k log q / (a log (1 + k)) + log (1/ε) / g` with `a = c g / (g + log C)`, then `q^(4 n j) b^M ≤ ε 2^(-j)`. -/
theorem pow_mul_pow_le_of_count {q n k j M : ℕ} {g C c b ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hg : 0 < g) (hC : 1 ≤ C) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) (h1 : b ≤ Real.exp (-g))
    (h2 : b ≤ C * (1 + (j : ℝ)) ^ (-c))
    (hM : 5 * (n * k * Real.log q) / (decayRate g C c * Real.log (1 + k)) + Real.log (1 / ε) / g ≤ M) :
    (q : ℝ) ^ (4 * n * j) * b ^ M ≤ ε * (1 / 2) ^ j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact pow_mul_pow_le_of_log_le hq hn (Nat.cast_nonneg j) (Real.log_pos (by linarith only [hj1, hjk']))
    (mul_log_one_add_le (by linarith only [hj1]) hjk') hg hC hc hε hε1 hb h1 h2 hM

/-- `∑_{j = 1}^k 2^(-j) = 1 - 2^(-k)`. -/
theorem sum_Icc_half_pow (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, ((1 : ℝ) / 2) ^ j = 1 - (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- **The sum over the number of copies.** Let `0 ≤ b j ≤ exp (-g)` and `b j ≤ C (1 + j)^(-c)` for `1 ≤ j ≤ k`. If
`M ≥ 5 n k log q / (a log (1 + k)) + log (1/ε) / g` with `a = c g / (g + log C)`, then
`∑_{j = 1}^k q^(4 n j) (b j)^M ≤ ε`. For `k = 0` the sum is empty. -/
theorem sum_pow_mul_pow_le_of_count {q n k M : ℕ} {g C c ε : ℝ} {b : ℕ → ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hg : 0 < g)
    (hC : 1 ≤ C) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ b j)
    (h1 : ∀ j, 1 ≤ j → j ≤ k → b j ≤ Real.exp (-g))
    (h2 : ∀ j : ℕ, 1 ≤ j → j ≤ k → b j ≤ C * (1 + (j : ℝ)) ^ (-c))
    (hM : 5 * (n * k * Real.log q) / (decayRate g C c * Real.log (1 + k)) + Real.log (1 / ε) / g ≤ M) :
    ∑ j ∈ Finset.Icc 1 k, (q : ℝ) ^ (4 * n * j) * b j ^ M ≤ ε := by
  calc ∑ j ∈ Finset.Icc 1 k, (q : ℝ) ^ (4 * n * j) * b j ^ M
      ≤ ∑ j ∈ Finset.Icc 1 k, ε * (1 / 2) ^ j := Finset.sum_le_sum fun j hj => by
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hj
        exact pow_mul_pow_le_of_count hq hn hj1 hjk hg hC hc hε hε1 (hb j hj1 hjk) (h1 j hj1 hjk) (h2 j hj1 hjk) hM
    _ = ε * (1 - (1 / 2) ^ k) := by rw [← Finset.mul_sum, sum_Icc_half_pow]
    _ ≤ ε := mul_le_of_le_one_right hε.le (sub_le_self _ (by positivity))

/-- **The sum with the number of layers of `StrongRelOfDegreeDecay`.** If
`T ≥ 1 + 5 n k log q (g + log C) / (c g log (1 + k)) + log (1/ε) / g`, then `∑_{j = 1}^k q^(4 n j) (b j)^(T - 1) ≤ ε`. -/
theorem sum_pow_mul_pow_le_of_depth {q n k T : ℕ} {g C c ε : ℝ} {b : ℕ → ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hg : 0 < g)
    (hC : 1 ≤ C) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ b j)
    (h1 : ∀ j, 1 ≤ j → j ≤ k → b j ≤ Real.exp (-g))
    (h2 : ∀ j : ℕ, 1 ≤ j → j ≤ k → b j ≤ C * (1 + (j : ℝ)) ^ (-c))
    (hT : 1 + 5 * (n * k * Real.log q) * (g + Real.log C) / (c * g * Real.log (1 + k)) + Real.log (1 / ε) / g ≤ T) :
    ∑ j ∈ Finset.Icc 1 k, (q : ℝ) ^ (4 * n * j) * b j ^ (T - 1) ≤ ε := by
  refine sum_pow_mul_pow_le_of_count hq hn hg hC hc hε hε1 hb h1 h2 ?_
  have hT1 : (T : ℝ) ≤ ((T - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ T - 1 + 1)
  have e : 5 * (n * k * Real.log q) / (decayRate g C c * Real.log (1 + k)) =
      5 * (n * k * Real.log q) * (g + Real.log C) / (c * g * Real.log (1 + k)) := by
    rw [decayRate, div_mul_eq_mul_div, div_div_eq_mul_div]
  rw [e]
  linarith only [hT, hT1]

/-! ## The number of layers up to a constant -/

/-- **A multiple of `n k / log (1 + k) + log (1/ε)` is enough.** For fixed `q ≥ 2`, `C ≥ 1` and `c > 0` there is a `K > 0`
such that `K (n k / log (1 + k) + log (1/ε))` is at least the number of layers in `StrongRelOfDegreeDecay`, for all
`n, k ≥ 1` and `0 < ε ≤ 1`. -/
theorem exists_depth_const {q : ℕ} (hq : 2 ≤ q) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n k : ℕ) (ε : ℝ), 1 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      1 + 5 * (n * k * Real.log q) * (Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) + Real.log C) /
          (c * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) * Real.log (1 + k)) +
        Real.log (1 / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤
      K * (n * k / Real.log (1 + k) + Real.log (1 / ε)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hg : 0 < Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
    refine Real.log_pos ?_
    rw [one_lt_div (by linarith only [hq2])]
    nlinarith only [hq2]
  generalize Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) = g at hg ⊢
  have hQ : 0 < Real.log q := Real.log_pos (by linarith only [hq2])
  have hL : 0 ≤ Real.log C := Real.log_nonneg hC
  have hA : 0 ≤ 5 * Real.log q * (g + Real.log C) / (c * g) := by positivity
  refine ⟨1 + 5 * Real.log q * (g + Real.log C) / (c * g) + 1 / g, by positivity, ?_⟩
  intro n k ε hn hk hε hε1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk : 0 < Real.log (1 + k) := Real.log_pos (by linarith only [hk1])
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hR : 1 ≤ n * k / Real.log (1 + k) := by
    have h1 : Real.log (1 + k) ≤ k := by
      have := Real.log_le_sub_one_of_pos (by linarith only [hk1] : (0 : ℝ) < 1 + k)
      linarith only [this]
    rw [one_le_div hlk]
    exact h1.trans (le_mul_of_one_le_left (by linarith only [hk1]) hn1)
  have e1 : 5 * (n * k * Real.log q) * (g + Real.log C) / (c * g * Real.log (1 + k)) =
      5 * Real.log q * (g + Real.log C) / (c * g) * (n * k / Real.log (1 + k)) := by
    rw [div_mul_div_comm]
    ring
  rw [e1, div_eq_mul_one_div (Real.log (1 / ε)) g]
  generalize (n * k / Real.log (1 + k) : ℝ) = R at hR ⊢
  generalize 5 * Real.log q * (g + Real.log C) / (c * g) = A at hA ⊢
  have h1 := mul_nonneg hA hE
  have h2 := mul_nonneg (one_div_pos.2 hg).le (zero_le_one.trans hR)
  linarith only [hR, hE, h1, h2]

/-- `Theorem19` together with the conditional statement `StrongRelOfDegreeDecay` implies
`StrongRelBrickworkOrder`. -/
theorem strongRelBrickworkOrder_of_theorem19 (h19 : Theorem19) (h : StrongRelOfDegreeDecay) :
    StrongRelBrickworkOrder := by
  intro q hq
  obtain ⟨C, c, hC, hc, hdec⟩ := h19 q hq
  obtain ⟨K, hK, hKle⟩ := exists_depth_const hq hC hc
  exact ⟨K, hK, fun n k s T ε hn hk hε hε1 hT =>
    h q C c hq hC hc hdec n k s T ε hn hk hε hε1 ((hKle n k ε (by omega) hk hε hε1).trans hT)⟩

end StrongKDesign

end
