import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.GCongr

/-!
# Moments of a mean-one nonnegative sequence

For `x : Fin d → ℝ` with `x ≥ 0` and `∑ x = d > 0` (for example the eigenvalues of `d ρ` for a density matrix `ρ`)
put `m̃_k = momentMean x k = (1/d) ∑ xᵢᵏ` (namespace `Rqc.LogConvex`).  The proofs use
only one tool, `cheb_weighted` (Chebyshev's sum inequality with nonnegative weights, proved from the double sum
`∑ᵢⱼ wᵢwⱼ (fᵢ − fⱼ)(gᵢ − gⱼ) ≥ 0`), with weights `wᵢ = xᵢ`: `x^a` and `x^b` are similarly ordered, so
`(∑ x·x^{a-1})(∑ x·x^{b-1}) ≤ (∑ x)(∑ x·x^{a-1}x^{b-1})`, i.e. `m̃_a m̃_b ≤ m̃_{a+b-1}`.

* `momentMean_zero`, `momentMean_one`: `m̃_0 = m̃_1 = 1`; `momentMean_nonneg`;
* `momentMean_mono`: `m̃_k ≤ m̃_{k+1}` (Chebyshev with weights `1`, `f = x`, `g = x^k`); `momentMean_monotone`;
* `one_le_momentMean`: `1 ≤ m̃_k` (from `m̃_0 = 1` and monotonicity);
* `momentMean_mul_le`: `m̃_a m̃_b ≤ m̃_{a+b-1}` for `a, b ≥ 1`;
* `prod_momentMean_le` (finset of indices) and `multiset_prod_momentMean_le` (multiset of indices): anchored
  log-convexity `∏ᵢ m̃_{kᵢ} ≤ m̃_{1 + ∑ᵢ (kᵢ − 1)}` for all `kᵢ ≥ 1` (induction on `momentMean_mul_le`);
* `momentMean_succ_le`: `m̃_{k+1} ≤ d · m̃_k` (since `xᵢ ≤ ∑ x = d`); `momentMean_le_pow`: `m̃_k ≤ d^{k-1}` for `k ≥ 1`.
-/

open Finset

noncomputable section

namespace Rqc.LogConvex

/-- Chebyshev's sum inequality with nonnegative weights: if `f` and `g` are similarly ordered on `s`, then
`(∑ w f)(∑ w g) ≤ (∑ w)(∑ w f g)`. -/
theorem cheb_weighted {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hfg : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i * g i) := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j)) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hfg i hi j hj)
  have e : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j))
      = 2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i * g i))
        - 2 * ((∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) := by
    have key : ∀ i j, w i * w j * ((f i - f j) * (g i - g j))
        = (w i * (f i * g i)) * w j - (w i * f i) * (w j * g j) - (w i * g i) * (w j * f j)
          + w i * (w j * (f j * g j)) := by intro i j; ring
    simp only [key, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum]
    rw [mul_comm (∑ i ∈ s, w i * g i)]
    ring
  linarith


/-! ## Moments of a nonnegative sequence with mean one -/

variable {d : ℕ} {x : Fin d → ℝ}

/-- `m̃_k = (1/d) ∑ᵢ xᵢᵏ`: the `k`-th moment of the empirical distribution of `x` (for the eigenvalues `x` of
`dρ`, this is `m̃_k(ρ)`). -/
def momentMean (x : Fin d → ℝ) (k : ℕ) : ℝ := (∑ i, x i ^ k) / d

theorem momentMean_zero (hd : 0 < d) : momentMean x 0 = 1 := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp [momentMean, this]

theorem momentMean_one (hd : 0 < d) (hs : ∑ i, x i = d) : momentMean x 1 = 1 := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp [momentMean, hs, this]

theorem momentMean_nonneg (hx : ∀ i, 0 ≤ x i) (k : ℕ) : 0 ≤ momentMean x k :=
  div_nonneg (sum_nonneg fun i _ => pow_nonneg (hx i) k) (Nat.cast_nonneg d)

/-- two powers of a nonnegative number are similarly ordered -/
theorem pow_similarly_ordered {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℕ) :
    0 ≤ (u ^ a - v ^ a) * (u ^ b - v ^ b) := by
  rcases le_total u v with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hu h a))
      (sub_nonpos.2 (pow_le_pow_left₀ hu h b))
  · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hv h a)) (sub_nonneg.2 (pow_le_pow_left₀ hv h b))

/-- `(∑ x^{a+1})(∑ x^{b+1}) ≤ d ∑ x^{a+b+1}` (Chebyshev with weights `xᵢ`) -/
theorem sum_pow_mul_sum_pow_le (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) (a b : ℕ) :
    (∑ i, x i ^ (a + 1)) * (∑ i, x i ^ (b + 1)) ≤ d * ∑ i, x i ^ (a + b + 1) := by
  have h := cheb_weighted univ x (fun i => x i ^ a) (fun i => x i ^ b) (fun i _ => hx i)
    (fun i _ j _ => pow_similarly_ordered (hx i) (hx j) a b)
  simp only [hs] at h
  have e1 : ∀ c : ℕ, ∑ i, x i * x i ^ c = ∑ i, x i ^ (c + 1) :=
    fun c => sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, x i * (x i ^ a * x i ^ b) = ∑ i, x i ^ (a + b + 1) :=
    sum_congr rfl fun i _ => by ring
  rw [e1, e1, e2] at h
  exact h

/-- **Anchored log-convexity, two factors**: `m̃_a m̃_b ≤ m̃_{a+b-1}` for `a, b ≥ 1`
(`x ≥ 0`, `∑ x = d`). -/
theorem momentMean_mul_le (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) : momentMean x a * momentMean x b ≤ momentMean x (a + b - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := sum_pow_mul_sum_pow_le hx hs a b
  have e : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  rw [e]
  unfold momentMean
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hd']
  nlinarith [h, hd']

/-- `m̃_k ≤ m̃_{k+1}` (`x ≥ 0`, `∑ x = d`) -/
theorem momentMean_mono (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) (k : ℕ) :
    momentMean x k ≤ momentMean x (k + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := cheb_weighted univ (fun _ => (1 : ℝ)) x (fun i => x i ^ k) (fun _ _ => zero_le_one)
    (fun i _ j _ => by simpa using pow_similarly_ordered (hx i) (hx j) 1 k)
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hs] at h
  unfold momentMean
  rw [div_le_div_iff_of_pos_right hd']
  have h2 : ∑ i, x i * x i ^ k = ∑ i, x i ^ (k + 1) := sum_congr rfl fun i _ => by ring
  rw [h2] at h
  nlinarith [h, hd']

theorem momentMean_monotone (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) : Monotone (momentMean x) :=
  monotone_nat_of_le_succ (momentMean_mono hd hx hs)

/-- `1 ≤ m̃_k` -/
theorem one_le_momentMean (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) (k : ℕ) : 1 ≤ momentMean x k := by
  have := momentMean_monotone hd hx hs (Nat.zero_le k)
  rwa [momentMean_zero hd] at this

/-- `m̃_{k+1} ≤ d m̃_k` (every `xᵢ ≤ ∑ x = d`) -/
theorem momentMean_succ_le (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) (k : ℕ) :
    momentMean x (k + 1) ≤ d * momentMean x k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold momentMean
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hd', Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hxi : x i ≤ d := hs ▸ single_le_sum (fun j _ => hx j) (mem_univ i)
  rw [pow_succ, mul_comm (x i ^ k)]
  exact mul_le_mul_of_nonneg_right hxi (pow_nonneg (hx i) k)

/-- `m̃_k ≤ d^{k-1}` for `k ≥ 1` -/
theorem momentMean_le_pow (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) {k : ℕ} (hk : 1 ≤ k) :
    momentMean x k ≤ (d : ℝ) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp [momentMean_one hd hs]
  | succ k hk ih =>
    calc momentMean x (k + 1) ≤ d * momentMean x k := momentMean_succ_le hd hx hs k
      _ ≤ d * (d : ℝ) ^ (k - 1) := by gcongr
      _ = (d : ℝ) ^ (k + 1 - 1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
        simp [pow_succ, mul_comm]

/-- **Anchored log-convexity** (finite products): for `kᵢ ≥ 1`,
`∏ᵢ m̃_{kᵢ} ≤ m̃_{1 + ∑ᵢ (kᵢ − 1)}`. -/
theorem prod_momentMean_le (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) (hk : ∀ i ∈ s, 1 ≤ k i) :
    ∏ i ∈ s, momentMean x (k i) ≤ momentMean x (1 + ∑ i ∈ s, (k i - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [momentMean_one hd hs]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hka : 1 ≤ k a := hk a (mem_insert_self a s)
    have ih' := ih fun i hi => hk i (mem_insert_of_mem hi)
    calc momentMean x (k a) * ∏ i ∈ s, momentMean x (k i) ≤ momentMean x (k a) * momentMean x (1 + ∑ i ∈ s, (k i - 1)) :=
          mul_le_mul_of_nonneg_left ih' (momentMean_nonneg hx _)
      _ ≤ momentMean x (k a + (1 + ∑ i ∈ s, (k i - 1)) - 1) := momentMean_mul_le hd hx hs hka (by omega)
      _ = momentMean x (1 + ((k a - 1) + ∑ i ∈ s, (k i - 1))) := by congr 1; omega

/-- **Anchored log-convexity** (multisets of indices `≥ 1`). -/
theorem multiset_prod_momentMean_le (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = d) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) :
    (κ.map (momentMean x)).prod ≤ momentMean x (1 + (κ.map (· - 1)).sum) := by
  induction κ using Multiset.induction_on with
  | empty => simp [momentMean_one hd hs]
  | cons a κ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have hka : 1 ≤ a := hκ a (Multiset.mem_cons_self a κ)
    have ih' := ih fun i hi => hκ i (Multiset.mem_cons_of_mem hi)
    calc momentMean x a * (κ.map (momentMean x)).prod ≤ momentMean x a * momentMean x (1 + (κ.map (· - 1)).sum) :=
          mul_le_mul_of_nonneg_left ih' (momentMean_nonneg hx _)
      _ ≤ momentMean x (a + (1 + (κ.map (· - 1)).sum) - 1) := momentMean_mul_le hd hx hs hka (by omega)
      _ = momentMean x (1 + ((a - 1) + (κ.map (· - 1)).sum)) := by congr 1; omega

end Rqc.LogConvex

end
