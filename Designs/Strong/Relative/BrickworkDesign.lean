import Designs.Strong.Relative.BrickworkNorm
import Designs.Operational.Relative
import Designs.Strong.Relative.Contraction
import Designs.Strong.Relative.Layers.Conversion

/-!
# Strong relative-error `k`-designs from one-dimensional brickwork

`T` alternating layers of brickwork on an open chain of `n ≥ 2` sites, with independent Haar gates on `U(q²)` and
`q ≥ 2`, form a strong `k`-design with two-sided relative error `ε ≤ 1`, `k ≥ 2`, if
`T ≥ 1 + ((n + 2) k log q + ((n − 2) / 2) log m_k + log (1/ε)) / brickRate q`. Here `m_k` is the average of `|tr u|^k` over
`U(q²)`; for `k = 2` the first two terms are `(2 n + 4) log q`. The matching lower bound is in `Results/Strong/Relative.lean`.

## Proof

By `hsN_chainBrickwork_sub_haarCE_le` the averaged channel of the circuit differs from the global twirl by at most
`exp (− brickRate q (T − 1))` in Hilbert–Schmidt operator norm, in every sector and for every reference. The first and
the last layer consist of `L ≥ (n − 2) / 2` disjoint gates, so by `strongRelLe_of_layers` the relative error is at most
`q^(nk) q^((n − 2L) k) m_k^L` times this. Since `m_k ≤ q^(2k)`, this factor is largest for `L = (n − 2) / 2`.

For all `k` and all `ε > 0` the criterion `strongRelLe_of_chanList_contraction` gives the same with `q^(2nk)` as the factor.

## Main results

* `length_chainLayer`: the number of gates in a layer;
* **`brickworkRelDesign : BrickworkRelDesign`**: the strong `k`-design with relative error `ε`;
* `brickwork_count_le`, `brickwork_count_le_all`: bounds on the count that contain no moment;
* **`brickworkRelDesign_all : BrickworkRelDesignAll`**: a larger number of layers, for all `k` and all `ε > 0`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The rate of a layer -/

/-- The rate `log ((q² + 1) / (2 q))` of one brickwork layer. -/
def brickRate (q : ℕ) : ℝ := Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))

/-- The rate of a brickwork layer is positive for `q ≥ 2`. -/
theorem brickRate_pos {q : ℕ} (hq : 2 ≤ q) : 0 < brickRate q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine Real.log_pos ?_
  rw [one_lt_div (by linarith)]
  nlinarith only [hq']

/-- The contraction factor of a brickwork layer is `2 q / (q² + 1) = exp (− brickRate q)`. -/
theorem exp_neg_brickRate {q : ℕ} (hq : 2 ≤ q) :
    Real.exp (-brickRate q) = 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [brickRate, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- For `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q` one has `(2 q / (q² + 1))^(T − 1) q^(2nk) ≤ ε`. -/
theorem brickFactor_pow_mul_le {q k n T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hε : 0 < ε)
    (hT : 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ T) :
    (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (T - 1) * ((q : ℝ) ^ (k * n) * (q : ℝ) ^ (k * n)) ≤ ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hT1 : (T : ℝ) ≤ ((T - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ T - 1 + 1)
  have h : (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ ((T - 1 : ℕ) : ℝ) := by linarith
  rw [div_le_iff₀ (brickRate_pos hq), one_div, Real.log_inv] at h
  have hp : (q : ℝ) ^ (k * n) = Real.exp (((k * n : ℕ) : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq']
  rw [← exp_neg_brickRate hq, ← Real.exp_nat_mul, hp, ← Real.exp_add, ← Real.exp_add]
  refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hε).le
  push_cast
  linarith

/-! ## The first and the last layer -/

/-- A layer of brickwork on `n` sites with parity `r` has `⌊(n − r) / 2⌋` gates. -/
theorem length_chainLayer (n : ℕ) {r : ℕ} (hr : r < 2) : (chainLayer n r).length = (n - r) / 2 := by
  have key : ∀ m : ℕ, ((List.finRange m).filter fun i => i.1 % 2 = r).length = (m + 1 - r) / 2 := fun m => by
    induction m with
    | zero =>
      rw [List.finRange_zero, List.filter_nil, List.length_nil]
      omega
    | succ m ih =>
      have e : ((fun i : Fin (m + 1) => decide (i.1 % 2 = r)) ∘ Fin.castSucc) = fun i : Fin m => decide (i.1 % 2 = r) := rfl
      rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map, List.length_map, e, ih]
      by_cases h : m % 2 = r
      · rw [List.filter_cons_of_pos (by simpa using h), List.filter_nil, List.length_singleton]
        omega
      · rw [List.filter_cons_of_neg (by simpa using h), List.filter_nil, List.length_nil]
        omega
  rw [chainLayer, List.length_map, key]
  omega

/-- Brickwork with `T + 1` layers is one layer followed by brickwork with `T` layers. -/
theorem chainBrickwork_succ' (n s T : ℕ) :
    chainBrickwork n s (T + 1) = chainLayer n (s % 2) ++ chainBrickwork n (s + 1) T := by
  have e : (fun t => chainLayer n ((s + (t + 1)) % 2)) = fun t => chainLayer n ((s + 1 + t) % 2) :=
    funext fun t => by rw [show s + (t + 1) = s + 1 + t by omega]
  unfold chainBrickwork
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  exact congrArg (fun f => chainLayer n (s % 2) ++ (List.range T).flatMap f) e

/-- `log m_k ≤ 2 (k − 2) log q`. -/
theorem log_gateTraceMoment_le {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) :
    Real.log (gateTraceMoment q k) ≤ 2 * ((k : ℝ) - 2) * Real.log q := by
  have h := Real.log_le_log (one_pos.trans_le (one_le_gateTraceMoment hq hk)) (gateTraceMoment_le_pow hq hk)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hk] at h
  exact_mod_cast h

/-- The constant of a layer of `L` gates is largest for `L = (n − 2) / 2`. -/
theorem layerConst_le_exp {q k n L : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (h1 : 2 * L ≤ n) (h2 : n ≤ 2 * L + 2) :
    (q : ℝ) ^ (k * n) * ((q : ℝ) ^ ((n - 2 * L) * k) * gateTraceMoment q k ^ L) ≤
      Real.exp ((n + 2) * k * Real.log q + (n - 2) / 2 * Real.log (gateTraceMoment q k)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hQ : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hb : 0 < gateTraceMoment q k := one_pos.trans_le (one_le_gateTraceMoment (by omega) hk)
  have h3 := log_gateTraceMoment_le (by omega : 1 ≤ q) hk
  have a1 := pow_pos hq0 (k * n)
  have a2 := pow_pos hq0 ((n - 2 * L) * k)
  have a3 := pow_pos hb L
  rw [← Real.log_le_iff_le_exp (mul_pos a1 (mul_pos a2 a3)), Real.log_mul a1.ne' (mul_pos a2 a3).ne',
    Real.log_mul a2.ne' a3.ne', Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
  have h2' : (n : ℝ) ≤ 2 * L + 2 := by exact_mod_cast h2
  have h4 : 0 ≤ (2 * (L : ℝ) + 2 - n) * (2 * k * Real.log q - Real.log (gateTraceMoment q k)) :=
    mul_nonneg (by linarith only [h2']) (by linarith only [h3, hQ])
  push_cast
  linarith only [h4]

/-! ## The count -/

/-- The count of `BrickworkRelDesign`: `(n + 2) k log q + ((n − 2) / 2) log m_k ≤ (2 n (k − 1) + 4) log q`. -/
theorem brickwork_count_le {q k n : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (n + 2) * k * Real.log q + (n - 2) / 2 * Real.log (gateTraceMoment q k) ≤
      (2 * n * ((k : ℝ) - 1) + 4) * Real.log q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (log_gateTraceMoment_le hq hk) (by linarith only [hn'] : (0 : ℝ) ≤ ((n : ℝ) - 2) / 2)
  linarith only [h]

/-- The count of `BrickworkRelDesign` is at most the one of `BrickworkRelDesignAll`, for every `n ≥ 2` and `k ≥ 2`. -/
theorem brickwork_count_le_all {q k n : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (n + 2) * k * Real.log q + (n - 2) / 2 * Real.log (gateTraceMoment q k) ≤ 2 * n * k * Real.log q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h := mul_nonneg (sub_nonneg.2 hn') hQ
  linarith only [h, brickwork_count_le hq hk hn]

/-! ## The strong design -/

/-- **Strong relative-error `k`-designs from one-dimensional brickwork**: for `k ≥ 2` and `ε ≤ 1`, `T` alternating layers on
an open chain of `n ≥ 2` sites form a strong `k`-design with relative error `ε` if
`T ≥ 1 + ((n + 2) k log q + ((n − 2) / 2) log m_k + log (1/ε)) / brickRate q`. -/
theorem brickworkRelDesign : BrickworkRelDesign := by
  intro q k n s ε hq hk hn hε hε1 T hT
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hB : 0 ≤ Real.log (gateTraceMoment q k) := Real.log_nonneg (one_le_gateTraceMoment (by omega) hk)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n + 2) * k * Real.log q + (n - 2) / 2 * Real.log (gateTraceMoment q k) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    have h1 : 0 ≤ ((n : ℝ) + 2) * k * Real.log q := by positivity
    have h2 : 0 ≤ ((n : ℝ) - 2) / 2 * Real.log (gateTraceMoment q k) := mul_nonneg (by linarith only [hn']) hB
    linarith only [hN, h1, h2]
  change 1 + (_ + Real.log (1 / ε)) / brickRate q ≤ T at hT
  rw [← hN] at hT
  have hT1 : 1 ≤ T := by
    have h : (1 : ℝ) ≤ T := by linarith only [hT, div_nonneg (add_nonneg hN0 hE) (brickRate_pos hq).le]
    exact_mod_cast h
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  -- the contraction times the constant of the layers
  have hcount : (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (T + 1 - 1) * Real.exp N ≤ ε := by
    have h : (N + Real.log (1 / ε)) / brickRate q ≤ T := by
      push_cast at hT
      linarith only [hT]
    rw [div_le_iff₀ (brickRate_pos hq), one_div, Real.log_inv] at h
    rw [Nat.add_sub_cancel, ← exp_neg_brickRate hq, ← Real.exp_nat_mul, ← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hε).le
    linarith only [h]
  have hlayer : ∀ (r : ℕ), r < 2 → ∀ p p' : ℕ, p + p' ≤ k →
      ∀ Y : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ, Y.PosSemidef →
        hsN (chanList p p' (PReg n q p p') (chainLayer n r) Y) ≤ Real.exp N * hsN (haarCE p p' (PReg n q p p') Y) := by
    intro r hr p p' hpk Y hY
    have hlen := length_chainLayer n hr
    refine (hsN_chanList_le_haarCE_of_pairwise p p' _ (by omega) hpk hk (pairwise_chainLayer n r) (by omega) hY).trans ?_
    rw [hN]
    exact mul_le_mul_of_nonneg_right (layerConst_le_exp hq hk (by omega) (by omega)) (hsN_nonneg _)
  refine (isStrongRelativeDesign_circuitLaw_iff (by omega) _ k ε).2 (strongRelLe_of_layers
    (l₀ := chainLayer n (s % 2)) (l₁ := chainLayer n ((s + T) % 2)) (pairwise_chainLayer n _) (fun p p' X => ?_)
    (fun p p' X => ?_) (by positivity) (Real.exp_pos N).le
    (fun p p' _ X => hsN_chainBrickwork_sub_haarCE_le p p' _ hq hn s (T + 1) X)
    (hlayer _ (Nat.mod_lt _ two_pos)) (hlayer _ (Nat.mod_lt _ two_pos)) hcount)
  · rw [chainBrickwork_succ', chanList_append, chanList_append,
      chanList_chanList_of_subset (pairwise_chainLayer n _) (fun _ he => he)]
  · rw [chainBrickwork_succ, chanList_append]
    exact chanList_chanList_of_subset (pairwise_chainLayer n _) (fun _ he => he) _

/-- **Strong relative-error `k`-designs from one-dimensional brickwork, for every `k` and every `ε > 0`**, in depth
`1 + (2 n k log q + log (1/ε)) / log ((q² + 1) / (2 q))`. For `k ≥ 2` and `ε ≤ 1`, `BrickworkRelDesign`
(`Results/Strong/Relative.lean`) has a smaller depth (`brickwork_count_le_all`). -/
def BrickworkRelDesignAll : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
      ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q (chainBrickwork n s T).get) k ε

theorem brickworkRelDesign_all : BrickworkRelDesignAll := by
  intro q k n s ε hq hn hε T hT
  exact (isStrongRelativeDesign_circuitLaw_iff (by omega) _ k ε).2
    (strongRelLe_of_chanList_contraction (by omega) (by positivity) (chainBrickwork n s T)
      (fun p p' _ X => hsN_chainBrickwork_sub_haarCE_le p p' _ hq hn s T X) (brickFactor_pow_mul_le hq hε hT))

end StrongKDesign

end
