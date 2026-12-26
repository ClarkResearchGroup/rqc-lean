import Misc.Designs.Sharpenings.PairsLargeK.PathBlock
import Misc.Designs.Sharpenings.PairsLargeK.Statement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Design
import Misc.Designs.Sharpenings.PairsLargeK.Constants
import Misc.Designs.Sharpenings.PairsLargeK.Middle

/-!
# Strong `k`-designs from uniformly random pairs of sites: proof

The circuit is split into two halves. If each half has parallel error at most `β = θ²/(2 (4k + 2)²)`, `θ = min ε (1/4)`, in every
sector `p + p' ≤ k`, the cascade lift (`randomEdgeStrongOfParallel`) gives strong error `ε`. There are two bounds for one half:

* every `n`: Hilbert–Schmidt contraction alone (`aFwdLe_smallN`);
* `n ≥ 100 Λ`: entropy decay, `aFwdLe_allToAll_of_static` with the path estimate of `PathBlock.lean`.

The rest of the file is the arithmetic of the constants.

## Main results

* `log_mqV_fifth`, `mqL_le_of_log`: the cutoff at the path gap `1/5`;
* `isStrongDesign_pairs_all`, `isStrongDesign_pairs_large`: the two gate counts;
* **`kDesignPairsSharp : KDesignPairsSharp`**; `pairsKCount_le`: a simpler upper bound for its count.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

variable {n q k : ℕ}

theorem one_add_log_cast_le (hq : 2 ≤ q) : 1 + Real.log q ≤ q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  linarith [Real.log_le_sub_one_of_pos hq0]

/-- `log mqV ≤ 96 + 3 log k + 3 log q` at the path gap `1/5`. -/
theorem log_mqV_fifth (hq : 2 ≤ q) (hk : 2 ≤ k) :
    Real.log (mqV q k (1 / 5)) ≤ 96 + 3 * Real.log k + 3 * Real.log q := by
  have hx := log_nonneg_of_two_le hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl2 := Real.log_two_lt_d9
  set s := 1 + Real.log q with hs
  have hs1 : 1 ≤ s := by linarith
  have hsq : s ≤ q := one_add_log_cast_le hq
  have hCB0 := twenty_le_mqCB hq (1 / 5)
  have hCB : mqCB q (1 / 5) ≤ 217 * s := by
    have h := log_mqK_fifth hq (Real.one_le_sqrt.2 hs1) (Real.sq_sqrt (by linarith)).symm
    rw [Real.log_sqrt (by linarith)] at h
    unfold mqCB
    linarith [Real.log_le_sub_one_of_pos (show 0 < s by linarith)]
  have hCM : mqCM q (1 / 5) ≤ 2 ^ 34 * s ^ 2 := by
    have h := mul_le_mul (staticC_fifth hq) hCB (by linarith) (by positivity)
    have h1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
    unfold mqCM
    linarith
  have hV : mqV q k (1 / 5) ≤ 2 ^ 138 * (q ^ 3 * k ^ 3) := by
    refine (mqV_mqW_le hq (1 / 5) hk).1.trans ?_
    have h1 : s * mqCM q (1 / 5) ≤ 2 ^ 34 * (q : ℝ) ^ 3 := by
      have h2 := mul_le_mul_of_nonneg_left hCM (show 0 ≤ s by linarith)
      have h3 := pow_le_pow_left₀ (by linarith) hsq 3
      linarith
    have h4 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 104 * k ^ 3 by positivity)
    linarith
  have h := Real.log_le_log (mqV_pos hq) hV
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- The cutoff in terms of an upper bound `W` for `log (2 n mqV / t)`. -/
theorem mqL_le_of_log (hq : 2 ≤ q) {γ t W : ℝ} (hW0 : 0 ≤ W) (hW : Real.log (2 * n * mqV q k γ / t) ≤ W) :
    (mqL n q k γ t : ℝ) ≤ 2 * (W / Real.log q + 3 * mqB q k γ + 2) := by
  have hx : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have h1 : (⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ : ℝ) ≤ W / Real.log q + 1 := by
    have h2 : Real.logb q (2 * n * mqV q k γ / t) ≤ W / Real.log q := div_le_div_of_nonneg_right hW hx.le
    exact (Nat.cast_le.2 (Nat.ceil_le_ceil h2)).trans (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : max ⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ (3 * mqB q k γ + 1) ≤
      ⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ + (3 * mqB q k γ + 1) :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h4 : ((max ⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ (3 * mqB q k γ + 1) : ℕ) : ℝ) ≤
      ⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ + (3 * mqB q k γ + 1) := by exact_mod_cast h3
  unfold mqL
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-! ## The lift -/

/-- The parallel accuracy `β = θ²/(2 (4k + 2)²)`, `θ = min ε (1/4)`, of each half of the circuit. -/
theorem log_inv_half_error_le {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (1 / (min ε (1 / 4) ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) ≤
      10 * Real.log 2 + 2 * (Real.log k + Real.log (1 / ε)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set θ : ℝ := min ε (1 / 4) with hθdef
  have hθ : 0 < θ := lt_min hε (by norm_num)
  have h1 : 1 / θ ≤ 4 * (1 / ε) := by
    rw [mul_one_div, div_le_div_iff₀ hθ hε]
    rcases min_choice ε (1 / 4) with h | h
    · rw [hθdef, h]; linarith
    · rw [hθdef, h]; linarith
  have h2 : 1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ≤ 2 ^ 10 * (k * (1 / ε)) ^ 2 := by
    have e : 1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) = 2 * (4 * k + 2) ^ 2 * (1 / θ) ^ 2 := by
      field_simp
    have h3 : (4 * (k : ℝ) + 2) ^ 2 ≤ (5 * k) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : (1 / θ) ^ 2 ≤ (4 * (1 / ε)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
    have h6 : 0 ≤ (k * (1 / ε)) ^ 2 := by positivity
    rw [e]
    linarith
  have h := Real.log_le_log (by positivity) h2
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul hk0.ne' (by positivity), Nat.cast_ofNat, Nat.cast_ofNat] at h

/-- If half of the circuit has parallel error `θ²/(2 (4k + 2)²)`, `θ = min ε (1/4)`, then the circuit is a strong `k`-design with
error `ε`. -/
theorem isStrongDesign_pairs_of_half {ε : ℝ} {T : ℕ} (hn : 2 ≤ n) (hε : 0 < ε)
    (h : AFwdLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) (T / 2)) k
      (min ε (1 / 4) ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) : IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε := by
  obtain ⟨-, -, -, hβe⟩ := casc_beta_facts (lt_min hε (by norm_num)) (min_le_right ε (1 / 4)) k
  have h' := randomEdgeStrongOfParallel n q k (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _)
    (sum_reW (reE_top_pos hn)) (T / 2) 1 T _ le_rfl h (by omega)
  rw [hβe] at h'
  rw [← ApproxDesign.randomEdgeLaw_reW_top hn]
  exact (ApproxDesign.isStrongDesign_reW_iff hn (connected_top hn) T k ε).2 (sErrLe_mono h' (min_le_left _ _))

theorem pairsKLog_eq {ε : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : 0 < ε) :
    pairsKLog q k n ε = Real.log n + 9 * (Real.log k + Real.log q + Real.log (1 / ε)) + 100 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [pairsKLog, ← mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_mul hk0.ne' hq0.ne']

/-! ## Every number of sites -/

/-- **Any number of sites**: `600 n k log q (n + Λ)` gates, by Hilbert–Schmidt contraction alone. -/
theorem isStrongDesign_pairs_all {ε : ℝ} {T : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT : 600 * n * k * Real.log q * (n + pairsKLog q k n ε) ≤ T) :
    IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk'
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hy0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε hε1)
  have ha0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hw := log_inv_half_error_le hk hε hε1
  obtain ⟨hβ0, hβθ, -, -⟩ := casc_beta_facts (lt_min hε (by norm_num)) (min_le_right ε (1 / 4)) k
  have hβ1 := hβθ.trans ((min_le_right ε (1 / 4)).trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
  have hgap : PathGapGe q k (1 / 5) := (pathGapGe_value hq k).mono (one_fifth_le_pathGapGe_value hq)
  refine isStrongDesign_pairs_of_half hn hε (aFwdLe_smallN hq (by omega) (by norm_num) hgap hn (connected_top hn)
    (isEdgeConnected_top hn) (by omega) hβ0 hβ1 ?_)
  rw [reE_top_div hn]
  generalize Real.log (1 / (min ε (1 / 4) ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) = w at hw ⊢
  have hS : (n : ℝ) + w ≤ n + pairsKLog q k n ε := by
    rw [pairsKLog_eq hq hk hε]
    linarith only [hw, hl2, hl2', hlk, hlq, hy0, ha0]
  have hS1 : 1 ≤ (n : ℝ) + pairsKLog q k n ε := by
    rw [pairsKLog_eq hq hk hε]
    linarith only [hl2, hlk, hlq, hy0, ha0, hn']
  generalize (n : ℝ) + pairsKLog q k n ε = S at hS hS1 hT
  have e1 : mlSmallC q k (1 / 5) = 100 * (4 * (k * Real.log q) + 2) := by
    unfold mlSmallC
    ring
  set x := Real.log q
  have hK : 1.38 ≤ (k : ℝ) * x := by
    have h := mul_le_mul hk' (show 0.69 ≤ x by linarith only [hl2, hlq]) (by norm_num) (by linarith only [hk'])
    linarith only [h]
  have hU : 1 ≤ (n : ℝ) * S := one_le_mul_of_one_le_of_one_le (by linarith only [hn']) hS1
  have hKU := mul_le_mul_of_nonneg_right hK (show 0 ≤ (n : ℝ) * S by linarith only [hU])
  have hTT : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ 2 * (T / 2) + 1)
  have h1 : mlSmallC q k (1 / 5) * ((n : ℝ) / 2 * (n + w)) ≤ 100 * (4 * (k * x) + 2) * (n / 2 * S) := by
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by linarith only [hn'])) (by linarith only [hK])
  have e2 : 100 * (4 * (k * x) + 2) * (n / 2 * S) = 200 * (k * x * (n * S)) + 100 * (n * S) := by ring
  have e3 : 600 * n * k * x * S = 600 * (k * x * (n * S)) := by ring
  rw [e2] at h1
  rw [e3] at hT
  linarith only [h1, hT, hTT, hKU, hU]

/-! ## Many sites -/

/-- **Many sites**: `14000 n k log(2k) Λ` gates, if `100 Λ ≤ n`. -/
theorem isStrongDesign_pairs_large {ε : ℝ} {T : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn : 100 * pairsKLog q k n ε ≤ n) (hT : 14000 * n * k * Real.log (2 * k) * pairsKLog q k n ε ≤ T) :
    IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk'
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hy0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε hε1)
  have ha0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [pairsKLog_eq hq hk hε] at hn hT
  have hn4 : (10000 : ℝ) ≤ n := by linarith
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  -- the accuracy of the middle theorem
  set θ : ℝ := min ε (1 / 4) with hθdef
  have hθ : 0 < θ := lt_min hε (by norm_num)
  have hθ4 : θ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hβ0, hβθ, -, -⟩ := casc_beta_facts hθ hθ4 k
  have hw := log_inv_half_error_le hk hε hε1
  refine isStrongDesign_pairs_of_half hn2 hε ?_
  rw [← hθdef] at hw ⊢
  set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) with hβ
  have hβ1 : β ≤ 1 := by linarith
  have ht : 0 < β ^ 2 / 4 := by positivity
  have elt : ∀ {f : ℝ}, 0 < f → Real.log (f / (β ^ 2 / 4)) = Real.log f + 2 * Real.log 2 + 2 * Real.log (1 / β) := by
    intro f hf
    rw [show f / (β ^ 2 / 4) = f * (2 ^ 2 * (1 / β) ^ 2) by field_simp; norm_num,
      Real.log_mul hf.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  set a := Real.log n with had
  set x := Real.log q with hxd
  set D := Real.log k + x + Real.log (1 / ε) with hD
  set L := Real.log (2 * k) with hL
  have eL : L = Real.log 2 + Real.log k := Real.log_mul (by norm_num) hk0.ne'
  have hD0 : 1.386 ≤ D := by linarith
  have hx0 : 0 < x := by linarith
  -- the block length and the cutoff
  have hB := mqB_fifth_le hq hk
  have hB5 : (5 : ℝ) ≤ mqB q k (1 / 5) := by exact_mod_cast five_le_mqB q k (1 / 5)
  have hB3 : 3 * mqB q k (1 / 5) ≤ n := by
    have h : (3 : ℝ) * mqB q k (1 / 5) ≤ n := by linarith
    exact_mod_cast h
  have hW : Real.log (2 * n * mqV q k (1 / 5) / (β ^ 2 / 4)) ≤ a + 7 * D + 112 := by
    have hV := mqV_pos (k := k) (γ := 1 / 5) hq
    rw [elt (by positivity), Real.log_mul (by positivity) hV.ne', Real.log_mul (by norm_num) hn0.ne']
    linarith [log_mqV_fifth hq hk]
  have hLc := mqL_le_of_log hq (by linarith) hW
  have hLn : mqL n q k (1 / 5) (β ^ 2 / 4) ≤ n := by
    have h1 : (a + 7 * D + 112) / x ≤ 3 / 2 * (a + 7 * D + 112) := by
      rw [div_le_iff₀ hx0]
      linarith [mul_le_mul_of_nonneg_left (show 2 / 3 ≤ x by linarith) (show 0 ≤ a + 7 * D + 112 by linarith)]
    have h : (mqL n q k (1 / 5) (β ^ 2 / 4) : ℝ) ≤ n := by linarith
    exact_mod_cast h
  have hLx : mqL n q k (1 / 5) (β ^ 2 / 4) * x ≤ 2 * (a + 7 * D + 112) + 648 * (L * x) + 4 * x := by
    have h1 := mul_le_mul_of_nonneg_right hLc hx0.le
    have h2 : (a + 7 * D + 112) / x * x = a + 7 * D + 112 := div_mul_cancel₀ _ hx0.ne'
    have h3 := mul_le_mul_of_nonneg_right hB hx0.le
    linarith
  -- the static constant
  set P := (k : ℝ) * L with hP
  have hP2 : 2.77 ≤ P := by
    have := mul_le_mul hk' (show 1.386 ≤ L by linarith) (by norm_num) hk0.le
    linarith
  set c := 3 * (22 / 7 * ((k : ℝ) * (3 * mqB q k (1 / 5))) + 27) with hc
  have hc20 : 20 ≤ c := by
    have : 0 ≤ (k : ℝ) * (3 * mqB q k (1 / 5)) := by positivity
    linarith
  have hcP : c ≤ 3085 * P := by
    have := mul_le_mul_of_nonneg_left hB hk0.le
    linarith
  -- the three parts of the circuit
  have hbk0 := two_le_rsBk hq k
  have hbk : Real.log (rsBk q k) ≤ 99 * Real.log 2 + Real.log k + x := by
    have h1 : rsBk q k ≤ 2 ^ 99 * (k * q) := (rsBk_le hq hk).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_add_log_cast_le hq) hk0.le) (by positivity))
    have h := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hk0.ne' hq0.ne', Real.log_pow] at h
    push_cast at h
    linarith
  have h1 : Real.log (n * rsBk q k / (β ^ 2 / 4)) ≤ a + 5 * D + 84 := by
    rw [elt (by positivity), Real.log_mul hn0.ne' (by linarith)]
    linarith
  have h2 : Real.log (2 * n) = Real.log 2 + a := Real.log_mul (by norm_num) hn0.ne'
  have h3 : Real.log (k / β ^ 2) ≤ 5 * D + 14 := by
    rw [show k / β ^ 2 = k * (1 / β) ^ 2 by field_simp, Real.log_mul hk0.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have hcl : c * Real.log (n * rsBk q k / (β ^ 2 / 4)) ≤ 3085 * P * (a + 5 * D + 84) :=
    (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (mul_le_mul_of_nonneg_right hcP (by linarith))
  have hkey : 11 / 5 * (c * Real.log (n * rsBk q k / (β ^ 2 / 4))) +
      34 * (Real.log (2 * n) + 2 * (mqL n q k (1 / 5) (β ^ 2 / 4) * x)) + 50 * Real.log (k / β ^ 2) + 1 ≤
        7000 * P * (a + 9 * D + 100) := by
    have hPa := mul_le_mul_of_nonneg_right hP2 ha0
    have hPD := mul_le_mul_of_nonneg_right hP2 (show 0 ≤ D by linarith)
    have hLD : 2 * (L * x) ≤ P * D := by
      have h4 : 2 * L ≤ P := mul_le_mul_of_nonneg_right hk' (by linarith)
      have h5 := mul_le_mul h4 (show x ≤ D by linarith) hx0.le (by linarith)
      linarith
    linarith
  set T₀ := T / 2 with hT₀
  have hTT : (T : ℝ) ≤ 2 * T₀ + 1 := by exact_mod_cast (by omega : T ≤ 2 * T₀ + 1)
  have hgap : PathGapGe q k (1 / 5) := (pathGapGe_value hq k).mono (one_fifth_le_pathGapGe_value hq)
  refine aFwdLe_allToAll_of_static hq hk (by norm_num) hgap hβ0 hβ1 hB3 hLn hc20
    (staticLe_layers hq (by linarith [five_le_mqB q k (1 / 5)]) hB3) ?_
  have h := mul_le_mul_of_nonneg_left hkey hn0.le
  have e : 14000 * n * k * L * (a + 9 * D + 100) = 2 * (n * (7000 * P * (a + 9 * D + 100))) := by
    rw [hP]
    ring
  rw [e] at hT
  rw [← hxd, show 2 * (n : ℝ) / (1 / 5) ^ 2 = 50 * n by ring]
  linarith only [h, hT, hTT, hn4]

/-! ## The combined count -/

/-- **Strong `k`-designs from random pairs of sites.** -/
theorem kDesignPairsSharp : KDesignPairsSharp := by
  intro q k n ε T hq hk hn hε hε1 hT
  unfold pairsKCount at hT
  split_ifs at hT with h
  · rcases min_le_iff.1 hT with h1 | h1
    · exact isStrongDesign_pairs_large hq hk hε hε1 h h1
    · exact isStrongDesign_pairs_all hq hk hn hε hε1 h1
  · exact isStrongDesign_pairs_all hq hk hn hε hε1 hT

/-- One closed form for every number of sites: the count is at most `14000 n k (log(2k) + 4.4 log q) Λ`. -/
theorem pairsKCount_le {ε : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    pairsKCount q k n ε ≤ 14000 * n * k * (Real.log (2 * k) + 22 / 5 * Real.log q) * pairsKLog q k n ε := by
  have hx := log_nonneg_of_two_le hq
  have hL : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this])
  have hΛ : 0 ≤ pairsKLog q k n ε := by
    rw [pairsKLog_eq hq hk hε]
    linarith only [hx, Real.log_natCast_nonneg n, Real.log_natCast_nonneg k, Real.log_nonneg (one_le_one_div hε hε1)]
  have hnk : 0 ≤ (n : ℝ) * k := by positivity
  have h1 := mul_nonneg (mul_nonneg hnk hx) hΛ
  have h2 := mul_nonneg (mul_nonneg hnk hL) hΛ
  unfold pairsKCount
  split_ifs with h
  · refine (min_le_left _ _).trans ?_
    linarith only [h1]
  · have h3 := mul_le_mul_of_nonneg_left (not_le.1 h).le (mul_nonneg hnk hx)
    linarith only [h1, h2, h3]

end StrongKDesign

end
