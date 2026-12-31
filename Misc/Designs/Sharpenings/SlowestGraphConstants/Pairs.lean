import Designs.LowerBounds.EveryCircuitStrongRel.Proof
import Designs.LowerBounds.StrongRelativeOrder.Proof
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Misc.Designs.Sharpenings.SlowestGraphConstants.PairsTest
import Misc.Designs.Sharpenings.SlowestGraphConstants.Statement

/-!
# Random pairs of qubits: `0.31 k n²` gates for strong relative error

* `k = 3`: the sharp bound for two queries, `(5/3) log 2 · n² = 0.385 · 3 n²`.
* even `k` and odd `k ≥ 11`: a site without a gate, `⌊k/2⌋ log 2 · n²`.
* `k = 5, 7, 9`: the test of `PairsTest.lean`, `⌊k/2⌋ log 2 / (1 - 2 gateFloor ⌊k/2⌋) · n²`.

## Main result

* `pairsStrongRelLower : PairsStrongRelLower`.
-/

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign randomEdgeLaw)

namespace PairsArith

/-! ## Large `n` -/

/-- `(n - a)(L n - D)` is eventually at least `L₀ n²` when `L₀ < L`. -/
theorem quad_ge {L L₀ a : ℝ} (hL : L₀ < L) (ha : 0 ≤ a) (D : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → L₀ * (n : ℝ) ^ 2 ≤ ((n : ℝ) - a) * (n * L - D) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((|D| + a * |L| + a * |D|) / (L - L₀))
  refine ⟨m + 1, fun n hn => ?_⟩
  have hn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn', hm0]
  have hn0 : (0 : ℝ) ≤ n := by linarith only [hn1]
  have h1 : |D| + a * |L| + a * |D| ≤ n * (L - L₀) :=
    (div_le_iff₀ (sub_pos.2 hL)).1 (hm.trans (by linarith only [hn']))
  have h2 : (n : ℝ) * (|D| + a * |L| + a * |D|) ≤ n * (n * (L - L₀)) := mul_le_mul_of_nonneg_left h1 hn0
  have h3 : (n : ℝ) * D ≤ n * |D| := mul_le_mul_of_nonneg_left (le_abs_self D) hn0
  have h4 : (n : ℝ) * (a * L) ≤ n * (a * |L|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self L) ha) hn0
  have h5 : a * -D ≤ a * |D| := mul_le_mul_of_nonneg_left (neg_le_abs D) ha
  have h6 : 1 * (a * |D|) ≤ n * (a * |D|) := mul_le_mul_of_nonneg_right hn1 (mul_nonneg ha (abs_nonneg D))
  have e : ((n : ℝ) - a) * (n * L - D) - L₀ * (n : ℝ) ^ 2 =
      n * (n * (L - L₀)) - n * D - n * (a * L) - a * -D := by ring
  have h7 : (n : ℝ) * (|D| + a * |L| + a * |D|) = n * |D| + n * (a * |L|) + n * (a * |D|) := by ring
  linarith only [h2, h3, h4, h5, h6, e, h7]

/-- If `(1 - g/n)^T ≤ B n e^{-p n}` and `c g < p`, then `T ≥ c n²` for large `n`. -/
theorem le_of_pow_le {g p c B : ℝ} (hg : 0 < g) (hg2 : g ≤ 2) (hB : 0 < B) (hc : c * g < p) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : ℕ,
      (1 - g / (n : ℝ)) ^ T ≤ B * n / Real.exp (p * n) → c * (n : ℝ) ^ 2 ≤ T := by
  obtain ⟨η, hη⟩ : ∃ η, η = (p - c * g) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith only [hη, hc]
  have hL : c * g < p - η := by linarith only [hη, hc]
  obtain ⟨n₀, h₀⟩ := quad_ge hL hg.le (Real.log B - 1 - Real.log η)
  refine ⟨max n₀ 3, fun n hn T h => ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ 3).trans hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn3]
  have hng : 0 < (n : ℝ) - g := by linarith only [hn3, hg2]
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - g / (n : ℝ) := ⟨_, rfl⟩
  have hxn : x * n = n - g := by rw [hx, sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
  have hx0 : 0 < x := by
    have h1 : g / (n : ℝ) < 1 := (div_lt_one hn0).2 (by linarith only [hng])
    rw [hx]
    linarith only [h1]
  have hinv : ((n : ℝ) - g) * (x⁻¹ - 1) = g := by
    have h1 : ((n : ℝ) - g) * x⁻¹ = n := by
      rw [← hxn, mul_comm x (n : ℝ), mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
    rw [mul_sub, h1]
    ring
  rw [← hx] at h
  have h1 : (T : ℝ) * Real.log x ≤ Real.log B + Real.log n - p * n := by
    have h2 := Real.log_le_log (pow_pos hx0 T) h
    rwa [Real.log_pow, Real.log_div (mul_pos hB hn0).ne' (Real.exp_ne_zero _), Real.log_mul hB.ne' hn0.ne',
      Real.log_exp] at h2
  have h3 : Real.log n ≤ η * n - 1 - Real.log η := by
    have h2 := Real.log_le_sub_one_of_pos (mul_pos hη0 hn0)
    rw [Real.log_mul hη0.ne' hn0.ne'] at h2
    linarith only [h2]
  have h4 : (T : ℝ) * (1 - x⁻¹) ≤ T * Real.log x :=
    mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx0) (Nat.cast_nonneg T)
  have h5 : (n : ℝ) * (p - η) - (Real.log B - 1 - Real.log η) ≤ T * (x⁻¹ - 1) := by
    have e1 : (n : ℝ) * (p - η) = p * n - η * n := by ring
    have e2 : (T : ℝ) * (x⁻¹ - 1) = -(T * (1 - x⁻¹)) := by ring
    linarith only [h1, h3, h4, e1, e2]
  have h6 := mul_le_mul_of_nonneg_left h5 hng.le
  have h7 : ((n : ℝ) - g) * (T * (x⁻¹ - 1)) = T * g := by rw [mul_left_comm, hinv]
  rw [h7] at h6
  have h8 : c * (n : ℝ) ^ 2 * g ≤ T * g := by
    have e : c * (n : ℝ) ^ 2 * g = c * g * (n : ℝ) ^ 2 := by ring
    rw [e]
    exact (h₀ n ((le_max_left n₀ 3).trans hn)).trans h6
  exact le_of_mul_le_mul_right h8 hg

theorem exp_two_log_two (n : ℕ) : Real.exp (2 * Real.log 2 * n) = 4 ^ n := by
  rw [mul_comm, Real.exp_nat_mul, two_mul, Real.exp_add, Real.exp_log zero_lt_two, show (2 : ℝ) * 2 = 4 by norm_num]

theorem gateFloor_lt (K : ℕ) : gateFloor K < 1 / 2 := by
  unfold gateFloor
  split_ifs <;> norm_num

/-- The numerical margins for five, seven and nine queries. -/
theorem margin {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) :
    0.31 * ((2 * K + 1 : ℕ) : ℝ) * (2 * (1 - 2 * gateFloor K)) < K * (2 * Real.log 2) := by
  have hl := Real.log_two_gt_d9
  obtain rfl | rfl | rfl : K = 2 ∨ K = 3 ∨ K = 4 := by omega
  · have h : gateFloor 2 = 2 / 35 := by norm_num [gateFloor]
    rw [h]
    push_cast
    linarith only [hl]
  · have h : gateFloor 3 = 11 / 500 := by norm_num [gateFloor]
    rw [h]
    push_cast
    linarith only [hl]
  · have h : gateFloor 4 = 4 / 1225 := by norm_num [gateFloor]
    rw [h]
    push_cast
    linarith only [hl]

/-! ## Random edges as a random schedule -/

theorem randLaw_randomEdges {n q T : ℕ} {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) :
    randLaw q (randomEdges w h0 h1 T) = iidLawW n q w T := by
  funext f
  show (RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))).mean (fun S => lawAvg (q := q) S.get f) = _
  rw [StrongDesign.Boundary.mean_concat_edgeBlock]
  simp only [lawAvg_get_ofFn]
  rfl

theorem strongRelative_randomEdges {n q k T : ℕ} {ε : ℝ} (hq : 1 ≤ q) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (h : IsStrongRelativeDesign (randomEdgeLaw q w T) k ε) :
    IsStrongRelativeDesign (ApproxDesign.scheduleLaw q (randomEdges w h0 h1 T)) k ε := by
  rw [isStrongRelativeDesign_scheduleLaw_iff hq, randLaw_randomEdges]
  exact (isStrongRelativeDesign_randomEdgeLaw_iff hq h0 h1 T k ε).1 h

end PairsArith

/-- Three queries, from `randomEdgeStrongRelLowerSharp`. -/
theorem pairs_three (ε : ℝ) (hε : 0 ≤ ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : ℕ,
    IsStrongRelativeDesign (randomEdgeLaw 2 (unifW n) T) 3 ε → 0.31 * (3 : ℕ) * (n : ℝ) ^ 2 ≤ T := by
  have hl := Real.log_two_gt_d9
  have hB : 0 < 4 * (1 + ε) := by linarith only [hε]
  obtain ⟨n₀, h₀⟩ := PairsArith.le_of_pow_le (g := 6 / 5) (p := 2 * Real.log 2) (c := 93 / 100) (B := 4 * (1 + ε))
    (by norm_num) (by norm_num) hB (by linarith only [hl])
  refine ⟨max n₀ 2, fun n hn T h => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right n₀ 2).trans hn
  have e : (0.31 : ℝ) * ((3 : ℕ) : ℝ) = 93 / 100 := by norm_num
  rw [e]
  refine h₀ n ((le_max_left n₀ 2).trans hn) T ?_
  have hw0 : ∀ e : Edge n, 0 ≤ unifW n e := ApproxDesign.unifW_nonneg hn2
  have h1 := randomEdgeStrongRelLowerSharp n 2 3 T ε (unifW n) hw0 (sum_unifW hn2) le_rfl hn2 (by norm_num) hε
    (PairsArith.strongRelative_randomEdges (by norm_num) hw0 (sum_unifW hn2) h)
  have e1 : 1 - 2 * (((2 : ℕ) : ℝ) ^ 2 - 1) / ((((2 : ℕ) : ℝ) ^ 2 + 1) * n) = 1 - 6 / 5 / (n : ℝ) := by
    rw [Nat.cast_ofNat, show 2 * ((2 : ℝ) ^ 2 - 1) = 6 by norm_num, show (2 : ℝ) ^ 2 + 1 = 5 by norm_num, div_div]
  rw [e1] at h1
  refine h1.trans ?_
  have e2 : (((2 : ℕ) : ℝ) ^ 2 - 1) / (((2 : ℕ) : ℝ) ^ (2 * n) - 1) ≤ 4 / 4 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine (EveryCircuitStrongRel.haarValue_le (q := 2) le_rfl m).trans (le_of_eq ?_)
    have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have h5 : (4 : ℝ) ^ m * 4 ≠ 0 := mul_ne_zero h4 (by norm_num)
    rw [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ, eq_div_iff h5,
      ← mul_assoc, inv_mul_cancel₀ h4, one_mul]
  rw [PairsArith.exp_two_log_two, mul_div_assoc (n : ℝ)]
  have h2 : (1 + ε) * ((n : ℝ) * ((((2 : ℕ) : ℝ) ^ 2 - 1) / (((2 : ℕ) : ℝ) ^ (2 * n) - 1))) ≤
      (1 + ε) * ((n : ℝ) * (4 / 4 ^ n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg n)) (by linarith only [hε])
  refine h2.trans (le_of_eq ?_)
  ring

/-- The bound from a site without a gate (`strongRelRandomPairsOrder`), when `⌊k/2⌋ log 2 > 0.31 k`. -/
theorem pairs_untouched (k : ℕ) (ε : ℝ) (hk : 3 ≤ k) (_hε : 0 ≤ ε) (h : k % 2 = 0 ∨ 11 ≤ k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : ℕ,
      IsStrongRelativeDesign (randomEdgeLaw 2 (unifW n) T) k ε → 0.31 * k * (n : ℝ) ^ 2 ≤ T := by
  have hl := Real.log_two_gt_d9
  obtain ⟨m, hm⟩ : ∃ m, m = k / 2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmk : 2 * m ≤ k := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hL : 0.62 * (k : ℝ) < 2 * m * Real.log 2 := by
    have h1 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le (by linarith only [hmR])
    rcases h with h | h
    · have hk2 : (k : ℝ) = 2 * m := by exact_mod_cast (by omega : k = 2 * m)
      rw [hk2]
      linarith only [h1, hmR]
    · have hk2 : (k : ℝ) ≤ 2 * m + 1 := by exact_mod_cast (by omega : k ≤ 2 * m + 1)
      have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
      linarith only [h1, hk2, hm5]
  obtain ⟨n₀, h₀⟩ := PairsArith.quad_ge hL zero_le_two
    (2 * m * Real.log 2 + m * Real.log (4 * m) + Real.log (1 + ε))
  refine ⟨max n₀ 2, fun n hn T h => ?_⟩
  have h1 := strongRelRandomPairsOrder n 2 m k T ε le_rfl ((le_max_right n₀ 2).trans hn) hm1 hmk h
  rw [Nat.cast_ofNat] at h1
  have h2 := h₀ n ((le_max_left n₀ 2).trans hn)
  have e : ((n : ℝ) - 2) * (n * (2 * m * Real.log 2) - (2 * m * Real.log 2 + m * Real.log (4 * m) + Real.log (1 + ε))) =
      ((n : ℝ) - 2) * (m * (2 * ((n : ℝ) - 1) * Real.log 2 - Real.log (4 * m)) - Real.log (1 + ε)) := by ring
  rw [e] at h2
  have h3 := h2.trans h1
  linarith only [h3]

/-- Five, seven and nine queries. -/
theorem pairs_bloch (K : ℕ) (ε : ℝ) (hK : 2 ≤ K) (hK' : K ≤ 4) (hε : 0 ≤ ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : ℕ,
    IsStrongRelativeDesign (randomEdgeLaw 2 (unifW n) T) (2 * K + 1) ε → 0.31 * (2 * K + 1 : ℕ) * (n : ℝ) ^ 2 ≤ T := by
  obtain ⟨C, hC, hH⟩ := integral_haar_blochSum_le K
  have hB : 0 < (1 + ε) * C := mul_pos (by linarith only [hε]) hC
  have hf := PairsArith.gateFloor_lt K
  have hf0 := PairsTest.gateFloor_nonneg K
  obtain ⟨n₀, h₀⟩ := PairsArith.le_of_pow_le (g := 2 * (1 - 2 * gateFloor K)) (p := K * (2 * Real.log 2))
    (c := 0.31 * ((2 * K + 1 : ℕ) : ℝ)) (B := (1 + ε) * C) (by linarith only [hf]) (by linarith only [hf0]) hB
    (PairsArith.margin hK hK')
  refine ⟨max n₀ 2, fun n hn T h => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right n₀ 2).trans hn
  refine h₀ n ((le_max_left n₀ 2).trans hn) T ?_
  obtain ⟨s, hs⟩ := RelativeMixed.exists_supp_eq (n := n) (q := 2) le_rfl {(⟨0, by omega⟩ : Fin n)}
  have h1 := pow_le_integral_blochSum hK hK' hn2 hs T
  have h2 := integral_blochSum_le_of_design (K := K) (by omega) h s
  have h3 := mul_le_mul_of_nonneg_left (hH n s _ hs) (by linarith only [hε] : 0 ≤ 1 + ε)
  have e1 : 2 / (n : ℝ) * (1 - 2 * gateFloor K) = 2 * (1 - 2 * gateFloor K) / n := div_mul_eq_mul_div _ _ _
  have e2 : Real.exp (K * (2 * Real.log 2) * n) = 4 ^ (n * K) := by
    rw [← PairsArith.exp_two_log_two (n * K)]
    congr 1
    push_cast
    ring
  rw [e1] at h1
  rw [e2]
  refine (h1.trans (h2.trans h3)).trans (le_of_eq ?_)
  ring

/-- **Random pairs of qubits** (`PairsStrongRelLower`). -/
theorem pairsStrongRelLower : PairsStrongRelLower := by
  intro k ε hk hε
  by_cases h : k % 2 = 0 ∨ 11 ≤ k
  · exact pairs_untouched k ε hk hε h
  · obtain rfl | ⟨K, hK, hK', rfl⟩ : k = 3 ∨ ∃ K, 2 ≤ K ∧ K ≤ 4 ∧ k = 2 * K + 1 := by
      by_cases h3 : k = 3
      · exact Or.inl h3
      · exact Or.inr ⟨k / 2, by omega, by omega, by omega⟩
    · exact pairs_three ε hε
    · exact pairs_bloch K ε hK hK' hε

end StrongKDesign.SlowestGraphConstants

end
