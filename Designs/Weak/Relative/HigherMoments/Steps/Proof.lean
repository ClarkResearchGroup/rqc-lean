import Designs.Weak.Relative.HigherMoments.Merging.LevelRecursion
import Designs.Weak.Relative.HigherMoments.Steps.Law
import Designs.Weak.Relative.HigherMoments.Steps.RunGain
import Results.Weak.Relative.HigherMoments

/-!
# Weak relative-error `k`-designs from independent steps: the proof of `RelIndependentSteps`

## Main results

* `hsN_stepChan_le_of_start`: the second and the third phase, from a bound for all partitions to the factor `1 + ε`.
* `hsN_stepChan_le`: the norm bound with the factor `1 + ε` for a circuit with enough crossing runs.
* **`relIndependentSteps : RelIndependentSteps`** (`Results/Weak/Relative/HigherMoments.lean`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The last part of the circuit -/

/-- Disjoint runs with total weight at least `c` at the site `x` each. -/
theorem mul_le_sum_siteLoad {w : ℕ → Edge n → ℝ} {c : ℝ} {s : ℕ → ℕ} (hs : Monotone s) {K : ℕ} {x : Fin n}
    (hJ : ∀ j < K, c ≤ ∑ i ∈ Finset.Ico (s j) (s (j + 1)), siteLoad (w i) x) (a d : ℕ) (hd : a + d ≤ K) :
    d * c ≤ ∑ i ∈ Finset.Ico (s a) (s (a + d)), siteLoad (w i) x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := hJ (a + d) (by omega)
    rw [← add_assoc, ← Finset.sum_Ico_consecutive _ (hs (by omega : a ≤ a + d)) (hs (by omega : a + d ≤ a + d + 1))]
    push_cast
    linarith only [h1, h2]

/-- If the last steps have gates at every site with total weight at least
`2 (2 k log q + log n + log (10/ε))`, then leaving out the twirls of the single sites costs at most the factor
`exp (ε / 10)`. -/
theorem prod_siteLoad_le (hq : 2 ≤ q) (hn : 1 ≤ n) (k : ℕ) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {ε : ℝ} (hε : 0 < ε) (s : ℕ)
    (h : ∀ x, 2 * (2 * k * Real.log q + Real.log n + Real.log (10 / ε)) ≤ ∑ i ∈ Finset.range s, siteLoad (w i) x) :
    ∏ x, (1 + (q : ℝ) ^ (2 * k) * ∏ i ∈ Finset.range s, (1 - siteLoad (w i) x / 2)) ≤ Real.exp (ε / 10) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : (0 : ℝ) < (q : ℝ) ^ (2 * k) := by positivity
  have hE : Real.exp (2 * k * Real.log q + Real.log n + Real.log (10 / ε)) = (q : ℝ) ^ (2 * k) * n * (10 / ε) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hn0, Real.exp_log (by positivity)]
    have h2 : 2 * (k : ℝ) * Real.log q = Real.log ((q : ℝ) ^ (2 * k)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h2, Real.exp_log hR]
  have hfac : ∀ x : Fin n, 1 + (q : ℝ) ^ (2 * k) * ∏ i ∈ Finset.range s, (1 - siteLoad (w i) x / 2) ≤
      Real.exp (ε / 10 / n) := by
    intro x
    have h2 : ∏ i ∈ Finset.range s, (1 - siteLoad (w i) x / 2) ≤
        Real.exp (-(2 * k * Real.log q + Real.log n + Real.log (10 / ε))) := by
      have h3 : ∏ i ∈ Finset.range s, (1 - siteLoad (w i) x / 2) ≤
          ∏ i ∈ Finset.range s, Real.exp (-(siteLoad (w i) x / 2)) :=
        Finset.prod_le_prod₀ (fun i _ => by linarith only [siteLoad_le_one (h0 i) (h1 i) x])
          fun i _ => Real.one_sub_le_exp_neg _
      refine h3.trans ?_
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
      exact Real.exp_le_exp.2 (by linarith only [h x])
    have h4 := mul_le_mul_of_nonneg_left h2 hR.le
    have h5 : (q : ℝ) ^ (2 * k) * Real.exp (-(2 * k * Real.log q + Real.log n + Real.log (10 / ε))) = ε / 10 / n := by
      rw [Real.exp_neg, hE]
      field_simp
    rw [h5] at h4
    linarith only [h4, Real.add_one_le_exp (ε / 10 / n)]
  have h6 : ∀ x : Fin n, 0 ≤ 1 + (q : ℝ) ^ (2 * k) * ∏ i ∈ Finset.range s, (1 - siteLoad (w i) x / 2) := fun x =>
    add_nonneg zero_le_one (mul_nonneg hR.le (Finset.prod_nonneg fun i _ => by
      linarith only [siteLoad_le_one (h0 i) (h1 i) x]))
  refine (Finset.prod_le_prod₀ (fun x _ => h6 x) fun x _ => hfac x).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1
  field_simp

/-- `z / max c (h / 2)` is at most `2 z / h` and at most `z / c`. -/
theorem div_max_half_le {c h z : ℝ} (hc : 0 < c) (hh : 0 < h) (hz : 0 ≤ z) :
    z / max c (h / 2) ≤ 2 * (z / h) ∧ z / max c (h / 2) ≤ z / c := by
  refine ⟨(div_le_div_of_nonneg_left hz (half_pos hh) (le_max_right _ _)).trans (le_of_eq ?_),
    div_le_div_of_nonneg_left hz hc (le_max_left _ _)⟩
  field_simp

/-- **The second and the third phase.** Suppose that after the first `b₀` runs the squared norms after the twirls of the
blocks are at most `exp (B + potPhi P)` times the squared norm after the global twirl. Then
`2 · 10⁵ log(q) ((k + log n) / h + log(1/ε) / c)` more runs give the factor `1 + ε` without any twirl. -/
theorem hsN_stepChan_le_of_start (hq : 2 ≤ q) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {w : ℕ → Edge n → ℝ}
    (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hh : 0 < h)
    {s : ℕ → ℕ} (hs : Monotone s) {K S b₀ : ℕ} (hS : s K ≤ S)
    (hJ : ∀ j < K, IsCrossingRun k c h w (Finset.Ico (s j) (s (j + 1)))) {t : ℕ} (ht : t ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : Y.PosSemidef) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : B / max c (h / 2) ≤ 200 * (Real.log q * ((k + Real.log n) / h)))
    (hstart : ∀ P, ValidP P →
      hsN (partCE t α P (stepChan t α w (s b₀) Y)) ≤ Real.exp (B + potPhi P) * hsN (haarCE t 0 α Y))
    (hK : b₀ + 2 * 10 ^ 5 * (Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c)) ≤ K) :
    hsN (stepChan t α w S Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hlq : (69 : ℝ) / 100 ≤ Real.log q := by
    have h2 := Real.log_le_log two_pos (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    linarith only [h2, Real.log_two_gt_d9]
  -- the quantities in the number of runs
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = k / h := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log n / h := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Real.log (1 / ε) / c := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have h1p : 1 / h ≤ p := by rw [hp]; exact div_le_div_of_nonneg_right hk1 hh.le
  have hp1 := mul_le_mul_of_nonneg_right hlq hp0.le
  have hl1 := mul_le_mul_of_nonneg_right hlq hl0
  have hV1 := mul_le_mul_of_nonneg_right hlq hV0
  rw [add_div, ← hp, ← hl] at hB
  rw [add_div, ← hp, ← hl, ← hV] at hK
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log q * p := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : ℝ, u' = Real.log q * l := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.log q * V := ⟨_, rfl⟩
  rw [mul_add, ← hu, ← hu'] at hB
  rw [mul_add (Real.log q), mul_add (Real.log q), ← hu, ← hu', ← hv] at hK
  rw [← hu] at hp1
  rw [← hu'] at hl1
  rw [← hv] at hV1
  have hbK : b₀ < K := by
    have h2 : (b₀ : ℝ) < K := by linarith only [hK, hp1, hl1, hV1, hp0, hl0, hV0]
    exact_mod_cast h2
  have hh2 : h ≤ 2 := (hJ b₀ hbK).le_two hn hk hh.le
  have hpu : (1 : ℝ) / 2 ≤ p := by
    refine le_trans ?_ h1p
    exact one_div_le_one_div_of_le hh hh2
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = max c (h / 2) := ⟨_, rfl⟩
  have hJ' : ∀ j < K, IsCrossingRun k c' h w (Finset.Ico (s j) (s (j + 1))) := fun j hj => by
    rw [hc']
    exact (hJ j hj).max_half hk hh.le
  have hc0 : 0 < c' := by rw [hc']; exact lt_max_iff.2 (Or.inl hc)
  have hc1 : c' ≤ 1 := (hJ' b₀ hbK).le_one hn
  have hdiv1 : ∀ z : ℝ, 0 ≤ z → z / c' ≤ 2 * (z / h) := fun z hz => by
    rw [hc']
    exact (div_max_half_le hc hh hz).1
  have hdn := hdiv1 _ hln
  have hd1 := hdiv1 1 zero_le_one
  have hdk := hdiv1 (k * Real.log q) (by positivity)
  have hdε : Real.log (1 / ε) / c' ≤ V := by
    rw [hc', hV]
    exact (div_max_half_le hc hh hlε).2
  rw [← hc'] at hB
  rw [← hl] at hdn
  have hdk' : k * Real.log q / h = u := by rw [hu, hp]; ring
  rw [hdk'] at hdk
  -- the numbers of runs of the two phases
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, K₂ = ⌈150000 * (u + u' + v)⌉₊ := ⟨_, rfl⟩
  have hK₂1 : 150000 * (u + u' + v) ≤ K₂ := by rw [hK₂]; exact Nat.le_ceil _
  have hK₂2 : (K₂ : ℝ) < 150000 * (u + u' + v) + 1 := by
    rw [hK₂]
    exact Nat.ceil_lt_add_one (by linarith only [hp1, hl1, hV1, hp0, hl0, hV0])
  have hbK₂ : b₀ + K₂ ≤ K := by
    have h2 : ((b₀ + K₂ : ℕ) : ℝ) ≤ K := by
      push_cast
      linarith only [hK, hK₂2, hp1, hl1, hV1, hpu, hl0, hV0]
    exact_mod_cast h2
  obtain ⟨K₃, rfl⟩ : ∃ K₃, K = b₀ + K₂ + K₃ := ⟨K - (b₀ + K₂), by omega⟩
  have hK₃ : 40000 * (u + u' + v) ≤ K₃ := by
    push_cast at hK
    linarith only [hK, hK₂2, hp1, hl1, hV1, hpu, hl0, hV0]
  have hH := hsN_nonneg (haarCE t 0 α Y)
  -- the partition into single sites
  have h2 : hsN (partCE t α (singlesP n) (stepChan t α w (s (b₀ + K₂)) Y)) ≤
      (1 + ε / 9) * hsN (haarCE t 0 α Y) := by
    refine hsN_partCE_singlesP_le_of_start (N := K₂) (X := fun j => stepChan t α w (s (b₀ + j)) Y) hq (by omega)
      (fun j => (dropChan_stepChan h0 h1 _).pos t α Y hY) (fun j => (dropChan_stepChan h0 h1 _).haar t α Y)
      hB0 (r := c' / 4) (by linarith only [hc0]) (by linarith only [hc1]) (by linarith only [hε])
      (by linarith only [hε1]) hstart
      (fun j hj => stepGain_stepChan_run hq hn h0 h1 hc0.le (hs (by omega)) (hJ' (b₀ + j) (by omega)) α Y)
      (le_trans ?_ hK₂1)
    have h3 : Real.log (1 / (ε / 9)) = Real.log 9 + Real.log (1 / ε) := by
      rw [one_div_div, div_eq_mul_one_div 9 ε, Real.log_mul (by norm_num) (one_div_pos.2 hε).ne']
    have h4 : Real.log 9 ≤ 8 := by
      have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
      linarith only [h5]
    have h5 : ∀ z : ℝ, z / (c' / 4) = 4 * (z / c') := fun z => by field_simp
    have h6 : Real.log 9 / c' ≤ 8 * (1 / c') := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right h4 hc0.le
    rw [h3, h5, h5, add_div, add_div, add_div]
    linarith only [hB, h6, hdn, hd1, hdε, h1p, hp1, hl1, hV1, hp0, hl0, hV0]
  -- the sites that no gate has touched
  have hbS : s (b₀ + K₂) ≤ S := (hs (by omega)).trans hS
  have h3 := hsN_stepChan_le_singles α hq ht h0 h1 hY (s (b₀ + K₂)) (S - s (b₀ + K₂))
  rw [Nat.add_sub_cancel' hbS] at h3
  have h4 := prod_siteLoad_le (w := fun i => w (s (b₀ + K₂) + i)) hq (by omega) k (fun i => h0 _) (fun i => h1 _) hε
    (S - s (b₀ + K₂)) fun x => by
      have h5 := mul_le_sum_siteLoad hs (fun j hj => (hJ' j hj).le_siteLoad hn x) (b₀ + K₂) K₃ le_rfl
      have h6 : ∑ i ∈ Finset.Ico (s (b₀ + K₂)) (s (b₀ + K₂ + K₃)), siteLoad (w i) x ≤
          ∑ i ∈ Finset.Ico (s (b₀ + K₂)) S, siteLoad (w i) x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hS) fun i _ _ => siteLoad_nonneg (h0 i) x
      rw [← Finset.sum_Ico_eq_sum_range (fun i => siteLoad (w i) x)]
      refine le_trans ?_ (h5.trans h6)
      rw [← div_le_iff₀ hc0]
      have h7 : Real.log (10 / ε) = Real.log 10 + Real.log (1 / ε) := by
        rw [div_eq_mul_one_div 10 ε, Real.log_mul (by norm_num) (one_div_pos.2 hε).ne']
      have h8 : Real.log 10 ≤ 9 := by
        have h9 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
        linarith only [h9]
      have h9 : Real.log 10 / c' ≤ 9 * (1 / c') := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right h8 hc0.le
      have h10 : 2 * (2 * k * Real.log q + Real.log n + (Real.log 10 + Real.log (1 / ε))) / c' =
          4 * (k * Real.log q / c') + 2 * (Real.log n / c') + 2 * (Real.log 10 / c') +
            2 * (Real.log (1 / ε) / c') := by ring
      rw [h7, h10]
      linarith only [hK₃, hdk, hdn, h9, hd1, hdε, h1p, hp1, hl1, hV1, hp0, hl0, hV0]
  have h5 : Real.exp (ε / 10) ≤ 1 + ε / 10 + (ε / 10) ^ 2 := by
    have h6 := Real.abs_exp_sub_one_sub_id_le (x := ε / 10) (by rw [abs_of_pos (by positivity)]; linarith only [hε1])
    linarith only [(abs_le.1 h6).2]
  have h6 : Real.exp (ε / 10) * (1 + ε / 9) ≤ 1 + ε := by
    refine (mul_le_mul_of_nonneg_right h5 (by linarith only [hε])).trans ?_
    have h7 : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
    have h8 : ε ^ 3 ≤ ε := by nlinarith only [hε, hε1, h7]
    nlinarith only [h7, h8, hε]
  calc _ ≤ _ := h3
    _ ≤ Real.exp (ε / 10) * ((1 + ε / 9) * hsN (haarCE t 0 α Y)) :=
        mul_le_mul h4 h2 (hsN_nonneg _) (Real.exp_pos _).le
    _ ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h6 hH

/-! ## The whole norm bound -/

/-- **The start without the recursion in the number of copies**: for at most three sites, or for `k⁸ > qⁿ` and
`h · min(L, n) ≤ c`, the exponent `2 n k log q` of the trivial bound is small enough. -/
theorem trivial_exponent_div_le (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hkn : k ^ 8 ≤ q ^ n ∨ h * min (Real.log (2 * k)) n ≤ c) (hcase : ¬(4 ≤ n ∧ k ^ 8 ≤ q ^ n)) :
    2 * n * k * Real.log q / max c (h / 2) ≤ 24 * (k * Real.log q / h) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith only [hk1]
  have hlq : (69 : ℝ) / 100 ≤ Real.log q := by
    have h2 := Real.log_le_log two_pos (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    linarith only [h2, Real.log_two_gt_d9]
  have hlq0 : 0 < Real.log q := by linarith only [hlq]
  have hkq : 0 < k * Real.log q := mul_pos hk0 hlq0
  rcases Nat.lt_or_ge n 4 with hn | hn
  · have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    refine (div_max_half_le hc hh (by positivity)).1.trans ?_
    have h1 : 2 * n * k * Real.log q / h = 2 * n * (k * Real.log q / h) := by ring
    have h2 := mul_le_mul_of_nonneg_right hn3 (div_nonneg hkq.le hh.le)
    rw [h1]
    linarith only [h2, div_nonneg hkq.le hh.le]
  · have hlt : q ^ n < k ^ 8 := not_le.1 fun h => hcase ⟨hn, h⟩
    have hmin := hkn.resolve_left (not_le.2 hlt)
    have h1 : n * Real.log q ≤ 8 * Real.log (2 * k) := by
      have h2 : Real.log ((q : ℝ) ^ n) ≤ Real.log ((k : ℝ) ^ 8) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
      rw [Real.log_pow, Real.log_pow] at h2
      have h3 := Real.log_le_log hk0 (by linarith only [hk0] : (k : ℝ) ≤ 2 * k)
      push_cast at h2
      linarith only [h2, h3]
    have hL := log_two_mul_pos hk
    rw [div_le_iff₀ (lt_max_iff.2 (Or.inl hc))]
    have h2 : k * Real.log q * min (Real.log (2 * k)) n ≤ k * Real.log q / h * max c (h / 2) := by
      have h3 := mul_le_mul_of_nonneg_left (hmin.trans (le_max_left c (h / 2))) (div_nonneg hkq.le hh.le)
      refine le_trans (le_of_eq ?_) h3
      field_simp
    rw [mul_assoc (24 : ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 24))
    rcases min_choice (Real.log (2 * k)) (n : ℝ) with h | h <;> rw [h]
    · have h3 := mul_le_mul_of_nonneg_left h1 hk0.le
      have h4 := mul_le_mul_of_nonneg_right hlq (mul_pos hk0 hL).le
      linarith only [h3, h4, mul_pos hk0 hL]
    · have h3 := mul_nonneg hkq.le (Nat.cast_nonneg (α := ℝ) n)
      linarith only [h3]

/-- **The norm bound.** If the first `S` steps contain `K ≥ 9 · 10⁵ log(q) ((k + log n) / h + log(1/ε) / c)` disjoint
crossing runs, then they bring the squared norm of every positive semidefinite matrix on `t ≤ k` copies within the
factor `1 + ε` of its value after the global twirl. -/
theorem hsN_stepChan_le (hq : 2 ≤ q) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hh : 0 < h)
    (hkn : k ^ 8 ≤ q ^ n ∨ h * min (Real.log (2 * k)) n ≤ c) {s : ℕ → ℕ} (hs : Monotone s) {K S : ℕ} (hS : s K ≤ S)
    (hJ : ∀ j < K, IsCrossingRun k c h w (Finset.Ico (s j) (s (j + 1))))
    (hK : 9 * 10 ^ 5 * Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ K) {t : ℕ} (ht : t ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : Y.PosSemidef) : hsN (stepChan t α w S Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hlq : (69 : ℝ) / 100 ≤ Real.log q := by
    have h2 := Real.log_le_log two_pos (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    linarith only [h2, Real.log_two_gt_d9]
  have hlq0 : 0 < Real.log q := by linarith only [hlq]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log q * ((k + Real.log n) / h) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.log q * (Real.log (1 / ε) / c) := ⟨_, rfl⟩
  have huv : Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c) = u + v := by rw [hu, hv, mul_add]
  have hu0 : 0 < u := by rw [hu]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  rw [mul_assoc, huv] at hK
  have hku : k * Real.log q / h ≤ u := by
    have h2 : u = k * Real.log q / h + Real.log q * Real.log n / h := by rw [hu]; ring
    have h3 : 0 ≤ Real.log q * Real.log n / h := by positivity
    linarith only [h2, h3]
  have hhaar : ∀ i, haarCE t 0 α (stepChan t α w i Y) = haarCE t 0 α Y := fun i =>
    (dropChan_stepChan h0 h1 i).haar t α Y
  have hpos : ∀ i, (stepChan t α w i Y).PosSemidef := fun i => (dropChan_stepChan h0 h1 i).pos t α Y hY
  by_cases hcase : 4 ≤ n ∧ k ^ 8 ≤ q ^ n
  · -- the recursion in the number of copies
    have hK0 : 0 < K := by
      have h2 : (0 : ℝ) < K := by linarith only [hK, hu0, hv0]
      exact_mod_cast h2
    have hh2 : h ≤ 2 := (hJ 0 hK0).le_two hn hk hh.le
    have hu1 : (34 : ℝ) / 100 ≤ u := by
      have h2 : 1 / 2 ≤ (k + Real.log n) / h := by
        rw [le_div_iff₀ hh]
        linarith only [hh2, hk1, hln]
      have h3 := mul_le_mul hlq h2 (by norm_num) hlq0.le
      rw [← hu] at h3
      linarith only [h3]
    obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = ⌈580000 * u⌉₊ := ⟨_, rfl⟩
    have hK₁1 : 580000 * u ≤ K₁ := by rw [hK₁]; exact Nat.le_ceil _
    have hK₁2 : (K₁ : ℝ) < 580000 * u + 1 := by rw [hK₁]; exact Nat.ceil_lt_add_one (by linarith only [hu0])
    have hK₁K : ((K₁ + 1 : ℕ) : ℝ) + 2 * 10 ^ 5 * (u + v) ≤ K := by
      push_cast
      linarith only [hK, hK₁2, hu1, hv0]
    have hK₁K' : K₁ + 1 ≤ K := by
      have h2 : ((K₁ + 1 : ℕ) : ℝ) ≤ K := by linarith only [hK₁K, hu0, hv0]
      exact_mod_cast h2
    refine hsN_stepChan_le_of_start (b₀ := K₁ + 1) (B := 100 * Real.log q * k) hq hn hk h0 h1 hε hε1 hc hh hs hS hJ ht
      α hY (by positivity) ?_ ?_ (by rw [huv]; exact hK₁K)
    · refine (div_max_half_le hc hh (by positivity)).1.trans ?_
      rw [← hu]
      have h2 : 100 * Real.log q * k / h = 100 * (k * Real.log q / h) := by ring
      rw [h2]
      linarith only [hku]
    · rcases (hsN_nonneg (haarCE t 0 α Y)).eq_or_lt with h00 | h00
      · intro P hP
        have h2 := hsN_partCE_le_pow α (by omega : 1 ≤ q) ht hP (hpos (s (K₁ + 1)))
        rw [hhaar, ← h00, mul_zero] at h2
        rw [← h00, mul_zero]
        exact h2
      refine hsN_stepChan_run_le hq hk h0 h1 hh.le (hs K₁.le_succ) (hJ K₁ (by omega)) α Y h00 fun P hP => ?_
      refine start_of_capGain (N := K₁) (g := h / 580) (ψ := fun _ => runPot k h)
        (Ψ := fun j t α _ _ => stepChan t α w (s j)) hq hcase.1 hk hcase.2 (le_pow_capLen hq k) (by positivity)
        (by linarith only [hh2]) (fun _ P _ => runPot_nonneg hk hh.le P) (fun j => dropChan_stepChan h0 h1 (s j))
        (fun j hj => capGain_stepChan_run hq hk h0 h1 hh.le (hs j.le_succ) (hJ j (by omega)))
        (le_trans (le_of_eq ?_) hK₁1) ht α hY hP
      rw [hu]
      field_simp
      norm_num
  · -- the trivial bound
    refine hsN_stepChan_le_of_start (b₀ := 0) (B := 2 * n * k * Real.log q) hq hn hk h0 h1 hε hε1 hc hh hs hS hJ ht
      α hY (by positivity) ?_ (fun P hP => ?_) (by
        rw [huv, Nat.cast_zero, zero_add]
        linarith only [hK, hu0, hv0])
    · rw [← hu]
      have h2 := trivial_exponent_div_le hq hk hc hh hkn hcase
      linarith only [h2, hku, hu0]
    · refine (hsN_partCE_le_pow α (by omega : 1 ≤ q) ht hP (hpos (s 0))).trans ?_
      rw [hhaar]
      refine mul_le_mul_of_nonneg_right ?_ (hsN_nonneg _)
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have h2 : 2 * n * k * Real.log q = Real.log ((q : ℝ) ^ (2 * n * k)) := by
        rw [Real.log_pow]
        push_cast
        ring
      calc (q : ℝ) ^ (2 * n * k) = Real.exp (2 * n * k * Real.log q) := by
            rw [h2, Real.exp_log (by positivity)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith only [potPhi_nonneg P])

/-- **Weak relative-error `k`-designs from independent steps**: the proof of `RelIndependentSteps`. -/
theorem relIndependentSteps : RelIndependentSteps := by
  intro q n k T K w h0 h1 r c h ε hq hn hk hε hε1 hc hh hkn hr hrT hJ hK
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hlq : (69 : ℝ) / 100 ≤ Real.log q := by
    have h2 := Real.log_le_log two_pos (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    linarith only [h2, Real.log_two_gt_d9]
  -- the steps as a sequence on the natural numbers
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Edge n → ℝ, W = fun i => if hi : i < T then w ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have hw : ∀ i : Fin T, W i = w i := fun i => by rw [hW]; exact dite_eq_left i.2
  have h0' : ∀ i e, 0 ≤ W i e := fun i e => by
    rw [hW]
    beta_reduce
    split_ifs
    exacts [h0 _ e, le_rfl]
  have h1' : ∀ i, ∑ e, W i e ≤ 1 := fun i => by
    rw [hW]
    beta_reduce
    split_ifs
    · exact h1 _
    · simp
  -- two halves of the runs
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c) := ⟨_, rfl⟩
  have hU0 : 0 < (k + Real.log n) / h := by positivity
  have hV0 : 0 ≤ Real.log (1 / ε) / c := by positivity
  have hx0 : 0 < x := by
    rw [hx]
    exact mul_pos (by linarith only [hlq]) (by linarith only [hU0, hV0])
  rw [mul_assoc, ← hx] at hK
  have hK0 : 0 < K := by
    have h2 : (0 : ℝ) < K := by linarith only [hK, hx0]
    exact_mod_cast h2
  have hh2 : h ≤ 2 := (hJ 0 hK0).le_two hn hk hh.le
  have hx1 : (34 : ℝ) / 100 ≤ x := by
    have h2 : 1 / 2 ≤ (k + Real.log n) / h := by
      rw [le_div_iff₀ hh]
      linarith only [hh2, hk1, hln]
    have h3 := mul_le_mul hlq (by linarith only [h2, hV0] : 1 / 2 ≤ (k + Real.log n) / h + Real.log (1 / ε) / c)
      (by norm_num) (by linarith only [hlq])
    rw [← hx] at h3
    linarith only [h3]
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = ⌈9 * 10 ^ 5 * x⌉₊ := ⟨_, rfl⟩
  have hK₁1 : 9 * 10 ^ 5 * x ≤ K₁ := by rw [hK₁]; exact Nat.le_ceil _
  have hK₁2 : (K₁ : ℝ) < 9 * 10 ^ 5 * x + 1 := by rw [hK₁]; exact Nat.ceil_lt_add_one (by linarith only [hx0])
  have hK₁K : K₁ ≤ K := by
    have h2 : (K₁ : ℝ) ≤ K := by linarith only [hK, hK₁2, hx1]
    exact_mod_cast h2
  have hK₂ : 9 * 10 ^ 5 * x ≤ ((K - K₁ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hK₁K]
    linarith only [hK, hK₁2, hx1]
  have hrK : ∀ j ≤ K, r j ≤ T := fun j hj => (hr hj).trans hrT
  refine isRelativeDesign_stepSchedule_of (a := r K₁) (b := T - r K₁) (W := W) (by omega)
    (Nat.add_sub_cancel' (hrK K₁ hK₁K)).symm h0 h1 hw hε.le (fun t ht α _ _ Y hY => ?_) fun t ht α _ _ Y hY => ?_
  · -- the first half
    refine hsN_stepChan_le (s := r) (K := K₁) hq hn hk h0' h1' hε hε1 hc hh hkn hr le_rfl (fun j hj => ?_)
      (by rw [mul_assoc, ← hx]; exact hK₁1) ht α hY
    refine (hJ j (by omega)).transport h0' (fun i => (i : ℕ)) (fun i _ i' _ hi => Fin.ext hi) (fun i hi => ?_)
      fun i _ => hw i
    simpa using hi
  · -- the second half, in reversed order
    refine hsN_stepChan_le (s := fun j => T - r (K - j)) (K := K - K₁) hq hn hk (fun i => h0' _) (fun i => h1' _) hε
      hε1 hc hh hkn (fun i j hij => Nat.sub_le_sub_left (hr (by omega)) T) (le_of_eq ?_) (fun j hj => ?_)
      (by rw [mul_assoc, ← hx]; exact hK₂) ht α hY
    · rw [Nat.sub_sub_self hK₁K]
    · have hj1 : K - 1 - j + 1 = K - j := by omega
      have hj2 : K - (j + 1) = K - 1 - j := by omega
      have hrj := hrK (K - j) (by omega)
      refine (hJ (K - 1 - j) (by omega)).transport (fun i => h0' _) (fun i => T - 1 - (i : ℕ))
        (fun i _ i' _ hi => Fin.ext ?_) (fun i hi => ?_) fun i _ => ?_
      · have hi1 : T - 1 - (i : ℕ) = T - 1 - (i' : ℕ) := hi
        have := i.2
        have := i'.2
        omega
      · have hi1 := (Finset.mem_filter.1 hi).2
        rw [hj1] at hi1
        have := i.2
        rw [Finset.mem_Ico, hj2]
        omega
      · have hi1 : T - 1 - (T - 1 - (i : ℕ)) = i := by
          have := i.2
          omega
        rw [hi1, hw]

end StrongKDesign

end
