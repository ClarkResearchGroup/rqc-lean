import Misc.Designs.Sharpenings.MatchingStrongRelative.DegreeSum
import Misc.Designs.Sharpenings.MatchingStrongRelative.FourthMoment
import Misc.Designs.Sharpenings.MatchingStrongRelative.LowerSharp
import Misc.Designs.Sharpenings.MatchingStrongRelative.OneLayer
import Misc.Designs.Sharpenings.MatchingStrongRelative.PairOrder
import Designs.Weak.Relative.HigherMoments.Matchings.Proof

/-!
# Random matchings, strong relative error: the sharp depth at fixed `k`

**`strongRelMatchingSharp`** proves the statement in `Statement.lean`. The two other bounds are
`strongRelMatchingSharpLower` (`LowerSharp.lean`) and `strongRelMatchingPairOrder`, `strongRelMatchingOrderLower`
(`PairOrder.lean`).

## Proof of the sufficient depth

The last `T₁ = O(k + log n)` layers form a weak `k`-design with relative error `1` (`relMatching`). The first `T₂` layers
contract the traceless operators on `j` copies by `(rateBase k ^ j + δ) ^ T₂` (`exists_matchMean_norm_le`, with
`gateGain_siteMax` and `two_mul_siteMax_le`). By `isStrongRelativeDesign_of_burnIn_of_traceless` the error is at most a
constant times the sum over `j` of `2 ^ (n j) (rateBase k ^ j + δ) ^ T₂`, which tends to `0` for
`T₂ ≥ (sharpRate k + η / 2) n`.
-/

open Filter Topology

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign scheduleLaw)
open PermSpaces (matchMean groupTwirl_matchingSchedule hsN_pow_matchMean_le)

/-- A linear function dominates `A + B log n`. -/
theorem exists_add_log_le (A : ℝ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → A + B * Real.log n ≤ c * n := by
  have hB1 : 0 < 2 * (B + 1) := by linarith only [hB]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c / (2 * (B + 1)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos hc hB1
  have hBa : B * a ≤ c / 2 := by
    have h : a * (2 * (B + 1)) = c := (eq_div_iff hB1.ne').1 ha
    linarith only [h, ha0]
  refine ⟨max ⌈(A - B - B * Real.log a) / (c / 2)⌉₊ 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h1 : (A - B - B * Real.log a) / (c / 2) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_left _ _).trans hn))
  rw [div_le_iff₀ (half_pos hc)] at h1
  have h2 := Real.log_le_sub_one_of_pos (mul_pos ha0 hn0)
  rw [Real.log_mul ha0.ne' hn0.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hB
  have h4 := mul_le_mul_of_nonneg_right hBa hn0.le
  linarith only [h1, h3, h4]

theorem relCount_nonneg_and_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 ≤ relCount k n 1 ∧ relCount k n 1 ≤ k * Real.log (2 * k) + Real.log (2 * k) * Real.log n := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith only [hk1])
  have h2 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h3 : relCount k n 1 = k * min (Real.log (2 * k)) n + Real.log (2 * k) * Real.log n := by
    rw [relCount, div_one, Real.log_one, add_zero]
  have h4 : (0 : ℝ) ≤ min (Real.log (2 * k)) n := le_min h1 (by linarith only [hn1])
  have h5 : min (Real.log (2 * k)) (n : ℝ) ≤ Real.log (2 * k) := min_le_left _ _
  have hk0 : (0 : ℝ) ≤ k := by linarith only [hk1]
  rw [h3]
  exact ⟨add_nonneg (mul_nonneg hk0 h4) (mul_nonneg h1 h2), add_le_add (mul_le_mul_of_nonneg_left h5 hk0) le_rfl⟩

/-- A slightly larger base absorbs an additive constant in all powers up to `k`. -/
theorem pow_add_le_pow {l μ : ℝ} (hl : 0 ≤ l) (hlμ : l ≤ μ) (hμ : μ ≤ 1) {j k : ℕ} (h1 : 1 ≤ j) (hj : j ≤ k) :
    l ^ j + (μ - l) * μ ^ k ≤ μ ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hμ0 : 0 ≤ μ := hl.trans hlμ
  have h2 : l ^ i * l ≤ μ ^ i * l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlμ i) hl
  have h3 : (μ - l) * μ ^ k ≤ (μ - l) * μ ^ i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ0 hμ (by omega)) (sub_nonneg.2 hlμ)
  rw [pow_succ, pow_succ]
  linarith only [h2, h3]

/-- The size of one factor: `T ≥ (s + η) n` layers with the base `2^(-1/s)` beat `2^n`. -/
theorem two_pow_mul_exp_pow_le {s η : ℝ} (hs : 0 < s) {n T : ℕ} (hT : (s + η) * n ≤ T) :
    (2 : ℝ) ^ n * Real.exp (Real.log 2 * -(1 / s)) ^ T ≤ Real.exp (-(Real.log 2 * η * (1 / s) * n)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / s := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact one_div_pos.2 hs
  have hus : u * s = 1 := (eq_div_iff hs.ne').1 hu
  have h1 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [← hu, h1, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left hT (mul_pos hl hu0).le
  have h3 : Real.log 2 * u * ((s + η) * n) = Real.log 2 * n * (u * s) + Real.log 2 * η * u * n := by ring
  rw [h3, hus, mul_one] at h2
  linarith only [h2]

/-- **The arithmetic of the sufficient depth.** -/
theorem exists_split {k : ℕ} (hk : 2 ≤ k) {η ε C : ℝ} (hη : 0 < η) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n → (sharpRate k + η) * n ≤ T →
      ∃ T₁ T₂ : ℕ, T₂ + T₁ = T ∧ 5 * 10 ^ 6 * Real.log (2 : ℕ) * relCount k n 1 ≤ T₁ ∧
        ∑ j ∈ Finset.Icc 1 k, √C * √(2 * (j.factorial : ℝ)) * ((2 : ℕ) : ℝ) ^ (n * j) *
          (rateBase k ^ j + δ) ^ T₂ ≤ ε := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr : 0 < sharpRate k := one_pos.trans (one_lt_sharpRate k)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sharpRate k + η / 4 := ⟨_, rfl⟩
  have hrs : sharpRate k < s := by linarith only [hs, hη]
  have hs0 : 0 < s := hr.trans hrs
  obtain ⟨l, hl'⟩ : ∃ l : ℝ, l = rateBase k := ⟨_, rfl⟩
  have hlexp : l = Real.exp (Real.log 2 * -(1 / sharpRate k)) := by
    rw [hl', rateBase]
    exact Real.rpow_def_of_pos two_pos _
  have hl0 : 0 < l := by
    rw [hlexp]
    exact Real.exp_pos _
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = Real.exp (Real.log 2 * -(1 / s)) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact Real.exp_pos _
  have hlμ : l < μ := by
    rw [hlexp, hμ]
    exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (neg_lt_neg (one_div_lt_one_div_of_lt hr hrs)) hl)
  have hμ1 : μ ≤ 1 := by
    rw [hμ]
    exact Real.exp_le_one_iff.2
      (mul_nonpos_of_nonneg_of_nonpos hl.le (neg_nonpos.2 (one_div_pos.2 hs0).le))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ j ∈ Finset.Icc 1 k, √C * √(2 * (j.factorial : ℝ)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log 2 * (η / 4) * (1 / s) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos (mul_pos hl (by linarith only [hη])) (one_div_pos.2 hs0)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 5 * 10 ^ 6 * Real.log (2 : ℕ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha, Nat.cast_ofNat]
    exact mul_nonneg (by norm_num) hl.le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hL0 : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith only [hk1])
  obtain ⟨n₁, hn₁, h1⟩ := exists_add_log_le (a * (k * Real.log (2 * k)) + 1) (mul_nonneg ha0 hL0) (half_pos hη)
  refine ⟨(μ - l) * μ ^ k, mul_pos (sub_pos.2 hlμ) (pow_pos hμ0 k), max n₁ ⌈A / ε / c⌉₊, fun n T hn hT => ?_⟩
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := hn₁.trans hnn₁
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn2 : A / ε / c ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  obtain ⟨hR0, hR1⟩ := relCount_nonneg_and_le (by omega : 1 ≤ k) hn1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = relCount k n 1 := ⟨_, rfl⟩
  rw [← hR] at hR0 hR1
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, T₁ = ⌈a * R⌉₊ := ⟨_, rfl⟩
  have h2 : a * R ≤ T₁ := by
    rw [hT₁]
    exact Nat.le_ceil _
  have h3 : (T₁ : ℝ) ≤ η / 2 * n := by
    have h4 : (T₁ : ℝ) < a * R + 1 := by
      rw [hT₁]
      exact Nat.ceil_lt_add_one (mul_nonneg ha0 hR0)
    have h5 := mul_le_mul_of_nonneg_left hR1 ha0
    have h6 := h1 n hnn₁
    linarith only [h4, h5, h6]
  have hrn : 0 < sharpRate k * n := mul_pos hr hn0
  have hηn : 0 < η * n := mul_pos hη hn0
  have hTT : T₁ ≤ T := by
    have h4 : (T₁ : ℝ) ≤ T := by linarith only [h3, hT, hrn, hηn]
    exact Nat.cast_le.1 h4
  have hT₂ : (s + η / 4) * n ≤ ((T - T₁ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hTT, hs]
    linarith only [h3, hT]
  refine ⟨T₁, T - T₁, Nat.sub_add_cancel hTT, ?_, ?_⟩
  · rw [← ha, ← hR]
    exact h2
  obtain ⟨T₂, hT₂'⟩ : ∃ T₂ : ℕ, T₂ = T - T₁ := ⟨_, rfl⟩
  rw [← hT₂'] at hT₂ ⊢
  rw [← hl']
  have h7 : (2 : ℝ) ^ n * μ ^ T₂ ≤ Real.exp (-(c * n)) := by
    rw [hμ, hc]
    exact two_pow_mul_exp_pow_le hs0 hT₂
  have h8 : 0 ≤ (2 : ℝ) ^ n * μ ^ T₂ := mul_nonneg (pow_nonneg zero_le_two n) (pow_nonneg hμ0.le T₂)
  have hcn : 0 < c * n := mul_pos hc0 hn0
  have h9 : (2 : ℝ) ^ n * μ ^ T₂ ≤ 1 := h7.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hcn.le))
  have hterm : ∀ j ∈ Finset.Icc 1 k, √C * √(2 * (j.factorial : ℝ)) * ((2 : ℕ) : ℝ) ^ (n * j) *
      (l ^ j + (μ - l) * μ ^ k) ^ T₂ ≤ √C * √(2 * (j.factorial : ℝ)) * Real.exp (-(c * n)) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hj
    have hδ0 : 0 ≤ l ^ j + (μ - l) * μ ^ k :=
      add_nonneg (pow_nonneg hl0.le j) (mul_nonneg (sub_nonneg.2 hlμ.le) (pow_nonneg hμ0.le k))
    have g1 : (l ^ j + (μ - l) * μ ^ k) ^ T₂ ≤ (μ ^ j) ^ T₂ :=
      pow_le_pow_left₀ hδ0 (pow_add_le_pow hl0.le hlμ.le hμ1 hj1 hjk) T₂
    have g2 : (2 : ℝ) ^ (n * j) * (μ ^ j) ^ T₂ = ((2 : ℝ) ^ n * μ ^ T₂) ^ j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm j T₂]
    have g3 : ((2 : ℝ) ^ n * μ ^ T₂) ^ j ≤ (2 : ℝ) ^ n * μ ^ T₂ := pow_le_of_le_one h8 h9 (by omega)
    have g4 : (2 : ℝ) ^ (n * j) * (l ^ j + (μ - l) * μ ^ k) ^ T₂ ≤ Real.exp (-(c * n)) :=
      (mul_le_mul_of_nonneg_left g1 (pow_nonneg zero_le_two (n * j))).trans (g2.le.trans (g3.trans h7))
    rw [Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left g4 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← hA, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h10 : A ≤ n * c * ε := (div_le_iff₀ hε).1 ((div_le_iff₀ hc0).1 hn2)
  have h11 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * n)) hε.le
  linarith only [h10, h11, hε]

/-- **The arithmetic of the necessary depth.** -/
theorem exists_lower_bound_ge {k : ℕ} (hk : 2 ≤ k) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ 2 * K ≤ k ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (sharpRate k - η) * n ≤
      (2 * K * n * Real.log 2 - Real.log ((1 + ε) * (n * (2 * K + 1) * 16 ^ K * (K.factorial : ℝ)))) /
        Real.log (((K : ℝ) + 1) * (K + 2) * (2 * K + 3) / 12) := by
  have h2K : 2 * critIdx k ≤ k := by
    unfold critIdx
    split_ifs <;> omega
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = critIdx k := ⟨_, rfl⟩
  have hrate := sharpRate_eq k
  have hK1 := one_le_critIdx k
  rw [← hK] at h2K hrate hK1
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (invMax K) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    exact log_invMax_pos hK1
  rw [← hL] at hrate
  have hrate' : sharpRate k * L = 2 * K * Real.log 2 := (eq_div_iff hL0.ne').1 hrate
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (1 + ε) * ((2 * K + 1) * 16 ^ K * (K.factorial : ℝ)) := ⟨_, rfl⟩
  have hf0 : (0 : ℝ) < K.factorial := Nat.cast_pos.2 K.factorial_pos
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  obtain ⟨n₀, hn₀, h1⟩ := exists_add_log_le (Real.log M) zero_le_one (mul_pos hη hL0)
  refine ⟨K, hK1, h2K, n₀, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (hn₀.trans hn)
  have h2 : (1 + ε) * (n * (2 * K + 1) * 16 ^ K * (K.factorial : ℝ)) = M * n := by
    rw [hM]
    ring
  have h3 : Real.log (((K : ℝ) + 1) * (K + 2) * (2 * K + 3) / 12) = L := hL.symm
  have h4 := h1 n hn
  have h5 : sharpRate k * L * n = 2 * K * Real.log 2 * n := by rw [hrate']
  rw [h2, h3, Real.log_mul hM0.ne' hn0.ne', le_div_iff₀ hL0]
  linarith only [h4, h5]

theorem rateBase_pos (k : ℕ) : 0 < rateBase k := Real.rpow_pos_of_pos two_pos _

theorem rateBase_le_one (k : ℕ) : rateBase k ≤ 1 := by
  have h : 0 < sharpRate k := one_pos.trans (one_lt_sharpRate k)
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (one_div_pos.2 h).le)

/-- **The sufficient depth.** -/
theorem exists_isStrongRelativeDesign {k : ℕ} (hk : 2 ≤ k) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n → Even n → (sharpRate k + η) * n ≤ T →
      IsStrongRelativeDesign (scheduleLaw 2 (matchingSchedule n T)) k ε := by
  obtain ⟨C, d₀, hC, h4⟩ := exists_fourthMoment_le k
  obtain ⟨δ, hδ, n₁, h1⟩ := exists_split hk hη hε hC
  obtain ⟨n₂, h2⟩ := exists_matchMean_norm_le (q := 2) le_rfl k (rateBase_pos k) (rateBase_le_one k) hδ
    gateGain_siteMax (fun i hi hik => two_mul_siteMax_le hk hi hik)
  refine ⟨max (max n₁ n₂) (max d₀ 2), fun n T hn heven hT => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : d₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨T₁, T₂, rfl, hT₁, hsum⟩ := h1 n T hn1 hT
  have hburn : IsRelativeDesign (scheduleLaw 2 (matchingSchedule n T₁)) k 1 :=
    relMatching 2 k n T₁ 1 le_rfl (by omega) hn4 one_pos le_rfl hT₁
  have hb : ∀ j, 0 ≤ rateBase k ^ j + δ := fun j => add_nonneg (pow_nonneg (rateBase_pos k).le j) hδ.le
  refine isStrongRelativeDesign_of_burnIn_of_traceless (ν₁ := scheduleLaw 2 (matchingSchedule n T₁))
    (ν₂ := scheduleLaw 2 (matchingSchedule n T₂)) (C := C) (c := fun j => (rateBase k ^ j + δ) ^ T₂) one_le_two
    (integral_matchingSchedule_add T₁ T₂) hburn
    (fun p p' hp => h4 n 2 p p' one_le_two (hn3.trans Nat.lt_two_pow_self.le) hp)
    (fun j _ _ => pow_nonneg (hb j) T₂) (fun j hj1 hjk X hX => ?_) hsum
  rw [groupTwirl_matchingSchedule]
  exact hsN_pow_matchMean_le (h2 n hn2 heven j hj1 hjk) T₂ hX

/-- **The sharp depth** (`StrongRelMatchingSharp`). -/
theorem strongRelMatchingSharp : StrongRelMatchingSharp := by
  intro k η ε hk hη hε
  obtain ⟨n₁, h1⟩ := exists_isStrongRelativeDesign hk hη hε
  obtain ⟨K, hK1, hKk, n₂, h2⟩ := exists_lower_bound_ge hk hη hε
  refine ⟨max (max n₁ n₂) 1, fun n T hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 1 ≤ n := (le_max_right _ _).trans hn
  exact ⟨fun heven hT => h1 n T hn1 heven hT,
    fun hD => (h2 n hn2).trans (strongRelMatchingSharpLower n k K T ε hn3 hK1 hKk hε.le hD)⟩

end StrongKDesign.MatchingStrongRelative

end
