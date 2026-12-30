import Misc.Designs.Sharpenings.MatchingStrongRelative.FewExcitations
import Misc.Designs.Sharpenings.MatchingStrongRelative.ManyExcitations
import Misc.Designs.Sharpenings.MatchingStrongRelative.NearPermutations

/-!
# The norm of one random matching on traceless operators, for fixed order and large `n`

**`exists_matchMean_norm_le`**: if `2 m i ≤ θ ^ i` for the gate factors `m i`, then the average over one random perfect
matching contracts the traceless operators on `j ≤ k` copies by the factor `θ ^ j + δ`, for all large even `n`.

The three inputs are used with `J = ⌈A log n⌉` excited sites, `A` depending on `k`, `θ` and `δ`. Then `J² / n → 0`,
`overlapBound n q (2 J) → 0`, and the factor of `hsN_matchMean_le_of_orthogonal` is at most any given number.
-/

open Filter Topology

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open PermSpaces (layT matchMean)
open Rqc (hsRe)
open Rqc.Weingarten (IsTraceless)

/-- The number of excited sites. -/
def excCount (A : ℝ) (n : ℕ) : ℕ := ⌈A * Real.log n⌉₊

theorem excCount_le (A : ℝ) {n : ℕ} (_hn : 1 ≤ n) : (excCount A n : ℝ) ≤ |A| * Real.log n + 1 := by
  have h0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have h1 : excCount A n ≤ ⌈|A| * Real.log n⌉₊ := Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self A) h0)
  have h2 : (excCount A n : ℝ) ≤ (⌈|A| * Real.log n⌉₊ : ℝ) := by exact_mod_cast h1
  exact h2.trans (Nat.ceil_lt_add_one (mul_nonneg (abs_nonneg A) h0)).le

/-- A logarithm is smaller than every linear function, for large arguments. -/
theorem exists_mul_log_add_le (A C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → A * Real.log y + C ≤ c * y := by
  have h1 := (Real.isLittleO_log_id_atTop.const_mul_left A).bound (half_pos hc)
  have hlim : ∀ᶠ x : ℝ in atTop, A * Real.log x + C ≤ c * x := by
    filter_upwards [h1, eventually_ge_atTop 0, eventually_ge_atTop (C / (c / 2))] with x hx hx0 hxC
    rw [id, Real.norm_of_nonneg hx0] at hx
    rw [div_le_iff₀ (half_pos hc)] at hxC
    have h2 := (Real.le_norm_self _).trans hx
    linarith only [h2, hxC]
  exact eventually_atTop.1 hlim

/-- The number of excited sites is smaller than any multiple of `√(n - 1)`. -/
theorem exists_excCount_le_mul_sqrt (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n ∧ (excCount A n : ℝ) ≤ ε * √((n : ℝ) - 1) := by
  obtain ⟨y₀, hy₀⟩ := exists_mul_log_add_le (2 * |A|) (|A| * Real.log 2 + 1) hε
  obtain ⟨N, hN⟩ := exists_nat_ge (y₀ ^ 2 + 3)
  refine ⟨N, fun n hn => ?_⟩
  have hnr : y₀ ^ 2 + 3 ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
  have hn3r : (3 : ℝ) ≤ n := by linarith only [hnr, sq_nonneg y₀]
  have hn3 : 3 ≤ n := by exact_mod_cast hn3r
  refine ⟨hn3, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √((n : ℝ) - 1) := ⟨_, rfl⟩
  have hy1 : 0 < y := by
    rw [hy]
    exact Real.sqrt_pos.2 (by linarith only [hn3r])
  have hy2 : y ^ 2 = (n : ℝ) - 1 := by
    rw [hy]
    exact Real.sq_sqrt (by linarith only [hn3r])
  have hy3 : y₀ ≤ y := by
    rw [hy]
    exact (le_abs_self y₀).trans (Real.abs_le_sqrt (by linarith only [hnr]))
  have h1 : Real.log (n : ℝ) ≤ Real.log 2 + 2 * Real.log y := by
    have h2 : Real.log (2 * y ^ 2) = Real.log 2 + 2 * Real.log y := by
      rw [Real.log_mul two_ne_zero (pow_pos hy1 2).ne', Real.log_pow, Nat.cast_ofNat]
    rw [← h2]
    exact Real.log_le_log (by linarith only [hn3r]) (by linarith only [hy2, hn3r])
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
  have h4 := excCount_le A (by omega : 1 ≤ n)
  rw [← hy]
  linarith only [h3, h4, hy₀ y hy3]

theorem tendsto_excCount_div_sqrt (A : ℝ) :
    Tendsto (fun n : ℕ => (excCount A n : ℝ) / √((n : ℝ) - 1)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_excCount_le_mul_sqrt A (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn3, h⟩ := hN n hn
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hs : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.2 (by linarith only [hn3r])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hs.le)]
  exact ((div_le_iff₀ hs).2 h).trans_lt (half_lt_self hε)

theorem log_two_mul_add_one_le {n : ℕ} (hn : 3 ≤ n) : Real.log (2 * (n : ℝ) + 1) ≤ 2 * Real.log n := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) := by rw [Real.log_pow, Nat.cast_ofNat]
  rw [h]
  exact Real.log_le_log (by linarith only [hnr]) (by nlinarith only [hnr])

theorem overlapBound_eq_exp {n q : ℕ} (hq : 1 ≤ q) (L : ℕ) : overlapBound n q L =
    Real.exp ((L : ℝ) * Real.log ((n : ℝ) + 1) + 2 * L * Real.log q - n * Real.log q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e1 : Real.exp ((L : ℝ) * Real.log ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ L := by
    rw [Real.exp_nat_mul, Real.exp_log hn0]
  have e2 : Real.exp (2 * L * Real.log q) = (q : ℝ) ^ (2 * L) := by
    have h : 2 * (L : ℝ) * Real.log q = ((2 * L : ℕ) : ℝ) * Real.log q := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h, Real.exp_nat_mul, Real.exp_log hq0]
  have e3 : Real.exp ((n : ℝ) * Real.log q) = (q : ℝ) ^ n := by
    rw [Real.exp_nat_mul, Real.exp_log hq0]
  rw [Real.exp_sub, Real.exp_add, e1, e2, e3, overlapBound]

theorem tendsto_overlapBound (A : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => overlapBound n q (2 * excCount A n)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N₁, hN₁⟩ := exists_excCount_le_mul_sqrt A (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨N₂, hN₂⟩ := exists_excCount_le_mul_sqrt 1 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / ε)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨h3, hu⟩ := hN₁ n hn1
  obtain ⟨-, hv⟩ := hN₂ n hn2
  have h3r : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hn4 : 4 / ε < (n : ℝ) := hN₃.trans_le (Nat.cast_le.2 hn3)
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = excCount A n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √((n : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (q : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Real.log ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hu', ← hy] at hu
  rw [← hy] at hv
  have hy2 : y ^ 2 = (n : ℝ) - 1 := by
    rw [hy]
    exact Real.sq_sqrt (by linarith only [h3r])
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Real.le_sqrt_of_sq_le (by linarith only [h3r])
  have hl1 : 1 / 2 ≤ l := by
    have h1 : Real.log 2 ≤ l := by
      rw [hl]
      exact Real.log_le_log two_pos (by exact_mod_cast hq)
    linarith only [h1, Real.log_two_gt_d9]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Real.log_nonneg (by linarith only [h3r])
  have hMy : M ≤ y := by
    have h1 : M ≤ 2 * Real.log (n : ℝ) := by
      rw [hM]
      exact (Real.log_le_log (by linarith only [h3r]) (by linarith only [h3r])).trans (log_two_mul_add_one_le h3)
    have h2 : 1 * Real.log (n : ℝ) ≤ excCount 1 n := Nat.le_ceil _
    linarith only [h1, h2, hv]
  -- the exponent
  have hexp : ((2 * excCount A n : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + 2 * ((2 * excCount A n : ℕ) : ℝ) * Real.log q -
      n * Real.log q ≤ -((n : ℝ) / 4) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← hu', ← hM, ← hl]
    have p1 : u * M ≤ (y ^ 2) / 16 := by
      calc u * M ≤ (1 / 16 * y) * y := mul_le_mul hu hMy hM0 (by linarith only [hy1])
        _ = (y ^ 2) / 16 := by ring
    have p2 : u * l ≤ ((n : ℝ) - 1) * l / 16 := by
      have h1 : u ≤ ((n : ℝ) - 1) / 16 := by
        rw [← hy2]
        nlinarith only [hu, hy1]
      calc u * l ≤ ((n : ℝ) - 1) / 16 * l := mul_le_mul_of_nonneg_right h1 (by linarith only [hl1])
        _ = ((n : ℝ) - 1) * l / 16 := by ring
    have p3 : 0 ≤ (3 * (n : ℝ) + 1) * (l - 1 / 2) :=
      mul_nonneg (by linarith only [h3r]) (by linarith only [hl1])
    rw [hy2] at p1
    have e1 : 2 * u * M + 2 * (2 * u) * l - n * l = 2 * (u * M) + 4 * (u * l) - n * l := by ring
    have e2 : ((n : ℝ) - 1) * l / 16 = (n * l) / 16 - l / 16 := by ring
    have e3 : (3 * (n : ℝ) + 1) * (l - 1 / 2) = 3 * (n * l) + l - 3 * n / 2 - 1 / 2 := by ring
    rw [e1]
    rw [e2] at p2
    rw [e3] at p3
    linarith only [p1, p2, p3]
  have hn0 : (0 : ℝ) < n := by linarith only [h3r]
  have hbound : overlapBound n q (2 * excCount A n) ≤ 4 / n := by
    rw [overlapBound_eq_exp (by omega : 1 ≤ q)]
    refine (Real.exp_le_exp.2 hexp).trans ?_
    have h1 : (n : ℝ) / 4 ≤ Real.exp ((n : ℝ) / 4) := by linarith only [Real.add_one_le_exp ((n : ℝ) / 4)]
    calc Real.exp (-((n : ℝ) / 4)) = (Real.exp ((n : ℝ) / 4))⁻¹ := Real.exp_neg _
      _ ≤ ((n : ℝ) / 4)⁻¹ := inv_anti₀ (by linarith only [hn0]) h1
      _ = 4 / n := inv_div _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (overlapBound_nonneg n q _)]
  refine hbound.trans_lt ?_
  rw [div_lt_iff₀ hε] at hn4
  rw [div_lt_iff₀ hn0]
  linarith only [hn4]

theorem exists_excCount_large {δ : ℝ} (hδ : 0 < δ) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, 800 ≤ excCount A n ∧
    Real.exp (-(((excCount A n : ℝ) / 400 - 2) / (4000 * Real.log (2 * n + 1) + 1))) ≤ δ ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = |Real.log (δ ^ 2)| := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact abs_nonneg _
  have hTlog : -T ≤ Real.log (δ ^ 2) := by
    rw [hT]
    exact neg_abs_le _
  have hTδ : Real.exp (-T) ≤ δ ^ 2 := (Real.exp_le_exp.2 hTlog).trans_eq (Real.exp_log (pow_pos hδ 2))
  refine ⟨400 * (8001 * T + 2), by linarith only [hT0], eventually_atTop.2 ⟨3, fun n hn => ?_⟩⟩
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (n : ℝ) := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith only [hnr])]
    linarith only [Real.exp_one_lt_d9, hnr]
  have hJ : 400 * (8001 * T + 2) * l ≤ (excCount (400 * (8001 * T + 2)) n : ℝ) := by
    rw [hl]
    exact Nat.le_ceil _
  obtain ⟨J, hJ'⟩ : ∃ J, J = excCount (400 * (8001 * T + 2)) n := ⟨_, rfl⟩
  rw [← hJ'] at hJ ⊢
  have hTl : 0 ≤ T * (l - 1) := mul_nonneg hT0 (by linarith only [hl1])
  have e1 : T * (l - 1) = T * l - T := by ring
  have e2 : 400 * (8001 * T + 2) * l = 3200400 * (T * l) + 800 * l := by ring
  rw [e1] at hTl
  rw [e2] at hJ
  constructor
  · have h1 : (800 : ℝ) ≤ J := by linarith only [hJ, hTl, hT0, hl1]
    exact_mod_cast h1
  · refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans hTδ
    have h0 : 0 ≤ Real.log (2 * (n : ℝ) + 1) := Real.log_nonneg (by linarith only [hnr])
    have h1 := log_two_mul_add_one_le hn
    rw [← hl] at h1
    rw [le_div_iff₀ (by linarith only [h0])]
    have h2 : T * (4000 * Real.log (2 * (n : ℝ) + 1) + 1) ≤ T * (8000 * l + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) hT0
    have e3 : T * (8000 * l + 1) = 8000 * (T * l) + T := by ring
    rw [e3] at h2
    linarith only [h2, hJ, hTl, hl1]

/-- The subspace of the traceless operators. -/
def tracelessSub (n q j : ℕ) : Submodule ℂ (Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) where
  carrier := {X | IsTraceless X}
  zero_mem' _ _ _ _ := Finset.sum_eq_zero fun _ _ => rfl
  add_mem' {X Y} hX hY r s I J := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    rw [hX r s I J, hY r s I J, add_zero]
  smul_mem' c X hX r s I J := by
    simp only [Matrix.smul_apply, ← Finset.smul_sum]
    rw [hX r s I J, smul_zero]

/-- The combination of the numbers in `exists_matchMean_norm_le`. -/
theorem sq_combine_le {r b y g η d : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηd : 48 * η ≤ d)
    (hb0 : 0 ≤ b) (hb : b ≤ r + η) (hy0 : 0 ≤ y) (hg0 : 0 ≤ g) (hyg : y + g ≤ η) :
    ((b + y + g) * (1 + y) + η) ^ 2 ≤ r ^ 2 + d := by
  have h1 : (b + y + g) * (1 + y) ≤ (r + 2 * η) * (1 + η) :=
    mul_le_mul (by linarith only [hb, hyg]) (by linarith only [hg0, hyg]) (by linarith only [hy0])
      (by linarith only [hr0, hη0])
  have h2 : r * η ≤ η := mul_le_of_le_one_left hη0 hr1
  have h3 : η * η ≤ η := mul_le_of_le_one_left hη0 hη1
  have h4 : (b + y + g) * (1 + y) + η ≤ r + 6 * η := by
    have e : (r + 2 * η) * (1 + η) = r + 2 * η + r * η + 2 * (η * η) := by ring
    rw [e] at h1
    linarith only [h1, h2, h3]
  have h5 : 0 ≤ (b + y + g) * (1 + y) + η :=
    add_nonneg (mul_nonneg (by linarith only [hb0, hy0, hg0]) (by linarith only [hy0])) hη0
  calc ((b + y + g) * (1 + y) + η) ^ 2 ≤ (r + 6 * η) ^ 2 := pow_le_pow_left₀ h5 h4 2
    _ = r ^ 2 + 12 * (r * η) + 36 * (η * η) := by ring
    _ ≤ r ^ 2 + d := by linarith only [h2, h3, hηd]

/-- **The norm of one random perfect matching on traceless operators.** -/
theorem exists_matchMean_norm_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) (k : ℕ) {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ : 0 < δ) {m : ℕ → ℝ} (hm : ∀ n j, GateGain n q j m) (hmθ : ∀ i, 1 ≤ i → i ≤ k → 2 * m i ≤ θ ^ i) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Even n → ∀ j, 1 ≤ j → j ≤ k →
      ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTraceless X →
        hsN (matchMean q j n X) ≤ (θ ^ j + δ) ^ 2 * hsN X := by
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (δ / 48) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min one_pos (by linarith only [hδ])
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact min_le_left _ _
  have hηδ : 48 * η ≤ δ := by
    have h := min_le_right 1 (δ / 48)
    rw [← hη] at h
    linarith only [h]
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  obtain ⟨A, -, hA⟩ := exists_excCount_large (pow_pos hη0 2)
  have hsmall := (tendsto_excCount_div_sqrt A).eventually_lt_const hη0
  have hover := (tendsto_overlapBound A hq).eventually_lt_const (div_pos (pow_pos (half_pos hη0) 2) hk0)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hA.and (hsmall.and (hover.and (eventually_ge_atTop 2))))
  refine ⟨n₀, fun n hn heven j hj hjk X hX => ?_⟩
  obtain ⟨⟨hJ, hfar⟩, hJs', hov', hn2⟩ := hn₀ n hn
  have hJs : (excCount A n : ℝ) / √((n : ℝ) - 1) < η := hJs'
  have hov : overlapBound n q (2 * excCount A n) < (η / 2) ^ 2 / k.factorial := hov'
  obtain ⟨J, hJ'⟩ : ∃ J, J = excCount A n := ⟨_, rfl⟩
  rw [← hJ'] at hJ hfar hJs hov
  have hr0 : 0 ≤ √(θ ^ j) := Real.sqrt_nonneg _
  have hr1 : √(θ ^ j) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (pow_le_one₀ hθ0.le hθ1)
  have hr2 : √(θ ^ j) ^ 2 = θ ^ j := Real.sq_sqrt (pow_nonneg hθ0.le j)
  have hb0 : 0 ≤ √(θ ^ j) + J / √((n : ℝ) - 1) :=
    add_nonneg hr0 (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  -- the overlaps
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = j.factorial * overlapBound n q (2 * J) := ⟨_, rfl⟩
  have ho0 := overlapBound_nonneg n q (2 * J)
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (Nat.cast_nonneg _) ho0
  have hy2 : y ≤ (η / 2) ^ 2 := by
    have h1 : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hjk
    have h2 := (lt_div_iff₀ hk0).1 hov
    rw [hy]
    refine (mul_le_mul_of_nonneg_right h1 ho0).trans ?_
    linarith only [h2]
  have hyη : y ≤ η / 4 := by
    have h1 : η * η ≤ η := mul_le_of_le_one_left hη0.le hη1
    have h2 : (η / 2) ^ 2 = η * η / 4 := by ring
    rw [h2] at hy2
    linarith only [h1, hy2]
  have hsy : √y ≤ η / 2 := by
    rw [← Real.sqrt_sq (half_pos hη0).le]
    exact Real.sqrt_le_sqrt hy2
  -- the form of one layer
  have hform : ∀ Y ∈ tracelessSub n q j, hsRe Y (matchMean q j n Y) ≤ (θ ^ j + δ) * hsN Y := by
    intro Y hY
    have h1 := hsRe_matchMean_le_of_traceless hq hb0 (pow_pos hη0 2).le hy (by linarith only [hyη, hη1])
      (fun Z hZ hcov => hsRe_matchMean_le_of_covers (hm n j) hθ0 hθ1 (fun i h1 h2 => hmθ i h1 (h2.trans hjk)) heven hn2
        hZ hcov)
      (fun Z hZ => (hsN_matchMean_le_of_orthogonal hq heven hn2 hJ hZ).trans
        (mul_le_mul_of_nonneg_right hfar (hsN_nonneg Z))) (X := Y) hY
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg Y))
    rw [Real.sqrt_sq hη0.le]
    exact (sq_combine_le hr0 hr1 hη0.le hη1 hηδ hb0 (by linarith only [hJs]) hy0 (Real.sqrt_nonneg _)
      (by linarith only [hyη, hsy, hη0])).trans_eq (by rw [hr2])
  exact hsN_matchMean_le_of_form (S := tracelessSub n q j) (fun Y hY => PermSpaces.isTraceless_matchMean hY) hform (X := X) hX

end StrongKDesign.MatchingStrongRelative

end
