import Misc.Designs.Sharpenings.MatchingsHoles.Tail

/-!
# The last phase: differences between nested supports disappear at the rate `u`

Two nested supports `V ⊆ W` with close to the equilibrium number of empty sites, `n/q²`, come closer: the mean number of
sites in which they differ is multiplied by about `u = 2/(q² + 1)` per layer. After `log n/(2 log (1/u)) + O(1)` layers
`√n` differences are gone. This gives the constant `25 q² n` with respect to the potential `ψ` for nested pairs whose
larger set is nearly full, and this class of pairs is kept by a layer, up to an exponentially small loss.

## Main results

* `iterate_sub_le_of_good`: the decay of the number of differences.
* `GoodLip.layerOp`: one layer contracts by `lateRate n q = (1 + 33/n)/(2 - u)`.
* `goodLip_start`: the constant after the last `s + 2` layers.
* `abs_iterate_card_sub_univ_le`: any starting set against the full one.
-/

open Finset

noncomputable section

namespace StrongDesign

open Graphical StrongKDesign LayerGates PairCount

variable {n q : ℕ}

/-! ## Numbers -/

theorem pow_six_le_exp {t : ℝ} (ht : 40 ≤ t) : t ^ 6 ≤ Real.exp (9 / 4 * t) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 3 / 8 * t) (by linarith only [ht])
  have h2 : t ≤ Real.exp (3 / 8 * t) := by nlinarith only [h1, ht]
  calc t ^ 6 ≤ Real.exp (3 / 8 * t) ^ 6 := pow_le_pow_left₀ (by linarith only [ht]) h2 6
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem pow_twelve_le_exp {t : ℝ} (ht : 40 ≤ t) : 12 * t ^ 12 ≤ Real.exp (9 / 16 * t ^ 2) := by
  have h1 := pow_six_le_exp ht
  have h0 : (0 : ℝ) ≤ t := by linarith only [ht]
  have h2 : 12 ≤ Real.exp (12 : ℝ) := by linarith only [Real.add_one_le_exp (12 : ℝ)]
  calc 12 * t ^ 12 = 12 * (t ^ 6 * t ^ 6) := by ring
    _ ≤ Real.exp 12 * (Real.exp (9 / 4 * t) * Real.exp (9 / 4 * t)) := by gcongr
    _ = Real.exp (12 + (9 / 4 * t + 9 / 4 * t)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith only [ht])

theorem exp_growth {y : ℝ} :
    (1 + y / 2) * Real.exp (5 / 2 * (4 / 5 * y)) ≤ Real.exp (5 / 2 * y) := by
  have h1 := Real.add_one_le_exp (y / 2)
  calc _ ≤ Real.exp (y / 2) * Real.exp (5 / 2 * (4 / 5 * y)) :=
        mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exp_five_half_le : Real.exp (5 / 2) ≤ 49 / 4 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [h2]
  calc Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg _) h1.le 5
    _ ≤ _ := by norm_num

/-- The number `s` of layers after which `N` differences are left with `u^s N ≈ 1`. -/
theorem exists_scale {u N : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 2 / 5) (hN : 1 < N) :
    ∃ s : ℕ, 1 ≤ u ^ s * N ∧ u ^ (s + 1) * N ≤ 1 := by
  have h0 : 0 < N := by linarith only [hN]
  obtain ⟨s, h1, h2⟩ := exists_nat_pow_near_of_lt_one (one_div_pos.2 h0) ((div_le_one h0).2 hN.le) hu0
    (by linarith only [hu1])
  exact ⟨s, (div_le_iff₀ h0).1 h2, ((lt_div_iff₀ h0).1 h1).le⟩

theorem scale_delta {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 2 / 5) (ht : 0 < t) {s : ℕ} (hs : 1 ≤ u ^ s * t ^ 2) :
    1 ≤ ((4 / 5 : ℝ) ^ s) ^ 2 * t := by
  have h1 : u ^ s ≤ ((4 / 5 : ℝ) ^ 4) ^ s := pow_le_pow_left₀ hu0.le (hu1.trans (by norm_num)) s
  have h2 : 1 ≤ (((4 / 5 : ℝ) ^ s) ^ 2 * t) ^ 2 := by
    refine hs.trans ((mul_le_mul_of_nonneg_right h1 (sq_nonneg t)).trans_eq ?_)
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
    congr 2
    ring
  exact (one_le_sq_iff₀ (by positivity)).1 h2

theorem scale_count {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 2 / 5) {s : ℕ} (hs : 1 ≤ u ^ s * t ^ 2) :
    ((s + 1 : ℕ) : ℝ) ≤ t ^ 2 := by
  have h1 : u ^ s ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ hu0.le (by linarith only [hu1]) s
  have h2 : ((s + 1 : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self (n := s)
  have h3 : 1 ≤ (1 / 2 : ℝ) ^ s * t ^ 2 := hs.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg t))
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ s by positivity)
  rw [← mul_assoc, ← mul_pow] at h4
  norm_num at h4
  push_cast at h2
  push_cast
  linarith only [h2, h4]

/-- The factor of one layer for nested pairs whose larger set is nearly full, `(1 + 33/n)/(2 - u)`. -/
def lateRate (n q : ℕ) : ℝ := (1 + 33 / n) / (2 - oneSiteProb q)

theorem lateRate_pos (hq : 2 ≤ q) : 0 < lateRate n q :=
  div_pos (by positivity) (by linarith only [oneSiteProb_le hq])

/-- `√n ≥ 400 q²`. -/
theorem sq_le_sqrt_sites (hnq : (20 * q) ^ 4 ≤ n) : (20 * (q : ℝ)) ^ 2 ≤ √n := by
  have h : (20 * (q : ℝ)) ^ 4 ≤ n := by exact_mod_cast hnq
  exact Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h)

/-- A numerical bound for the rate. -/
theorem lateRate_le (hq : 2 ≤ q) (hnq : (20 * q) ^ 4 ≤ n) : lateRate n q ≤ 627 / 1000 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (20 * (2 : ℝ)) ^ 4 ≤ n := by
    refine (pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left hq' (by norm_num)) 4).trans ?_
    exact_mod_cast hnq
  have h2 : 33 / (n : ℝ) ≤ 33 / (20 * (2 : ℝ)) ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have h3 := oneSiteProb_le hq
  unfold lateRate
  rw [div_le_iff₀ (by linarith only [h3])]
  norm_num at h2
  linarith only [h2, h3]

/-- The last phase has at least three layers. -/
theorem one_le_scale (hq : 2 ≤ q) (hnq : (20 * q) ^ 4 ≤ n) {s : ℕ} (hs' : oneSiteProb q ^ (s + 1) * √n ≤ 1) :
    1 ≤ s := by
  by_contra h0
  obtain rfl : s = 0 := by omega
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := mul_le_mul_of_nonneg_left (sq_le_sqrt_sites hnq) (oneSiteProb_pos q).le
  rw [zero_add, pow_one] at hs'
  have h2 := h1.trans hs'
  unfold oneSiteProb at h2
  rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h2
  nlinarith only [h2, hq']

/-- The loss by the rare event fits between the two rates. -/
theorem layerRate_add_le (hq : 2 ≤ q) (hn : 0 < n) : layerRate n q + 1 / (2 * n) ≤ lateRate n q := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : 0 < 2 - oneSiteProb q := by linarith only [oneSiteProb_le hq]
  have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / n / (2 - oneSiteProb q) := by
    rw [div_div]
    refine one_div_le_one_div_of_le (mul_pos hn0 hm) ?_
    linarith only [mul_le_mul_of_nonneg_left (oneSiteProb_pos q).le hn0.le]
  have h2 : lateRate n q = layerRate n q + 1 / n / (2 - oneSiteProb q) := by
    unfold lateRate layerRate
    ring
  linarith only [h1, h2]

/-! ## The decay of the number of differences -/

/-- **The number of differences decays by the factor `u`.** Induction on `j` with `y` general: after a layer the
excess `y` of empty sites over equilibrium is multiplied by `4/5`, except with probability at most the last
exponential. -/
theorem iterate_sub_le_of_good (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {h : ℕ → ℝ} (hh : ∀ w, 0 ≤ h w ∧ h w ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) : ∀ {y : ℝ}, y ≤ 1 → 4 / 5 * δ ≤ (4 / 5) ^ j * y → 0 ≤ y →
      ∀ {V W : Finset (Fin n)}, V.Nonempty → V ⊆ W → (n : ℝ) - V.card ≤ (1 + y / 2) / (q : ℝ) ^ 2 * n →
      |(layerOp q)^[j + 1] (fun A : Finset (Fin n) => h A.card) V -
        (layerOp q)^[j + 1] (fun A : Finset (Fin n) => h A.card) W| ≤
        4 * q / √n * oneSiteProb q ^ j * Real.exp (5 / 2 * y) * ((W.card : ℝ) - V.card) +
          j * Real.exp (-(9 * n * δ ^ 2 / (1600 * (q : ℝ) ^ 2))) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hu0 := oneSiteProb_pos q
  have hm : 0 < 2 - oneSiteProb q := by linarith only [oneSiteProb_le hq]
  set ζ := Real.exp (-(9 * n * δ ^ 2 / (1600 * (q : ℝ) ^ 2))) with hζ
  have hζ0 : 0 ≤ ζ := Real.exp_nonneg _
  induction j with
  | zero =>
    intro y hy1 _ hy0 V W hV hVW hVn
    have hvw : (0 : ℝ) ≤ (W.card : ℝ) - V.card := sub_nonneg.2 (by exact_mod_cast card_le_card hVW)
    refine (abs_layerOp_card_sub_le hq hn (fun w => abs_le.2 ⟨by linarith only [(hh w).1], (hh w).2⟩) hV hVW).trans ?_
    have h3 : (1 + y / 2) / (q : ℝ) ^ 2 * n ≤ 3 / 8 * n := by
      refine mul_le_mul_of_nonneg_right ?_ hn0.le
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hq', hy1]
    have h4 : 3 / 4 * √(n : ℝ) ≤ √(V.card : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hn0.le]
      linarith only [h3, hVn, hn0]
    have h5 : 3 * (q : ℝ) / √(V.card : ℝ) ≤ 4 * q / √n := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h4) hsn]
      nlinarith only [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ q by positivity)]
    have h6 : 4 * (q : ℝ) / √n ≤ 4 * q / √n * Real.exp (5 / 2 * y) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) hvw
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
    linarith only [h7]
  | succ j ih =>
    intro y hy1 hδy hy0 V W hV hVW hVn
    have hvw : (0 : ℝ) ≤ (W.card : ℝ) - V.card := sub_nonneg.2 (by exact_mod_cast card_le_card hVW)
    have hy' : 4 / 5 * δ ≤ (4 / 5) ^ j * (4 / 5 * y) := hδy.trans_eq (by ring)
    have hδ1 : δ ≤ y := by
      have h3 : (4 / 5 : ℝ) ^ j * (4 / 5 * y) ≤ 1 * (4 / 5 * y) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      linarith only [hy', h3]
    have hunit := iterate_mem_unit (n := n) hq1 (F := fun A : Finset (Fin n) => h A.card) (fun A => hh _) (j + 1)
    set F := (layerOp q)^[j + 1] fun A : Finset (Fin n) => h A.card with hF
    set M := 4 * q / √n * oneSiteProb q ^ j * Real.exp (5 / 2 * (4 / 5 * y)) with hM
    have hM0 : 0 ≤ M := by positivity
    rw [Function.iterate_succ_apply']
    have hpt : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => |F (φ V) - F (φ W)|) ≤
        suppEx q (matchLayer σ) fun φ => M * (((φ W).card : ℝ) - (φ V).card) + (j * ζ +
          if (1 + 2 * y / 5) / (q : ℝ) ^ 2 * n < (n : ℝ) - (φ V).card then (1 : ℝ) else 0) := by
      intro σ
      refine suppEx_mono_nested hq1 _ fun φ hmono hne => ?_
      have h3 : (0 : ℝ) ≤ ((φ W).card : ℝ) - (φ V).card :=
        sub_nonneg.2 (by exact_mod_cast card_le_card (hmono hVW))
      split_ifs with hbad
      · have h4 : |F (φ V) - F (φ W)| ≤ 1 := abs_le.2
          ⟨by linarith only [(hunit (φ V)).1, (hunit (φ W)).2], by linarith only [(hunit (φ V)).2, (hunit (φ W)).1]⟩
        have h5 : 0 ≤ (j : ℝ) * ζ := by positivity
        linarith only [h4, h5, mul_nonneg hM0 h3]
      · rw [add_zero]
        refine ih (by linarith only [hy1, hy0]) hy' (by positivity) (hne V hV) (hmono hVW) ((not_lt.1 hbad).trans_eq ?_)
        ring
    refine (abs_layerOp_sub_le hq1 F V W).trans ((permAvg_mono hpt).trans ?_)
    simp only [suppEx_add, permAvg_add, suppEx_const_mul, permAvg_const_mul, suppEx_const, permAvg_const]
    have h6 := mul_le_mul_of_nonneg_left (permAvg_suppEx_card_sub_le hq hn h2 hVW) hM0
    have h7 := permAvg_suppEx_tail_good hq hn h2 hy0 hy1 hVn
    have h8 : Real.exp (-(9 * n * y ^ 2 / (1600 * (q : ℝ) ^ 2))) ≤ ζ := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      gcongr
    have h9 : (2 - oneSiteProb q) * (((n : ℝ) - V.card) / n) ≤ oneSiteProb q * (1 + y / 2) := by
      have h10 : ((n : ℝ) - V.card) / n ≤ (1 + y / 2) / (q : ℝ) ^ 2 := (div_le_iff₀ hn0).2 hVn
      refine (mul_le_mul_of_nonneg_left h10 hm.le).trans_eq ?_
      unfold oneSiteProb
      field_simp
      ring
    have h11 : M * (oneSiteProb q * (1 + y / 2)) ≤
        4 * q / √n * oneSiteProb q ^ (j + 1) * Real.exp (5 / 2 * y) := by
      have h12 := mul_le_mul_of_nonneg_left (exp_growth (y := y))
        (show 0 ≤ 4 * q / √n * oneSiteProb q ^ (j + 1) by positivity)
      refine le_trans (le_of_eq ?_) h12
      rw [hM]
      ring
    have h13 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h9 hM0).trans h11) hvw
    push_cast
    linarith only [h6, h7, h8, h13]
/-! ## Nested pairs whose larger set is nearly full -/

/-- The fourth root of the number of sites. -/
theorem exists_root (hq : 2 ≤ q) (hnq : (20 * q) ^ 4 ≤ n) :
    ∃ t : ℝ, 40 ≤ t ∧ t ^ 4 = n ∧ t ^ 2 = √n ∧ 400 * (q : ℝ) ^ 2 ≤ t ^ 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := sq_le_sqrt_sites hnq
  have h2 : √√(n : ℝ) ^ 2 = √n := Real.sq_sqrt (Real.sqrt_nonneg _)
  refine ⟨√√(n : ℝ), ?_, ?_, h2, by rw [h2]; linarith only [h1]⟩
  · exact Real.le_sqrt_of_sq_le (by nlinarith only [h1, hq'])
  · rw [show 4 = 2 * 2 from rfl, pow_mul, h2, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- `|F V - F W| ≤ L (ψ |V| - ψ |W|)` for nested pairs whose larger set misses at most `5/(4 q²)` of the sites. -/
def GoodLip (q : ℕ) (L : ℝ) (F : Finset (Fin n) → ℝ) : Prop :=
  ∀ V W : Finset (Fin n), V.Nonempty → V ⊆ W → (n : ℝ) - W.card ≤ 5 / (4 * (q : ℝ) ^ 2) * n →
    |F V - F W| ≤ L * (psi V.card - psi W.card)

/-- Differences of `ψ` between nested sets are at least `(|W| - |V|)/n²`. -/
theorem sub_le_sq_mul_psi_sub {V W : Finset (Fin n)} (hV : V.Nonempty) (h : V ⊆ W) :
    (W.card : ℝ) - V.card ≤ (n : ℝ) ^ 2 * (psi V.card - psi W.card) := by
  have hv : 1 ≤ V.card := card_pos.2 hV
  have hvw := card_le_card h
  have hv' : (1 : ℝ) ≤ V.card := by exact_mod_cast hv
  have hvw' : (V.card : ℝ) ≤ W.card := by exact_mod_cast hvw
  have hwn : (W.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ W).trans_eq (Fintype.card_fin n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_div_le_psi_sub hv hvw) (sq_nonneg _))
  rw [mul_div_assoc', le_div_iff₀ (by nlinarith only [hv', hvw']), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hvw'])
  nlinarith only [hv', hvw', hwn]

/-- One layer for nested pairs whose larger set is nearly full. -/
theorem GoodLip.layerOp (hq : 2 ≤ q) (hn : Even n) (hnq : (20 * q) ^ 4 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    {F : Finset (Fin n) → ℝ} (hF : GoodLip q L F) : GoodLip q (lateRate n q * L) (StrongDesign.layerOp q F) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  obtain ⟨t, ht, ht4, -, htq⟩ := exists_root hq hnq
  have hn0 : (0 : ℝ) < n := by rw [← ht4]; positivity
  have h2 : 2 ≤ n := le_trans (le_trans (by omega) (Nat.le_self_pow (by norm_num) (20 * q))) hnq
  intro V W hV hVW hWn
  rcases hVW.eq_or_ssubset with rfl | hlt
  · simp
  have hW := hV.mono hVW
  have hpt : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => |F (φ V) - F (φ W)|) ≤
      suppEx q (matchLayer σ) fun φ => L * (psi (φ V).card - psi (φ W).card) + 6 * L *
        if (1 + 2 * (1 / 2) / 5) / (q : ℝ) ^ 2 * n < (n : ℝ) - (φ W).card then (1 : ℝ) else 0 := by
    intro σ
    refine suppEx_mono_nested hq1 _ fun φ hmono hne => ?_
    have hv := card_pos.2 (hne V hV)
    have hw := card_pos.2 (hne W hW)
    split_ifs with hbad
    · have hun : (n : ℝ) - (univ : Finset (Fin n)).card ≤ 5 / (4 * (q : ℝ) ^ 2) * n := by
        rw [card_univ, Fintype.card_fin, sub_self]
        positivity
      have h3 := hF _ univ (hne V hV) (subset_univ _) hun
      have h4 := hF _ univ (hne W hW) (subset_univ _) hun
      have h5 := abs_sub_le (F (φ V)) (F univ) (F (φ W))
      rw [abs_sub_comm (F univ)] at h5
      have h6 := mul_nonneg hL (psi_pos (hw.trans_le (card_le_univ _))).le
      rw [show Fintype.card (Fin n) = (univ : Finset (Fin n)).card from rfl] at h6
      have h7 := mul_le_mul_of_nonneg_left ((psi_anti le_rfl hw).trans_eq (show psi 1 = 3 by norm_num [psi])) hL
      linarith only [h3, h4, h5, h6, h7]
    · rw [mul_zero, add_zero]
      refine hF _ _ (hne V hV) (hmono hVW) ((not_lt.1 hbad).trans (mul_le_mul_of_nonneg_right ?_ hn0.le))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hq0]
  refine (abs_layerOp_sub_le hq1 F V W).trans ((permAvg_mono hpt).trans ?_)
  simp only [suppEx_add, permAvg_add, suppEx_const_mul, permAvg_const_mul]
  have h3 := mul_le_mul_of_nonneg_left (permAvg_suppEx_psi_sub_le hq hn h2 hV hVW) hL
  have h4 := permAvg_suppEx_tail_good hq hn h2 (V := W) (y := 1 / 2) (by norm_num) (by norm_num)
    (hWn.trans_eq (by field_simp; norm_num))
  -- the probability is at most `1/(12 n³)`
  have h5 : Real.exp (-(9 * n * (1 / 2) ^ 2 / (1600 * (q : ℝ) ^ 2))) ≤ 1 / (12 * (n : ℝ) ^ 3) := by
    have h6 : 9 / 16 * t ^ 2 ≤ 9 * n * (1 / 2) ^ 2 / (1600 * (q : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), ← ht4]
      linarith only [mul_le_mul_of_nonneg_left htq (sq_nonneg t)]
    have h7 : 12 * (n : ℝ) ^ 3 ≤ Real.exp (9 * n * (1 / 2) ^ 2 / (1600 * (q : ℝ) ^ 2)) := by
      refine le_trans ?_ ((pow_twelve_le_exp ht).trans (Real.exp_le_exp.2 h6))
      rw [← ht4]
      exact le_of_eq (by ring)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h7
  have h8 : 6 * (1 / (12 * (n : ℝ) ^ 3)) ≤ 1 / (2 * n) * (psi V.card - psi W.card) := by
    have h9 := sub_le_sq_mul_psi_sub hV hVW
    have h10 : (V.card : ℝ) + 1 ≤ W.card := by exact_mod_cast card_lt_card hlt
    have h11 : 1 / (n : ℝ) ^ 2 ≤ psi V.card - psi W.card := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [h9, h10]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h11 (by positivity))
    field_simp
    norm_num
  have h12 : (layerRate n q + 1 / (2 * n)) * (psi V.card - psi W.card) ≤ lateRate n q * (psi V.card - psi W.card) :=
    mul_le_mul_of_nonneg_right (layerRate_add_le hq (by omega))
      (sub_nonneg.2 (psi_anti (card_pos.2 hV) (card_le_card hVW)))
  have h13 := mul_le_mul_of_nonneg_left (h4.trans h5) (show 0 ≤ 6 * L by positivity)
  have h14 := mul_le_mul_of_nonneg_left h8 hL
  have h15 := mul_le_mul_of_nonneg_left h12 hL
  linarith only [h3, h13, h14, h15]

/-- **The last `s + 2` layers**, where `u^s √n ≥ 1 ≥ u^(s+1) √n`. -/
theorem goodLip_start (hq : 2 ≤ q) (hn : Even n) (hnq : (20 * q) ^ 4 ≤ n) {h : ℕ → ℝ}
    (hh : ∀ w, 0 ≤ h w ∧ h w ≤ 1) {s : ℕ} (hs : 1 ≤ oneSiteProb q ^ s * √n) (hs' : oneSiteProb q ^ (s + 1) * √n ≤ 1) :
    GoodLip q (25 * (q : ℝ) ^ 2 * n) ((StrongDesign.layerOp q)^[s + 2] fun A : Finset (Fin n) => h A.card) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  obtain ⟨t, ht, ht4, ht2, htq⟩ := exists_root hq hnq
  have ht0 : 0 < t := by linarith only [ht]
  have hn0 : (0 : ℝ) < n := by rw [← ht4]; positivity
  have h2 : 2 ≤ n := le_trans (le_trans (by omega) (Nat.le_self_pow (by norm_num) (20 * q))) hnq
  have hu0 := oneSiteProb_pos q
  have hu := oneSiteProb_le hq
  intro V W hV hVW hWn
  rcases hVW.eq_or_ssubset with rfl | hlt
  · simp
  have hd : (V.card : ℝ) + 1 ≤ W.card := by exact_mod_cast card_lt_card hlt
  have hpsi := sub_le_sq_mul_psi_sub hV hVW
  have hunit := iterate_mem_unit (n := n) hq1 (F := fun A : Finset (Fin n) => h A.card) (fun A => hh _) (s + 2)
  -- the right side in terms of the number of differences
  have hR : 25 * (q : ℝ) ^ 2 * ((W.card : ℝ) - V.card) / n ≤
      25 * (q : ℝ) ^ 2 * n * (psi V.card - psi W.card) := by
    rw [div_le_iff₀ hn0]
    linarith only [mul_le_mul_of_nonneg_left hpsi (show 0 ≤ 25 * (q : ℝ) ^ 2 by positivity)]
  refine le_trans ?_ hR
  rw [le_div_iff₀ hn0]
  by_cases hVn : (n : ℝ) - V.card ≤ (1 + 1 / 2) / (q : ℝ) ^ 2 * n
  · have h3 := iterate_sub_le_of_good hq hn h2 hh (δ := (4 / 5) ^ s) (by positivity) (s + 1) (y := 1) le_rfl
      (by rw [pow_succ]; linarith only) zero_le_one hV hVW hVn
    set ζ := Real.exp (-(9 * n * ((4 / 5 : ℝ) ^ s) ^ 2 / (1600 * (q : ℝ) ^ 2)))
    have h4 : ((s + 1 : ℕ) : ℝ) * ζ * n ≤ 1 := by
      rw [← ht2] at hs
      have h5 := scale_delta hu0 hu ht0 hs
      have h6 := scale_count hu0 hu hs
      have h7 : 9 / 4 * t ≤ 9 * n * ((4 / 5 : ℝ) ^ s) ^ 2 / (1600 * (q : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity), ← ht4]
        have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ t ^ 3 by positivity)
        have h9 := mul_le_mul_of_nonneg_left htq ht0.le
        linarith only [h8, h9]
      have h10 : ζ * t ^ 6 ≤ 1 := by
        have h11 := mul_le_mul_of_nonneg_left ((pow_six_le_exp ht).trans (Real.exp_le_exp.2 h7))
          (show 0 ≤ ζ from Real.exp_nonneg _)
        refine h11.trans_eq ?_
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h12 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ ζ * t ^ 4 by positivity)
      rw [← ht4]
      linarith only [h10, h12]
    have h5 : 4 * q / √n * oneSiteProb q ^ (s + 1) * Real.exp (5 / 2 * 1) * n ≤ 49 * q := by
      have h6 : 4 * q / √n * oneSiteProb q ^ (s + 1) * Real.exp (5 / 2 * 1) * n =
          4 * q * Real.exp (5 / 2) * (oneSiteProb q ^ (s + 1) * √n) := by
        nth_rewrite 2 [← Real.mul_self_sqrt hn0.le]
        have : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
        rw [mul_one]
        field_simp
      rw [h6]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left exp_five_half_le (by positivity)) hs' (by positivity)
        (by positivity)).trans_eq (by ring)
    have h7 : (0 : ℝ) ≤ W.card - V.card := by linarith only [hd]
    have h8 : (49 * (q : ℝ) + 1) * (W.card - V.card) ≤ 25 * (q : ℝ) ^ 2 * (W.card - V.card) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hq']) h7
    linarith only [mul_le_mul_of_nonneg_right h3 hn0.le, h4, mul_le_mul_of_nonneg_right h5 h7, h8, hd]
  · have h3 : |(StrongDesign.layerOp q)^[s + 2] (fun A : Finset (Fin n) => h A.card) V -
        (StrongDesign.layerOp q)^[s + 2] (fun A : Finset (Fin n) => h A.card) W| ≤ 1 := abs_le.2
      ⟨by linarith only [(hunit V).1, (hunit W).2], by linarith only [(hunit V).2, (hunit W).1]⟩
    have e1 : (1 + 1 / 2) / (q : ℝ) ^ 2 * n - 5 / (4 * (q : ℝ) ^ 2) * n = n / (4 * (q : ℝ) ^ 2) := by
      field_simp
      norm_num
    have h4 : (n : ℝ) / (4 * (q : ℝ) ^ 2) ≤ W.card - V.card := by linarith only [not_le.1 hVn, hWn, e1]
    rw [div_le_iff₀ (by positivity)] at h4
    linarith only [mul_le_mul_of_nonneg_right h3 hn0.le, h4, hn0]

/-- Any set against the full one, after `j + (s + 2)` layers. -/
theorem abs_iterate_card_sub_univ_le (hq : 2 ≤ q) (hn : Even n) (hnq : (20 * q) ^ 4 ≤ n) {h : ℕ → ℝ}
    (hh : ∀ w, 0 ≤ h w ∧ h w ≤ 1) {s : ℕ} (hs : 1 ≤ oneSiteProb q ^ s * √n) (hs' : oneSiteProb q ^ (s + 1) * √n ≤ 1)
    (j : ℕ) {V : Finset (Fin n)} (hV : V.Nonempty) :
    |(layerOp q)^[j + (s + 2)] (fun A : Finset (Fin n) => h A.card) V -
      (layerOp q)^[j + (s + 2)] (fun A : Finset (Fin n) => h A.card) univ| ≤
      75 * (q : ℝ) ^ 2 * n * lateRate n q ^ j := by
  have hr := (lateRate_pos (n := n) hq).le
  have h1 : GoodLip q (lateRate n q ^ j * (25 * (q : ℝ) ^ 2 * n))
      ((layerOp q)^[j + (s + 2)] fun A : Finset (Fin n) => h A.card) := by
    induction j with
    | zero => simpa using goodLip_start hq hn hnq hh hs hs'
    | succ j ih =>
      rw [show j + 1 + (s + 2) = (j + (s + 2)) + 1 by omega, Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ih.layerOp hq hn hnq (by positivity)
  have h2 := h1 V univ hV (subset_univ V) (by
    rw [card_univ, Fintype.card_fin, sub_self]
    positivity)
  have h3 := (psi_anti le_rfl (card_pos.2 hV)).trans_eq (show psi 1 = 3 by norm_num [psi])
  have h4 := psi_pos (card_pos.2 (hV.mono (subset_univ V)))
  have h5 := mul_le_mul_of_nonneg_left (show psi V.card - psi (univ : Finset (Fin n)).card ≤ 3 by
    linarith only [h3, h4]) (show 0 ≤ lateRate n q ^ j * (25 * (q : ℝ) ^ 2 * n) by positivity)
  linarith only [h2, h5]

end StrongDesign

end
