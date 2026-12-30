import Designs.LowerBounds.RelativeInK.SiteProof
import Designs.LowerBounds.StrongRelativeOrder.CutProof
import Designs.Operational.Relative
import Misc.Designs.Sharpenings.MatchingStrongRelative.Statement

/-!
# The necessary depth of random matchings for `k` larger than `n`

A fixed pair of sites is matched in all `T` layers with probability at least `n^(-2T)`. Then no gate crosses the cut between
the pair and the other sites, and the test of `Designs/LowerBounds/StrongRelativeOrder/CutProof.lean` for this cut is at
least `cutGain n q 2 ^ K`, where `K = ⌊k/2⌋`; for Haar it is at most `4^K K!`.

## Main results

* **`strongRelMatchingPairOrder`**: the explicit bound, with the denominator `2 log n`.
* **`strongRelMatchingOrderLower`**: together with `strongRelOrder_matchings`, whose denominator is `log (k + 1)`, the depth
  is at least of order `n k / log (1 + min n k)`.
-/

open MeasureTheory

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open StrongRelativeOrder
open ApproxDesign (IsStrongRelativeDesign scheduleLaw circuitLaw)

variable {n q : ℕ}

/-- The average of the test over a random schedule. -/
theorem formAvg_scheduleLaw_linVec (X : RandomSchedule n)
    (κ : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ) (k : ℕ) :
    formAvg (scheduleLaw q X) (linVec κ k) =
      ∑ ω, X.prob ω * formAvg (circuitLaw q (X.sched ω).get) (linVec κ k) := by
  have hc := continuous_norm_linSum_pow κ (2 * k)
  rw [formAvg_linVec, ApproxDesign.integral_scheduleLaw X hc]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [formAvg_linVec, ApproxDesign.integral_circuitLaw (X.sched ω).get hc]

theorem formAvg_scheduleLaw_cutVec (hq : 2 ≤ q) (X : RandomSchedule n) (v : Fin n) (k : ℕ) (s : PString n q) :
    formAvg (scheduleLaw q X) (cutVec hq v k s) =
      ∑ ω, X.prob ω * formAvg (circuitLaw q (X.sched ω).get) (cutVec hq v k s) := by
  unfold cutVec
  exact formAvg_scheduleLaw_linVec X _ k

/-- A list of gates without a gate across `A`. -/
theorem uncrossed_of_cutGates_eq_zero {A : Finset (Fin n)} {S : List (Edge n)} (h : cutGates A S = 0)
    (t : Fin S.length) : (S.get t).1.1 ∈ A ↔ (S.get t).1.2 ∈ A := by
  unfold cutGates at h
  by_contra hne
  exact List.countP_eq_zero.1 h (S.get t) (List.get_mem S t) (decide_eq_true hne)

/-- The test for the pair `{u, v}`, averaged over the random matchings. -/
theorem inv_sq_pow_mul_cutGain_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (T K : ℕ) {u v : Fin n} (huv : u ≠ v) :
    ((n : ℝ) ^ 2)⁻¹ ^ T * cutGain n q 2 ^ K ≤
      ((MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ).card : ℝ)⁻¹ *
        ∑ s ∈ MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ,
          formAvg (scheduleLaw q (matchingSchedule n T)) (cutVec hq v K s) := by
  have hinv : (0 : ℝ) ≤ ((MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ : Finset (PString n q)).card : ℝ)⁻¹ :=
    inv_nonneg.2 (Nat.cast_nonneg _)
  have hG : 0 < cutGain n q 2 ^ K := pow_pos (cutGain_pos hq n 2) K
  have hv : v ∈ ({u, v} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have key : ((n : ℝ) ^ 2)⁻¹ ^ T * cutGain n q 2 ^ K ≤ (matchingSchedule n T).mean fun S =>
      ((MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ).card : ℝ)⁻¹ *
        ∑ s ∈ MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ,
          formAvg (circuitLaw q S.get) (cutVec hq v K s) := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (RelativeOrder.inv_sq_le_perm_pair hn huv) T) hG.le).trans ?_
    rw [mul_pow, Fintype.sum_pow, Finset.mul_sum, Finset.sum_mul, StrongDesign.RandomSchedule.mean]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hc : (matchingSchedule n T).prob σ = (n.factorial : ℝ)⁻¹ ^ T := by
      change (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ = _
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, inv_pow]
    rw [hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change _ ≤ ((MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ).card : ℝ)⁻¹ *
      ∑ s ∈ MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ,
        formAvg (circuitLaw q (matchSched σ).get) (cutVec hq v K s)
    by_cases h : ∀ t, σ t ⟨0, by omega⟩ = u ∧ σ t ⟨1, by omega⟩ = v
    · have h0 : cutGates {u, v} (matchSched σ) = 0 :=
        RelativeOrder.cutGates_matchSched_eq_zero fun t => by
          have := RelativeOrder.cutGates_matchLayer_pair hn (σ t)
          rwa [(h t).1, (h t).2] at this
      have h1 := cutGain_pow_le hq (matchSched σ).get (uncrossed_of_cutGates_eq_zero h0) hv K
      rw [Finset.card_pair huv] at h1
      rw [Finset.prod_eq_one fun t _ => ite_eq_left (h t), one_mul]
      exact h1
    · obtain ⟨t, ht⟩ := not_forall.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht), zero_mul]
      exact mul_nonneg hinv (Finset.sum_nonneg fun s _ => formAvg_nonneg _ _)
  refine key.trans_eq ?_
  simp only [StrongDesign.RandomSchedule.mean, formAvg_scheduleLaw_cutVec hq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ω _ => by ring

/-- The inequality behind the bound. -/
theorem inv_sq_pow_mul_cutGain_le_of_design [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {T k K : ℕ} (hK : 2 * K ≤ k) {ε : ℝ}
    (hD : IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε) :
    0 < 1 + ε ∧ ((n : ℝ) ^ 2)⁻¹ ^ T * cutGain n q 2 ^ K ≤ (1 + ε) * (4 ^ K * (K.factorial : ℝ)) := by
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin n, u ≠ v :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => zero_ne_one (congrArg Fin.val h)⟩
  have hC : SecRelUpper (randLaw q (matchingSchedule n T)) K K (1 + ε) :=
    ((isStrongRelativeDesign_scheduleLaw_iff (by omega) (matchingSchedule n T) k ε).1 hD K K (by omega)).2
  have hsec := ((isLawOf_scheduleLaw (matchingSchedule n T)).secRelUpper_iff K K (1 + ε)).1 hC
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (PString n q), F = MixedLower.trivialOn q ({u, v} : Finset (Fin n))ᶜ := ⟨_, rfl⟩
  have hcard : (0 : ℝ) < (F.card : ℝ) := by
    rw [hFdef]
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (F.card : ℝ)⁻¹ * ∑ s ∈ F, formAvg (haar (Reg n q)) (cutVec hq v K s) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hH]
    exact mul_nonneg (inv_pos.2 hcard).le (Finset.sum_nonneg fun s _ => formAvg_nonneg _ _)
  have hH1 : H ≤ 4 ^ K * (K.factorial : ℝ) := by
    rw [hH, inv_mul_le_iff₀ hcard]
    refine (Finset.sum_le_sum fun s _ => formAvg_haar_cutVec_le hq v K s).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h : ((n : ℝ) ^ 2)⁻¹ ^ T * cutGain n q 2 ^ K ≤ (1 + ε) * H := by
    have h0 := inv_sq_pow_mul_cutGain_le hq hn T K huv
    rw [← hFdef] at h0
    refine h0.trans ?_
    have hs : ∑ s ∈ F, formAvg (scheduleLaw q (matchingSchedule n T)) (cutVec hq v K s) ≤
        (1 + ε) * ∑ s ∈ F, formAvg (haar (Reg n q)) (cutVec hq v K s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hsec _
    rw [hH, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs (inv_pos.2 hcard).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < ((n : ℝ) ^ 2)⁻¹ ^ T * cutGain n q 2 ^ K :=
    mul_pos (pow_pos (inv_pos.2 (pow_pos hn0 2)) T) (pow_pos (cutGain_pos hq n 2) K)
  have hC0 : 0 < 1 + ε := pos_of_mul_pos_left (hpos.trans_le h) hH0
  exact ⟨hC0, h.trans (mul_le_mul_of_nonneg_left hH1 hC0.le)⟩

/-- **The bound from a matched pair** (`StrongRelMatchingPairOrder`). -/
theorem strongRelMatchingPairOrder : StrongRelMatchingPairOrder := by
  intro n q k K T ε hq hn hK hKk hD
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hε, h⟩ := inv_sq_pow_mul_cutGain_le_of_design hq (by omega : 2 ≤ n) hKk hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹ ^ T := by positivity
  have hG : 0 < cutGain n q 2 ^ K := pow_pos (cutGain_pos hq n 2) K
  have hF : (0 : ℝ) < 4 ^ K * (K.factorial : ℝ) :=
    mul_pos (by positivity) (by exact_mod_cast K.factorial_pos)
  have hlog := Real.log_le_log (mul_pos hp hG) h
  rw [Real.log_mul hp.ne' hG.ne', Real.log_mul hε.ne' hF.ne', Real.log_pow, Real.log_pow, Real.log_inv, Real.log_pow,
    log_cutGain hq (by omega : 1 ≤ n)] at hlog
  have hfac := log_four_pow_mul_factorial_le K
  simp only [Nat.cast_ofNat] at hlog
  linarith only [hlog, hfac]

/-- The arithmetic for `n ≥ 8`: the bracket is at least `n log q / 4`. -/
theorem bracket_ge_of_eight_le {n q K : ℕ} (hq : 2 ≤ q) (hn : 8 ≤ n) (hK : 1 ≤ K) (h : 8 * K ≤ q ^ (n - 1)) :
    K * (n * Real.log q / 4) ≤ K * ((2 * (n : ℝ) - 5) * Real.log q - Real.log (4 * K)) - Real.log 2 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn1 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h1 : 2 * (4 * (K : ℝ)) ≤ (q : ℝ) ^ (n - 1) := by
    have h0 : 8 * (K : ℝ) ≤ (q : ℝ) ^ (n - 1) := by exact_mod_cast h
    linarith only [h0]
  have h2 := Real.log_le_log (mul_pos two_pos (mul_pos four_pos hK0)) h1
  rw [Real.log_mul two_ne_zero (mul_pos four_pos hK0).ne', Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one] at h2
  have h3 : 8 * Real.log q ≤ n * Real.log q := mul_le_mul_of_nonneg_right hn1 hL
  have h4 : n * Real.log q / 4 + Real.log 2 ≤ (2 * (n : ℝ) - 5) * Real.log q - Real.log (4 * K) := by
    linarith only [h2, h3, hL]
  have h5 := mul_le_mul_of_nonneg_left h4 hK0.le
  have h6 : 1 * Real.log 2 ≤ K * Real.log 2 := mul_le_mul_of_nonneg_right hK1 hl.le
  linarith only [h5, h6]

/-- From the bound `N / (2 Q M) ≤ T` to the form of the statement. -/
theorem order_arith {x L l Q M D N T : ℝ} (hx : 0 ≤ x) (hQ : 0 < Q) (hM : 0 < M) (hD : 0 < D)
    (h1 : l * M ≤ 7 * L * D) (hN : x * L / 9 ≤ N) (hT : N / (2 * Q * M) ≤ T) : l / (126 * Q) * (x / D) ≤ T := by
  have hQ' : 0 < 126 * Q := mul_pos (by norm_num) hQ
  refine le_trans ?_ hT
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hQ' hD) (mul_pos (mul_pos two_pos hQ) hM)]
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_pos two_pos hQ).le hx)
  have h4 := mul_le_mul_of_nonneg_left hN (mul_pos hQ' hD).le
  linarith only [h3, h4]

/-- **The order of the necessary depth** (`StrongRelMatchingOrderLower`). For `k ≤ n` and for `n < 8` use
`strongRelOrder_matchings`; in the second case `log (⌊k/2⌋ + 1) ≤ 6 log q`. Otherwise use `strongRelMatchingPairOrder`. -/
theorem strongRelMatchingOrderLower : StrongRelMatchingOrderLower := by
  intro q hq
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 1 ≤ (q : ℝ) ^ 4 - 1 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 4
    linarith only [this]
  have hQ0 : 0 < (q : ℝ) ^ 4 - 1 := by linarith only [hQ]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlL : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hqR
  have hL : 0 ≤ Real.log q := hl.le.trans hlL
  refine ⟨Real.log 2 / (126 * ((q : ℝ) ^ 4 - 1)), div_pos hl (mul_pos (by norm_num) hQ0), ?_⟩
  intro n k T ε hn hk h4k hε hD
  have : NeZero q := ⟨by omega⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = k / 2 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 * K ≤ k := by omega
  have hK3 : k ≤ 3 * K := by omega
  have h8 : 8 * K ≤ q ^ (n - 1) := (by omega : 8 * K ≤ 4 * k).trans h4k
  have hε0 : 0 < 1 + ε := (inv_sq_pow_mul_cutGain_le_of_design hq hn hK2 hD).1
  have hlogε : Real.log (1 + ε) ≤ Real.log 2 := Real.log_le_log hε0 (by linarith only [hε])
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK3R : (k : ℝ) ≤ 3 * K := by exact_mod_cast hK3
  have h8R : 8 * (K : ℝ) ≤ (q : ℝ) ^ (n - 1) := by exact_mod_cast h8
  have hmin : (2 : ℝ) ≤ ((min n k : ℕ) : ℝ) := by exact_mod_cast le_min hn hk
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Real.log (1 + ((min n k : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hD2 : Real.log 2 ≤ D := by
    rw [hDdef]
    exact Real.log_le_log two_pos (by linarith only [hmin])
  have hD0 : 0 < D := hl.trans_le hD2
  have s3 : (n : ℝ) * Real.log q * k ≤ n * Real.log q * (3 * K) :=
    mul_le_mul_of_nonneg_left hK3R (mul_nonneg hn0.le hL)
  rw [← hDdef]
  by_cases hc : 8 ≤ n ∧ n < k
  · -- many sites and `k > n`: the pair of sites
    have hme : min n k = n := min_eq_left hc.2.le
    have h := strongRelMatchingPairOrder n q k K T ε hq (by omega) hK1 hK2 hD
    have hb := bracket_ge_of_eight_le hq hc.1 hK1 h8
    have hlogn : Real.log n ≤ D := by
      rw [hDdef, hme]
      exact Real.log_le_log hn0 (by linarith only)
    have s1 : Real.log 2 / (126 * ((q : ℝ) ^ 4 - 1)) ≤ Real.log q / 24 := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hQ0) (by norm_num)]
      have h0 := mul_le_mul_of_nonneg_left hQ hL
      linarith only [h0, hlL, hL]
    have s2 := mul_le_mul_of_nonneg_right s1 (mul_nonneg hn0.le hk0)
    have s4 := mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg (α := ℝ) T)
    rw [mul_div_assoc', div_le_iff₀ hD0]
    linarith only [s2, s3, s4, h, hb, hlogε]
  · -- `k ≤ n` or fewer than `8` sites: the gates at one site
    have hM : 0 < Real.log ((K : ℝ) + 1) := Real.log_pos (by linarith only [hKR])
    have hpow : ∀ y : ℝ, 0 < y → y ≤ (q : ℝ) ^ (n - 1) → Real.log y ≤ ((n : ℝ) - 1) * Real.log q := by
      intro y hy hy2
      have h0 := Real.log_le_log hy hy2
      rwa [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h0
    have h1 : Real.log 2 * Real.log ((K : ℝ) + 1) ≤ 7 * Real.log q * D := by
      by_cases hkn : k ≤ n
      · have hMD : Real.log ((K : ℝ) + 1) ≤ D := by
          have hKk : (K : ℝ) ≤ k := by exact_mod_cast (by omega : K ≤ k)
          rw [hDdef, min_eq_right hkn]
          exact Real.log_le_log (by linarith only [hK0]) (by linarith only [hKk])
        have h0 := mul_le_mul hlL hMD hM.le hL
        have h00 := mul_nonneg hL hD0.le
        linarith only [h0, h00]
      · have hn7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
        have hM6 : Real.log ((K : ℝ) + 1) ≤ 6 * Real.log q :=
          (hpow _ (by linarith only [hK0]) (by linarith only [h8R, hKR])).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hn7]) hL)
        have h0 := mul_le_mul hD2 hM6 hM.le hD0.le
        have h00 := mul_nonneg hL hD0.le
        linarith only [h0, h00]
    have hN : (n : ℝ) * k * Real.log q / 9 ≤ K * (((n : ℝ) - 1) * Real.log q) - Real.log (1 + ε) := by
      have e8 : Real.log 8 = 3 * Real.log 2 := by
        have h0 : (8 : ℝ) = 2 ^ 3 := by norm_num
        rw [h0, Real.log_pow, Nat.cast_ofNat]
      have h0 := hpow 8 (by norm_num) (by linarith only [h8R, hKR])
      rw [e8] at h0
      have a1 := mul_le_mul_of_nonneg_left h0 hK0
      have a2 := mul_le_mul_of_nonneg_right hKR hl.le
      have a3 : (K : ℝ) * Real.log q * n ≤ K * Real.log q * (2 * ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hnR]) (mul_nonneg hK0 hL)
      linarith only [a1, a2, a3, s3, hlogε]
    have hT := (le_strongOrderBound (C := 1 + ε) hq (by omega : 1 ≤ n) hK1
      ((by omega : 4 * K ≤ 8 * K).trans h8)).trans
      (strongRelOrder_matchings hq (by omega : 1 ≤ n) hK1 hK2 hD)
    exact order_arith (mul_nonneg hn0.le hk0) hQ0 hM hD0 h1 hN hT

end StrongKDesign.MatchingStrongRelative

end
