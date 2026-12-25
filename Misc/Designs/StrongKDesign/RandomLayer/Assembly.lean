import Misc.Designs.Architectures.Brickwork.BrickworkFree
import Misc.Designs.Architectures.AllToAll.RandomLayer.QuenchedK2
import Misc.Designs.StrongKDesign.RandomLayer.Mix
import Misc.Designs.StrongKDesign.RandomLayer.Product
import Misc.Designs.StrongKDesign.RandomLayer.Window
import Misc.Designs.StrongKDesign.MiddleArbFree
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.NoOS

/-!
# Strong `k`-designs from all-to-all random circuits: assembly

Proof of the Statement Props of `Misc/Designs/StrongKDesign/AllToAllStatement.lean`, by Route A of
`Notes/plans/RANDOM_LAYER_SCOUT.md`: condition on the whole schedule. A schedule `S : Fin T → Edge n` is cut into the
`L` blocks `2i` (`i < k − 1`, `a2aRL` windows of `τ = a2aTau n` gates each) and the `M` blocks `2i + 1`
(`i < k − 2`, `a2aRM` windows) of `ArbBlocksK` (`schedBlocks`, `RandomLayer/Product.lean`). The schedule is bad
(`A2ABad`) if some `L` block has `∑_y α_y > ε_L` for itself or its reverse, or fewer than `⌈sameTypeCount⌉₊`
windows that are `g`-sweeps, or some `M` block has fewer than `N θ` such windows. On good schedules `arb_blocks_noOS`
gives strong `k`-error `≤ ε/2`, with the `L`-block inputs from `k2_of_goodL` and the middle theorem as a
hypothesis. The bad schedules have weight at most `(4k − 5) ε/(8k) ≤ ε/2` (Markov's inequality for the voter
bound, `markov_alpha_either`; at least half of the windows of a block are `g`-sweeps except with probability
`2^{−R}`, `prob_not_hasWindows_le`, `prob_not_gSweep_le`). The mixture bound `sErrLe_mix` adds the two.

## Main results

* `a2a_good_sErrLe`: a good schedule has strong `k`-error `≤ ε`.
* `a2a_prob_bad_le`: the weight of the bad schedules.
* `allToAllKDesign_explicit`, `allToAllKDesign : AllToAllKDesign` (given `MiddleGSweep`).
* `allToAllKDesignGap : AllToAllKDesignGap` (through `middleGSweep_pathGap`).
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Elementary facts -/

theorem a2aA_pos (hn : 1 ≤ n) : 0 < a2aA n := by
  unfold a2aA
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Nat.ceil_pos.2 (Real.log_pos (by linarith))

theorem a2aTau_pos (hn : 1 ≤ n) : 0 < a2aTau n := Nat.mul_pos hn (a2aA_pos hn)

/-- `(1/2)^m ≤ p` once `m ≥ ⌈log₂(1/p)⌉₊`. -/
theorem half_pow_le_of_logb {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : ⌈Real.logb 2 (1 / p)⌉₊ ≤ m) :
    (1 / 2 : ℝ) ^ m ≤ p := by
  have h1 : Real.logb 2 (1 / p) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have h2 : 1 / p ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    calc 1 / p = (2 : ℝ) ^ Real.logb 2 (1 / p) := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have h3 : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ hp] at h2
  rw [one_div_pow, div_le_iff₀ h3]
  linarith

/-- The weight of a union of two events is at most the sum of their weights. -/
theorem prob_or_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (A B : ι → Prop) [DecidablePred A]
    [DecidablePred B] :
    ∑ i ∈ univ.filter (fun i => A i ∨ B i), w i ≤ ∑ i ∈ univ.filter A, w i + ∑ i ∈ univ.filter B, w i := by
  classical
  rw [Finset.filter_or, ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

/-- The weight of an event is at most the weight of a larger event. -/
theorem sum_filter_le_of_imp {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {A : ι → Prop}
    (B : ι → Prop) [DecidablePred A] [DecidablePred B] (h : ∀ i, A i → B i) :
    ∑ i ∈ univ.filter A, w i ≤ ∑ i ∈ univ.filter B, w i :=
  sum_le_sum_of_subset_of_nonneg (fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact h i hi) fun i _ _ => hw i

/-! ## The constants -/

section Constants

variable {k : ℕ} {κ ε : ℝ} {N : ℝ → ℕ} {η : ℝ → ℝ}

theorem two_mul_ceil_le_a2aRL : 2 * ⌈sameTypeCount n q (kEpsL κ (ε / 2) k η)⌉₊ ≤ a2aRL n q k κ ε η := by
  unfold a2aRL
  exact Nat.mul_le_mul_left 2 ((le_max_left _ _).trans (le_max_left _ _))

theorem logb_le_a2aRL : ⌈Real.logb 2 (1 / a2aP k ε)⌉₊ ≤ a2aRL n q k κ ε η := by
  unfold a2aRL
  have h1 := le_max_right ⌈sameTypeCount n q (kEpsL κ (ε / 2) k η)⌉₊ ⌈Real.logb 2 (1 / a2aP k ε)⌉₊
  have h2 := le_max_left (max ⌈sameTypeCount n q (kEpsL κ (ε / 2) k η)⌉₊ ⌈Real.logb 2 (1 / a2aP k ε)⌉₊)
    ⌈randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (kEpsL κ (ε / 2) k η * a2aP k ε) / a2aTau n⌉₊
  omega

theorem randMixedTime_le_a2aRL (hn : 1 ≤ n) :
    randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (kEpsL κ (ε / 2) k η * a2aP k ε) ≤
      ((a2aRL n q k κ ε η * a2aTau n : ℕ) : ℝ) := by
  have hc : ⌈randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (kEpsL κ (ε / 2) k η * a2aP k ε) / a2aTau n⌉₊ ≤
      a2aRL n q k κ ε η := by
    unfold a2aRL
    have h1 := le_max_right (max ⌈sameTypeCount n q (kEpsL κ (ε / 2) k η)⌉₊ ⌈Real.logb 2 (1 / a2aP k ε)⌉₊)
      ⌈randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (kEpsL κ (ε / 2) k η * a2aP k ε) / a2aTau n⌉₊
    omega
  have hτ : (0 : ℝ) < a2aTau n := by exact_mod_cast a2aTau_pos hn
  have h := (Nat.le_ceil _).trans (by exact_mod_cast hc :
    ((⌈randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (kEpsL κ (ε / 2) k η * a2aP k ε) / a2aTau n⌉₊ : ℕ) : ℝ) ≤
      a2aRL n q k κ ε η)
  rw [div_le_iff₀ hτ] at h
  push_cast
  exact h

theorem two_mul_le_a2aRM : 2 * N (kTheta κ (ε / 2) k) ≤ a2aRM k κ ε N := by
  unfold a2aRM
  exact Nat.mul_le_mul_left 2 (le_max_left _ _)

theorem logb_le_a2aRM : ⌈Real.logb 2 (1 / a2aP k ε)⌉₊ ≤ a2aRM k κ ε N := by
  unfold a2aRM
  have h := le_max_right (N (kTheta κ (ε / 2) k)) ⌈Real.logb 2 (1 / a2aP k ε)⌉₊
  omega

end Constants

/-! ## The bad event -/

/-- The bad event: some `L` block `2i` (`i < k − 1`) has `∑_y α_y > ε_L` for itself or for its reverse, or fewer than
`R` windows that are `g`-sweeps; or some `M` block `2i + 1` (`i < k − 2`) has fewer than `R'` such windows. The
blocks are `schedBlocks (RL τ) (RM τ) (List.ofFn S)`, `τ = a2aTau n`, `g = a2aG n`. -/
abbrev A2ABad (q k RL RM R R' : ℕ) (εL : ℝ) {T : ℕ} (S : Fin T → Edge n) : Prop :=
  (∃ i ∈ range (k - 1),
    (εL < ∑ y, alphaAt q (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i)).get y ∨
      εL < ∑ y, alphaAt q (rev (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i)).get) y) ∨
    ¬ HasWindows (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i)).get R (IsGSweep (a2aG n))) ∨
  ∃ i ∈ range (k - 2),
    ¬ HasWindows (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i + 1)).get R' (IsGSweep (a2aG n))

/-- **A good schedule is a strong `k`-design.** -/
theorem a2a_good_sErrLe (hn : 2 ≤ n) (hq : 2 ≤ q) {k : ℕ} (hk : 3 ≤ k) {κ ε : ℝ} (hκ : 136 ≤ κ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {N : ℝ → ℕ} {η : ℝ → ℝ} (hMid : MiddleGSweep n q k (a2aG n) N η)
    (hη : 0 < η (kTheta κ ε k)) {RL RM R T : ℕ} (hR : sameTypeCount n q (kEpsL κ ε k η) ≤ R)
    (S : Fin T → Edge n) (hS : ¬ A2ABad q k RL RM R (N (kTheta κ ε k)) (kEpsL κ ε k η) S) :
    SErrLe (lawAvg (q := q) S) k ε := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨h0, h1⟩ := kEpsL_mem hκ hε0 hε1 hη
  have hg : 1 ≤ a2aG n := by
    have := a2aA_pos (n := n) (by omega)
    unfold a2aG
    omega
  simp only [A2ABad, not_or, not_exists, not_and, not_lt, not_not, mem_range] at hS
  obtain ⟨hL, hM⟩ := hS
  refine arb_blocks_noOS (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S)) [] _ S hn hq hg hk hκ hε0 hε1
    hMid ?_ hM (ofFn_eq_schedBlocks _ _ k (by omega) S)
  intro i hi
  obtain ⟨⟨ha, ha'⟩, hw⟩ := hL i hi
  exact k2_of_goodL hq hn _ h0 h1 ha ha' (StrongKDesign.hasWindows_mono hw fun B hB => hB.1) hR
    (min_le_left _ _) (min_le_right _ _)

/-! ## Weights of the bad events -/

/-- The voter bound of an `L` block fails with weight at most `2p`. -/
theorem a2a_prob_alpha_L (hn : 2 ≤ n) (hq : 2 ≤ q) {k i RL RM T : ℕ} (hi : i < k - 1)
    (hT : (k - 1) * (RL * a2aTau n) + (k - 2) * (RM * a2aTau n) ≤ T) {εL p : ℝ} (hεL0 : 0 < εL) (hεL1 : εL ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hmix : randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (εL * p) ≤ ((RL * a2aTau n : ℕ) : ℝ)) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n =>
        εL < ∑ y, alphaAt q (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i)).get y ∨
          εL < ∑ y, alphaAt q (rev (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i)).get) y),
      schedWeight (unifW n) S ≤ 2 * p := by
  refine (prob_schedBlock_L (unifW n) (sum_unif_eq_one hn) _ _ hi hT
    (fun l : List (Edge n) => εL < ∑ y, alphaAt q l.get y ∨ εL < ∑ y, alphaAt q (rev l.get) y)).trans_le ?_
  have h := markov_alpha_either (q := q) (w := unifW n) rfl (RL * a2aTau n) hεL0
    (sum_abar_uniform_le hq hn rfl (mul_pos hεL0 hp0) (by nlinarith) hmix)
  rw [mul_div_cancel_left₀ p hεL0.ne'] at h
  refine (Finset.sum_congr (Finset.filter_congr fun B _ => ?_) fun _ _ => rfl).trans_le h
  exact pred_ofFn_get (fun L (S : Fin L → Edge n) => εL < ∑ y, alphaAt q S y ∨ εL < ∑ y, alphaAt q (rev S) y) B

open Classical in
/-- A block of `m` windows of uniformly random pairs has fewer than `R` windows that are `g`-sweeps with weight at
most `(1/2)^m`, if `2R ≤ m`. -/
theorem a2a_prob_not_hasWindows (hn : 2 ≤ n) {m R : ℕ} (hR : 2 * R ≤ m) :
    ∑ B ∈ univ.filter (fun B : Fin (m * a2aTau n) → Edge n => ¬ HasWindows B R (IsGSweep (a2aG n))),
      schedWeight (unifW n) B ≤ (1 / 2) ^ m := by
  classical
  refine prob_not_hasWindows_le (unifW n) (fun _ => unif_nonneg n) (sum_unif_eq_one hn) hR _ ?_
  rw [Finset.sum_filter]
  refine le_trans (le_of_eq ?_) (prob_not_gSweep_le hn (w := unifW n) rfl)
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs <;> simp

open Classical in
/-- The windows of an `L` block fail with weight at most `(1/2)^RL`. -/
theorem a2a_prob_win_L (hn : 2 ≤ n) {k i RL RM R T : ℕ} (hi : i < k - 1)
    (hT : (k - 1) * (RL * a2aTau n) + (k - 2) * (RM * a2aTau n) ≤ T) (hR : 2 * R ≤ RL) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n =>
        ¬ HasWindows (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i)).get R (IsGSweep (a2aG n))),
      schedWeight (unifW n) S ≤ (1 / 2) ^ RL := by
  classical
  refine (prob_schedBlock_L (unifW n) (sum_unif_eq_one hn) _ _ hi hT
    (fun l : List (Edge n) => ¬ HasWindows l.get R (IsGSweep (a2aG n)))).trans_le ?_
  refine (Finset.sum_congr (Finset.filter_congr fun B _ => ?_) fun _ _ => rfl).trans_le
    (a2a_prob_not_hasWindows hn hR)
  exact pred_ofFn_get (fun L (S : Fin L → Edge n) => ¬ HasWindows S R (IsGSweep (a2aG n))) B

open Classical in
/-- The windows of an `M` block fail with weight at most `(1/2)^RM`. -/
theorem a2a_prob_win_M (hn : 2 ≤ n) {k i RL RM R T : ℕ} (hi : i < k - 2)
    (hT : (k - 1) * (RL * a2aTau n) + (k - 2) * (RM * a2aTau n) ≤ T) (hR : 2 * R ≤ RM) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n =>
        ¬ HasWindows (schedBlocks (RL * a2aTau n) (RM * a2aTau n) (List.ofFn S) (2 * i + 1)).get R
          (IsGSweep (a2aG n))),
      schedWeight (unifW n) S ≤ (1 / 2) ^ RM := by
  classical
  refine (prob_schedBlock_M (unifW n) (sum_unif_eq_one hn) _ _ hi hT
    (fun l : List (Edge n) => ¬ HasWindows l.get R (IsGSweep (a2aG n)))).trans_le ?_
  refine (Finset.sum_congr (Finset.filter_congr fun B _ => ?_) fun _ _ => rfl).trans_le
    (a2a_prob_not_hasWindows hn hR)
  exact pred_ofFn_get (fun L (S : Fin L → Edge n) => ¬ HasWindows S R (IsGSweep (a2aG n))) B

open Classical in
/-- **The weight of the bad schedules**: at most `(k − 1)(2p + 2^{−RL}) + (k − 2) 2^{−RM}`. -/
theorem a2a_prob_bad_le (hn : 2 ≤ n) (hq : 2 ≤ q) {k RL RM R R' T : ℕ}
    (hT : (k - 1) * (RL * a2aTau n) + (k - 2) * (RM * a2aTau n) ≤ T) {εL p : ℝ} (hεL0 : 0 < εL) (hεL1 : εL ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hmix : randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (εL * p) ≤ ((RL * a2aTau n : ℕ) : ℝ))
    (hR : 2 * R ≤ RL) (hR' : 2 * R' ≤ RM) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => A2ABad q k RL RM R R' εL S), schedWeight (unifW n) S ≤
      ((k - 1 : ℕ) : ℝ) * (2 * p + (1 / 2) ^ RL) + ((k - 2 : ℕ) : ℝ) * (1 / 2) ^ RM := by
  have hs0 : ∀ S : Fin T → Edge n, 0 ≤ schedWeight (unifW n) S :=
    schedWeight_nonneg _ fun _ => unif_nonneg n
  refine (prob_or_le _ hs0 _ _).trans (add_le_add ((prob_exists_le _ hs0 _ _).trans ?_)
    ((prob_exists_le _ hs0 _ _).trans ?_))
  · refine (sum_le_sum fun i hi => (prob_or_le _ hs0 _ _).trans (add_le_add
      (a2a_prob_alpha_L hn hq (mem_range.1 hi) hT hεL0 hεL1 hp0 hp1 hmix)
      (a2a_prob_win_L hn (mem_range.1 hi) hT hR))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  · refine (sum_le_sum fun i hi => a2a_prob_win_M hn (mem_range.1 hi) hT hR').trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]

/-! ## The theorem -/

/-- **Strong `k`-designs from all-to-all random circuits, given the middle theorem.** -/
theorem allToAllKDesign_explicit (n q k T : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMid : MiddleGSweep n q k (a2aG n) N η)
    (hη : 0 < η (kTheta κ (ε / 2) k)) (hT : a2aDepth n q k κ ε N η ≤ T) :
    SErrLe (iidLaw n q T) k ε := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε0
  obtain ⟨hεL0, hεL1⟩ := kEpsL_mem (k := k) hκ hε2 (by linarith) hη
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : 0 < a2aP k ε := by unfold a2aP; exact div_pos hε0 (by linarith)
  have hp1 : a2aP k ε ≤ 1 := by unfold a2aP; rw [div_le_one (by linarith)]; linarith
  have hTb : (k - 1) * (a2aRL n q k κ ε η * a2aTau n) + (k - 2) * (a2aRM k κ ε N * a2aTau n) ≤ T := by
    have h : a2aDepth n q k κ ε N η =
        (k - 1) * (a2aRL n q k κ ε η * a2aTau n) + (k - 2) * (a2aRM k κ ε N * a2aTau n) := by
      unfold a2aDepth; ring
    omega
  have hbad := a2a_prob_bad_le (q := q) hn hq hTb hεL0 hεL1 hp0 hp1 (randMixedTime_le_a2aRL (by omega))
    two_mul_ceil_le_a2aRL two_mul_le_a2aRM
  have hRL : (1 / 2 : ℝ) ^ a2aRL n q k κ ε η ≤ a2aP k ε := half_pow_le_of_logb hp0 logb_le_a2aRL
  have hRM : (1 / 2 : ℝ) ^ a2aRM k κ ε N ≤ a2aP k ε := half_pow_le_of_logb hp0 logb_le_a2aRM
  have hsum : ((k - 1 : ℕ) : ℝ) * (2 * a2aP k ε + (1 / 2) ^ a2aRL n q k κ ε η) +
      ((k - 2 : ℕ) : ℝ) * (1 / 2) ^ a2aRM k κ ε N ≤ ε / 2 := by
    have h1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hp8 : 8 * ((k : ℝ) * a2aP k ε) = ε := by unfold a2aP; field_simp
    rw [h1, h2]
    have e1 := mul_le_mul_of_nonneg_left hRL (by linarith : (0 : ℝ) ≤ k - 1)
    have e2 := mul_le_mul_of_nonneg_left hRM (by linarith : (0 : ℝ) ≤ k - 2)
    nlinarith
  have key := sErrLe_mix (q := q) (fun S : Fin T → Edge n => schedWeight (unifW n) S)
    (schedWeight_nonneg _ fun _ => unif_nonneg n) (sum_schedWeight _ T (sum_unif_eq_one hn))
    (fun S : Fin T → Edge n => (⟨T, S⟩ : Σ L, Fin L → Edge n))
    (fun S => ¬ A2ABad q k (a2aRL n q k κ ε η) (a2aRM k κ ε N) ⌈sameTypeCount n q (kEpsL κ (ε / 2) k η)⌉₊
      (N (kTheta κ (ε / 2) k)) (kEpsL κ (ε / 2) k η) S) hε2.le
    (fun S hS => a2a_good_sErrLe hn hq hk hκ hε2 (by linarith) hMid hη (Nat.le_ceil _) S hS)
    ((sum_filter_le_of_imp _ (schedWeight_nonneg _ fun _ => unif_nonneg n)
      (fun S => A2ABad q k (a2aRL n q k κ ε η) (a2aRM k κ ε N) ⌈sameTypeCount n q (kEpsL κ (ε / 2) k η)⌉₊
        (N (kTheta κ (ε / 2) k)) (kEpsL κ (ε / 2) k η) S) fun S h => not_not.1 h).trans (hbad.trans hsum))
  exact sErrLe_mono key (by linarith)

/-- `AllToAllKDesign` (`AllToAllStatement.lean`). -/
theorem allToAllKDesign : AllToAllKDesign :=
  fun n q k T κ ε N η hn hq hk hκ hε0 hε1 hMid hη hT =>
    allToAllKDesign_explicit n q k T κ ε N η hn hq hk hκ hε0 hε1 hMid hη hT

/-- **Strong `k`-designs from all-to-all random circuits** (`AllToAllKDesignGap`, `AllToAllStatement.lean`):
the middle theorem is `middleGSweep_pathGap`. -/
theorem allToAllKDesignGap : AllToAllKDesignGap :=
  fun n q k T κ ε hn hq hk hκ hε0 hε1 hT =>
    allToAllKDesign_explicit n q k T κ ε _ _ hn hq hk hκ hε0 hε1
      (middleGSweep_pathGap (pathGap_pos hq (by omega)))
      (etaArb_pos hq (by omega) hn (kTheta_pos (by linarith) (half_pos hε0) k)) hT

end StrongKDesign
