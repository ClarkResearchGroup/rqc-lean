import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.GlobalBurnIn
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.OneGate
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.RegionComponents
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.SmallComponents

/-!
# The squared norm after `log n / (2 log (1/r))` layers

## Main results

* `exists_hsN_partCE_le_of_largeBlock`: after `log n / (2 log (1/r)) + C` layers the twirls of a partition with a block
  of at least `(1 - η) n` sites give at most a constant times the squared norm after the global twirl;
* `exists_hsN_singlesP_le`: the same for the partition into single sites;
* **`exists_hsN_matchOut_le_two`**: after `log n / (2 log (1/r)) + C` layers the squared norm of a positive semidefinite matrix is
  at most twice its squared norm after the global twirl.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

/-! ## Elementary facts -/

theorem log_one_div_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < Real.log (1 / r) :=
  Real.log_pos ((one_lt_div hr0).2 hr1)

theorem log_div_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    0 ≤ Real.log n / (2 * Real.log (1 / r)) :=
  div_nonneg (Real.log_natCast_nonneg n) (mul_nonneg zero_le_two (log_one_div_pos hr0 hr1).le)

/-- After `log n / (2 log (1/r))` layers `n r^(2T) ≤ 1`. -/
theorem mul_pow_le_one_of_log_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n T : ℕ} (hn : 1 ≤ n)
    (h : Real.log n / (2 * Real.log (1 / r)) ≤ T) : (n : ℝ) * r ^ (2 * T) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrT : 0 < r ^ (2 * T) := pow_pos hr0 _
  have h1 := (div_le_iff₀ (mul_pos two_pos (log_one_div_pos hr0 hr1))).1 h
  have h2 : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have h3 : Real.log ((n : ℝ) * r ^ (2 * T)) ≤ 0 := by
    rw [Real.log_mul hn0.ne' hrT.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [h2] at h1
    linarith only [h1]
  calc (n : ℝ) * r ^ (2 * T) = Real.exp (Real.log ((n : ℝ) * r ^ (2 * T))) := (Real.exp_log (mul_pos hn0 hrT)).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 h3
    _ = 1 := Real.exp_zero

theorem burnIn_compNorm_nonneg {n q t : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin t)) (B : Finset (Fin n))
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : 0 ≤ compNorm π B Z :=
  hsNorm_nonneg _

/-! ## The burn-in -/

/-- **Partitions with a very large block.** From the small components, the scalar recursion and the twirl of a large region. -/
theorem exists_hsN_partCE_le_of_largeBlock {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) (hr1 : r < 1)
    (t : ℕ) : ∃ (η C D : ℝ) (n₀ : ℕ), 0 < η ∧ 0 ≤ D ∧ ∀ (n a : ℕ) (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), n₀ ≤ n → Even n → Y.PosSemidef →
      Real.log n / (2 * Real.log (1 / r)) + C ≤ a → ∀ P, ValidP P → ∀ A ∈ P, ((Aᶜ).card : ℝ) ≤ η * n →
        hsN (partCE t α P (matchOut t 0 α n a Y)) ≤ D * hsN (haarCE t 0 α Y) := by
  obtain ⟨z₀, hz₀, hscalar⟩ := exists_scalar_bound hq hr hr1
  obtain ⟨s, η₀, hη₀, hsmall⟩ := exists_compNorm_le_pow hq t hz₀
  obtain ⟨η, C₀, hη, hη2, hC₀, hsum⟩ := hscalar η₀ hη₀
  obtain ⟨m, hm⟩ := exists_hsN_regionCE_le hq t
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hfac : (0 : ℝ) ≤ (t.factorial : ℝ) * C₀ := mul_nonneg (Nat.cast_nonneg _) hC₀.le
  refine ⟨min η η₀, (s : ℝ), 2 * ((t.factorial : ℝ) * C₀), 2 * m + 2, lt_min hη hη₀,
    mul_nonneg zero_le_two hfac, ?_⟩
  intro n a α _ _ Y hn heven hY ha P hP A hA hcard
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAη : ((Aᶜ).card : ℝ) ≤ η * n := hcard.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0)
  have hAη₀ : ((Aᶜ).card : ℝ) ≤ η₀ * n := hcard.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0)
  have hAm : m ≤ A.card := by
    have h1 : (A.card : ℝ) + ((Aᶜ).card : ℝ) = n := by
      rw [← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin]
    have h2 := mul_le_mul_of_nonneg_right hη2 hn0
    have h3 : 2 * (m : ℝ) + 2 ≤ n := by exact_mod_cast hn
    have h4 : (m : ℝ) ≤ A.card := by linarith only [h1, h2, h3, hAη]
    exact_mod_cast h4
  have hsa : s ≤ a := by
    have h1 := log_div_nonneg hr0 hr1 n
    have h2 : (s : ℝ) ≤ a := by linarith only [h1, ha]
    exact_mod_cast h2
  obtain ⟨T, rfl⟩ : ∃ T, a = s + T := Nat.exists_eq_add_of_le hsa
  have hT : (n : ℝ) * r ^ (2 * T) ≤ 1 := by
    refine mul_pow_le_one_of_log_le hr0 hr1 hn1 ?_
    rw [Nat.cast_add] at ha
    linarith only [ha]
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = refNorm Y := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθd]
    exact hsNorm_nonneg _
  have hbd : ∀ (T' : ℕ) (π : Equiv.Perm (Fin t)) (B : Finset (Fin n)), (B.card : ℝ) ≤ η₀ * n →
      compNorm π B (matchOut t 0 α n (s + T') Y) ≤ z₀ ^ B.card * θ := by
    intro T' π B hB
    rw [hθd]
    exact hsmall n α Y hn2 heven hY (s + T') π B (Nat.le_add_right s T') hB
  -- the components for one permutation of the copies
  have hπ : ∀ π : Equiv.Perm (Fin t),
      ∑ B ∈ Aᶜ.powerset, compNorm π B (matchOut t 0 α n (s + T) Y) ^ 2 ≤ C₀ * θ ^ 2 := by
    intro π
    rcases hθ0.eq_or_lt with h0 | hpos
    · have h : ∀ B ∈ Aᶜ.powerset, compNorm π B (matchOut t 0 α n (s + T) Y) ^ 2 = 0 := by
        intro B hB
        have hB1 : (B.card : ℝ) ≤ ((Aᶜ).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card (Finset.mem_powerset.1 hB))
        have h1 := hbd T π B (hB1.trans hAη₀)
        rw [← h0, mul_zero] at h1
        rw [le_antisymm h1 (burnIn_compNorm_nonneg π B _), zero_pow two_ne_zero]
      rw [Finset.sum_eq_zero h]
      exact mul_nonneg hC₀.le (sq_nonneg θ)
    · have hrec : CompRecursion q n fun T' B => compNorm π B (matchOut t 0 α n (s + T') Y) / θ := by
        intro T' B y ρ hy hρ h
        have h1 : ∀ B' : Finset (Fin n), B'.card ≤ 2 * B.card →
            compNorm π B' (matchOut t 0 α n (s + T') Y) ≤ (y ^ B'.card + ρ) * θ := fun B' hB' =>
          (div_le_iff₀ hpos).1 (h B' hB')
        have h2 := compNorm_layerAvg_le hq heven π B hy hρ hpos.le h1
        show compNorm π B (matchOut t 0 α n (s + T' + 1) Y) / θ ≤ _
        rw [div_le_iff₀ hpos, matchOut_succ]
        exact h2
      have h := hsum n (fun T' B => compNorm π B (matchOut t 0 α n (s + T') Y) / θ) hn2 heven
        (fun T' B => div_nonneg (burnIn_compNorm_nonneg π B _) hpos.le) hrec
        (fun T' B hB => (div_le_iff₀ hpos).2 (hbd T' π B hB)) T Aᶜ hT hAη
      have e : ∑ B ∈ Aᶜ.powerset, compNorm π B (matchOut t 0 α n (s + T) Y) ^ 2 =
          (∑ B ∈ Aᶜ.powerset, (compNorm π B (matchOut t 0 α n (s + T) Y) / θ) ^ 2) * θ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')]
      rw [e]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg θ)
  -- the twirl of the large block
  have h1 : hsN (partCE t α P (matchOut t 0 α n (s + T) Y)) ≤ hsN (regionCE t 0 α A (matchOut t 0 α n (s + T) Y)) := by
    have h := hsN_map_le (isCondExp_partCE t α hP.1) (regionCE t 0 α A (matchOut t 0 α n (s + T) Y))
    rwa [partCE_regionCE t α hP.1 hA (Finset.Subset.refl A)] at h
  have h2 := hm n α A hAm (matchOut t 0 α n (s + T) Y)
  have h3 : ∑ π : Equiv.Perm (Fin t), ∑ B ∈ Aᶜ.powerset, compNorm π B (matchOut t 0 α n (s + T) Y) ^ 2 ≤
      (t.factorial : ℝ) * (C₀ * θ ^ 2) := by
    refine (Finset.sum_le_sum fun π _ => hπ π).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h4 : θ ^ 2 ≤ hsN (haarCE t 0 α Y) := by
    rw [hθd, refNorm, hsNorm_sq]
    exact hsN_depol_univ_le (by omega) Y
  have h5 := mul_le_mul_of_nonneg_left h4 hfac
  linarith only [h1, h2, h3, h5]

/-- **The partition into single sites.** -/
theorem exists_hsN_singlesP_le {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) (hr1 : r < 1) (t : ℕ) :
    ∃ (C D : ℝ) (n₀ : ℕ), 0 ≤ D ∧ ∀ (n a : ℕ) (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), n₀ ≤ n → Even n → Y.PosSemidef →
      Real.log n / (2 * Real.log (1 / r)) + C ≤ a →
        hsN (partCE t α (singlesP n) (matchOut t 0 α n a Y)) ≤ D * hsN (haarCE t 0 α Y) := by
  obtain ⟨η, C, D, n₀, hη, hD, hL⟩ := exists_hsN_partCE_le_of_largeBlock hq hr hr1 t
  have hη1 : 0 < η / 3200 := div_pos hη (by norm_num)
  have hη2 : 0 < η / 4800 := div_pos hη (by norm_num)
  obtain ⟨a₀, ha₀⟩ := exists_hsN_partCE_matchOut_le_exp hq t hη1
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hη2 (by norm_num : (1 - 1 / 4000 : ℝ) < 1)
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  refine ⟨max C a₀ + 1 + i, D + Real.exp 2, max n₀ 1, add_nonneg hD (Real.exp_pos 2).le, ?_⟩
  intro n a α _ _ Y hn heven hY ha
  have hn₀ : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rcases (hsN_nonneg (haarCE t 0 α Y)).eq_or_lt with h0 | hH
  · have h := hsN_partCE_matchOut_le_start (k := t) α hq hn1 le_rfl a hY (validP_singlesP n)
    rw [← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  have hl := log_div_nonneg hr0 hr1 n
  have hC1 : C ≤ max C (a₀ : ℝ) := le_max_left _ _
  have hC2 : (a₀ : ℝ) ≤ max C (a₀ : ℝ) := le_max_right _ _
  have ha₀' : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg a₀
  have hia : i ≤ a := by
    have h : (i : ℝ) ≤ a := by linarith only [hl, hC2, ha₀', ha]
    exact_mod_cast h
  obtain ⟨s, rfl⟩ : ∃ s, a = s + i := ⟨a - i, (Nat.sub_add_cancel hia).symm⟩
  rw [Nat.cast_add] at ha
  have hs1 : Real.log n / (2 * Real.log (1 / r)) + C ≤ s := by linarith only [hC1, ha]
  have hs2 : a₀ ≤ s := by
    have h : (a₀ : ℝ) ≤ s := by linarith only [hl, hC2, ha]
    exact_mod_cast h
  have hηn : 0 ≤ η * n := mul_nonneg hη.le (Nat.cast_nonneg n)
  -- the bound for all partitions after `s` layers
  have hstart : ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n s Y)) ≤
      (D + Real.exp (1 - η * n / 1600 + crossPot P)) * hsN (haarCE t 0 α Y) := by
    intro P hP
    obtain ⟨B, hB, hmax⟩ := hP.exists_largest hn1
    rcases le_total ((Bᶜ).card : ℝ) (η * n) with h | h
    · exact (hL n s α Y hn₀ heven hY hs1 P hP B hB h).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) hH.le)
    · refine (ha₀ n s t hn1 hs2 le_rfl α Y hY P hP).trans (mul_le_mul_of_nonneg_right ?_ hH.le)
      have h1 := card_compl_le_sepRho hP hn1 hmax
      have h2 : sepRho P / 400 ≤ crossPot P := by
        unfold crossPot
        linarith only [potPhi_nonneg P]
      refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_left hD)
      linarith only [h, h1, h2, hηn]
  have key := hsN_partCE_matchOut_decay_add t α hq hn1 Y s hD hH hstart i (singlesP n) (validP_singlesP n)
  refine key.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hH.le)
  have h1 : crossPot (singlesP n) ≤ 3 * n := by
    linarith only [crossPot_le (validP_singlesP n) hn1, sepRho_le (singlesP n), hn1']
  have h2 : (1 - 1 / 4000 : ℝ) ^ i * crossPot (singlesP n) ≤ η / 4800 * (3 * n) :=
    mul_le_mul hi.le h1 (crossPot_nonneg _) hη2.le
  linarith only [h2]

/-- **The burn-in with the leading term `log n / (2 log (1/r))`**, for all numbers of copies up to `k`. -/
theorem exists_hsN_matchOut_le_two {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) (hr1 : r < 1) (k : ℕ) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n a t : ℕ, n₀ ≤ n → Even n → Real.log n / (2 * Real.log (1 / r)) + C ≤ a → t ≤ k →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef →
        hsN (matchOut t 0 α n a Y) ≤ (1 + 1) * hsN (haarCE t 0 α Y) := by
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  choose C D n₀ hD h using fun t : ℕ => exists_hsN_singlesP_le hq hr hr1 t
  obtain ⟨n₁, hn₁⟩ := exists_layerAvg_norm hq hr
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = ∑ t ∈ Finset.range (k + 1), |C t| := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = ∑ t ∈ Finset.range (k + 1), D t := ⟨_, rfl⟩
  have hD0 : 0 ≤ D' := by
    rw [hD']
    exact Finset.sum_nonneg fun t _ => hD t
  have hC0 : 0 ≤ C' := by
    rw [hC']
    exact Finset.sum_nonneg fun t _ => abs_nonneg (C t)
  have hpos : 0 < 2 * D' + 1 := by linarith only [hD0]
  -- the number of layers after which the distance from the global twirl is small
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 hpos) hr1
  have hp0 : 0 ≤ r ^ j := pow_nonneg hr0.le j
  have hp1 : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hp2 : (r ^ j) ^ 2 * (2 * D') ≤ 1 := by
    have h1 := (lt_div_iff₀ hpos).1 hj
    have h2 : (r ^ j) ^ 2 ≤ r ^ j := by nlinarith only [hp0, hp1]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg zero_le_two hD0)
    linarith only [h1, h3, hp0]
  refine ⟨C' + 2 + j, max (∑ t ∈ Finset.range (k + 1), n₀ t) (max n₁ (q ^ (2 * k) + 1)), ?_⟩
  intro n a t hn heven ha ht α _ _ Y hY
  have hmem : t ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le ht)
  have hn₀' : n₀ t ≤ n :=
    (Finset.single_le_sum (f := n₀) (fun i _ => Nat.zero_le (n₀ i)) hmem).trans ((le_max_left _ _).trans hn)
  have hn₁' : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnq : q ^ (2 * k) + 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hnq
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hCt : C t ≤ C' := by
    rw [hC']
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |C t|) (fun i _ => abs_nonneg (C i)) hmem)
  have hDt : D t ≤ D' := by
    rw [hD']
    exact Finset.single_le_sum (f := D) (fun i _ => hD i) hmem
  have hl := log_div_nonneg hr0 hr1 n
  have hja : 2 + j ≤ a := by
    have h1 : (2 : ℝ) + j ≤ a := by linarith only [hl, hC0, ha]
    exact_mod_cast h1
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 + j := ⟨a - (2 + j), by omega⟩
  have hb : Real.log n / (2 * Real.log (1 / r)) + C t ≤ b := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat] at ha
    linarith only [ha, hCt]
  have hH := hsN_nonneg (haarCE t 0 α Y)
  -- the single sites
  have h1 : hsN (partCE t α (singlesP n) (matchOut t 0 α n b Y)) ≤ D' * hsN (haarCE t 0 α Y) :=
    (h t n b α Y hn₀' heven hY hb).trans (mul_le_mul_of_nonneg_right hDt hH)
  -- two more layers
  have h2 : hsN (matchOut t 0 α n 2 (matchOut t 0 α n b Y)) ≤ 2 * D' * hsN (haarCE t 0 α Y) := by
    have h3 := hsN_matchOut_succ_le t α (k := k) (by omega : 1 ≤ q) ht hn1 (posSemidef_matchOut t 0 α b hY) 1
    have h4 : (q : ℝ) ^ (2 * k) / (n : ℝ) ^ 1 ≤ 1 := by
      rw [pow_one]
      refine (div_le_one hn0).2 ?_
      exact_mod_cast (Nat.le_succ _).trans hnq
    have h5 : (1 + (q : ℝ) ^ (2 * k) / (n : ℝ) ^ 1) * hsN (partCE t α (singlesP n) (matchOut t 0 α n b Y)) ≤
        2 * hsN (partCE t α (singlesP n) (matchOut t 0 α n b Y)) :=
      mul_le_mul_of_nonneg_right (by linarith only [h4]) (hsN_nonneg _)
    have h6 : hsN (matchOut t 0 α n 2 (matchOut t 0 α n b Y)) ≤
        2 * hsN (partCE t α (singlesP n) (matchOut t 0 α n b Y)) := h3.trans h5
    linarith only [h1, h6]
  -- the distance from the global twirl
  have h3 := hsN_matchOut_sub_haarCE_le_of_layer (hn₁ n hn₁' t 0 α) j (matchOut t 0 α n 2 (matchOut t 0 α n b Y))
  rw [haarCE_matchOut, haarCE_matchOut] at h3
  have h4 := hsN_pythagoras (isCondExp_haarCE t 0 α)
    (matchOut t 0 α n j (matchOut t 0 α n 2 (matchOut t 0 α n b Y)))
  rw [haarCE_matchOut, haarCE_matchOut, haarCE_matchOut] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (r ^ j))
  have h6 := mul_le_mul_of_nonneg_right hp2 hH
  rw [matchOut_add t 0 α (b + 2) j Y, matchOut_add t 0 α b 2 Y, h4]
  linarith only [h3, h5, h6]

end StrongKDesign.MatchWeak

end
