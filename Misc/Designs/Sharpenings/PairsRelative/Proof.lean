import Designs.Weak.Relative.SecondMoments.Architectures
import Misc.Designs.Sharpenings.PairsRelative.Count
import Misc.Designs.Sharpenings.PairsRelative.Statement

/-!
# Random pairs, relative error, at the sharp rate

## Main result

* `relativeDesignPairsSharp`: `c n log (n/ε)` gates on independent uniformly random pairs of sites are a relative
  `ε`-approximate `2`-design, for every `c > (q² + 1)/(2 (q² - 1))` and `n ≥ n₀(q, c)`.

## Proof

The sign kernel of a circuit is a mean over the process on signed partitions, so for random pairs it is given by the
powers of `pairMean`. A circuit that leaves the sites `U` untouched costs a factor `λ^|U|` in the completely positive
order (`momentLe_of_kernel`). These sites are parts of their own at the end of the process, so `λ^|U|` is at most
`λ^(2 (parts - 1))`, and both sides of the relative error follow from the bound on the mean of `(1 + a)^(parts - 1)`
in `exists_powParts_le`.
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

open private tilt tilt_mono tilt_const_mul tilt_add tilt_h mean_tilt mean_mul_const oneG den_pos kernel_eq from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private isCPMap_sum IsCPMap.smul IsCPMap.add isCPMap_mpMap mpMap_sub mpMap_smul mpMap_sum mem_untouched
  touched_gateList from Designs.Weak.Relative.SecondMoments.ChannelComparison
open private BlockEquilibration.schedMoment_comm_siteE from Designs.TwoCopies.ConnectedBlocks.MomentChain

variable {n q : ℕ}

/-! ## From the sign kernel to the channel, with the untouched sites -/

private theorem siteE_comm_schedMoment (hq : 2 ≤ q) (S : List (Edge n)) (k : Fin n) :
    siteE k ∘ₗ schedMoment (gateList S) = (schedMoment (gateList S) ∘ₗ siteE k : OpMap n q) := by
  by_cases h : k ∈ untouched S
  · refine (BlockEquilibration.schedMoment_comm_siteE hq _ fun e he => ?_).symm
    simp only [gateList, List.mem_reverse, List.mem_map] at he
    obtain ⟨e, he, rfl⟩ := he
    have := mem_untouched.1 h e he
    exact ⟨this.1.symm, this.2.symm⟩
  · rw [siteE_schedMoment hq (touched_gateList h), schedMoment_siteE hq (touched_gateList h)]

private theorem allTwirl_comp_schedMoment (hq : 2 ≤ q) (S : List (Edge n)) :
    allTwirl n q ∘ₗ schedMoment (gateList S) = mpMap fun σ τ => schedKernel q (gateList S) σ τ := by
  rw [← schedMoment_comp_allTwirl hq, allTwirl]
  induction List.finRange n with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldr_cons, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, siteE_comm_schedMoment hq,
      LinearMap.comp_assoc]

/-- **The upper side from the sign kernel**, with a factor `λ = q² (q² + 1)/2` for each untouched site. -/
theorem momentLe_of_kernel (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) {b : ℝ}
    (h : ∀ σ τ : Config n, parity σ = parity τ →
      X.mean (fun S => twirlConst q ^ (untouched S).card * schedKernel q (gateList S) σ τ) ≤ b * sectorWeight q τ) :
    X.MomentLe q b := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 := isCPMap_sum univ fun ω _ =>
    IsCPMap.smul (isCPMap_twirl_sub hq (X.sched ω)) (X.prob_nonneg ω)
  have h2 : IsCPMap (mpMap fun σ τ => b * sectorKernel (q : ℝ) σ τ -
      X.mean fun S => twirlConst q ^ (untouched S).card * schedKernel q (gateList S) σ τ : OpMap n q) := by
    refine isCPMap_mpMap hq fun σ τ => sub_nonneg.2 ?_
    unfold sectorKernel
    split_ifs with hst
    · exact h σ τ hst
    · simp only [BlockEquilibration.sched_parity hq' _ hst, mul_zero, RandomSchedule.mean_const, le_refl]
  rw [momentLe_iff hn hq]
  convert IsCPMap.add h1 h2 using 1
  simp only [allTwirl_comp_schedMoment hq, smul_sub, sum_sub_distrib, mpMap_smul, mpMap_sum, RandomSchedule.channel,
    ← mpMap_sub, haarMap, RandomSchedule.mean]
  abel

/-! ## The process of a circuit of random pairs -/

private theorem mean_randomEdges_tilt (Q : ℝ) (G : SLab n → ℝ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1)
    (T : ℕ) (X : SLab n) :
    (randomEdges (unifW n) h0 h1 T).mean (fun S => tilt Q G S X) = (pairMean Q)^[T] G X := by
  induction T generalizing X with
  | zero => exact RandomSchedule.mean_concat_nil _
  | succ T ih =>
    have e : ∀ e : Edge n, (randomEdges (unifW n) h0 h1 T).mean (fun S => tilt Q G (e :: S) X) =
        gateMean Q ((pairMean Q)^[T] G) e X := fun e => by
      simp only [tilt, gateMean]
      split_ifs
      · exact ih X
      · simp only [RandomSchedule.mean_add, RandomSchedule.mean_const_mul, ih]
    rw [Function.iterate_succ_apply', randomEdges, List.replicate_succ, RandomSchedule.mean_concat_cons]
    exact sum_congr rfl fun e' _ => congrArg _ (e e')

/-- The sites that no gate touches stay parts of their own. -/
private theorem tilt_mono_untouched {Q : ℝ} (hQ : 1 < Q) {G G' : SLab n → ℝ} (U : Finset (Fin n)) (s : ℝ)
    (h : ∀ Y : SLab n, Y.sgn = s → (∀ k ∈ U, ∀ i, Y.l i = Y.l k → i = k) → G Y ≤ G' Y) (S : List (Edge n)) :
    U ⊆ untouched S → ∀ X : SLab n, X.sgn = s → (∀ k ∈ U, ∀ i, X.l i = X.l k → i = k) →
      tilt Q G S X ≤ tilt Q G' S X := by
  have hη0 := (zero_lt_eta hQ).le
  have hη1 := (eta_lt_one' hQ).le
  induction S with
  | nil => exact fun _ X h1 h2 => h X h1 h2
  | cons e S ih =>
    intro hU X h1 h2
    have hU' : U ⊆ untouched S := fun k hk =>
      mem_untouched.2 fun e' he' => mem_untouched.1 (hU hk) e' (List.mem_cons_of_mem _ he')
    have hUe : ∀ k ∈ U, k ≠ e.1.1 ∧ k ≠ e.1.2 := fun k hk =>
      have := mem_untouched.1 (hU hk) e List.mem_cons_self
      ⟨this.1.symm, this.2.symm⟩
    have hUl : ∀ k ∈ U, X.l k ≠ X.l e.1.1 ∧ X.l k ≠ X.l e.1.2 := fun k hk =>
      ⟨fun h => (hUe k hk).1 (h2 k hk _ h.symm).symm, fun h => (hUe k hk).2 (h2 k hk _ h.symm).symm⟩
    have hmove : ∀ i j : Fin n, (∀ k ∈ U, k ≠ i ∧ X.l k ≠ X.l j) →
        ∀ k ∈ U, ∀ m, (X.move i (X.l j)).l m = (X.move i (X.l j)).l k → m = k := by
      intro i j hij k hk m hm
      obtain ⟨hki, hkj⟩ := hij k hk
      by_cases h : m = i
      · subst h
        simp only [SLab.move, Function.update_self, Function.update_of_ne hki] at hm
        exact absurd hm.symm hkj
      · simp only [SLab.move, Function.update_of_ne h, Function.update_of_ne hki] at hm
        exact h2 k hk m hm
    simp only [tilt]
    split_ifs with hab
    · exact ih hU' X h1 h2
    · have g1 := ih hU' (X.merge (X.l e.1.1) (X.l e.1.2)) (by rw [SLab.sgn_merge X hab]; exact h1) fun k hk m hm => by
        obtain ⟨h3, h4⟩ := hUl k hk
        simp only [SLab.merge, h3, ite_false] at hm
        split_ifs at hm with h5
        · exact absurd hm.symm h4
        · exact h2 k hk m hm
      have g2 := ih hU' (X.move e.1.1 (X.l e.1.2)) h1 (hmove _ _ fun k hk => ⟨(hUe k hk).1, (hUl k hk).2⟩)
      have g3 := ih hU' (X.move e.1.2 (X.l e.1.1)) h1 (hmove _ _ fun k hk => ⟨(hUe k hk).2, (hUl k hk).1⟩)
      gcongr

/-- The final bound, with the untouched sites. -/
private theorem final_le {Q lam : ℝ} (hQ : 2 ≤ Q) (hl : 1 ≤ lam) (hn : 2 ≤ n) (σ : Config n) (U : Finset (Fin n))
    (Y : SLab n) (hY : parity σ = Y.sgn) (hU : ∀ k ∈ U, ∀ i, Y.l i = Y.l k → i = k) :
    lam ^ U.card * (sectorMass n Q Y.sgn * Y.g σ) ≤ powParts Q (16 * lam ^ 2 - 1) Y := by
  have hQ1 : 1 < Q := by linarith only [hQ]
  have h1 := Y.one_le_parts (show 1 ≤ n by omega)
  have hh := Y.h_nonneg hQ1
  have hUp : U.card ≤ Y.parts := by
    rw [← card_image_of_injOn (f := Y.l) (s := U) fun a _ b hb hab => hU b hb a hab]
    exact card_le_card (image_subset_image (subset_univ _))
  unfold powParts
  rw [add_sub_cancel]
  rcases Nat.lt_or_ge Y.parts 2 with h2 | h2
  · have hp : Y.parts = 1 := by omega
    have hU0 : U = ∅ := by
      by_contra hne
      obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 hne
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨s, hs⟩ := exists_ne k
      exact hs (hU k hk s (card_le_one.1 hp.le _ (mem_image_of_mem _ (mem_univ _)) _
        (mem_image_of_mem _ (mem_univ _))))
    rw [SLab.base_one hQ1 Y hp σ hY, hp, hU0]
    simp
  obtain ⟨j, hj⟩ : ∃ j, Y.parts = j + 2 := ⟨Y.parts - 2, by omega⟩
  have hS : sectorMass n Q Y.sgn ≤ 1 := by
    rw [SLab.sectorMass_eq hQ1 Y.sgn_cases]
    have h3 : Q⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hQ1.le)
    have h4 : 0 ≤ Q⁻¹ ^ n := by positivity
    rcases Y.sgn_cases with h | h <;> rw [h] <;> linarith only [h3, h4]
  have hg : Y.g σ ≤ 4 ^ Y.parts * Y.h Q := by
    refine (Y.g_le_pow_mul_h hQ1 σ).trans (mul_le_mul_of_nonneg_right ?_ hh)
    refine pow_le_pow_left₀ (div_nonneg (by linarith only [hQ]) (by linarith only [hQ])) ?_ _
    rw [div_le_iff₀ (by linarith only [hQ])]
    linarith only [hQ]
  have h5 := (mul_le_of_le_one_left (Y.g_nonneg σ) hS).trans hg
  have h6 : lam ^ U.card ≤ lam ^ (2 * (j + 1)) := pow_le_pow_right₀ hl (by omega)
  have h7 : (4 : ℝ) ^ Y.parts ≤ 4 ^ (2 * (j + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8 : 0 ≤ sectorMass n Q Y.sgn * Y.g σ :=
    mul_nonneg (sum_nonneg fun y _ => (piWeight_pos hQ1 y).le) (Y.g_nonneg σ)
  calc lam ^ U.card * (sectorMass n Q Y.sgn * Y.g σ)
      ≤ lam ^ (2 * (j + 1)) * (4 ^ (2 * (j + 1)) * Y.h Q) :=
        mul_le_mul h6 (h5.trans (mul_le_mul_of_nonneg_right h7 hh)) h8 (by positivity)
    _ = (16 * lam ^ 2) ^ (Y.parts - 1) * Y.h Q := by
        rw [hj, show j + 2 - 1 = j + 1 by omega, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
        congr 2
        ring

/-! ## The theorem -/

/-- **Relative `2`-designs from random pairs at the sharp rate**, `c n log (n/ε)` gates. -/
theorem relativeDesignPairsSharp : RelativeDesignPairsSharp := by
  intro q _ c hq hc
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith only [hq']
  set lam := twirlConst q with hlam
  have hl : 1 ≤ lam := by
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
    rw [hlam, twirlConst]
    nlinarith only [h4]
  have ha : 1 ≤ 16 * lam ^ 2 - 1 := by nlinarith only [hl]
  obtain ⟨n₀, H⟩ := exists_powParts_le hq' hc ha
  refine ⟨max n₀ 2, fun n hn ε T h0 h1 hε hε1 hT => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hdev := H n ((le_max_left _ _).trans hn) ε T hε hε1 hT
  set X := randomEdges (unifW n) h0 h1 T with hX
  refine (isRelativeDesign_scheduleLaw_iff (by omega) _ 2 ε).2
    ((moment_iff_weakRelLe (q := q) (by omega) _ ε).1 ⟨?_, ?_⟩)
  · -- the lower side
    refine momentGe_of_kernel (by omega) hq X (onePartProb q) (fun S σ τ h => onePartProb_mul_le hq1 S h)
      (fun S hS τ => ?_) fun τ => ?_
    · obtain ⟨k, hk⟩ := hS
      have hk := mem_untouched.1 hk
      exact onePartProb_eq_zero _ hn2 (fun e he => ⟨(hk e he).1.symm, (hk e he).2.symm⟩) τ
    have hD := den_pos hq1 τ
    have h2 : (pairMean q)^[T] (fun Y : SLab n => 2 * Y.h q + -1 * powParts q (16 * lam ^ 2 - 1) Y) (SLab.init τ) ≤
        (pairMean q)^[T] (oneG q) (SLab.init τ) := by
      refine (pairMean_monotone hq').iterate T (fun Y => ?_) _
      have hY := Y.h_nonneg hq1
      have hp := Y.one_le_parts (show 1 ≤ n by omega)
      unfold oneG powParts
      split_ifs with h
      · rw [h, Nat.sub_self, pow_zero]
        linarith only
      · have h3 : (2 : ℝ) ≤ (1 + (16 * lam ^ 2 - 1)) ^ (Y.parts - 1) := by
          calc (2 : ℝ) ≤ (1 + (16 * lam ^ 2 - 1)) ^ 1 := by linarith only [ha]
            _ ≤ _ := pow_le_pow_right₀ (by linarith only [ha]) (by omega)
        have h4 := mul_le_mul_of_nonneg_right h3 hY
        linarith only [h4]
    rw [iterate_add_mul, iterate_h hn2 hq'] at h2
    have h3 := hdev (SLab.init τ)
    have h4 : X.mean (fun S => onePartProb q S τ) =
        (pairMean q)^[T] (oneG q) (SLab.init τ) / (2 ^ n * piWeight q τ) := by
      simp only [onePartProb, div_eq_mul_inv, mean_mul_const]
      rw [hX, mean_randomEdges_tilt]
    rw [h4, le_div_iff₀ hD, ← SLab.init_h]
    linarith only [h2, h3]
  · -- the upper side
    refine momentLe_of_kernel (by omega) hq X fun σ τ h => ?_
    have hD := den_pos hq1 τ
    have hs := sectorWeight_pos hq1 τ
    have h2 : ∀ S : List (Edge n), lam ^ (untouched S).card * schedKernel q (gateList S) σ τ *
        ((sectorWeight q τ)⁻¹ * (2 ^ n * piWeight q τ)) ≤
          tilt q (powParts q (16 * lam ^ 2 - 1)) S (SLab.init τ) := by
      intro S
      have h3 := tilt_mono_untouched hq1 (untouched S) (parity τ)
        (G := fun Y => lam ^ (untouched S).card * (sectorMass n q (parity τ) * Y.g σ))
        (G' := powParts q (16 * lam ^ 2 - 1)) (fun Y hY hU => by
          have := final_le hq' hl hn2 σ (untouched S) Y (h.trans hY.symm) hU
          rwa [hY] at this) S (Subset.refl _) (SLab.init τ) (SLab.init_sgn τ) fun k _ i hi => hi
      rw [tilt_const_mul, kernel_eq hq1] at h3
      refine le_trans (le_of_eq ?_) h3
      unfold gateList
      ring
    have h3 := X.mean_mono h2
    rw [mean_mul_const, hX, mean_randomEdges_tilt] at h3
    have h4 := h3.trans (hdev (SLab.init τ))
    rw [SLab.init_h, ← mul_assoc] at h4
    have h5 := le_of_mul_le_mul_right h4 hD
    rwa [← div_eq_mul_inv, div_le_iff₀ hs] at h5

end StrongDesign

end
