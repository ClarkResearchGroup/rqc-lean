import Designs.TwoCopies.ConflictCounts.Conflicts
import Designs.TwoCopies.ConflictCounts.Tail
import Designs.TwoCopies.ConflictCounts.WallCost
import Designs.TwoCopies.Criteria.CriteriaProof
import Designs.TwoCopies.WeightFunction.CutConstants
import Results.Strong.Additive.SecondMoments.Criteria

/-!
# Strong 2-designs from independent random blocks: proofs

Proofs of the statements of `Designs/TwoCopies/ConflictCounts/BlockCriterionStatement.lean`, and of `BlockCriterion` and
`InfluenceTime` (`Results/Strong/Additive/SecondMoments/Criteria.lean`).

## Main results

* `blockCriterion`, `blockCriterionTypical`: the criterion for independent random blocks, for the random circuit and for
  one sampled schedule.
* `wallBlocks`, `sweepBoundary`, `randomEdgeBoundary`: the special cases.
* `influenceTime`: the 2-design time is the time in which a local operator spreads to every site, up to a logarithm.
-/

open Finset

noncomputable section

namespace StrongDesign

open RandomSchedule

variable {n q : ℕ}

/-! ## Blocks with a lower bound on the cost -/

theorem le_mean_of_forall (B : RandomSchedule n) {f : List (Edge n) → ℝ} {β : ℝ}
    (h : ∀ ω, B.prob ω ≠ 0 → β ≤ f (B.sched ω)) : β ≤ B.mean f := by
  have h1 : β = ∑ ω, B.prob ω * β := by rw [← Finset.sum_mul, B.sum_prob, one_mul]
  rw [h1]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h0 : B.prob ω = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h ω h0) (B.prob_nonneg ω)

theorem minCharge_eq_zero (g : ℕ → ℝ) (S : List (Edge n)) (A : Finset (Fin n)) (h : ∀ e ∈ S, ¬ IsConflict A e) :
    minCharge g S A = 0 := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    simp only [minCharge, ite_eq_right (h e (by simp))]
    exact ih fun e' he' => h e' (by simp [he'])

theorem crossesCuts_of_charges {g : ℕ → ℝ} {β : ℝ} {B : RandomSchedule n} (h : B.Charges g β) : B.CrossesCuts β := by
  classical
  intro A hA hAu
  refine (h A fun h0 => h0.elim hA.ne_empty hAu).1.trans (B.mean_mono fun S => ?_)
  split_ifs with hS
  · exact min_le_left _ _
  · push Not at hS
    rw [minCharge_eq_zero g S A hS]
    exact min_le_right _ _

/-! ## The averaged bounds -/

/-- The voter part of the bound for the schedule `S`. -/
def voterPart (q : ℕ) (S : List (Edge n)) : ℝ := ∑ y, Coins.ex q S {y} Coins.notAbs

/-- The partition part of the bound for the schedule `S`. -/
def classPart (q : ℕ) (S : List (Edge n)) : ℝ := sameVal (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) S ⊥

theorem voterPart_nonneg (S : List (Edge n)) : 0 ≤ voterPart q S :=
  Finset.sum_nonneg fun y _ => Coins.ex_nonneg q S {y} fun D => by unfold Coins.notAbs; split_ifs <;> norm_num

theorem classPart_nonneg (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Edge n)) : 0 ≤ classPart q S := by
  obtain ⟨h0, h1⟩ := sameVal_rate_bounds hq
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  unfold classPart
  generalize (⊥ : Setoid (Fin n)) = t
  induction S generalizing t with
  | nil =>
    simp only [sameVal]
    have : (1 : ℝ) ≤ BlockEquilibration.numClasses t := by exact_mod_cast BlockEquilibration.numClasses_pos t
    linarith only [this]
  | cons e S ih =>
    simp only [sameVal]
    exact add_nonneg (mul_nonneg (by linarith only [h1]) (ih _))
      (mul_nonneg h0 (div_nonneg (add_nonneg (ih _) (ih _)) zero_le_two))

/-- A mixed pair for one fixed schedule, from the influence criterion. -/
theorem advantage_mixed_le_voterPart [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Edge n)) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    StrongDesign.advantage S.get Q₁ Q₂ x ≤ 5 / 3 * (((n : ℝ) - 1) * voterPart q S) := by
  have h := (RandomSchedule.fixed S).advantage_mixed_le_voter hq hn Q₁ Q₂ hQ x
  unfold RandomSchedule.advantage at h
  simp only [mean_fixed] at h
  exact h

section Averages

variable {g : ℕ → ℝ} {β L : ℝ} {Bs : List (RandomSchedule n)} {R : ℕ}

theorem mean_voterPart_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hg : ∀ k, 1 ≤ k → k < n → 1 ≤ g k) (hβ : 0 ≤ β)
    (hR : R ≤ countBlocks (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      β ≤ B.mean (fun S => min 1 (minCharge g S A))) Bs)
    (h : 8 * ∑ k ∈ Finset.Ico 1 n, 1 / g k + 18 * L ≤ β * R) :
    (concat Bs).mean (voterPart q) ≤ n * Real.exp (-L) ^ 2 := by
  have hG : 0 ≤ ∑ k ∈ Finset.Ico 1 n, 1 / g k := Finset.sum_nonneg fun k hk => by
    have := hg k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
    positivity
  unfold voterPart
  rw [mean_sum]
  refine (Finset.sum_le_sum fun y _ => mean_concat_notAbs_le_charge hg hq hn hβ Bs R hR y).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg n)
  push_cast
  linarith only [h, hG]

theorem same_rate (hq : 2 ≤ q) : 1 / 18 ≤ ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) ∧
    ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) ≤ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hq', mul_nonneg (sub_nonneg.2 hq') (sub_nonneg.2 hq')]
  · rw [div_le_one (by positivity)]
    nlinarith only [hq']

theorem connectivity_exp (hq : 2 ≤ q) (hn : 2 ≤ n) (hβ : 0 ≤ β)
    (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts β) Bs) (h : 18 * L ≤ β * R) :
    ((n : ℝ) - 1) * (1 - β * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)))) ^ R ≤ 2 * n * Real.exp (-L) := by
  obtain ⟨r0, r1⟩ := same_rate hq
  set r := ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 0 ≤ (1 - β * r) ^ R ∧ (1 - β * r) ^ R ≤ Real.exp (-L) := by
    rcases Nat.eq_zero_or_pos R with rfl | hpos
    · have hL : L ≤ 0 := by simp at h; linarith only [h]
      simp [hL]
    · obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hpos.trans_le hR)
      have hβ1 := le_one_of_crossesCuts hn hB
      have hb : 0 ≤ 1 - β * r := by nlinarith only [hβ1, hβ, r0, r1]
      refine ⟨pow_nonneg hb R, (pow_le_pow_left₀ hb (Real.one_sub_le_exp_neg (β * r)) R).trans ?_⟩
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h3 : β * R * (1 / 18) ≤ β * R * r := mul_le_mul_of_nonneg_left r0 (by positivity)
      nlinarith only [h3, h]
  have h4 := Real.exp_pos (-L)
  calc ((n : ℝ) - 1) * (1 - β * r) ^ R ≤ (2 * n) * (1 - β * r) ^ R :=
        mul_le_mul_of_nonneg_right (by linarith only [hn']) hpow.1
    _ ≤ 2 * n * Real.exp (-L) := mul_le_mul_of_nonneg_left hpow.2 (by linarith only [hn'])

theorem mean_classPart_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hβ : 0 ≤ β)
    (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts β) Bs) (h : 18 * L ≤ β * R) :
    (concat Bs).mean (classPart q) ≤ 2 * n * Real.exp (-L) := by
  obtain ⟨h0, h1⟩ := sameVal_rate_bounds hq
  have hf := mean_concat_sameVal_le_of_crossesCuts hn h0 h1 hβ Bs hR
  rw [rate_eq] at hf
  exact hf.trans (connectivity_exp hq hn hβ hR h)

theorem mean_classPart_reverse_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hβ : 0 ≤ β)
    (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts β) Bs) (h : 18 * L ≤ β * R) :
    (concat Bs).mean (fun S => classPart q S.reverse) ≤ 2 * n * Real.exp (-L) := by
  obtain ⟨h0, h1⟩ := sameVal_rate_bounds hq
  have hb := mean_concat_rev_sameVal_le_of_crossesCuts hn h0 h1 hβ Bs hR
  rw [rate_eq, mean_rev] at hb
  exact hb.trans (connectivity_exp hq hn hβ hR h)

end Averages

/-! ## The criterion -/

private theorem two_mul_exp_neg_log (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    2 * (n : ℝ) * Real.exp (-Real.log (2 * n / ε)) = ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- Proof of `BlockCriterion`: `connectivityTheorem` for two queries in the same direction, and the influence criterion
with the tail lemma for a mixed pair. -/
theorem blockCriterion : BlockCriterion := by
  intro n q _ hq hn g β ε Bs R hg hβ hε hε1 hR h Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp := two_mul_exp_neg_log hn hε
  set z := Real.exp (-Real.log (2 * n / ε))
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hcut := hR.trans (countBlocks_mono (fun B hB => crossesCuts_of_charges hB) Bs)
    have hG : 0 ≤ ∑ k ∈ Finset.Ico 1 n, 1 / g k := Finset.sum_nonneg fun k hk => by
      have := hg k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
      positivity
    refine (connectivityTheorem n q hq hn Bs R β hβ hcut Q₁ Q₂ hQ α x).trans ?_
    exact (connectivity_exp hq hn hβ hcut (by linarith only [h, hG])).trans_eq hexp
  · have hv := mean_voterPart_le hq hn hg hβ
      (hR.trans (countBlocks_mono (fun B hB A hA => (hB A hA).1) Bs)) h
    unfold voterPart at hv
    rw [mean_sum] at hv
    refine ((concat Bs).advantage_mixed_le_voter hq hn Q₁ Q₂ hQ x).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hv (by linarith only [hn'] : (0 : ℝ) ≤ n - 1)
    have h2 : ((n : ℝ) - 1) * (n * z ^ 2) ≤ ε ^ 2 / 4 := by
      have e : ε ^ 2 / 4 = n * (n * z ^ 2) := by rw [← hexp]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    nlinarith only [h1, h2, hε, hε1]

open Classical in
/-- Proof of `BlockCriterionTypical`. -/
theorem blockCriterionTypical : BlockCriterionTypical := by
  intro n q _ hq hn g β ε δ Bs R hg hβ hε hε1 hδ hδ1 hR h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hεδ : 0 < ε * δ := mul_pos hε hδ
  have hG : 0 ≤ ∑ k ∈ Finset.Ico 1 n, 1 / g k := Finset.sum_nonneg fun k hk => by
    have := hg k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
    positivity
  have hcut := hR.trans (countBlocks_mono (fun B hB => crossesCuts_of_charges hB) Bs)
  have a1 := mean_voterPart_le hq hn hg hβ (hR.trans (countBlocks_mono (fun B hB A hA => (hB A hA).1) Bs)) h
  have b1 := mean_classPart_le (L := Real.log (8 * n / (ε * δ))) hq hn hβ hcut
    (by linarith only [h, hG])
  have b2 := mean_classPart_reverse_le (L := Real.log (8 * n / (ε * δ))) hq hn hβ hcut
    (by linarith only [h, hG])
  have hval : 2 * (n : ℝ) * Real.exp (-Real.log (8 * n / (ε * δ))) = ε * δ / 4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    norm_num
  rw [hval] at b1 b2
  have a2 : 2 * (n : ℝ) * (concat Bs).mean (voterPart q) ≤ ε * δ / 4 := by
    refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans ?_
    set z := Real.exp (-Real.log (8 * n / (ε * δ)))
    have e : 2 * (n : ℝ) * (n * z ^ 2) = (ε * δ / 4) ^ 2 / 2 := by rw [← hval]; ring
    have h1 : ε * δ ≤ 1 := (mul_le_mul hε1 hδ1 hδ.le zero_le_one).trans_eq (one_mul 1)
    rw [e]
    nlinarith only [h1, hεδ]
  have key : ∀ S : List (Edge n), (if IsStrongTwoDesign q S ε then (0 : ℝ) else 1) ≤
      ε⁻¹ * (2 * n * voterPart q S + (classPart q S + classPart q S.reverse)) := by
    intro S
    have p1 := voterPart_nonneg (q := q) S
    have p2 := mul_nonneg (by linarith only [hn'] : (0 : ℝ) ≤ n) p1
    have p3 := classPart_nonneg hq hn S
    have p4 := classPart_nonneg hq hn S.reverse
    split_ifs with hS
    · positivity
    · by_contra hlt
      rw [not_le, inv_mul_lt_iff₀ hε, mul_one] at hlt
      refine hS fun Q₁ Q₂ α _ _ x => ?_
      by_cases hQ : Q₁.forward = Q₂.forward
      · have h1 : StrongDesign.advantage S.get Q₁ Q₂ x ≤ classPart q (lastSched Q₂ S) :=
          advantage_same_le_sameVal hq hn S Q₁ Q₂ hQ x
        refine h1.trans ?_
        cases Q₂ <;> simp only [lastSched] <;> linarith only [p2, p3, p4, hlt]
      · refine (advantage_mixed_le_voterPart hq hn S Q₁ Q₂ hQ x).trans ?_
        linarith only [p1, p2, p3, p4, hlt]
  refine (RandomSchedule.mean_mono _ key).trans ?_
  rw [mean_const_mul, mean_add, mean_const_mul, mean_add, inv_mul_le_iff₀ hε]
  linarith only [a2, b1, b2, hεδ]

/-! ## Special cases -/

/-- Proof of `WallBlocks`. -/
theorem wallBlocks : WallBlocks := by
  intro n q _ hq hn f ε Bs R hf hε hε1 hR h Q₁ Q₂ α _ _ x
  obtain ⟨g, hg, hsum, hch⟩ := exists_profile n hn f hf
  refine blockCriterion n q hq hn g (Real.log 2) ε Bs R hg (Real.log_nonneg (by norm_num)) hε hε1
    (hR.trans (countBlocks_mono (fun B hB A hA => ?_) Bs)) (by linarith only [h, hsum]) Q₁ Q₂ α x
  exact ⟨le_mean_of_forall B fun ω hω => (hch _ (hB ω hω) A hA).1,
    le_mean_of_forall B fun ω hω => (hch _ (hB ω hω) A hA).2⟩

private theorem min_card_bounds {A : Finset (Fin n)} (hA : ¬ Absorbed A) :
    1 ≤ min A.card (n - A.card) ∧ min A.card (n - A.card) ≤ n / 2 := by
  have := not_absorbed_card hA
  omega

/-- Proof of `SweepBoundary`. -/
theorem sweepBoundary : SweepBoundary := by
  intro n q _ G _ hq hn Δ b ε Bs R hΔ hb hbd hε hε1 hR h Q₁ Q₂ α _ _ x
  have hw : ∀ S : List (Edge n), CoversG G S → ∀ A : Finset (Fin n), ¬ Absorbed A →
      b (min A.card (n - A.card)) ≤ Δ * (wallCost S A : ℝ) := fun S hS A hA =>
    (hbd A hA).trans (by exact_mod_cast boundary_le_wallCost G Δ hΔ S hS A hA)
  by_cases hΔ0 : Δ = 0
  · -- no block can fire: the count is zero
    have hR0 : R = 0 := by
      by_contra hR0
      obtain ⟨B, hB⟩ := exists_of_countBlocks_pos ((Nat.pos_of_ne_zero hR0).trans_le hR)
      obtain ⟨ω, hω⟩ : ∃ ω, B.prob ω ≠ 0 := by
        by_contra hall
        push Not at hall
        have := B.sum_prob
        simp [hall] at this
      have hA := not_absorbed_singleton hn (⟨0, by omega⟩ : Fin n)
      have h1 := hw _ (hB ω hω) _ hA
      have h2 := hb.1 _ (min_card_bounds hA).1 (min_card_bounds hA).2
      rw [hΔ0] at h1
      simp only [Nat.cast_zero, zero_mul] at h1
      linarith only [h1, h2]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hL : 0 < Real.log (2 * n / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith only [hε1, hn'])
    rw [hR0, hΔ0] at h
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add] at h
    linarith only [h, hL]
  have hΔp : (0 : ℝ) < Δ := by exact_mod_cast Nat.pos_of_ne_zero hΔ0
  have hf : AdmissibleF n fun s => max 1 (b s / Δ) :=
    ⟨fun s _ _ => le_max_left _ _, fun s t h1 h2 h3 =>
      max_le_max le_rfl (div_le_div_of_nonneg_right (hb.2 s t h1 h2 h3) hΔp.le)⟩
  refine wallBlocks n q hq hn _ ε Bs R hf hε hε1 (hR.trans (countBlocks_mono (fun B hB ω hω A hA => ?_) Bs)) ?_
    Q₁ Q₂ α x
  · have h1 := hw _ (hB ω hω) A hA
    have h2 := hb.1 _ (min_card_bounds hA).1 (min_card_bounds hA).2
    refine max_le ?_ (by rw [div_le_iff₀ hΔp]; linarith only [h1])
    have h3 : 0 < wallCost (B.sched ω) A := by
      by_contra h0
      have h4 : wallCost (B.sched ω) A = 0 := by omega
      rw [h4] at h1
      simp only [Nat.cast_zero, mul_zero] at h1
      linarith only [h1, h2]
    exact_mod_cast h3
  · have h1 : sigmaF n (fun s => max 1 (b s / Δ)) ≤ Δ * sigmaF n b := by
      unfold sigmaF
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨s1, s2⟩ := Finset.mem_Icc.1 hs
      have hbs : 0 < b s := by linarith only [hb.1 s s1 s2]
      calc 1 / max 1 (b s / Δ) ≤ 1 / (b s / Δ) := one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
        _ = Δ * (1 / b s) := by field_simp
    linarith only [h, h1]

/-- Proof of `RandomEdgeBoundary`. -/
theorem randomEdgeBoundary : RandomEdgeBoundary := by
  intro n q _ hq hn w h0 h1 φ c ε T hc hφ hcut hε hε1 hT Q₁ Q₂ α _ _ x
  have hφ0 : ∀ k, 1 ≤ k → k < n → 0 < φ k := fun k a b => hc.trans_le (hφ k a b)
  have hch : (edgeBlock w h0 h1).Charges (fun k => φ k / c) c := by
    intro A hA
    have hk := not_absorbed_card hA
    have hp := hφ0 A.card hk.1 (by omega)
    have hle : c / φ A.card ≤ 1 := (div_le_one hp).2 (hφ _ hk.1 (by omega))
    have hone : ∀ e : Edge n, min 1 (minCharge (fun k => φ k / c) [e] A) =
        if IsConflict A e then c / φ A.card else 0 := by
      intro e
      simp only [minCharge, min_self, add_zero, one_div_div]
      split_ifs
      · exact min_eq_right hle
      · simp
    have hm : c ≤ ∑ e, w e * min 1 (minCharge (fun k => φ k / c) [e] A) := by
      simp_rw [hone, mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      calc c = φ A.card * (c / φ A.card) := by field_simp
        _ ≤ cutW w A * (c / φ A.card) := mul_le_mul_of_nonneg_right (hcut A hA) (by positivity)
    exact ⟨hm, hm⟩
  refine blockCriterion n q hq hn (fun k => φ k / c) c ε _ T (fun k a b => (one_le_div hc).2 (hφ k a b)) hc.le hε hε1
    ?_ ?_ Q₁ Q₂ α x
  · classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using hch)]
  · have h2 := mul_le_mul_of_nonneg_left hT hc.le
    have h3 : ∑ k ∈ Finset.Ico 1 n, 1 / (φ k / c) = c * ∑ k ∈ Finset.Ico 1 n, 1 / φ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [one_div_div]; ring
    have h4 : c * (8 * ∑ k ∈ Finset.Ico 1 n, 1 / φ k + 18 / c * Real.log (2 * n / ε)) =
        8 * (c * ∑ k ∈ Finset.Ico 1 n, 1 / φ k) + 18 * Real.log (2 * n / ε) := by field_simp
    rw [h3, ← h4]
    exact h2

/-! ## The spreading time -/

/-- `R` copies of `τ` copies of a block are `R τ` copies. -/
theorem mean_concat_replicate (B : RandomSchedule n) (τ R : ℕ) (f : List (Edge n) → ℝ) :
    (concat (List.replicate R (concat (List.replicate τ B)))).mean f = (concat (List.replicate (R * τ) B)).mean f := by
  induction R generalizing f with
  | zero => simp
  | succ R ih =>
    rw [List.replicate_succ, show (R + 1) * τ = τ + R * τ by ring, List.replicate_add, mean_concat_append]
    change ((concat (List.replicate τ B)).append _).mean f = _
    rw [mean_append]
    exact congrArg _ (funext fun S => ih _)

/-- The Haar influence is at least `3/4`. -/
theorem haar_ge (hq : 2 ≤ q) (hn : 2 ≤ n) : 3 / 4 ≤ haarInfluence n q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hq'])
  have h2 : 1 / (q : ℝ) ^ (2 * n) < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith only [hq']) (by omega)
  have h3 : 0 < 1 / (q : ℝ) ^ (2 * n) := by positivity
  unfold haarInfluence
  rw [le_div_iff₀ (by linarith only [h2])]
  linarith only [h1, h3]

/-- Proof of `InfluenceTime`. -/
theorem influenceTime : InfluenceTime := by
  intro n q _ hq hn B a τ ha hτ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun P₁ P₂ hP h u v _ => ?_, fun h ε T hε hε1 hT Q₁ Q₂ α _ _ x => ?_⟩
  · obtain ⟨y, hy⟩ := influenceLower n q hq hn _ a ha P₁ P₂ hP u v
    linarith only [hy, h y, haar_ge hq hn]
  · set X := concat (List.replicate τ B)
    set R := T / τ
    set Bs := List.replicate R X ++ [concat (List.replicate (T % τ) B)] with hBs
    have hmean : ∀ f, (concat (List.replicate T B)).mean f = (concat Bs).mean f := by
      intro f
      have e : T = R * τ + T % τ := by rw [mul_comm]; exact (Nat.div_add_mod T τ).symm
      conv_lhs => rw [e, List.replicate_add, mean_concat_append, ← mean_concat_replicate]
      rw [hBs, mean_concat_append]
      refine congrArg _ (funext fun S => ?_)
      change _ = ((concat (List.replicate (T % τ) B)).append (concat [])).mean _
      rw [mean_append]
      simp only [mean_concat_nil, List.append_nil]
    have hadv : (concat (List.replicate T B)).advantage Q₁ Q₂ x = (concat Bs).advantage Q₁ Q₂ x := by
      unfold RandomSchedule.advantage
      rw [hmean]
    have hcount : R ≤ countBlocks (RandomSchedule.Influences (1 / 4) a) Bs := by
      classical
      unfold countBlocks
      rw [hBs, List.countP_append, List.countP_replicate, ite_eq_left (by simpa using h)]
      exact Nat.le_add_right _ _
    have hR : 72 * Real.log (n ^ 2 / ε) ≤ R := by
      have h1 : T < τ * (R + 1) := Nat.lt_mul_div_succ T (by omega)
      have h2 : (T : ℝ) < τ * ((R : ℝ) + 1) := by exact_mod_cast h1
      have h3 : (0 : ℝ) < τ := by exact_mod_cast hτ
      have := lt_of_mul_lt_mul_left (hT.trans_lt h2) h3.le
      linarith only [this]
    rw [hadv]
    refine (influenceBlocks n q hq hn _ R (1 / 4) (by norm_num) a ha hcount Q₁ Q₂ α x).trans ?_
    have hpow : (1 - 1 / 4 / 18 : ℝ) ^ R ≤ ε / (n : ℝ) ^ 2 := by
      refine (pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg (1 / 4 / 18)) R).trans ?_
      rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by positivity)]
      have h1 : Real.log (ε / (n : ℝ) ^ 2) = -Real.log ((n : ℝ) ^ 2 / ε) := by rw [← Real.log_inv, inv_div]
      rw [h1]
      linarith only [hR]
    calc (n : ℝ) ^ 2 * (1 - 1 / 4 / 18) ^ R ≤ (n : ℝ) ^ 2 * (ε / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ε := by field_simp

end StrongDesign
