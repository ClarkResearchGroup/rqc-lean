import StrongDesign.Core.MixedLower
import StrongDesign.Core.OperatorInfluence
import StrongDesign.Core.SameKernel
import StrongDesign.Core.SameValue
import StrongDesign.Core.Voter
import StrongDesign.RandomEdge.Annealed

/-!
# The influence and connectivity criteria: proofs

Proofs of the statements of `StrongDesign/CoreStatement.lean` (`influenceIndependent` is in
`StrongDesign/Core/OperatorInfluence.lean`).

## Main results

* `influenceUpper`, `influenceLower`, `influenceLowerSet`: the influence criterion for one forward and one backward
  query.
* `connectivityTheorem`, `connectivityWindows`: the connectivity criterion for two queries in the same direction.
* `influenceBlocks`: independent blocks with a lower bound on the pair influences, all query types.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## Mixed queries: the voter bound for a random schedule -/

theorem ofFn_schedFor (Q : Query) (S : List (Edge n)) : List.ofFn (schedFor Q S.get) = lastSched Q S := by
  have h : List.ofFn (fun k => S.get (Fin.rev k)) = S.reverse := by rw [ofFn_comp_rev', List.ofFn_get]
  cases Q
  · exact h
  · exact List.ofFn_get S
  · exact List.ofFn_get S
  · exact h

theorem advantage_mixed_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Edge n)) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    StrongDesign.advantage S.get Q₁ Q₂ x ≤ ∑ y, Coins.ex q (lastSched Q₂ S) {y} Coins.notAbs := by
  refine (advantage_le_sum_alphaAt hq hn S.get Q₁ Q₂ hQ α x).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
  rw [Coins.alphaAt_eq_alphaFrom, Coins.alphaFrom_eq_ex, ofFn_schedFor]

namespace RandomSchedule

/-- The random schedule in the order seen by a pair with last query `Q`. -/
def orient (X : RandomSchedule n) : Query → RandomSchedule n
  | .adj => X
  | .trans => X
  | .fwd => X.rev
  | .conj => X.rev

theorem mean_lastSched (X : RandomSchedule n) (Q : Query) (f : List (Edge n) → ℝ) :
    (X.mean fun S => f (lastSched Q S)) = (X.orient Q).mean f := by
  cases Q <;> rfl

theorem advantage_le_mean [NeZero q] (X : RandomSchedule n) (Q₁ Q₂ : Query) {α : Type*} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ X.mean fun S => StrongDesign.advantage S.get Q₁ Q₂ x := by
  have hH := X.mean_const (∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q))
  unfold RandomSchedule.advantage
  rw [← hH, ← mean_sub]
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (X.prob_nonneg ω)]
  exact le_rfl

theorem advantage_mixed_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ ∑ y, (X.orient Q₂).mean fun S => Coins.ex q S {y} Coins.notAbs := by
  refine (X.advantage_le_mean Q₁ Q₂ x).trans ?_
  refine (X.mean_mono fun S => StrongDesign.advantage_mixed_le hq hn S Q₁ Q₂ hQ x).trans_eq ?_
  rw [mean_sum]
  exact Finset.sum_congr rfl fun y _ => X.mean_lastSched Q₂ fun S => Coins.ex q S {y} Coins.notAbs

/-- The influence for the last query `Q` is the voter influence of the oriented schedule. -/
theorem influenceFor_eq [NeZero q] (hq : 2 ≤ q) (X : RandomSchedule n) {a : Matrix (Fin q) (Fin q) ℂ}
    (ha : NotScalar a) (Q : Query) (x y : Fin n) :
    X.influenceFor Q a x y = (X.orient Q).voterInfluence q x y := by
  cases Q
  · exact (X.influence_eq_voterInfluence hq ha y x).trans (voterInfluence_rev hq X x y).symm
  · exact X.influence_eq_voterInfluence hq ha x y
  · exact X.influence_eq_voterInfluence hq ha x y
  · exact (X.influence_eq_voterInfluence hq ha y x).trans (voterInfluence_rev hq X x y).symm

theorem sum_influenceFor (X : RandomSchedule n) (Q : Query) (a : Matrix (Fin q) (Fin q) ℂ) (h : ℝ) :
    ∑ y, ∑ x, (h - X.influenceFor Q a x y) = ∑ u, ∑ v, (h - X.influence a u v) := by
  cases Q
  · rfl
  · exact Finset.sum_comm
  · exact Finset.sum_comm
  · rfl

end RandomSchedule

/-! ## Influence criterion -/

/-- Proof of `InfluenceUpper`. -/
theorem influenceUpper : InfluenceUpper := by
  intro n q _ hq hn X a ha Q₁ Q₂ hQ α _ _ x
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith only [hq']
  have h2 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  refine (X.advantage_mixed_le hq hn Q₁ Q₂ hQ x).trans ?_
  rw [← X.sum_influenceFor Q₂ a, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := voter_deficit hq hn (X.orient Q₂) y
  simp_rw [← X.influenceFor_eq hq ha Q₂] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ h2] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith only [h]

/-- The lower bound with the exact Haar value for the set `V`. -/
theorem influence_lower_haar [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n)
    {a : Matrix (Fin q) (Fin q) ℂ} (ha : NotScalar a) (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) (u : Fin n)
    (V : Finset (Fin n)) :
    ∃ x : Experiment n q (Reg n q),
      (1 - 1 / (q : ℝ) ^ (2 * V.card)) / (1 - 1 / (q : ℝ) ^ (2 * n)) - ∑ v ∈ V, X.influenceFor Q₂ a u v ≤
        X.advantage Q₁ Q₂ x := by
  obtain ⟨b, hb, h⟩ := influence_lower_set (n := n) hq (by omega)
  obtain ⟨x, hx⟩ := h X Q₁ Q₂ hQ u V
  refine ⟨x, le_of_eq_of_le ?_ hx⟩
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [X.influenceFor_eq hq ha, RandomSchedule.influence_eq_voterInfluence hq _ hb]
  cases Q₂ <;> rfl

/-- Proof of `InfluenceLowerSet`. -/
theorem influenceLowerSet : InfluenceLowerSet := by
  intro n q _ hq hn X a ha Q₁ Q₂ hQ u V
  obtain ⟨x, hx⟩ := influence_lower_haar hq hn X ha Q₁ Q₂ hQ u V
  refine ⟨x, le_trans (sub_le_sub_right ?_ _) hx⟩
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ^ (2 * n) < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ hq' (by omega)
  have h2 : 1 / (q : ℝ) ^ (2 * V.card) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hq'.le
  have h3 : 0 < 1 / (q : ℝ) ^ (2 * n) := by positivity
  rw [le_div_iff₀ (by linarith only [h1])]
  nlinarith only [h2, h3]

/-- Proof of `InfluenceLower`. -/
theorem influenceLower : InfluenceLower := by
  intro n q _ hq hn X a ha Q₁ Q₂ hQ u v
  have key : ∀ s t : Fin n, X.influenceFor Q₂ a s t = X.influence a u v →
      ∃ x : Experiment n q (Reg n q), haarInfluence n q - X.influence a u v ≤ X.advantage Q₁ Q₂ x := by
    intro s t hst
    obtain ⟨x, hx⟩ := influence_lower_haar hq hn X ha Q₁ Q₂ hQ s {t}
    rw [Finset.sum_singleton, Finset.card_singleton, hst] at hx
    exact ⟨x, hx⟩
  cases Q₂
  · exact key v u rfl
  · exact key u v rfl
  · exact key u v rfl
  · exact key v u rfl

/-! ## Connectivity criterion -/

theorem theta_bounds (hq : 2 ≤ q) :
    0 ≤ 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ∧ 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith only [sq_nonneg ((q : ℝ) - 1)]

theorem rate_eq (q : ℕ) (c : ℝ) :
    1 - (1 - 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) * c / 2 =
      1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2)) := by
  have h : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Proof of `ConnectivityTheorem`. -/
theorem connectivityTheorem : ConnectivityTheorem := by
  intro n q _ hq hn Bs R c hc hR Q₁ Q₂ hQ α _ _ x
  obtain ⟨h0, h1⟩ := theta_bounds hq
  have hf := mean_concat_sameVal_le_of_crossesCuts hn h0 h1 hc Bs hR
  have hb := mean_concat_rev_sameVal_le_of_crossesCuts hn h0 h1 hc Bs hR
  rw [rate_eq] at hf hb
  cases Q₂
  · exact (RandomSchedule.advantage_fwd_le hq hn _ Q₁ _ hQ (.inl rfl) x).trans hb
  · exact (RandomSchedule.advantage_bwd_le hq hn _ Q₁ _ hQ (.inr rfl) x).trans hf
  · exact (RandomSchedule.advantage_bwd_le hq hn _ Q₁ _ hQ (.inl rfl) x).trans hf
  · exact (RandomSchedule.advantage_fwd_le hq hn _ Q₁ _ hQ (.inr rfl) x).trans hb

/-- Proof of `ConnectivityWindows`. -/
theorem connectivityWindows : ConnectivityWindows := by
  intro n q _ hq hn Bs R hR Q₁ Q₂ hQ α _ _ x
  obtain ⟨h0, h1⟩ := theta_bounds hq
  have hf := mean_concat_sameVal_le_of_alwaysConnected hn h0 h1 Bs hR
  have hb := mean_concat_rev_sameVal_le_of_alwaysConnected hn h0 h1 Bs hR
  cases Q₂
  · exact (RandomSchedule.advantage_fwd_le hq hn _ Q₁ _ hQ (.inl rfl) x).trans hb
  · exact (RandomSchedule.advantage_bwd_le hq hn _ Q₁ _ hQ (.inr rfl) x).trans hf
  · exact (RandomSchedule.advantage_bwd_le hq hn _ Q₁ _ hQ (.inl rfl) x).trans hf
  · exact (RandomSchedule.advantage_fwd_le hq hn _ Q₁ _ hQ (.inr rfl) x).trans hb

/-! ## Block form -/

theorem countBlocks_mono {P P' : RandomSchedule n → Prop} (h : ∀ B, P B → P' B)
    (Bs : List (RandomSchedule n)) : countBlocks P Bs ≤ countBlocks P' Bs := by
  classical
  unfold countBlocks
  exact List.countP_mono_left fun B _ hB => by simpa using h B (by simpa using hB)

theorem exists_of_countBlocks_pos {P : RandomSchedule n → Prop} {Bs : List (RandomSchedule n)}
    (h : 0 < countBlocks P Bs) : ∃ B, P B := by
  classical
  unfold countBlocks at h
  obtain ⟨B, _, hB⟩ := List.countP_pos_iff.1 h
  exact ⟨B, by simpa using hB⟩

/-- Proof of `InfluenceBlocks`. -/
theorem influenceBlocks : InfluenceBlocks := by
  intro n q _ hq hn Bs R c hc a ha hR Q₁ Q₂ α _ _ x
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hvot : ∀ B : RandomSchedule n, B.Influences c a → ∀ s t, s ≠ t → c ≤ B.voterInfluence q s t := by
    intro B hB s t hst
    rw [← B.influence_eq_voterInfluence hq ha]
    exact hB s t hst
  have hcut : ∀ B : RandomSchedule n, B.Influences c a → B.CrossesCuts c := fun B hB =>
    crossesCuts_of_voterInfluence B (hvot B hB)
  have hRv := hR.trans (countBlocks_mono hvot Bs)
  have hRc := hR.trans (countBlocks_mono hcut Bs)
  set r : ℝ := 1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2)) with hr
  set s : ℝ := 1 - c * (1 - 1 / (q : ℝ) ^ 2) with hs
  have hsq : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hq']
  have hsq0 : 0 < 1 / (q : ℝ) ^ 2 := by positivity
  have hg : ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hq']
  have hsr : s ≤ r := by
    rw [hr, hs]
    have := mul_le_mul_of_nonneg_left (show ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2) ≤ 1 - 1 / (q : ℝ) ^ 2 by
      linarith only [hg, hsq]) hc
    linarith only [this]
  have hpow : 0 ≤ s ^ R ∧ s ^ R ≤ r ^ R := by
    rcases Nat.eq_zero_or_pos R with rfl | hpos
    · simp
    · obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hpos.trans_le hR)
      have hc1 := le_one_of_crossesCuts hn (hcut B hB)
      have hs0 : 0 ≤ s := by
        rw [hs]
        nlinarith only [mul_nonneg hc hsq0.le, hc1]
      exact ⟨pow_nonneg hs0 R, pow_le_pow_left₀ hs0 hsr R⟩
  have hr0 : 0 ≤ r ^ R := hpow.1.trans hpow.2
  have hmix : Q₁.forward ≠ Q₂.forward →
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ (n : ℝ) ^ 2 * s ^ R := by
    intro hQ
    have hy : ∀ y : Fin n, (((RandomSchedule.concat Bs).orient Q₂).mean fun S => Coins.ex q S {y} Coins.notAbs) ≤
        ((n : ℝ) - 1) * s ^ R := by
      intro y
      have hf := mean_concat_notAbs_le hq hn Bs R hc hRv y
      have hb := mean_concat_rev_notAbs_le hq hn Bs R hc hRv y
      cases Q₂
      · exact hb
      · exact hf
      · exact hf
      · exact hb
    refine ((RandomSchedule.concat Bs).advantage_mixed_le hq hn Q₁ Q₂ hQ x).trans ?_
    refine (Finset.sum_le_sum fun y _ => hy y).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ n by linarith only [hn']) hpow.1]
  refine ⟨?_, hmix⟩
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine (connectivityTheorem n q hq hn Bs R c hc hRc Q₁ Q₂ hQ α x).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn']) hr0
  · exact (hmix hQ).trans (mul_le_mul_of_nonneg_left hpow.2 (by positivity))

end StrongDesign
