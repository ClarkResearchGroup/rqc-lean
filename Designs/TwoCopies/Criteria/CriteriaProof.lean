import Designs.TwoCopies.Criteria.InfluenceDecay
import Designs.TwoCopies.Criteria.MixedLower
import Designs.TwoCopies.Criteria.OperatorInfluence
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.TwoCopies.Criteria.SameKernel
import Designs.TwoCopies.Criteria.SameValue
import Results.Strong.Additive.SecondMoments.Criteria

/-!
# The influence and connectivity criteria: proofs

Proofs of the statements of `Designs/Model/TwoQueries/CriteriaStatement.lean` (`influenceIndependent` is in
`OperatorInfluence.lean`), and of `InfluenceUpper`, `InfluenceLower` and `ConnectivityTheorem`
(`Results/Strong/Additive/SecondMoments/Criteria.lean`).

## Main results

* `influenceUpper`, `influenceLower`, `influenceLowerSet`: the influence criterion for one forward and one backward
  query.
* `connectivityTheorem`, `connectivityWindows`: the connectivity criterion for two queries in the same direction.
* `RandomSchedule.advantage_mixed_le_inactive`, `advantage_mixed_le_voter`: `influenceUpper` in terms of the voter model
  from single sites.
* `influence_deficit_concat_le`: over independent blocks with a lower bound on the pair influences, the total influence
  deficit decays geometrically.
* `influenceBlocks`: hence, by the two criteria, the advantage does as well, for all query types.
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

/-- A one-site operator that is not a scalar. -/
theorem exists_notScalar (hq : 2 ≤ q) : ∃ a : Matrix (Fin q) (Fin q) ℂ, NotScalar a := by
  refine ⟨Matrix.single (⟨0, by omega⟩ : Fin q) ⟨0, by omega⟩ (1 : ℂ), fun z hz => ?_⟩
  have e0 := congrFun (congrFun hz ⟨0, by omega⟩) ⟨0, by omega⟩
  have e1 := congrFun (congrFun hz ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [Fin.ext_iff] at e0 e1
  exact one_ne_zero (e0.trans e1.symm)

/-- **The influence criterion for the voter model.** A mixed pair is controlled by the expected number of inactive sites
of the voter model started from one site. One orientation of the schedule is enough. -/
theorem RandomSchedule.advantage_mixed_le_inactive [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n)
    (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ 5 / 3 * ∑ y, X.mean fun S => Coins.ex q S {y} inactive := by
  obtain ⟨a, ha⟩ := exists_notScalar hq
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hf0 : 0 ≤ ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) := div_nonneg (by positivity) (by nlinarith only [hq'])
  have hf1 : ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) ≤ 5 / 3 := by
    rw [div_le_iff₀ (by nlinarith only [hq'])]
    nlinarith only [hq']
  have hd : ∑ u, ∑ v, (haarInfluence n q - X.influence a u v) ≤
      ∑ y, X.mean fun S => Coins.ex q S {y} inactive := by
    rw [Finset.sum_comm]
    simp only [fun u v => X.influence_eq_voterInfluence hq ha u v]
    exact Finset.sum_le_sum fun y _ => voter_deficit_le_inactive hq hn X y
  have h0 : 0 ≤ ∑ y, X.mean fun S => Coins.ex q S {y} inactive := Finset.sum_nonneg fun y _ =>
    X.mean_nonneg fun S => Coins.ex_nonneg q S {y} inactive_nonneg
  refine (influenceUpper n q hq hn X a ha Q₁ Q₂ hQ α x).trans ((mul_le_mul_of_nonneg_left hd hf0).trans ?_)
  exact mul_le_mul_of_nonneg_right hf1 h0

/-- `advantage_mixed_le_inactive` in terms of the probabilities that the voter model is not absorbed. -/
theorem RandomSchedule.advantage_mixed_le_voter [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n)
    (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ 5 / 3 * (((n : ℝ) - 1) * ∑ y, X.mean fun S => Coins.ex q S {y} Coins.notAbs) := by
  refine (X.advantage_mixed_le_inactive hq hn Q₁ Q₂ hQ x).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← RandomSchedule.mean_const_mul]
  refine X.mean_mono fun S => ?_
  rw [← Coins.ex_smul]
  exact Coins.ex_mono q S _ inactive_le_notAbs

/-- The lower bound with the exact Haar value for the set `V`. -/
theorem influence_lower_haar [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n)
    {a : Matrix (Fin q) (Fin q) ℂ} (ha : NotScalar a) (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) (u : Fin n)
    (V : Finset (Fin n)) :
    ∃ x : Experiment n q (Reg n q),
      (1 - 1 / (q : ℝ) ^ (2 * V.card)) / (1 - 1 / (q : ℝ) ^ (2 * n)) - ∑ v ∈ V, X.influenceFor Q₂ a u v ≤
        X.advantage Q₁ Q₂ x := by
  obtain ⟨b, hb, h⟩ := influence_lower_set (n := n) hq (by omega)
  obtain ⟨-, x, -, hx⟩ := h X Q₁ Q₂ hQ u V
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

theorem sameVal_rate_bounds (hq : 2 ≤ q) :
    0 ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ∧ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith only [sq_nonneg ((q : ℝ) - 1)]

/-- A weaker form of the rate, used where a statement has `4q/(q + 1)²`. -/
theorem sameVal_rate_le (q : ℕ) : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (sq_nonneg ((q : ℝ) - 1))]

/-- The same comparison for the rate of `ConnectivityTheorem`. -/
theorem mergeRate_le (q : ℕ) :
    ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2) ≤ ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by nlinarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])

theorem rate_eq (q : ℕ) (c : ℝ) :
    1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) * c / 2 =
      1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) := by
  have h0 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h : 1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
    rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]
    ring
  rw [h]
  generalize (q : ℝ) ^ 2 + 1 = D
  ring

/-- Proof of `ConnectivityTheorem`. -/
theorem connectivityTheorem : ConnectivityTheorem := by
  intro n q _ hq hn Bs R c hc hR Q₁ Q₂ hQ α _ _ x
  obtain ⟨h0, h1⟩ := sameVal_rate_bounds hq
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
  obtain ⟨h0, h1⟩ := sameVal_rate_bounds hq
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

/-- **Decay of the influence deficit** over `R` independent blocks with all pair influences at least `c`, and arbitrary
other blocks. -/
theorem influence_deficit_concat_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ)
    {c : ℝ} (hc : 0 ≤ c) {a : Matrix (Fin q) (Fin q) ℂ} (ha : NotScalar a)
    (hR : R ≤ countBlocks (RandomSchedule.Influences c a) Bs) :
    ∑ u, ∑ v, (haarInfluence n q - (RandomSchedule.concat Bs).influence a u v) ≤
      n * (((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R) := by
  have hvot : ∀ B : RandomSchedule n, B.Influences c a → ∀ s t, s ≠ t → c ≤ B.voterInfluence q s t := by
    intro B hB s t hst
    rw [← B.influence_eq_voterInfluence hq ha]
    exact hB s t hst
  rw [Finset.sum_comm]
  simp only [fun u v => (RandomSchedule.concat Bs).influence_eq_voterInfluence hq ha u v]
  refine (Finset.sum_le_sum fun y _ =>
    voter_deficit_concat_le hq hn Bs R hc (hR.trans (countBlocks_mono hvot Bs)) y).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- An advantage is a difference of two probabilities. -/
theorem RandomSchedule.advantage_le_one [NeZero q] (X : RandomSchedule n) (Q₁ Q₂ : Query) {α : Type*} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) : X.advantage Q₁ Q₂ x ≤ 1 := by
  have hS := fun S : List (Edge n) => integral_accept_circuit_mem Q₁ Q₂ x S.get
  have hH := integral_accept_haar_mem (q := q) Q₁ Q₂ x
  have h0 := (X.mean_const 0).symm.le.trans (X.mean_mono fun S => (hS S).1)
  have h1 := (X.mean_mono fun S => (hS S).2).trans (X.mean_const 1).le
  unfold RandomSchedule.advantage
  rw [abs_le]
  constructor <;> linarith only [h0, h1, hH.1, hH.2]

/-- Proof of `InfluenceBlocks`: `connectivityTheorem` for two queries in the same direction, and `influenceUpper` with
the decay of the deficit for a mixed pair. -/
theorem influenceBlocks : InfluenceBlocks := by
  intro n q _ hq hn Bs R c hc a ha hR Q₁ Q₂ α _ _ x
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn']
  have hcut : ∀ B : RandomSchedule n, B.Influences c a → B.CrossesCuts c := fun B hB =>
    crossesCuts_of_voterInfluence (q := q) B fun s t hst => by
      rw [← B.influence_eq_voterInfluence hq ha]
      exact hB s t hst
  rcases Nat.eq_zero_or_pos R with rfl | hpos
  · refine (RandomSchedule.advantage_le_one _ Q₁ Q₂ x).trans ?_
    rw [pow_zero, mul_one]
    linarith only [hn2]
  have hc1 : c ≤ 1 := by
    obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hpos.trans_le hR)
    exact le_one_of_crossesCuts hn (hcut B hB)
  set y : ℝ := (1 - c / 18) ^ R with hy
  have hy0 : 0 ≤ y := pow_nonneg (by linarith only [hc1]) R
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine (connectivityTheorem n q hq hn Bs R c hc (hR.trans (countBlocks_mono hcut Bs)) Q₁ Q₂ hQ α x).trans ?_
    have hr0 : 1 / 18 ≤ ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hq', mul_nonneg (sub_nonneg.2 hq') (sub_nonneg.2 hq')]
    have hr1 : ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [hq']
    set r := ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))
    have h1 := mul_le_mul_of_nonneg_left hr0 hc
    have h2 := mul_le_mul_of_nonneg_left hr1 hc
    have hp : (1 - c * r) ^ R ≤ y :=
      pow_le_pow_left₀ (by linarith only [h2, hc1]) (by linarith only [h1]) R
    exact mul_le_mul (by nlinarith only [hn']) hp (pow_nonneg (by linarith only [h2, hc1]) R) (by positivity)
  · by_cases hbig : 1 ≤ (n : ℝ) ^ 2 * y
    · exact (RandomSchedule.advantage_le_one _ Q₁ Q₂ x).trans hbig
    have hsmall : (n : ℝ) ^ 2 * y ≤ 1 := (lt_of_not_ge hbig).le
    have hf0 : 0 ≤ ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) := div_nonneg (by positivity) (by nlinarith only [hq'])
    have hf1 : ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) ≤ 2 := by
      rw [div_le_iff₀ (by nlinarith only [hq'])]
      nlinarith only [hq']
    have hw : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hq'])
    have hw0 : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    have hs0 : 0 ≤ 1 - c * (1 - 1 / (q : ℝ) ^ 2) := by nlinarith only [mul_nonneg hc hw0, hc1]
    -- the mixed rate is better than the square of the claimed one
    have hs1 : 1 - c * (1 - 1 / (q : ℝ) ^ 2) ≤ (1 - c / 18) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hw hc, hc, sq_nonneg c]
    have hp : (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R ≤ y ^ 2 := by
      refine (pow_le_pow_left₀ hs0 hs1 R).trans_eq ?_
      rw [hy, ← pow_mul, ← pow_mul, mul_comm]
    have hp0 := pow_nonneg hs0 R
    have hd : (n : ℝ) * (((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R) ≤ (n : ℝ) ^ 2 * y ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by nlinarith only [hn']) hp hp0 (by positivity)
    refine (influenceUpper n q hq hn (RandomSchedule.concat Bs) a ha Q₁ Q₂ hQ α x).trans ?_
    refine (mul_le_mul_of_nonneg_left (influence_deficit_concat_le hq hn Bs R hc ha hR) hf0).trans ?_
    refine (mul_le_mul hf1 hd (mul_nonneg (by linarith only [hn'])
      (mul_nonneg (by linarith only [hn']) hp0)) two_pos.le).trans ?_
    have h1 := mul_le_mul_of_nonneg_right hsmall hy0
    have h2 := mul_le_mul_of_nonneg_right hn2 hy0
    linarith only [h1, h2, hy0]

end StrongDesign
