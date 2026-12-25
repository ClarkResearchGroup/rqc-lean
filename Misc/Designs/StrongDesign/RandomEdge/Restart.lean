import Designs.TwoCopies.Criteria.RandomEdgePowers
import Designs.TwoCopies.WeightFunction.CutConstants
import Misc.Designs.StrongDesign.RandomEdge.ProofStrong
import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import Misc.Designs.StrongDesign.RandomEdge.FillStatement

/-!
# Monotone coupling and restart for the annealed voter model (part not on the main line)

Split off from `Designs/TwoCopies/Criteria/RandomEdgePowers.lean`, which keeps what the main line uses.

Paper proof: `Notes/13_12_tree_upper_bound.tex`, Section 2, Lemma 1 (monotone coupling) and Lemma 2 (restart).

The gate `Coins.step V e β` is monotone in `V` for a fixed edge and coin (`Coins.step_mono`,
`Designs/TwoCopies/Criteria/RandomEdgePowers.lean`), so the annealed voter `annVoter q w`
preserves monotone functions of the set. In particular the probability of having reached `Finset.univ` after `T`
steps is monotone in the starting set. If from every single site the chain fills the whole system within `τ` steps
with probability at least `c`, then from every non-absorbed set it is absorbed within `τ` steps with probability at
least `c`, and restarting every `τ` steps gives `ᾱ_V(k τ) ≤ (1 − c)^k`.

## Main results (namespace `StrongDesign`)

* `annVoter_apply_sum_mono`, `annVoter_pow_apply_sum_mono`: for `w ≥ 0` and `F` monotone, `V ↦ ∑_D P(V, D) F(D)` is
  monotone, for `P = annVoter q w` and its powers; `annVoter_pow_univ_mono`: `P^T(V, univ) ≤ P^T(V', univ)` for
  `V ⊆ V'`.
* `abarFrom_add_le`: `ᾱ_V(T + s) ≤ ᾱ_V(T)`.
* `abarFrom_restart`: under the fill hypothesis `c ≤ P^τ({x}, univ)` for all `x`, `ᾱ_V(k τ) ≤ (1 − c)^k`;
  `abarFrom_le_exp`: `ᾱ_V(T) ≤ exp(−c k)` for `k τ ≤ T`.
* `strongDesignRandomEdgeFill : StrongDesignRandomEdgeFill` (`RandomEdge/FillStatement.lean`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ} {w : Edge n → ℝ}

/-! ## Monotone coupling -/

/-- One step of the annealed voter preserves monotone functions. -/
theorem annVoter_apply_sum_mono (hw : ∀ e, 0 ≤ w e) {F : Finset (Fin n) → ℝ}
    (hF : ∀ D D', D ⊆ D' → F D ≤ F D') {V V' : Finset (Fin n)} (h : V ⊆ V') :
    ∑ D, annVoter q w V D * F D ≤ ∑ D, annVoter q w V' D * F D := by
  rw [annVoter_apply_sum_step, annVoter_apply_sum_step]
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
  exact add_le_add (mul_le_mul_of_nonneg_left (hF _ _ (Coins.step_mono h e true)) (Coins.coefP_nonneg q))
    (mul_le_mul_of_nonneg_left (hF _ _ (Coins.step_mono h e false)) (Coins.one_sub_coefP_nonneg q))

/-- Powers of the annealed voter preserve monotone functions. -/
theorem annVoter_pow_apply_sum_mono (hw : ∀ e, 0 ≤ w e) (T : ℕ) {F : Finset (Fin n) → ℝ}
    (hF : ∀ D D', D ⊆ D' → F D ≤ F D') {V V' : Finset (Fin n)} (h : V ⊆ V') :
    ∑ D, (annVoter q w ^ T) V D * F D ≤ ∑ D, (annVoter q w ^ T) V' D * F D := by
  induction T generalizing F with
  | zero => simpa [Matrix.one_apply] using hF V V' h
  | succ T ih =>
    have e : ∀ U, ∑ D, (annVoter q w ^ (T + 1)) U D * F D =
        ∑ D', (annVoter q w ^ T) U D' * ∑ D, annVoter q w D' D * F D := by
      intro U
      simpa using annVoter_pow_add_apply_sum q w T 1 U F
    rw [e, e]
    exact ih fun D D' hD => annVoter_apply_sum_mono hw hF hD

/-- Monotone coupling: the probability of having filled the system is monotone in the starting set. -/
theorem annVoter_pow_univ_mono (hw : ∀ e, 0 ≤ w e) (T : ℕ) {V V' : Finset (Fin n)} (h : V ⊆ V') :
    (annVoter q w ^ T) V Finset.univ ≤ (annVoter q w ^ T) V' Finset.univ := by
  have key := annVoter_pow_apply_sum_mono (q := q) hw T
    (F := fun D => if D = Finset.univ then 1 else 0) ?_ h
  · simpa using key
  · intro D D' hD
    by_cases h1 : D = Finset.univ
    · subst h1
      have : D' = Finset.univ := Finset.univ_subset_iff.1 hD
      simp [this]
    · simp only [h1, ite_false]
      split_ifs <;> norm_num

/-! ## `ᾱ` does not increase in time -/

theorem notAbs_le_one (D : Finset (Fin n)) : Coins.notAbs D ≤ 1 := by
  unfold Coins.notAbs; split_ifs <;> norm_num

theorem abarFrom_eq_sum (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) :
    abarFrom q w T V = ∑ D, (annVoter q w ^ T) V D * Coins.notAbs D := by
  unfold abarFrom Coins.notAbs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  split_ifs <;> simp

/-- `ᾱ_V(T) ≤ 1_{V not absorbed}`. -/
theorem abarFrom_le_notAbs (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) (V : Finset (Fin n)) :
    abarFrom q w T V ≤ Coins.notAbs V := by
  rw [abarFrom_eq_sum]
  induction T generalizing V with
  | zero => simp [Matrix.one_apply]
  | succ T ih =>
    rw [show T + 1 = 1 + T by omega, annVoter_pow_add_apply_sum, pow_one]
    calc ∑ D', annVoter q w V D' * ∑ D, (annVoter q w ^ T) D' D * Coins.notAbs D
        ≤ ∑ D', annVoter q w V D' * Coins.notAbs D' :=
          Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left (ih D') (annVoter_nonneg hw _ _)
      _ ≤ Coins.notAbs V := by
          by_cases hV : Absorbed V
          · simp_rw [annVoter_absorbed hw1 hV]
            simp
          · have h1 : Coins.notAbs V = 1 := by simp [Coins.notAbs, hV]
            rw [h1]
            exact (Finset.sum_le_sum fun D' _ =>
              mul_le_of_le_one_right (annVoter_nonneg hw _ _) (notAbs_le_one D')).trans
              (annVoter_row_sum hw1 V).le

/-- Absorbed sets stay absorbed: `ᾱ_V(T + s) ≤ ᾱ_V(T)`. -/
theorem abarFrom_add_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T s : ℕ) (V : Finset (Fin n)) :
    abarFrom q w (T + s) V ≤ abarFrom q w T V := by
  rw [abarFrom_eq_sum, abarFrom_eq_sum, annVoter_pow_add_apply_sum]
  refine Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left ?_ (annVoter_pow_nonneg hw T V D')
  have := abarFrom_le_notAbs (q := q) hw hw1 s D'
  rwa [abarFrom_eq_sum] at this

/-! ## Restart -/

/-- One period: under the fill hypothesis, `ᾱ_V(τ) ≤ (1 − c) 1_{V not absorbed}`. -/
theorem abarFrom_tau_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ} {τ : ℕ}
    (hfill : ∀ x : Fin n, c ≤ (annVoter q w ^ τ) {x} Finset.univ) (V : Finset (Fin n)) :
    abarFrom q w τ V ≤ (1 - c) * Coins.notAbs V := by
  by_cases hV : Absorbed V
  · have h0 := abarFrom_le_notAbs (q := q) hw hw1 τ V
    have : Coins.notAbs V = 0 := by simp [Coins.notAbs, hV]
    rw [this] at h0 ⊢
    simpa using h0
  · have h1 : Coins.notAbs V = 1 := by simp [Coins.notAbs, hV]
    rw [h1, mul_one]
    obtain ⟨x, hx⟩ : V.Nonempty := by
      rcases Finset.eq_empty_or_nonempty V with h | h
      · exact absurd (Or.inl h) hV
      · exact h
    have hc : c ≤ (annVoter q w ^ τ) V Finset.univ :=
      (hfill x).trans (annVoter_pow_univ_mono hw τ (Finset.singleton_subset_iff.2 hx))
    have hle : ∀ D : Finset (Fin n), Coins.notAbs D ≤ 1 - (if D = Finset.univ then 1 else 0) := by
      intro D
      by_cases hD : D = Finset.univ
      · subst hD
        simp [Coins.notAbs, Absorbed]
      · simp only [hD, ite_false, sub_zero]
        exact notAbs_le_one D
    rw [abarFrom_eq_sum]
    calc ∑ D, (annVoter q w ^ τ) V D * Coins.notAbs D
        ≤ ∑ D, (annVoter q w ^ τ) V D * (1 - if D = Finset.univ then 1 else 0) :=
          Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hle D) (annVoter_pow_nonneg hw τ V D)
      _ = 1 - (annVoter q w ^ τ) V Finset.univ := by
          simp [mul_sub, Finset.sum_sub_distrib, annVoter_pow_row_sum hw1]
      _ ≤ 1 - c := by linarith

/-- Restart: `ᾱ_V(k τ) ≤ (1 − c)^k` under the fill hypothesis. -/
theorem abarFrom_restart (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ} {τ : ℕ} (hc1 : c ≤ 1)
    (hfill : ∀ x : Fin n, c ≤ (annVoter q w ^ τ) {x} Finset.univ) (k : ℕ) (V : Finset (Fin n)) :
    abarFrom q w (k * τ) V ≤ (1 - c) ^ k := by
  induction k generalizing V with
  | zero =>
    rw [zero_mul, pow_zero]
    exact (abarFrom_le_notAbs hw hw1 0 V).trans (notAbs_le_one V)
  | succ k ih =>
    rw [add_one_mul, abarFrom_eq_sum, annVoter_pow_add_apply_sum]
    calc ∑ D', (annVoter q w ^ (k * τ)) V D' * ∑ D, (annVoter q w ^ τ) D' D * Coins.notAbs D
        ≤ ∑ D', (annVoter q w ^ (k * τ)) V D' * ((1 - c) * Coins.notAbs D') := by
          refine Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left ?_ (annVoter_pow_nonneg hw _ V D')
          have := abarFrom_tau_le hw hw1 hfill D'
          rwa [abarFrom_eq_sum] at this
      _ = (1 - c) * abarFrom q w (k * τ) V := by
          rw [abarFrom_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (1 - c) * (1 - c) ^ k := mul_le_mul_of_nonneg_left (ih V) (by linarith)
      _ = (1 - c) ^ (k + 1) := by ring

/-- Restart, exponential form: `ᾱ_V(T) ≤ exp(−c k)` for `k τ ≤ T`. -/
theorem abarFrom_le_exp (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ} {τ : ℕ} (hc1 : c ≤ 1)
    (hfill : ∀ x : Fin n, c ≤ (annVoter q w ^ τ) {x} Finset.univ) {k T : ℕ} (hk : k * τ ≤ T)
    (V : Finset (Fin n)) : abarFrom q w T V ≤ Real.exp (-(c * k)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc abarFrom q w (k * τ + s) V ≤ abarFrom q w (k * τ) V := abarFrom_add_le hw hw1 _ _ _
    _ ≤ (1 - c) ^ k := abarFrom_restart hw hw1 hc1 hfill k V
    _ ≤ Real.exp (-c) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) k
    _ = Real.exp (-(c * k)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-! ## Strong 2-designs from a fill time -/

/-- Strong 2-design from i.i.d. edges in terms of a fill time: `T ≥ τ (log(n/ε)/c + 1)` and
`T ≥ randSameTimeCut n q cG ε` give advantage `≤ ε` for every two-query experiment. -/
theorem strongDesignRandomEdgeFill : StrongDesignRandomEdgeFill := by
  intro n q _ w cG c ε τ hq hn hw0 hw1 hcG hcut hc hc1 hτ hfill hε hε1 T hTm hTs Q₁ Q₂ α _ _ x
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hcb := isCutBound_gateW_of_le w hw0 hw1 hcG.le hcut
    have hK : ∀ σ τ, BlockEquilibration.parity σ = BlockEquilibration.parity τ →
        (BlockEquilibration.avgKernel (q : ℝ) (gateW w) ^ T) σ τ ≤
          (1 + ε / 2) * BlockEquilibration.sectorWeight (q : ℝ) τ := by
      intro σ τ h
      have hR := BlockEquilibration.theoremRDepth n (q : ℝ) (gateW w) cG (ε / 2) hn hq' hcb hcG
        (by positivity) (by linarith) T ((theoremR_threshold_le_cut hq hn hcG hε).trans hTs) σ τ h
      have h1 := (abs_le.1 hR).2
      have hs := BlockEquilibration.sectorWeight_pos hq' τ
      rw [← div_le_iff₀ hs]
      linarith
    have := annAdvantage_same_le hq hn w hw0 hw1 T (by positivity) hK
      (sum_offSite_pow_le_cut hq hn w hw0 hw1 hcG (fun v => hcut {v} (not_absorbed_singleton hn v)) hε hε1 hTs)
      Q₁ Q₂ hQ x
    linarith
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hτ0 : 0 < τ := by omega
    have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ0
    have hkτ : T / τ * τ ≤ T := Nat.div_mul_le_self T τ
    have hlt : (T : ℝ) < ((T / τ : ℕ) + 1) * τ := by
      have h1 : T < T / τ * τ + τ := Nat.lt_div_mul_add hτ0
      have h2 : ((T : ℕ) : ℝ) < ((T / τ * τ + τ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hL : Real.log (n / ε) ≤ c * (T / τ : ℕ) := by
      have h1 : (τ : ℝ) * (Real.log (n / ε) / c + 1) < (τ : ℝ) * ((T / τ : ℕ) + 1) := by
        nlinarith
      have h2 := lt_of_mul_lt_mul_left h1 hτR.le
      have h3 : Real.log (n / ε) / c < (T / τ : ℕ) := by linarith
      rw [div_lt_iff₀ hc] at h3
      linarith
    have hsum := annAdvantage_le_sum_abar hq hn w hw0 hw1 T Q₁ Q₂ hQ α x
    refine hsum.trans ?_
    calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, Real.exp (-(c * (T / τ : ℕ))) :=
          Finset.sum_le_sum fun y _ => abarFrom_le_exp hw0 hw1 hc1 hfill hkτ {y}
      _ = (n : ℝ) * Real.exp (-(c * (T / τ : ℕ))) := by simp
      _ ≤ (n : ℝ) * Real.exp (-Real.log (n / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hn0.le
      _ = ε := by
          rw [Real.exp_neg, Real.exp_log (div_pos hn0 hε)]
          field_simp

end StrongDesign

end
