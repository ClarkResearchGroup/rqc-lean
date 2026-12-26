import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.TwoCopies.VoterReduction.Coins

/-!
# Lyapunov bounds for the annealed voter model

The annealed voter `annVoter q w = ∑_e w_e · voterGate q e` (`RandomEdgeStatement.lean`) is a Markov kernel on
subsets of `Fin n` with the absorbed sets `∅`, `univ` fixed.

## Main results (namespace `StrongDesign`)

* `annVoter_apply_sum`: the one-step formula
  `∑_D annVoter q w V D * F D = ∑_e w_e * (if IsConflict V e then p F(V ∪ e) + (1 - p) F(V \ e) else F V)`.
* `annVoter_nonneg`, `annVoter_row_sum`, `annVoter_absorbed`, `annVoter_pow_nonneg`.
* `annVoter_pow_apply_le_mul`, `annVoter_pow_apply_le_add`: a bound for one step, multiplicative or additive, gives the
  bound for `T` steps.
* `abarFrom_le_of_lyap`: if `F ≥ 0` vanishes on absorbed sets, `∑_D annVoter V D F D ≤ r F V` for non-absorbed `V`
  and `Fmin ≤ F V` there (`Fmin > 0`), then `abarFrom q w T V ≤ F V / Fmin * r ^ T`.
* `card_of_not_absorbed` (`1 ≤ |V| ≤ n − 1`), `singleton_not_absorbed`, `coefP_ge_half` (`p ≥ 1/2`), `coefP_ge`
  (`p ≥ 4/5` for `q ≥ 2`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ} {q : ℕ} {w : Edge n → ℝ}

theorem annVoter_apply (q : ℕ) (w : Edge n → ℝ) (V D : Finset (Fin n)) :
    annVoter q w V D = ∑ e, w e * voterGate q e V D := by
  simp [annVoter, Matrix.sum_apply, Matrix.smul_apply]

theorem voterGate_nonneg (q : ℕ) (e : Edge n) (V D : Finset (Fin n)) : 0 ≤ voterGate q e V D := by
  rw [Coins.voterGate_eq]
  have h1 := Coins.coefP_nonneg q
  have h2 := Coins.one_sub_coefP_nonneg q
  split_ifs <;> positivity

theorem annVoter_nonneg (hw : ∀ e, 0 ≤ w e) (V D : Finset (Fin n)) : 0 ≤ annVoter q w V D := by
  rw [annVoter_apply]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (voterGate_nonneg q e V D)

/-- One step of the annealed voter applied to a function. -/
theorem annVoter_apply_sum (q : ℕ) (w : Edge n → ℝ) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ D, annVoter q w V D * F D = ∑ e, w e *
      (if IsConflict V e then
        coefP q * F (insert e.1.1 (insert e.1.2 V)) + (1 - coefP q) * F ((V.erase e.1.1).erase e.1.2)
       else F V) := by
  calc ∑ D, annVoter q w V D * F D
      = ∑ D, ∑ e, w e * (voterGate q e V D * F D) := by
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [annVoter_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ e, w e * ∑ D, voterGate q e V D * F D := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Coins.voterGate_sum]
        by_cases h : IsConflict V e
        · simp only [h, ↓reduceIte, Coins.step_true h, Coins.step_false h]
        · simp only [h, ↓reduceIte, Coins.step_of_not_conflict h]
          ring

theorem annVoter_row_sum (hw : ∑ e, w e = 1) (V : Finset (Fin n)) : ∑ D, annVoter q w V D = 1 := by
  have := annVoter_apply_sum q w V (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  calc ∑ e, w e * (if IsConflict V e then coefP q + (1 - coefP q) else 1) = ∑ e, w e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    _ = 1 := hw

/-- Absorbed sets are fixed by the annealed voter. -/
theorem annVoter_absorbed (hw : ∑ e, w e = 1) {V : Finset (Fin n)} (hV : Absorbed V) (D : Finset (Fin n)) :
    annVoter q w V D = if D = V then 1 else 0 := by
  rw [annVoter_apply]
  have : ∀ e, voterGate q e V D = if D = V then 1 else 0 := by
    intro e
    rw [Coins.voterGate_eq, Coins.step_of_absorbed hV, Coins.step_of_absorbed hV]
    by_cases h : D = V <;> simp [h]
  simp_rw [this, ← Finset.sum_mul, hw, one_mul]

theorem annVoter_pow_nonneg (hw : ∀ e, 0 ≤ w e) (T : ℕ) (V D : Finset (Fin n)) :
    0 ≤ (annVoter q w ^ T) V D := by
  induction T generalizing V with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ T ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun D' _ => mul_nonneg (annVoter_nonneg hw _ _) (ih _)

/-- Cardinalities after a conflict gate. -/
theorem card_conflict {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    (insert e.1.1 (insert e.1.2 V)).card = V.card + 1 ∧
      ((V.erase e.1.1).erase e.1.2).card + 1 = V.card := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1), Finset.card_insert_of_notMem h2]
    · rw [Finset.erase_eq_of_notMem (a := e.1.2) (by simp [h2]), Finset.card_erase_add_one h1]
  · constructor
    · rw [Finset.insert_eq_of_mem h2, Finset.card_insert_of_notMem h1]
    · rw [Finset.erase_eq_of_notMem (a := e.1.1) h1, Finset.card_erase_add_one h2]

/-- `T + 1` steps are one step followed by `T` steps. -/
theorem annVoter_pow_succ_apply_sum (T : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ D, (annVoter q w ^ (T + 1)) V D * F D =
      ∑ D', annVoter q w V D' * ∑ D, (annVoter q w ^ T) D' D * F D := by
  simp_rw [pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- If one step multiplies the expectation of `F` by at most `r`, then `T` steps multiply it by at most `r ^ T`. -/
theorem annVoter_pow_apply_le_mul {F : Finset (Fin n) → ℝ} {r : ℝ} (hr : 0 ≤ r) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ V, ∑ D, annVoter q w V D * F D ≤ r * F V) (T : ℕ) (V : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ T) V D * F D ≤ r ^ T * F V := by
  induction T generalizing V with
  | zero => simp [Matrix.one_apply]
  | succ T ih =>
    rw [annVoter_pow_succ_apply_sum]
    calc ∑ D', annVoter q w V D' * ∑ D, (annVoter q w ^ T) D' D * F D
        ≤ ∑ D', annVoter q w V D' * (r ^ T * F D') :=
          Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left (ih D') (annVoter_nonneg hw V D')
      _ = r ^ T * ∑ D', annVoter q w V D' * F D' := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ r ^ T * (r * F V) := mul_le_mul_of_nonneg_left (h V) (pow_nonneg hr T)
      _ = r ^ (T + 1) * F V := by ring

/-- If one step adds at most `c` to the expectation of `F`, then `T` steps add at most `c T`. -/
theorem annVoter_pow_apply_le_add {F : Finset (Fin n) → ℝ} {c : ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (h : ∀ V, ∑ D, annVoter q w V D * F D ≤ F V + c) (T : ℕ) (V : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ T) V D * F D ≤ F V + c * T := by
  induction T generalizing V with
  | zero => simp [Matrix.one_apply]
  | succ T ih =>
    rw [annVoter_pow_succ_apply_sum]
    calc ∑ D', annVoter q w V D' * ∑ D, (annVoter q w ^ T) D' D * F D
        ≤ ∑ D', annVoter q w V D' * (F D' + c * T) :=
          Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left (ih D') (annVoter_nonneg hw V D')
      _ = ∑ D', annVoter q w V D' * F D' + c * T := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, annVoter_row_sum hsum, one_mul]
      _ ≤ F V + c * (T + 1 : ℕ) := by
          have h1 := h V
          push_cast
          linarith

/-- Key estimate: the Lyapunov inequality propagates to all powers. -/
theorem annVoter_pow_lyap {F : Finset (Fin n) → ℝ} {r : ℝ} (hr : 0 ≤ r) (hw : ∀ e, 0 ≤ w e)
    (hsum : ∑ e, w e = 1) (hF0 : ∀ V, Absorbed V → F V = 0)
    (hlyap : ∀ V, ¬ Absorbed V → ∑ D, annVoter q w V D * F D ≤ r * F V) (T : ℕ) (V : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ T) V D * F D ≤ r ^ T * F V := by
  refine annVoter_pow_apply_le_mul hr hw (fun V => ?_) T V
  by_cases hV : Absorbed V
  · have : ∑ D, annVoter q w V D * F D = F V := by
      simp_rw [annVoter_absorbed hsum hV]
      simp
    rw [this, hF0 V hV]; simp
  · exact hlyap V hV

/-- Lyapunov bound for the annealed voter: if `F ≥ 0` vanishes on absorbed sets, contracts by `r` in expectation at
every non-absorbed set, and `F ≥ Fmin > 0` on non-absorbed sets, then `ᾱ_V(T) ≤ F(V)/Fmin · r^T`. -/
theorem abarFrom_le_of_lyap {F : Finset (Fin n) → ℝ} {r Fmin : ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hF : ∀ V, 0 ≤ F V) (hF0 : ∀ V, Absorbed V → F V = 0)
    (hlyap : ∀ V, ¬ Absorbed V → ∑ D, annVoter q w V D * F D ≤ r * F V)
    (hFmin : 0 < Fmin) (hmin : ∀ V, ¬ Absorbed V → Fmin ≤ F V) (T : ℕ) (V : Finset (Fin n)) :
    abarFrom q w T V ≤ F V / Fmin * r ^ T := by
  by_cases hex : ∃ V0 : Finset (Fin n), ¬ Absorbed V0
  · obtain ⟨V0, hV0⟩ := hex
    have hr : 0 ≤ r := by
      by_contra hneg
      push Not at hneg
      have h1 : 0 ≤ ∑ D, annVoter q w V0 D * F D :=
        Finset.sum_nonneg fun D _ => mul_nonneg (annVoter_nonneg hw _ _) (hF D)
      have h2 := hlyap V0 hV0
      have h3 := hmin V0 hV0
      nlinarith
    have hG := annVoter_pow_lyap hr hw hsum hF0 hlyap T V
    calc abarFrom q w T V
        ≤ ∑ D ∈ Finset.univ.filter (fun D => ¬ Absorbed D), (annVoter q w ^ T) V D * (F D / Fmin) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hD' : ¬ Absorbed D := (Finset.mem_filter.1 hD).2
          have : 1 ≤ F D / Fmin := by rw [le_div_iff₀ hFmin]; linarith [hmin D hD']
          nlinarith [annVoter_pow_nonneg (q := q) hw T V D]
      _ ≤ ∑ D, (annVoter q w ^ T) V D * (F D / Fmin) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun D _ _ =>
            mul_nonneg (annVoter_pow_nonneg hw T V D) (div_nonneg (hF D) hFmin.le)
      _ = (∑ D, (annVoter q w ^ T) V D * F D) / Fmin := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ r ^ T * F V / Fmin := div_le_div_of_nonneg_right hG hFmin.le
      _ = F V / Fmin * r ^ T := by ring
  · push Not at hex
    have : abarFrom q w T V = 0 := by
      unfold abarFrom
      refine Finset.sum_eq_zero fun D hD => ?_
      exact absurd (hex D) (Finset.mem_filter.1 hD).2
    rw [this, hF0 V (hex V)]; simp

/-! ## Non-absorbed sets and the coin bias -/

theorem card_of_not_absorbed {V : Finset (Fin n)} (hV : ¬ Absorbed V) : 1 ≤ V.card ∧ V.card + 1 ≤ n := by
  unfold Absorbed at hV
  push Not at hV
  refine ⟨Finset.card_pos.2 hV.1, ?_⟩
  have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hV.2)
  simpa using this

theorem singleton_not_absorbed (hn : 2 ≤ n) (y : Fin n) : ¬ Absorbed ({y} : Finset (Fin n)) := by
  intro h
  rcases h with h | h
  · simp at h
  · have := congrArg Finset.card h
    simp at this
    omega

theorem coefP_ge_half (hq : 1 ≤ q) : 1 / 2 ≤ coefP q := by
  unfold coefP
  have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem coefP_ge (q : ℕ) (hq : 2 ≤ q) : 4 / 5 ≤ coefP q := by
  unfold coefP
  have : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

end StrongDesign
