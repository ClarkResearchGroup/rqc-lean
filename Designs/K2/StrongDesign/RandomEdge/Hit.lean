import StrongDesign.RandomEdge.FirstMoment
import StrongDesign.RandomEdge.HitStatement
import StrongDesign.RandomEdge.Restart

/-!
# Strong 2-designs from a hitting time

Write `D_t` for the annealed voter `annVoter q w`, `p = coefP q = q²/(q² + 1)`. Suppose `P[x ∈ D_τ | D_0 = {y}] ≥ c`
for all sites `x ≠ y`. Then the chain is absorbed with high probability after `O(τ log(n/ε)/c)` steps:

1. Each step changes `|D|` by `+1` with probability `p` and by `−1` with probability `1 − p`, when it changes it. A site
   outside `V` that is in `D_τ` was switched on by a successful step, so
   `(2p − 1) E|D_τ \ V| ≤ p (E|D_τ| − |V|)` for `D_0 = V` (`sum_card_sdiff_le`).
2. By monotonicity the hypothesis holds from every nonempty `V`, so `E|D_τ \ V| ≥ c (n − |V|)`. Hence the expected number
   of inactive sites, set to `0` at `∅`, shrinks by the factor `1 − c (1 − q⁻²)` every `τ` steps (`HitHyp.contract`).
3. That number is at least `1` until absorption, which gives `HitHyp.abarFrom_le`.

For two queries of the same direction one needs a lower bound on the cuts, and leaving `V` within `τ` steps has
probability at most `τ w(∂V)`, so `w(∂V) ≥ c/τ` (`HitHyp.le_cut`).

## Main results (namespace `StrongDesign`)

* `HitHyp.contract`: the contraction over `τ` steps.
* `HitHyp.abarFrom_le`: `ᾱ_y(T) ≤ n exp(−c (1 − q⁻²) k)` for `k τ ≤ T`.
* `hitHyp_of_fill`: the fill hypothesis of `StrongDesignRandomEdgeFill` implies the hitting hypothesis.
* `strongDesignRandomEdgeHit : StrongDesignRandomEdgeHit` (`RandomEdge/HitStatement.lean`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ} {w : Edge n → ℝ}

/-! ## One step -/

/-- Expected size after one step: `|D| + (2p − 1) w(∂D)`. -/
theorem annVoter_sum_card (hw1 : ∑ e, w e = 1) (D : Finset (Fin n)) :
    ∑ D', annVoter q w D D' * (D'.card : ℝ) = D.card + (2 * coefP q - 1) * cutW w D := by
  have h := annVoter_apply_sum_card (q := q) hw1 D (fun m => (m : ℝ))
  refine h.trans ?_
  rcases Finset.eq_empty_or_nonempty D with rfl | hD
  · have : cutW w (∅ : Finset (Fin n)) = 0 := by simp [cutW, IsConflict]
    rw [this]; ring
  · have h1 : 1 ≤ D.card := Finset.card_pos.2 hD
    push_cast [Nat.cast_sub h1]
    ring

/-- Expected number of sites switched on by one step: `p w(∂D)`. -/
theorem annVoter_sum_card_sdiff (D : Finset (Fin n)) :
    ∑ D', annVoter q w D D' * ((D' \ D).card : ℝ) = coefP q * cutW w D := by
  rw [annVoter_apply_sum, cutW, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : IsConflict D e
  · have h1 : ((insert e.1.1 (insert e.1.2 D)) \ D).card = 1 := by
      have hs : D ⊆ insert e.1.1 (insert e.1.2 D) :=
        (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      have := Finset.card_sdiff_add_card_eq_card hs
      have := (card_conflict h).1
      omega
    have h2 : ((D.erase e.1.1).erase e.1.2) \ D = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.2 ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    simp only [h, ↓reduceIte, h1, h2, Finset.card_empty]
    push_cast
    ring
  · simp [h]

/-- Leaving a set `V` requires a gate on its boundary. -/
theorem annVoter_sum_not_subset (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (V D : Finset (Fin n)) :
    ∑ D', annVoter q w D D' * (if D' ⊆ V then 0 else 1) ≤ (if D ⊆ V then 0 else 1) + cutW w V := by
  have hcut : 0 ≤ cutW w V := Finset.sum_nonneg fun e _ => hw e
  by_cases hD : D ⊆ V
  · rw [annVoter_apply_sum, ite_eq_left hD, zero_add, cutW, Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h : IsConflict D e
    · have h2 : (D.erase e.1.1).erase e.1.2 ⊆ V :=
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hD
      by_cases h3 : insert e.1.1 (insert e.1.2 D) ⊆ V
      · simp only [h, h2, h3, ↓reduceIte, mul_zero, add_zero]
        split_ifs
        · exact hw e
        · exact le_rfl
      · have hV : IsConflict V e := by
          have h3' : ¬ (e.1.1 ∈ V ∧ e.1.2 ∈ V) := fun ⟨a, b⟩ =>
            h3 (Finset.insert_subset a (Finset.insert_subset b hD))
          rcases h with ⟨a, _⟩ | ⟨_, b⟩
          · exact Or.inl ⟨hD a, fun b => h3' ⟨hD a, b⟩⟩
          · exact Or.inr ⟨fun a => h3' ⟨a, hD b⟩, hD b⟩
        simp only [h, h2, h3, hV, ↓reduceIte, mul_zero, add_zero, mul_one]
        exact mul_le_of_le_one_right (hw e) (Coins.coefP_le_one q)
    · simp only [h, ↓reduceIte, mul_zero]
      split_ifs
      · exact hw e
      · exact le_rfl
  · have h1 : ∑ D', annVoter q w D D' * (if D' ⊆ V then (0 : ℝ) else 1) ≤ ∑ D', annVoter q w D D' :=
      Finset.sum_le_sum fun D' _ => mul_le_of_le_one_right (annVoter_nonneg hw _ _) (by split_ifs <;> norm_num)
    rw [annVoter_row_sum hw1] at h1
    simp only [hD, ↓reduceIte]
    linarith

/-! ## `T` steps -/

theorem annVoter_pow_succ_apply_sum (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n))
    (F : Finset (Fin n) → ℝ) :
    ∑ D, (annVoter q w ^ (T + 1)) V D * F D =
      ∑ D, (annVoter q w ^ T) V D * ∑ D', annVoter q w D D' * F D' := by
  simpa using annVoter_pow_add_apply_sum q w T 1 V F

/-- **Successes against growth.** The expected number of sites outside `V` that are in the set after `T` steps, times
`2p − 1`, is at most `p` times the expected growth of the set: each such site was switched on by its own successful
gate, and the growth is the number of successes minus the number of failures. -/
theorem sum_card_sdiff_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hq : 1 ≤ q) (T : ℕ) (V : Finset (Fin n)) :
    (2 * coefP q - 1) * ∑ D, (annVoter q w ^ T) V D * ((D \ V).card : ℝ) ≤
      coefP q * (∑ D, (annVoter q w ^ T) V D * (D.card : ℝ) - V.card) := by
  have hp : 0 ≤ 2 * coefP q - 1 := by linarith [coefP_ge_half hq]
  induction T with
  | zero => simp [Matrix.one_apply]
  | succ T ih =>
    have hS : ∑ D, (annVoter q w ^ (T + 1)) V D * ((D \ V).card : ℝ) ≤
        ∑ D, (annVoter q w ^ T) V D * ((D \ V).card : ℝ) +
          coefP q * ∑ D, (annVoter q w ^ T) V D * cutW w D := by
      rw [annVoter_pow_succ_apply_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun D _ => ?_
      have h1 : ∑ D', annVoter q w D D' * ((D' \ V).card : ℝ) ≤ (D \ V).card + coefP q * cutW w D := by
        calc ∑ D', annVoter q w D D' * ((D' \ V).card : ℝ)
            ≤ ∑ D', annVoter q w D D' * (((D \ V).card : ℝ) + ((D' \ D).card : ℝ)) := by
              refine Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left ?_ (annVoter_nonneg hw _ _)
              have hsub : D' \ V ⊆ (D \ V) ∪ (D' \ D) := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
                tauto
              exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ = (D \ V).card + coefP q * cutW w D := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, annVoter_row_sum hw1, one_mul,
                annVoter_sum_card_sdiff]
      calc (annVoter q w ^ T) V D * ∑ D', annVoter q w D D' * ((D' \ V).card : ℝ)
          ≤ (annVoter q w ^ T) V D * ((D \ V).card + coefP q * cutW w D) :=
            mul_le_mul_of_nonneg_left h1 (annVoter_pow_nonneg hw T V D)
        _ = _ := by ring
    have hC : ∑ D, (annVoter q w ^ (T + 1)) V D * (D.card : ℝ) =
        ∑ D, (annVoter q w ^ T) V D * (D.card : ℝ) +
          (2 * coefP q - 1) * ∑ D, (annVoter q w ^ T) V D * cutW w D := by
      rw [annVoter_pow_succ_apply_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [annVoter_sum_card hw1]
      ring
    have h2 := mul_le_mul_of_nonneg_left hS hp
    rw [hC]
    linarith

/-- The probability of having left `V ∋ y` within `T` steps is at most `T w(∂V)`. -/
theorem sum_not_subset_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) {V D₀ : Finset (Fin n)}
    (h0 : D₀ ⊆ V) : ∑ D, (annVoter q w ^ T) D₀ D * (if D ⊆ V then 0 else 1) ≤ T * cutW w V := by
  induction T with
  | zero =>
    refine le_of_eq ?_
    rw [Finset.sum_eq_single D₀]
    · simp [h0]
    · intro D _ hD
      rw [pow_zero, Matrix.one_apply_ne (Ne.symm hD), zero_mul]
    · simp
  | succ T ih =>
    rw [annVoter_pow_succ_apply_sum]
    calc ∑ D, (annVoter q w ^ T) D₀ D * ∑ D', annVoter q w D D' * (if D' ⊆ V then 0 else 1)
        ≤ ∑ D, (annVoter q w ^ T) D₀ D * ((if D ⊆ V then 0 else 1) + cutW w V) :=
          Finset.sum_le_sum fun D _ =>
            mul_le_mul_of_nonneg_left (annVoter_sum_not_subset hw hw1 V D) (annVoter_pow_nonneg hw T _ D)
      _ = ∑ D, (annVoter q w ^ T) D₀ D * (if D ⊆ V then 0 else 1) + cutW w V := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, annVoter_pow_row_sum hw1, one_mul]
      _ ≤ ((T + 1 : ℕ) : ℝ) * cutW w V := by push_cast; linarith

theorem annVoter_pow_absorbed (hw1 : ∑ e, w e = 1) {V : Finset (Fin n)} (hV : Absorbed V) (T : ℕ)
    (F : Finset (Fin n) → ℝ) : ∑ D, (annVoter q w ^ T) V D * F D = F V := by
  induction T generalizing F with
  | zero => simp [Matrix.one_apply]
  | succ T ih =>
    rw [annVoter_pow_succ_apply_sum, ih]
    simp_rw [annVoter_absorbed hw1 hV]
    simp

/-! ## The hitting hypothesis -/

/-- `P[x ∈ D_τ | D_0 = {y}] ≥ c` for all `x ≠ y`. -/
def HitHyp (q : ℕ) (w : Edge n → ℝ) (τ : ℕ) (c : ℝ) : Prop :=
  ∀ x y : Fin n, x ≠ y → c ≤ ∑ D with x ∈ D, (annVoter q w ^ τ) {y} D

/-- Filling implies hitting. -/
theorem hitHyp_of_fill (hw : ∀ e, 0 ≤ w e) {τ : ℕ} {c : ℝ}
    (hfill : ∀ x : Fin n, c ≤ (annVoter q w ^ τ) {x} Finset.univ) : HitHyp q w τ c := by
  intro x y _
  exact (hfill y).trans (Finset.single_le_sum (f := fun D => (annVoter q w ^ τ) {y} D)
    (fun D _ => annVoter_pow_nonneg hw τ _ D) (by simp))

/-- Hitting passes to every starting set that is not empty. -/
theorem HitHyp.of_mem (hw : ∀ e, 0 ≤ w e) {τ : ℕ} {c : ℝ} (h : HitHyp q w τ c) {V : Finset (Fin n)}
    {x y : Fin n} (hy : y ∈ V) (hx : x ∉ V) :
    c ≤ ∑ D, (annVoter q w ^ τ) V D * (if x ∈ D then 1 else 0) := by
  have h1 := h x y (fun hxy => hx (hxy ▸ hy))
  rw [Finset.sum_filter] at h1
  have h2 := annVoter_pow_apply_sum_mono (q := q) hw τ (F := fun D => if x ∈ D then (1 : ℝ) else 0)
    (V := {y}) (V' := V) ?_ (Finset.singleton_subset_iff.2 hy)
  · refine h1.trans (le_trans (le_of_eq ?_) h2)
    exact Finset.sum_congr rfl fun D _ => by split_ifs <;> simp
  · intro D D' hD
    by_cases hxD : x ∈ D
    · simp [hxD, hD hxD]
    · simp only [hxD, ↓reduceIte]
      split_ifs <;> norm_num

/-- Every cut has weight at least `c/τ`. -/
theorem HitHyp.le_cut (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {τ : ℕ} {c : ℝ} (h : HitHyp q w τ c)
    {V : Finset (Fin n)} (hV : ¬ Absorbed V) : c ≤ τ * cutW w V := by
  unfold Absorbed at hV
  push Not at hV
  obtain ⟨y, hy⟩ := hV.1
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V := by
    by_contra hcon
    push Not at hcon
    exact hV.2 (Finset.eq_univ_iff_forall.2 hcon)
  refine (h.of_mem hw hy hx).trans (le_trans ?_ (sum_not_subset_le (q := q) hw hw1 τ (Finset.Subset.refl V)))
  refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (annVoter_pow_nonneg hw τ V D)
  by_cases hxD : x ∈ D
  · have : ¬ D ⊆ V := fun hs => hx (hs hxD)
    simp [hxD, this]
  · simp only [hxD, ↓reduceIte]
    split_ifs <;> norm_num

/-- Number of inactive sites, set to `0` once the chain has died. -/
def inactive (D : Finset (Fin n)) : ℝ := if D = ∅ then 0 else (n : ℝ) - D.card

theorem inactive_nonneg (D : Finset (Fin n)) : 0 ≤ inactive D := by
  unfold inactive
  split_ifs
  · exact le_rfl
  · have : (D.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ D).trans (by simp)
    linarith

theorem inactive_le (D : Finset (Fin n)) : inactive D ≤ (n : ℝ) - D.card := by
  unfold inactive
  split_ifs with h
  · subst h; simp
  · exact le_rfl

theorem notAbs_le_inactive (D : Finset (Fin n)) : Coins.notAbs D ≤ inactive D := by
  by_cases hD : Absorbed D
  · simpa [Coins.notAbs, hD] using inactive_nonneg D
  · have h1 : D ≠ ∅ := fun h => hD (Or.inl h)
    have h2 : ((D.card + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (card_of_not_absorbed hD).2
    push_cast at h2
    simp only [Coins.notAbs, inactive, hD, h1, ↓reduceIte]
    linarith

/-- **Contraction.** Over `τ` steps the expected number of inactive sites, counted while the chain is alive, shrinks by
the factor `1 − c (2p − 1)/p`. -/
theorem HitHyp.contract (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hq : 1 ≤ q) {τ : ℕ} {c : ℝ}
    (h : HitHyp q w τ c) (V : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ τ) V D * inactive D ≤ (1 - c * ((2 * coefP q - 1) / coefP q)) * inactive V := by
  have hp0 : 0 < coefP q := by linarith [coefP_ge_half hq]
  have hp1 : 0 ≤ 2 * coefP q - 1 := by linarith [coefP_ge_half hq]
  rcases Finset.eq_empty_or_nonempty V with rfl | ⟨y, hy⟩
  · rw [annVoter_pow_absorbed hw1 (Or.inl rfl)]
    simp [inactive]
  have hV : V ≠ ∅ := Finset.ne_empty_of_mem hy
  have hin : inactive V = (n : ℝ) - V.card := by simp [inactive, hV]
  -- hitting, summed over the sites outside `V`
  have hhit : c * ((n : ℝ) - V.card) ≤ ∑ D, (annVoter q w ^ τ) V D * ((D \ V).card : ℝ) := by
    have h1 : ∑ x ∈ Vᶜ, c ≤ ∑ x ∈ Vᶜ, ∑ D, (annVoter q w ^ τ) V D * (if x ∈ D then 1 else 0) :=
      Finset.sum_le_sum fun x hx => h.of_mem hw hy (Finset.mem_compl.1 hx)
    have h2 : ∑ x ∈ Vᶜ, c = c * ((n : ℝ) - V.card) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub ((Finset.card_le_univ V).trans (by simp))]
      ring
    have h3 : ∑ x ∈ Vᶜ, ∑ D, (annVoter q w ^ τ) V D * (if x ∈ D then (1 : ℝ) else 0) =
        ∑ D, (annVoter q w ^ τ) V D * ((D \ V).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext x
      simp [and_comm]
    rw [h2, h3] at h1
    exact h1
  have hgrow := sum_card_sdiff_le (q := q) hw hw1 hq τ V
  have hle : ∑ D, (annVoter q w ^ τ) V D * inactive D ≤
      (n : ℝ) - ∑ D, (annVoter q w ^ τ) V D * (D.card : ℝ) := by
    calc ∑ D, (annVoter q w ^ τ) V D * inactive D
        ≤ ∑ D, (annVoter q w ^ τ) V D * ((n : ℝ) - D.card) :=
          Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (inactive_le D) (annVoter_pow_nonneg hw τ V D)
      _ = _ := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, annVoter_pow_row_sum hw1, one_mul]
  have hkey : (2 * coefP q - 1) / coefP q * (c * ((n : ℝ) - V.card)) ≤
      ∑ D, (annVoter q w ^ τ) V D * (D.card : ℝ) - V.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
    have := mul_le_mul_of_nonneg_left hhit hp1
    linarith
  rw [hin]
  nlinarith

/-- Iterated contraction. -/
theorem HitHyp.contract_iterate (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hq : 1 ≤ q) {τ : ℕ} {c : ℝ}
    (h : HitHyp q w τ c) (hr : 0 ≤ 1 - c * ((2 * coefP q - 1) / coefP q)) (k : ℕ) (V : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ (k * τ)) V D * inactive D ≤
      (1 - c * ((2 * coefP q - 1) / coefP q)) ^ k * inactive V := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [add_one_mul, annVoter_pow_add_apply_sum]
    calc ∑ D', (annVoter q w ^ (k * τ)) V D' * ∑ D, (annVoter q w ^ τ) D' D * inactive D
        ≤ ∑ D', (annVoter q w ^ (k * τ)) V D' * ((1 - c * ((2 * coefP q - 1) / coefP q)) * inactive D') :=
          Finset.sum_le_sum fun D' _ =>
            mul_le_mul_of_nonneg_left (h.contract hw hw1 hq D') (annVoter_pow_nonneg hw _ V D')
      _ = (1 - c * ((2 * coefP q - 1) / coefP q)) *
            ∑ D', (annVoter q w ^ (k * τ)) V D' * inactive D' := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (1 - c * ((2 * coefP q - 1) / coefP q)) *
            ((1 - c * ((2 * coefP q - 1) / coefP q)) ^ k * inactive V) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by ring

theorem coefP_ratio (hq : 1 ≤ q) : (2 * coefP q - 1) / coefP q = 1 - 1 / (q : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold coefP
  field_simp
  ring

/-- **Hitting implies filling.** If `P[x ∈ D_τ | D_0 = {y}] ≥ c` for all `x ≠ y`, the chain started at one site is not
absorbed after `T ≥ k τ` steps with probability at most `n exp(−c (1 − q⁻²) k)`. -/
theorem HitHyp.abarFrom_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hq : 1 ≤ q) {τ : ℕ} {c : ℝ}
    (h : HitHyp q w τ c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {k T : ℕ} (hk : k * τ ≤ T) (y : Fin n) :
    abarFrom q w T {y} ≤ n * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * k)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : 1 - 1 / (q : ℝ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    linarith
  have hs0 : 0 ≤ 1 - 1 / (q : ℝ) ^ 2 := by
    have : 1 / (q : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hr : 0 ≤ 1 - c * (1 - 1 / (q : ℝ) ^ 2) := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hit := h.contract_iterate hw hw1 hq (by rw [coefP_ratio hq]; exact hr) k {y}
  rw [coefP_ratio hq] at hit
  have hin : inactive ({y} : Finset (Fin n)) ≤ n := by
    refine (inactive_le _).trans ?_
    simp
  calc abarFrom q w (k * τ + s) {y} ≤ abarFrom q w (k * τ) {y} := abarFrom_add_le hw hw1 _ _ _
    _ ≤ ∑ D, (annVoter q w ^ (k * τ)) {y} D * inactive D := by
        rw [abarFrom_eq_sum]
        exact Finset.sum_le_sum fun D _ =>
          mul_le_mul_of_nonneg_left (notAbs_le_inactive D) (annVoter_pow_nonneg hw _ _ D)
    _ ≤ (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ k * inactive ({y} : Finset (Fin n)) := hit
    _ ≤ Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2))) ^ k * n := by
        refine mul_le_mul ?_ hin (inactive_nonneg _) (by positivity)
        exact pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp (-(c * (1 - 1 / (q : ℝ) ^ 2)))]) k
    _ = n * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * k)) := by
        rw [← Real.exp_nat_mul, mul_comm]
        congr 2
        ring

/-! ## Strong 2-designs from a hitting time -/

/-- Two queries of the same direction: `T ≥ randSameTimeCut n q cG ε` suffices when every cut has weight `≥ cG`. -/
theorem annAdvantage_le_of_cut [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {cG ε : ℝ} (hcG : 0 < cG) (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → cG ≤ cutW w A) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {T : ℕ} (hTs : randSameTimeCut n q cG ε ≤ T) {Q₁ Q₂ : Query} (hQ : Q₁.forward = Q₂.forward)
    (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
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

/-- The numerical step: `T ≥ randSameTimeCut n q (c/τ) ε` leaves enough windows of length `τ`. -/
theorem hit_windows (hq : 2 ≤ q) (hn : 2 ≤ n) {τ T : ℕ} (hτ : 0 < τ) {c ε : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : randSameTimeCut n q (c / τ) ε ≤ T) :
    2 * Real.log n - Real.log ε ≤ c * (1 - 1 / (q : ℝ) ^ 2) * (T / τ : ℕ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ
  set s : ℝ := 1 - 1 / (q : ℝ) ^ 2 with hs
  set R : ℝ := (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 with hR
  set L : ℝ := Real.log (35 * n / ε) with hL
  have hs1 : s ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    linarith
  have hs0 : 0 < s := by
    have : 1 / (q : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have hsR : 1 ≤ s * R := by
    have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hq0 : (0 : ℝ) < q := by linarith
    have e : s * R = ((q : ℝ) + 1) ^ 3 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1)) := by
      rw [hs, hR]
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q : ℝ)]
  have hLn : L = Real.log 35 + Real.log n - Real.log ε := by
    rw [hL, Real.log_div (by positivity) hε.ne', Real.log_mul (by norm_num) hn0.ne']
  have h35 : 1 ≤ Real.log 35 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hL0 : 0 ≤ L := by rw [hLn]; linarith
  have hlt : (T : ℝ) < ((T / τ : ℕ) + 1) * τ := by
    have h1 : T < T / τ * τ + τ := Nat.lt_div_mul_add hτ
    have h2 : ((T : ℕ) : ℝ) < ((T / τ * τ + τ : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hT' : 2 * R * L * τ / c ≤ T := by
    have : randSameTimeCut n q (c / τ) ε = 2 * R * L * τ / c := by
      unfold randSameTimeCut
      rw [← hR, ← hL]
      field_simp
    rw [← this]; exact hT
  have h3 : 2 * R * L < c * ((T / τ : ℕ) + 1) := by
    rw [div_le_iff₀ hc] at hT'
    have h4 : 2 * R * L * τ < c * ((T / τ : ℕ) + 1) * τ := by nlinarith
    exact lt_of_mul_lt_mul_right h4 hτR.le
  have h5 : 2 * L ≤ s * (2 * R * L) := by nlinarith
  have h6 : s * (2 * R * L) ≤ s * (c * ((T / τ : ℕ) + 1)) := mul_le_mul_of_nonneg_left h3.le hs0.le
  have h7 : s * c ≤ 1 := by nlinarith
  have h8 : 2 * L - 1 ≤ c * s * (T / τ : ℕ) := by nlinarith
  linarith

/-- **Strong 2-design from a hitting time.** -/
theorem strongDesignRandomEdgeHit : StrongDesignRandomEdgeHit := by
  intro n q _ w c ε τ hq hn hw0 hw1 hc hhit hε hε1 T hT Q₁ Q₂ α _ _ x
  have h : HitHyp q w τ c := hhit
  have hq1 : 1 ≤ q := by omega
  have hy : ¬ Absorbed ({⟨0, by omega⟩} : Finset (Fin n)) := not_absorbed_singleton hn _
  have hτ : 0 < τ := by
    rcases Nat.eq_zero_or_pos τ with h0 | h0
    · have := h.le_cut hw0 hw1 hy
      rw [h0] at this
      simp at this
      linarith
    · exact h0
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hc1 : c ≤ 1 := by
    refine (h ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun D _ _ =>
      annVoter_pow_nonneg hw0 τ _ D).trans (annVoter_pow_row_sum hw1 τ _).le
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine annAdvantage_le_of_cut hq hn hw0 hw1 (div_pos hc hτR) (fun A hA => ?_) hε hε1 hT hQ α x
    rw [div_le_iff₀ hτR, mul_comm]
    exact h.le_cut hw0 hw1 hA
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hwin := hit_windows hq hn hτ hc hc1 hε hε1 hT
    refine (annAdvantage_le_sum_abar hq hn w hw0 hw1 T Q₁ Q₂ hQ α x).trans ?_
    calc ∑ y, abarFrom q w T {y}
        ≤ ∑ _y : Fin n, (n : ℝ) * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * (T / τ : ℕ))) :=
          Finset.sum_le_sum fun y _ => h.abarFrom_le hw0 hw1 hq1 hc.le hc1 (Nat.div_mul_le_self T τ) y
      _ = (n : ℝ) * (n * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * (T / τ : ℕ)))) := by simp
      _ ≤ (n : ℝ) * (n * Real.exp (-(2 * Real.log n - Real.log ε))) := by
          gcongr
      _ = ε := by
          rw [show -(2 * Real.log n - Real.log ε) = Real.log ε - Real.log n - Real.log n by ring, Real.exp_sub,
            Real.exp_sub, Real.exp_log hε, Real.exp_log hn0]
          field_simp

end StrongDesign

end
