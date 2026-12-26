import Designs.TwoCopies.ConflictCounts.BlockCriterionProof

/-!
# Random edges and cut weights

`T` independent random edges with law `w`, bounded through the weights of the cuts. Everything here follows from
`randomEdgeBoundary` and `connectivityTheorem`.

## Main results

* `StrongDesign.Boundary.annAdvantage_eq_concat`: the advantage of `T` i.i.d. gates is that of `T` independent
  random-edge blocks.
* `StrongDesign.Boundary.annAdvantage_le_of_profile`: the count of `randomEdgeBoundary` for `annAdvantage`.
* **`StrongDesign.annAdvantage_le_of_cutW_min`**: `T ≥ (34/c) log (2n/ε)` random edges give advantage at most `ε` for
  every two-query experiment, of any query types.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule

variable {n q : ℕ}

/-! ## Random edges as independent blocks -/

namespace Boundary

/-- A function of the length and the tuple of a schedule does not see the passage through lists. -/
theorem apply_get_ofFn {β : Type*} {T : ℕ} (S : Fin T → Edge n) (F : (M : ℕ) → (Fin M → Edge n) → β) :
    F (List.ofFn S).length (List.ofFn S).get = F T S :=
  congrArg (fun p : Σ M, Fin M → Edge n => F p.1 p.2) (List.equivSigmaTuple.right_inv ⟨T, S⟩)

/-- The mean over `T` independent random-edge blocks is the weighted sum over all schedules of length `T`. -/
theorem mean_concat_edgeBlock (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (f : List (Edge n) → ℝ) :
    (concat (List.replicate T (edgeBlock w h0 h1))).mean f =
      ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S) := by
  induction T generalizing f with
  | zero =>
    rw [List.replicate_zero, mean_concat_nil]
    simp [schedWeight]
  | succ T ih =>
    rw [List.replicate_succ]
    change ((edgeBlock w h0 h1).append (concat (List.replicate T (edgeBlock w h0 h1)))).mean f = _
    rw [mean_append]
    change ∑ e : Edge n, w e * (concat (List.replicate T (edgeBlock w h0 h1))).mean (fun S => f ([e] ++ S)) = _
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (T + 1) => Edge n), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [schedWeight, Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]

/-- The advantage of `T` i.i.d. gates is the advantage of `T` independent random-edge blocks. -/
theorem annAdvantage_eq_concat [NeZero q] (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (Q₁ Q₂ : Query) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) w T Q₁ Q₂ x = (concat (List.replicate T (edgeBlock w h0 h1))).advantage Q₁ Q₂ x := by
  unfold annAdvantage RandomSchedule.advantage
  rw [mean_concat_edgeBlock]
  congr 2
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  exact (apply_get_ofFn S fun M R => ∫ g, accept Q₁ Q₂ x (circuit R g) ∂ gateMeasure q M).symm

/-- The voter model over `T` i.i.d. gates is the annealed voter chain. -/
theorem mean_ex_edgeBlock {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) (V : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    ((concat (List.replicate T (edgeBlock w h0 h1))).mean fun S => Coins.ex q S V f) =
      ∑ D, (annVoter q w ^ T) V D * f D := by
  rw [mean_concat_edgeBlock, ← sum_schedWeight_voterKernel q w T]
  simp only [Coins.ex_ofFn_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  simp [Matrix.sum_apply, sum_mul, mul_assoc]

theorem sum_inv_le {m n : ℕ} (hm : 1 ≤ m) (h : (m : ℝ) ≤ n) :
    ∑ s ∈ Icc 1 m, ((s : ℝ))⁻¹ ≤ 1 + log n := by
  have h1 := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  have h2 : log m ≤ log n := log_le_log (by exact_mod_cast hm) h
  linarith only [h1, h2]

theorem sigma_id_le (hn : 2 ≤ n) : sigmaF n (fun s => (s : ℝ)) ≤ 1 + log ((n : ℝ) / 2) := by
  unfold sigmaF
  have h1 := harmonic_le_one_add_log (n / 2)
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  have h2 : log ((n / 2 : ℕ) : ℝ) ≤ log ((n : ℝ) / 2) :=
    log_le_log (by exact_mod_cast (by omega : 0 < n / 2)) (by exact_mod_cast Nat.cast_div_le (m := n) (n := 2))
  simp only [one_div]
  linarith only [h1, h2]

/-- A sum of a nonnegative function of the smaller side over all sizes is at most twice the sum up to `n / 2`. -/
theorem sum_min_le (F : ℕ → ℝ) (hF : ∀ s ∈ Icc 1 (n / 2), 0 ≤ F s) :
    ∑ s ∈ Ico 1 n, F (min s (n - s)) ≤ 2 * ∑ s ∈ Icc 1 (n / 2), F s := by
  have h1 : ∑ s ∈ (Ico 1 n).filter (fun s => 2 * s ≤ n), F (min s (n - s)) ≤ ∑ s ∈ Icc 1 (n / 2), F s := by
    rw [Finset.sum_congr rfl (g := F) fun s hs => by
      rw [mem_filter, mem_Ico] at hs
      rw [min_eq_left (by omega)]]
    refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s hs _ => hF s hs
    rw [mem_filter, mem_Ico] at hs
    rw [mem_Icc]
    omega
  have h2 : ∑ s ∈ (Ico 1 n).filter (fun s => ¬ 2 * s ≤ n), F (min s (n - s)) ≤ ∑ s ∈ Icc 1 (n / 2), F s := by
    rw [Finset.sum_congr rfl (g := fun s : ℕ => F (n - s)) fun s hs => by
      rw [mem_filter, mem_Ico] at hs
      rw [min_eq_right (by omega)]]
    rw [← sum_image (s := (Ico 1 n).filter fun s => ¬ 2 * s ≤ n) (g := fun s => n - s) (f := F)]
    · refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun s hs _ => hF s hs
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      rw [mem_filter, mem_Ico] at hs
      rw [mem_Icc]
      omega
    · intro a ha b hb hab
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at ha hb
      dsimp only at hab
      omega
  rw [← sum_filter_add_sum_filter_not (Ico 1 n) (fun s => 2 * s ≤ n)]
  linarith only [h1, h2]

theorem sum_inv_min_le (hn : 2 ≤ n) :
    ∑ s ∈ Ico 1 n, (((min s (n - s) : ℕ) : ℝ))⁻¹ ≤ 2 * (1 + log ((n : ℝ) / 2)) := by
  have hb := sigma_id_le hn
  unfold sigmaF at hb
  simp only [one_div] at hb
  have h := sum_min_le (n := n) (fun s => ((s : ℝ))⁻¹) fun s _ => by positivity
  linarith only [h, hb]

/-- Two queries in the same direction: `T ≥ 2((q + 1)/(q - 1))² log (n/ε)/c` gates, `c` a lower bound on every cut
weight. -/
theorem same_le_rate [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    {c ε : ℝ} (hc : 0 < c) (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (T : ℕ) (hT : 2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * log (n / ε) / c ≤ T) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward = Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcross : (edgeBlock w h0 h1).CrossesCuts c := by
    classical
    intro A hA hAu
    refine (hcut A fun h => h.elim hA.ne_empty hAu).trans (le_of_eq ?_)
    unfold cutW
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    dsimp only [edgeBlock]
    by_cases h : IsConflict A e <;> simp [h]
  have hcount : T ≤ countBlocks (RandomSchedule.CrossesCuts c) (List.replicate T (edgeBlock w h0 h1)) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using hcross)]
  rw [annAdvantage_eq_concat w h0 h1]
  refine (connectivityTheorem n q hq hn _ T c hc.le hcount Q₁ Q₂ hQ α x).trans ?_
  obtain ⟨r0, r1⟩ := same_rate hq
  have hrr := mergeRate_le q
  set r := ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))
  have hc1 := le_one_of_crossesCuts hn hcross
  have hb : 0 ≤ 1 - c * r := by nlinarith only [hc1, hc, r0, r1]
  have hL : 0 ≤ log (n / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn'])
  have hrT : log (n / ε) ≤ c * r * T := by
    have hq' : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith only [this]
    have h3 := (mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).1 hT) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hrr (mul_nonneg (Nat.cast_nonneg T) hc.le))
    have e : ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2) *
        (2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * log (n / ε)) = log (n / ε) := by
      field_simp
    linarith only [h3, e]
  have hpow : (1 - c * r) ^ T ≤ ε / n := by
    refine (pow_le_pow_left₀ hb (one_sub_le_exp_neg (c * r)) T).trans ?_
    rw [← exp_nat_mul, ← le_log_iff_exp_le (by positivity)]
    have e : log (ε / n) = -log (n / ε) := by rw [← log_inv, inv_div]
    rw [e]
    linarith only [hrT]
  calc ((n : ℝ) - 1) * (1 - c * r) ^ T ≤ n * (ε / n) :=
        mul_le_mul (by linarith only) hpow (pow_nonneg hb T) (by positivity)
    _ = ε := by field_simp

/-- `same_le_rate` with a count that does not depend on `q`. -/
theorem same_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    {c ε : ℝ} (hc : 0 < c) (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (T : ℕ) (hT : 18 / c * log (n / ε) ≤ T) (Q₁ Q₂ : Query) (hQ : Q₁.forward = Q₂.forward)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 ≤ log (n / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn'])
  refine same_le_rate hq hn w h0 h1 hc hcut hε hε1 T (le_trans ?_ hT) Q₁ Q₂ hQ x
  have h3 : (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 ≤ 9 := by
    have : ((q : ℝ) + 1) / ((q : ℝ) - 1) ≤ 3 := by
      rw [div_le_iff₀ (by linarith only [hq'])]
      linarith only [hq']
    have h4 : 0 ≤ ((q : ℝ) + 1) / ((q : ℝ) - 1) := div_nonneg (by positivity) (by linarith only [hq'])
    nlinarith only [this, h4]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL) hc.le
  linarith only [h3]

/-- `randomEdgeBoundary` for `annAdvantage`: `T ≥ 8 ∑ 1/φ + (18/c) log (2n/ε)` random edges, for a boundary profile
`φ ≥ c`. -/
theorem annAdvantage_le_of_profile [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (φ : ℕ → ℝ) {c ε : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s < n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 8 * ∑ s ∈ Ico 1 n, 1 / φ s + 18 / c * log (2 * n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  rw [annAdvantage_eq_concat w h0 h1]
  exact randomEdgeBoundary n q hq hn w h0 h1 φ c ε T hc hφ hcut hε hε1 hT Q₁ Q₂ α x

/-- `T ≥ (34/c) log (2n/ε)` random edges, for a boundary profile `φ ≥ c` with `c ∑ 1/φ ≤ 2 log (2n)`. -/
theorem annAdvantage_le_of_profile_log [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (φ : ℕ → ℝ) {c ε : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s < n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A)
    (hS : c * ∑ s ∈ Ico 1 n, (φ s)⁻¹ ≤ 2 * log (2 * n)) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 34 / c * log (2 * n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine annAdvantage_le_of_profile hq hn w h0 h1 φ hc hφ hcut hε hε1 T (le_trans ?_ hT) Q₁ Q₂ x
  have hl : log (2 * n) ≤ log (2 * n / ε) :=
    log_le_log (by positivity) (le_div_self (by positivity) hε hε1)
  have h2 : ∑ s ∈ Ico 1 n, (φ s)⁻¹ ≤ 2 * log (2 * n / ε) / c := by
    rw [le_div_iff₀ hc]
    linarith only [hS, hl]
  have e : 34 / c * log (2 * n / ε) = 8 * (2 * log (2 * n / ε) / c) + 18 / c * log (2 * n / ε) := by ring
  simp only [one_div]
  linarith only [h2, e]

end Boundary

/-! ## Cuts proportional to the smaller side -/

open Boundary in
/-- **Strong 2-designs from random edges.** If every cut has weight at least `c min(|A|, n - |A|)`, `c > 0`, then
`T ≥ (34/c) log (2n/ε)` random edges have advantage at most `ε` for every two-query experiment. -/
theorem annAdvantage_le_of_cutW_min [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) {c ε : ℝ} (hc : 0 < c)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c * (min A.card (n - A.card) : ℕ) ≤ cutW w A)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ) (hT : 34 / c * log (2 * n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type}
    [Fintype α] [DecidableEq α] (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine annAdvantage_le_of_profile_log hq hn w h0 h1 (fun s => c * (min s (n - s) : ℕ)) hc (fun s a b => ?_) hcut ?_
    hε hε1 T hT Q₁ Q₂ x
  · have : (1 : ℝ) ≤ (min s (n - s) : ℕ) := by exact_mod_cast (by omega : 1 ≤ min s (n - s))
    exact le_mul_of_one_le_right hc.le this
  · have e : c * ∑ s ∈ Ico 1 n, (c * (min s (n - s) : ℕ))⁻¹ = ∑ s ∈ Ico 1 n, (((min s (n - s) : ℕ) : ℝ))⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by rw [mul_inv, mul_inv_cancel_left₀ hc.ne']
    have l2 := log_two_gt_d9
    norm_num at l2
    rw [e]
    refine (sum_inv_min_le hn).trans ?_
    rw [log_div hn0.ne' two_ne_zero, log_mul two_ne_zero hn0.ne']
    linarith only [l2]

end StrongDesign

end
