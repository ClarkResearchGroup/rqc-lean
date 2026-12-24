import Architectures.TwoDesignStatement
import Architectures.Grid.GridDProof
import Architectures.Hypercube.HypercubeWall
import Architectures.Matchings.Complete.RandomMatchings
import Architectures.RandomEdges.Depth
import StrongDesign.Brickwork.GridDAdj
import StrongDesign.Brickwork.GridDBrick
import StrongDesign.Core.BlockProof
import StrongDesign.ProofStrong
import StrongDesign.RandomEdge.ProofProfile
import StrongDesign.StrongAssembly
import StrongDesign.WallProof
import StrongKDesign.RandomEdge.Annealed.Chan

/-!
# Strong 2-designs, architecture by architecture: proofs

Proofs of the propositions of `Architectures/TwoDesignStatement.lean`, as corollaries of the criteria for independent
random blocks and of the annealed voter bound.

## Main results

* `StrongDesign.mean_concat_edgeBlock`, `StrongDesign.annAdvantage_eq_concat`: `T` independent random edges, as a sum
  over schedules and as `T` independent random blocks.
* `twoDesignExpansion`, `twoDesignAllToAll`, `twoDesignStar`, `twoDesignTypical`, `twoDesignTypicalAllToAll`,
  `twoDesignExpanderSweeps`, `twoDesignBrickworkWindows`, `twoDesignBrickwork`, `twoDesignBrickworkLine`,
  `twoDesignHypercube`, `twoDesignMatchings`, `twoDesignWeak`, `twoDesignWeakTree`.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign

variable {n q : ℕ}

/-! ## Random edges as independent blocks -/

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

namespace TwoDesign

/-! ## Harmonic sums -/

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

theorem sum_inv_min_le (hn : 2 ≤ n) :
    ∑ s ∈ Ico 1 n, (((min s (n - s) : ℕ) : ℝ))⁻¹ ≤ 2 * (1 + log ((n : ℝ) / 2)) := by
  have hb := sigma_id_le hn
  unfold sigmaF at hb
  simp only [one_div] at hb
  have h1 : ∑ s ∈ (Ico 1 n).filter (fun s => 2 * s ≤ n), (((min s (n - s) : ℕ) : ℝ))⁻¹ ≤
      ∑ s ∈ Icc 1 (n / 2), ((s : ℝ))⁻¹ := by
    rw [Finset.sum_congr rfl (g := fun s : ℕ => ((s : ℝ))⁻¹) fun s hs => by
      rw [mem_filter, mem_Ico] at hs
      rw [min_eq_left (by omega)]]
    refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => by positivity
    rw [mem_filter, mem_Ico] at hs
    rw [mem_Icc]
    omega
  have h2 : ∑ s ∈ (Ico 1 n).filter (fun s => ¬ 2 * s ≤ n), (((min s (n - s) : ℕ) : ℝ))⁻¹ ≤
      ∑ s ∈ Icc 1 (n / 2), ((s : ℝ))⁻¹ := by
    rw [Finset.sum_congr rfl (g := fun s : ℕ => (((n - s : ℕ) : ℝ))⁻¹) fun s hs => by
      rw [mem_filter, mem_Ico] at hs
      rw [min_eq_right (by omega)]]
    rw [← sum_image (s := (Ico 1 n).filter fun s => ¬ 2 * s ≤ n) (g := fun s => n - s)
      (f := fun t : ℕ => ((t : ℝ))⁻¹)]
    · refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun s _ _ => by positivity
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      rw [mem_filter, mem_Ico] at hs
      rw [mem_Icc]
      omega
    · intro a ha b hb hab
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at ha hb
      dsimp only at hab
      omega
  rw [← sum_filter_add_sum_filter_not (Ico 1 n) (fun s => 2 * s ≤ n)]
  linarith only [h1, h2, hb]

/-! ## Random edges with a boundary profile -/

/-- Two queries in the same direction: `T ≥ (18/c) log (n/ε)` gates, `c` a lower bound on every cut weight. -/
theorem same_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    {c ε : ℝ} (hc : 0 < c) (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (T : ℕ) (hT : 18 / c * log (n / ε) ≤ T) (Q₁ Q₂ : Query) (hQ : Q₁.forward = Q₂.forward)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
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
  set r := ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2)
  have hc1 := le_one_of_crossesCuts hn hcross
  have hb : 0 ≤ 1 - c * r := by nlinarith only [hc1, hc, r0, r1]
  have hL : 0 ≤ log (n / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn'])
  have h18 : 18 * log (n / ε) ≤ c * T := by
    have := mul_le_mul_of_nonneg_left hT hc.le
    have e : c * (18 / c * log (n / ε)) = 18 * log (n / ε) := by field_simp
    linarith only [this, e]
  have hpow : (1 - c * r) ^ T ≤ ε / n := by
    refine (pow_le_pow_left₀ hb (one_sub_le_exp_neg (c * r)) T).trans ?_
    rw [← exp_nat_mul, ← le_log_iff_exp_le (by positivity)]
    have e : log (ε / n) = -log (n / ε) := by rw [← log_inv, inv_div]
    have h3 : c * T * (1 / 18) ≤ c * T * r := mul_le_mul_of_nonneg_left r0 (by positivity)
    rw [e]
    linarith only [h3, h18]
  calc ((n : ℝ) - 1) * (1 - c * r) ^ T ≤ n * (ε / n) :=
        mul_le_mul (by linarith only) hpow (pow_nonneg hb T) (by positivity)
    _ = ε := by field_simp

/-- Strong 2-design from `T ≥ (18/c) log (2n/ε)` random edges, for a boundary profile `φ ≥ c` with
`c ∑ 1/φ ≤ 2 (1 + log n)`. -/
theorem strong_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (φ : ℕ → ℝ) {c ε : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A)
    (hS : c * profSum n φ ≤ 2 * (1 + log n)) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 18 / c * log (2 * n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hcut' : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A := fun A hA => by
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    exact (hφ _ a1 a2).trans (hcut A hA)
  have e1 : log (2 * n / ε) = log 2 + log (n / ε) := by
    rw [mul_div_assoc, log_mul two_ne_zero (by positivity)]
  have e2 : log (n / ε) = log n - log ε := log_div hn0.ne' hε.ne'
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hln : log 2 ≤ log n := log_le_log two_pos hn'
  have hle : log ε ≤ 0 := log_nonpos hε.le hε1
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine same_le hq hn w h0 h1 hc hcut' hε hε1 T (le_trans ?_ hT) Q₁ Q₂ hQ x
    exact mul_le_mul_of_nonneg_left (by linarith only [e1, hl2]) (by positivity)
  · have y0 : Fin n := ⟨0, by omega⟩
    have hc1 : c ≤ 1 := (hcut' {y0} (not_absorbed_singleton hn y0)).trans (cutW_le_one h0 h1 _)
    have hP := coefP_ge q hq
    have hinv := inv_profA q
    have hA : 0 < profA q := one_div_pos.1 (by rw [hinv]; linarith only [hP])
    have hA5 : profA q ≤ 5 := by
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
      unfold profA
      rw [div_le_iff₀ (by linarith only [h4])]
      linarith only [h4]
    have hx0 : 0 ≤ c / profA q := (div_pos hc hA).le
    have hx5 : c / 5 ≤ c / profA q := div_le_div_of_nonneg_left hc.le hA hA5
    have hx1 : c / profA q ≤ 1 := by
      have h2 : 1 ≤ profA q := by
        have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
        unfold profA
        rw [le_div_iff₀ (by linarith only [h4])]
        linarith only [h4]
      exact (div_le_one hA).2 (hc1.trans h2)
    have h18 : 18 * log (2 * n / ε) ≤ c * T := by
      have := mul_le_mul_of_nonneg_left hT hc.le
      have e : c * (18 / c * log (2 * n / ε)) = 18 * log (2 * n / ε) := by field_simp
      linarith only [this, e]
    have hT' : c * profSum n φ + log (n / ε) ≤ c / profA q * T := by
      have h3 := mul_le_mul_of_nonneg_right hx5 (Nat.cast_nonneg (α := ℝ) T)
      have l2 := log_two_gt_d9
      norm_num at l2
      linarith only [hS, h3, h18, e1, e2, hln, hle, l2]
    refine (annAdvantage_le_sum_abar hq hn w h0 h1 T Q₁ Q₂ hQ α x).trans ?_
    calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, exp (c * profSum n φ) * (1 - c / profA q) ^ T :=
          sum_le_sum fun y _ => profileAbar n q w φ c hq hn h0 h1 hc hφ hcut T y
      _ = (n : ℝ) * (exp (c * profSum n φ) * (1 - c / profA q) ^ T) := by simp
      _ ≤ ε := profile_tail hn0 hx1 hε T hT'

open Classical in
/-- One sample of `T ≥ (34/c) log (8n/(εδ))` random edges, under the hypotheses of `strong_le`. -/
theorem typical_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (φ : ℕ → ℝ) {c ε δ : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A)
    (hS : c * profSum n φ ≤ 2 * (1 + log n)) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (T : ℕ)
    (hT : 34 / c * log (8 * n / (ε * δ)) ≤ T) :
    (∑ S : Fin T → Edge n, schedWeight w S * if IsStrongTwoDesign q (List.ofFn S) ε then 0 else 1) ≤ δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hch : (edgeBlock w h0 h1).Charges (fun k => φ k / c) c := by
    intro A hA
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    have hp := hc.trans_le (hφ _ a1 a2)
    have hle : c / φ A.card ≤ 1 := (div_le_one hp).2 (hφ _ a1 a2)
    have hone : ∀ e : Edge n, min 1 (minCharge (fun k => φ k / c) [e] A) =
        if IsConflict A e then c / φ A.card else 0 := by
      intro e
      simp only [minCharge, min_self, add_zero, one_div_div]
      split_ifs
      · exact min_eq_right hle
      · simp
    have hm : c ≤ ∑ e, w e * min 1 (minCharge (fun k => φ k / c) [e] A) := by
      simp_rw [hone, mul_ite, mul_zero]
      rw [← sum_filter, ← sum_mul]
      calc c = φ A.card * (c / φ A.card) := by field_simp
        _ ≤ cutW w A * (c / φ A.card) := mul_le_mul_of_nonneg_right (hcut A hA) (by positivity)
    exact ⟨hm, hm⟩
  have hcount : T ≤ countBlocks (RandomSchedule.Charges (fun k => φ k / c) c)
      (List.replicate T (edgeBlock w h0 h1)) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using hch)]
  have hsum : ∑ k ∈ Ico 1 n, 1 / (φ k / c) = c * profSum n φ := by
    unfold profSum
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [one_div_div, div_eq_mul_inv]
  have hcond : 8 * ∑ k ∈ Ico 1 n, 1 / (φ k / c) + 18 * log (8 * n / (ε * δ)) ≤ c * T := by
    have h34 : 34 * log (8 * n / (ε * δ)) ≤ c * T := by
      have := mul_le_mul_of_nonneg_left hT hc.le
      have e : c * (34 / c * log (8 * n / (ε * δ))) = 34 * log (8 * n / (ε * δ)) := by field_simp
      linarith only [this, e]
    have hbig : log 8 + log n ≤ log (8 * n / (ε * δ)) := by
      rw [← log_mul (by norm_num) hn0.ne']
      refine log_le_log (by positivity) ?_
      rw [le_div_iff₀ (mul_pos hε hδ)]
      exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_right hε.le hδ1).trans hε1)
    have h8 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
      norm_num
    have l2 := log_two_gt_d9
    norm_num at l2
    rw [hsum]
    linarith only [hS, h34, hbig, h8, l2]
  have h := blockCriterionTypical n q hq hn (fun k => φ k / c) c ε δ _ T
    (fun k a b => (one_le_div hc).2 (hφ k a (by omega))) hc.le hε hε1 hδ hδ1 hcount hcond
  rw [mean_concat_edgeBlock] at h
  exact h

/-! ## The profile of an expander -/

theorem expansion_data (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h)
    (hexp : EdgeExpansionGe G h) :
    0 < reE G ∧ 0 < h / reE G ∧
      (∀ s, 1 ≤ s → s + 1 ≤ n → h / reE G ≤ h * (min s (n - s) : ℕ) / reE G) ∧
      (∀ A : Finset (Fin n), ¬ Absorbed A → h * (min A.card (n - A.card) : ℕ) / reE G ≤ cutW (reW G) A) ∧
      h / reE G * profSum n (fun s => h * (min s (n - s) : ℕ) / reE G) ≤ 2 * (1 + log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE := reE_pos hn (me_connected hn hh hexp)
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  refine ⟨hE, div_pos hh hEr, fun s a b => ?_, fun A hA => ?_, ?_⟩
  · have : (1 : ℝ) ≤ (min s (n - s) : ℕ) := by exact_mod_cast (by omega : 1 ≤ min s (n - s))
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hh.le this) hEr.le
  · obtain ⟨a1, a2⟩ := not_absorbed_card hA
    rw [cutW_reW]
    refine div_le_div_of_nonneg_right ?_ hEr.le
    by_cases h2 : 2 * A.card ≤ n
    · rw [min_eq_left (by omega)]
      exact hexp A (by omega) h2
    · have hc : Aᶜ.card = n - A.card := by rw [card_compl, Fintype.card_fin]
      have := hexp Aᶜ (by omega) (by omega)
      rw [card_boundary_compl, hc] at this
      rw [min_eq_right (by omega)]
      exact this
  · have e : h / reE G * profSum n (fun s => h * (min s (n - s) : ℕ) / reE G) =
        ∑ s ∈ Ico 1 n, (((min s (n - s) : ℕ) : ℝ))⁻¹ := by
      unfold profSum
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [inv_div]
      field_simp
    rw [e]
    refine (sum_inv_min_le hn).trans ?_
    have : log ((n : ℝ) / 2) ≤ log n := log_le_log (by linarith only [hn']) (by linarith only [hn'])
    linarith only [this]

/-! ## The profile of the complete graph -/

theorem cutW_unifW (hn : 2 ≤ n) (A : Finset (Fin n)) :
    cutW (unifW n) A = 2 * (A.card : ℝ) * ((n : ℝ) - A.card) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [reE_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.cast_choose_two]
  have hb : (((A ×ˢ Aᶜ).filter fun x => (⊤ : SimpleGraph (Fin n)).Adj x.1 x.2).card : ℝ) =
      (A.card : ℝ) * ((n : ℝ) - A.card) := by
    have h : ((A ×ˢ Aᶜ).filter fun x => (⊤ : SimpleGraph (Fin n)).Adj x.1 x.2) = A ×ˢ Aᶜ := by
      refine filter_true_of_mem fun x hx => ?_
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      exact fun e => mem_compl.1 h2 (e ▸ h1)
    have hle : A.card ≤ n := by simpa using card_le_univ A
    rw [h, card_product, card_compl, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hle]
  rw [← me_reW_top hn, cutW_reW, hb, hE]
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith only [hn']
  field_simp

theorem complete_data (hn : 2 ≤ n) :
    (0 : ℝ) < 2 / n ∧
      (∀ s : ℕ, 1 ≤ s → s + 1 ≤ n → (2 : ℝ) / n ≤ 2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1))) ∧
      (∀ A : Finset (Fin n), ¬ Absorbed A →
        2 * (A.card : ℝ) * ((n : ℝ) - A.card) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ cutW (unifW n) A) ∧
      (2 : ℝ) / n * profSum n (fun s => 2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 2 * (1 + log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  refine ⟨div_pos two_pos hn0, fun s a b => ?_, fun A _ => (cutW_unifW hn A).ge, ?_⟩
  · have a' : (1 : ℝ) ≤ s := by exact_mod_cast a
    have b' : (s : ℝ) + 1 ≤ n := by exact_mod_cast b
    rw [div_le_div_iff₀ hn0 (mul_pos hn0 hn1)]
    have := mul_nonneg (sub_nonneg.2 a') (sub_nonneg.2 (le_sub_iff_add_le.2 b'))
    nlinarith only [mul_nonneg hn0.le this]
  · have hsum : ∑ s ∈ Ico 1 n, ((s : ℝ))⁻¹ ≤ 1 + log n := by
      have e : Ico 1 n = Icc 1 (n - 1) := by
        ext s
        rw [mem_Ico, mem_Icc]
        omega
      rw [e]
      exact sum_inv_le (by omega) (by exact_mod_cast Nat.sub_le n 1)
    have hrefl : ∑ s ∈ Ico 1 n, ((n : ℝ) - s)⁻¹ = ∑ s ∈ Ico 1 n, ((s : ℝ))⁻¹ := by
      refine sum_nbij' (fun s => n - s) (fun s => n - s) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [mem_Ico] at hs ⊢
        omega
      · rw [mem_Ico] at hs ⊢
        omega
      · rw [mem_Ico] at hs
        omega
      · rw [mem_Ico] at hs
        omega
      · rw [mem_Ico] at hs
        rw [Nat.cast_sub hs.2.le]
    have hterm : (2 : ℝ) / n * profSum n (fun s => 2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
        ∑ s ∈ Ico 1 n, (((s : ℝ))⁻¹ + ((n : ℝ) - s)⁻¹) := by
      unfold profSum
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      rw [mem_Ico] at hs
      have s0 : (0 : ℝ) < s := by exact_mod_cast hs.1
      have s1 : (0 : ℝ) < (n : ℝ) - s := sub_pos.2 (by exact_mod_cast hs.2)
      have e1 : (2 : ℝ) / n * (2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ =
          ((n : ℝ) - 1) / (s * ((n : ℝ) - s)) := by
        rw [inv_div]
        field_simp
      have e2 : ((s : ℝ))⁻¹ + ((n : ℝ) - s)⁻¹ = n / (s * ((n : ℝ) - s)) := by
        rw [inv_add_inv s0.ne' s1.ne']
        congr 1
        ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith only) (mul_pos s0 s1).le
    rw [sum_add_distrib, hrefl] at hterm
    linarith only [hterm, hsum]

/-! ## Fixed schedules with windows -/

theorem mean_concat_fixed (Ls : List (List (Edge n))) (f : List (Edge n) → ℝ) :
    (concat (Ls.map RandomSchedule.fixed)).mean f = f Ls.flatten := by
  induction Ls generalizing f with
  | nil => exact mean_concat_nil f
  | cons L Ls ih =>
    change ((RandomSchedule.fixed L).append (concat (Ls.map RandomSchedule.fixed))).mean f = _
    rw [mean_append, mean_fixed, ih, List.flatten_cons]

theorem advantage_concat_fixed [NeZero q] {M : ℕ} (S : Fin M → Edge n) (Ls : List (List (Edge n)))
    (h : List.ofFn S = Ls.flatten) (Q₁ Q₂ : Query) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (concat (Ls.map RandomSchedule.fixed)).advantage Q₁ Q₂ x = StrongDesign.advantage S Q₁ Q₂ x := by
  unfold RandomSchedule.advantage StrongDesign.advantage
  rw [mean_concat_fixed, ← h]
  congr 2
  exact apply_get_ofFn S fun M R => ∫ g, accept Q₁ Q₂ x (circuit R g) ∂ gateMeasure q M

theorem le_countBlocks_windows {P : RandomSchedule n → Prop} : ∀ (R : ℕ) (Bw G : Fin R → List (Edge n)),
    (∀ k, P (RandomSchedule.fixed (Bw k))) →
    R ≤ countBlocks P ((List.ofFn fun k => [Bw k, G k]).flatten.map RandomSchedule.fixed)
  | 0, _, _, _ => Nat.zero_le _
  | R + 1, Bw, G, h => by
    classical
    have ih := le_countBlocks_windows R (fun k => Bw k.succ) (fun k => G k.succ) fun k => h k.succ
    unfold countBlocks at ih ⊢
    simp only [List.ofFn_succ, List.flatten_cons, List.map_append, List.countP_append, List.map_cons, List.map_nil,
      List.countP_cons, List.countP_nil, h 0, decide_true, ite_true]
    omega

/-- `wallBlocks` for one fixed schedule with `R` windows that each meet `f (min |A| (n − |A|))` conflicts. -/
theorem advantage_le_of_windows [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {M R : ℕ} (S : Fin M → Edge n)
    (f : ℕ → ℝ) (hf : AdmissibleF n f) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : HasWindows S R fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      f (min A.card (n - A.card)) ≤ wallCost B A)
    (hR : 16 * sigmaF n f + 18 * log (2 * n / ε) ≤ log 2 * R) (Q₁ Q₂ : Query) {α : Type} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) : StrongDesign.advantage S Q₁ Q₂ x ≤ ε := by
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  rw [← advantage_concat_fixed S _ hflat]
  refine wallBlocks n q hq hn f ε _ R hf hε hε1 ?_ hR Q₁ Q₂ α x
  have hc := le_countBlocks_windows (P := fun B => ∀ ω : B.Ω, B.prob ω ≠ 0 → ∀ A : Finset (Fin n), ¬ Absorbed A →
    f (min A.card (n - A.card)) ≤ wallCost (B.sched ω) A) R Bw (fun k => W k.succ) fun k _ _ => hP k
  refine hc.trans ?_
  classical
  unfold countBlocks
  rw [List.map_cons, List.countP_cons]
  exact Nat.le_add_right _ _

/-! ## Matching layers -/

/-- A layer of disjoint gates with `cnt S D` conflicts has charge at least `cnt S D / K` for the profile
`g k = min k (n − k)`, when `K` bounds the sizes that the voter can reach. -/
theorem cnt_div_le_minCharge (S : List (Edge n)) (hS : S.Pairwise GDisj) (K : ℕ) (D : Finset (Fin n))
    (hK : min D.card (n - D.card) + cnt D S ≤ K + 1) :
    (cnt D S : ℝ) / K ≤ minCharge (fun k => ((min k (n - k) : ℕ) : ℝ)) S D := by
  induction S generalizing D with
  | nil => simp [cnt, minCharge]
  | cons e S ih =>
    rw [List.pairwise_cons] at hS
    obtain ⟨s1, s2⟩ := cnt_step hS.1 D
    by_cases hc : IsConflict D e
    · rw [cnt_cons_pos S hc] at hK ⊢
      have hne : e.1.1 ≠ e.1.2 := e.2
      have hcards : (insert e.1.1 (insert e.1.2 D)).card = D.card + 1 ∧
          ((D.erase e.1.1).erase e.1.2).card + 1 = D.card := by
        rcases hc with ⟨a, b⟩ | ⟨a, b⟩
        · have b' : e.1.2 ∉ D.erase e.1.1 := fun h => b (mem_of_mem_erase h)
          rw [erase_eq_of_notMem b', insert_eq_of_mem (mem_insert_of_mem a), card_insert_of_notMem b]
          exact ⟨rfl, card_erase_add_one a⟩
        · have a' : e.1.1 ∉ insert e.1.2 D := by
            rw [mem_insert]
            push Not
            exact ⟨hne, a⟩
          rw [erase_eq_of_notMem a, card_insert_of_notMem a', insert_eq_of_mem b]
          exact ⟨rfl, card_erase_add_one b⟩
      have hpos : 1 ≤ min D.card (n - D.card) := by
        have hlt : D.card < n := by
          have h2 := card_le_univ (insert e.1.1 (insert e.1.2 D))
          rw [Fintype.card_fin, hcards.1] at h2
          omega
        omega
      have h1 := ih hS.2 (insert e.1.1 (insert e.1.2 D)) (by rw [s1, hcards.1]; omega)
      have h2 := ih hS.2 ((D.erase e.1.1).erase e.1.2) (by rw [s2]; omega)
      rw [s1] at h1
      rw [s2] at h2
      have h3 : (1 : ℝ) / K ≤ 1 / ((min D.card (n - D.card) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast hpos)
          (by exact_mod_cast (by omega : min D.card (n - D.card) ≤ K))
      simp only [minCharge, ite_eq_left hc]
      rw [Nat.cast_add, Nat.cast_one, add_div, add_comm]
      exact add_le_add h3 (le_min h1 h2)
    · rw [cnt_cons_neg S hc] at hK ⊢
      simp only [minCharge, ite_eq_right hc]
      exact ih hS.2 D hK

theorem matchingBlock_charges (hn : 2 ≤ n) :
    (matchingBlock n).Charges (fun k => ((min k (n - k) : ℕ) : ℝ)) (1 / 4) := by
  intro A hA
  obtain ⟨a1, a2⟩ := not_absorbed_card hA
  obtain ⟨s, hs⟩ : ∃ s, s = min A.card (n - A.card) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hcnt : ∀ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm) ≤ s := by
    intro perm
    have h1 := cnt_matchLayer_le perm A
    have h2 := cnt_matchLayer_le perm Aᶜ
    have e : cnt Aᶜ (matchLayer perm) = cnt A (matchLayer perm) := by
      unfold cnt
      refine List.countP_congr fun g _ => ?_
      by_cases x : g.1.1 ∈ A <;> by_cases y : g.1.2 ∈ A <;> simp [x, y]
    rw [e, card_compl, Fintype.card_fin] at h2
    omega
  have hmean : (1 : ℝ) / 4 ≤ ∑ perm : Equiv.Perm (Fin n),
      1 / (n.factorial : ℝ) * ((cnt A (matchLayer perm) : ℝ) / (2 * s)) := by
    have h := sum_wallCost_matchLayer_ge A hn
    simp only [wallCost_matchLayer] at h
    have hprod : n * s ≤ 2 * (A.card * (n - A.card)) := by
      rcases le_total A.card (n - A.card) with hle | hle
      · rw [min_eq_left hle] at hs
        rw [hs]
        calc n * A.card ≤ 2 * (n - A.card) * A.card := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (A.card * (n - A.card)) := by ring
      · rw [min_eq_right hle] at hs
        rw [hs]
        calc n * (n - A.card) ≤ 2 * A.card * (n - A.card) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (A.card * (n - A.card)) := by ring
    have h2 : s * n.factorial ≤ 2 * ∑ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n by omega)
      calc n * (s * n.factorial) = (n * s) * n.factorial := by ring
        _ ≤ 2 * (A.card * (n - A.card)) * n.factorial := Nat.mul_le_mul_right _ hprod
        _ = 2 * (A.card * (n - A.card) * n.factorial) := by ring
        _ ≤ 2 * (n * ∑ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm)) := Nat.mul_le_mul_left _ h
        _ = n * (2 * ∑ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm)) := by ring
    have h3 : (s : ℝ) * n.factorial ≤ 2 * ∑ perm : Equiv.Perm (Fin n), (cnt A (matchLayer perm) : ℝ) := by
      exact_mod_cast h2
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [← mul_sum, ← sum_div]
    rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    linarith only [h3]
  have key : ∀ S : List (Edge n), S.Pairwise GDisj → cnt A S ≤ s →
      (cnt A S : ℝ) / (2 * s) ≤ min 1 (minCharge (fun k => ((min k (n - k) : ℕ) : ℝ)) S A) := by
    intro S hS hc
    refine le_min ?_ ?_
    · have : (cnt A S : ℝ) ≤ s := by exact_mod_cast hc
      rw [div_le_one (by positivity)]
      linarith only [this, hsR]
    · have := cnt_div_le_minCharge S hS (2 * s) A (by omega)
      push_cast at this ⊢
      exact this
  constructor
  · refine hmean.trans (sum_le_sum fun perm _ => ?_)
    exact mul_le_mul_of_nonneg_left (key _ (matchLayer_pairwise perm) (hcnt perm)) (by positivity)
  · refine hmean.trans (sum_le_sum fun perm _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := key _ (matchLayer_reverse_pairwise perm) (by rw [cnt_reverse]; exact hcnt perm)
    rw [cnt_reverse] at h
    exact h

end TwoDesign

open TwoDesign

/-! ## Random edges -/

/-- **Uniformly random edges of an expander.** -/
theorem twoDesignExpansion : TwoDesignExpansion := by
  intro n q _ G _ h ε T hq hn hh hexp hε hε1 hT Q₁ Q₂ α _ _ x
  obtain ⟨hE, hc, hφ, hcut, hS⟩ := expansion_data hn hh hexp
  refine strong_le hq hn (reW G) (reW_nonneg G) (sum_reW hE) _ hc hφ hcut hS hε hε1 T ?_ Q₁ Q₂ x
  rwa [div_div_eq_mul_div, mul_div_assoc]

/-- **All-to-all random circuits.** -/
theorem twoDesignAllToAll : TwoDesignAllToAll := by
  intro n q _ ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  obtain ⟨hc, hφ, hcut, hS⟩ := complete_data hn
  refine strong_le hq hn (unifW n) (fun e => ?_) (sum_unifW hn) _ hc hφ hcut hS hε hε1 T ?_ Q₁ Q₂ x
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold unifW
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith only [hn']))
  · have e : (18 : ℝ) / (2 / n) = 9 * n := by
      rw [div_div_eq_mul_div]
      ring
    rwa [e]

/-- **Uniformly random edges of a star.** -/
theorem twoDesignStar : TwoDesignStar := by
  intro n q _ c ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  refine twoDesignExpansion n q (starGraph c) 1 ε T hq hn one_pos (starGraph_expansion c) hε hε1 ?_ Q₁ Q₂ α x
  rwa [div_one, reE_starGraph, Nat.cast_sub (by omega), Nat.cast_one]

/-- **Typical circuits of random edges of an expander.** -/
theorem twoDesignTypical : TwoDesignTypical := by
  intro n q _ G _ h ε δ T hq hn hh hexp hε hε1 hδ hδ1 hT
  obtain ⟨hE, hc, hφ, hcut, hS⟩ := expansion_data hn hh hexp
  refine typical_le hq hn (reW G) (reW_nonneg G) (sum_reW hE) _ hc hφ hcut hS hε hε1 hδ hδ1 T ?_
  rwa [div_div_eq_mul_div, mul_div_assoc]

/-- **Typical all-to-all circuits.** -/
theorem twoDesignTypicalAllToAll : TwoDesignTypicalAllToAll := by
  intro n q _ ε δ T hq hn hε hε1 hδ hδ1 hT
  obtain ⟨hc, hφ, hcut, hS⟩ := complete_data hn
  refine typical_le hq hn (unifW n) (fun e => ?_) (sum_unifW hn) _ hc hφ hcut hS hε hε1 hδ hδ1 T ?_
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold unifW
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith only [hn']))
  · have e : (34 : ℝ) / (2 / n) = 17 * n := by
      rw [div_div_eq_mul_div]
      ring
    rwa [e]

/-- **Weak designs on edge-connected graphs.** -/
theorem twoDesignWeak : TwoDesignWeak := by
  intro n q _ G _ m ε T hq hn hm hconn hε hε1 hT Q₁ Q₂ hQ α _ _ x
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hG := hconn.connected (by omega : m ≠ 0)
  have hE := reE_pos hn hG
  obtain ⟨h0, h1, -, hcut⟩ := isCutBoundE_reW hn hG hconn
  have hc : (0 : ℝ) < m / reE G := div_pos (by exact_mod_cast hm) (by exact_mod_cast hE)
  refine TwoDesign.same_le hq hn (reW G) h0 h1 hc (fun A hA => ?_) hε hε1 T ?_ Q₁ Q₂ hQ x
  · refine (hcut A (nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)) fun h => hA (Or.inr h)).trans (le_of_eq ?_)
    unfold cutW
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases a : e.1.1 ∈ A <;> by_cases b : e.1.2 ∈ A <;> simp [IsConflict, a, b]
  · rwa [div_div_eq_mul_div, mul_div_assoc]

/-- **Weak designs on trees.** -/
theorem twoDesignWeakTree : TwoDesignWeakTree := by
  intro n q _ G _ ε T hq hn htree hε hε1 hT Q₁ Q₂ hQ α _ _ x
  have h1 : G.IsEdgeConnected 1 := SimpleGraph.isEdgeConnected_one.2 htree.connected.preconnected
  have hE : reE G + 1 = n := by
    rw [reE_eq_card_edgeFinset, htree.card_edgeFinset, Fintype.card_fin]
  refine twoDesignWeak n q G 1 ε T hq hn le_rfl h1 hε hε1 ?_ Q₁ Q₂ hQ α x
  have e : (reE G : ℝ) = (n : ℝ) - 1 := by
    have : (reE G : ℝ) + 1 = n := by exact_mod_cast hE
    linarith only [this]
  rwa [Nat.cast_one, div_one, e]

/-! ## Independent blocks -/

/-- **Sweeps of an expander of bounded degree.** -/
theorem twoDesignExpanderSweeps : TwoDesignExpanderSweeps := by
  intro n q _ G _ Δ h ε Bs R hq hn hdeg hh hexp hε hε1 hR hT Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdeg' : ∀ v, G.degree v ≤ Δ := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have hbd : ∀ A : Finset (Fin n), ¬ Absorbed A →
      max 1 (h * (min A.card (n - A.card) : ℕ)) ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by
    intro A hA
    obtain ⟨hE, -, -, hcut, -⟩ := expansion_data hn hh hexp
    have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
    have h1 := hcut A hA
    rw [cutW_reW, div_le_div_iff_of_pos_right hEr] at h1
    have h2 := me_le_cut hh.le hexp (S := A) (nonempty_iff_ne_empty.2 fun h => hA (Or.inl h))
      fun h => hA (Or.inr h)
    have h3 : (0 : ℝ) < (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) := hh.trans_le h2
    exact max_le (by exact_mod_cast (Nat.cast_pos.1 h3)) h1
  have hb : AdmissibleF n fun s => max 1 (h * s) :=
    ⟨fun _ _ _ => le_max_left _ _, fun s t _ hst _ =>
      max_le_max le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hh.le)⟩
  have hhΔ : h ≤ Δ := by
    have y : Fin n := ⟨0, by omega⟩
    have h1 := hexp {y} (by simp) (by simpa using hn)
    have h2 : (({y} ×ˢ ({y} : Finset (Fin n))ᶜ).filter fun x => G.Adj x.1 x.2).card ≤ Δ := by
      refine le_trans (card_le_card_of_injOn Prod.snd (t := univ.filter fun w => G.Adj y w) ?_ ?_) (hdeg y)
      · intro p hp
        simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
        rw [← hp.1.1]
        exact hp.2
      · intro a ha b hb' hab
        simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq] at ha hb'
        exact Prod.ext (ha.1.1.trans hb'.1.1.symm) hab
    rw [card_singleton, Nat.cast_one, mul_one] at h1
    exact h1.trans (by exact_mod_cast h2)
  have hsig : sigmaF n (fun s => max 1 (h * s)) ≤ (1 + log ((n : ℝ) / 2)) / h := by
    have h1 := sigma_id_le hn
    unfold sigmaF at h1 ⊢
    rw [le_div_iff₀ hh, sum_mul]
    refine le_trans (sum_le_sum fun s hs => ?_) h1
    have s0 : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.1 hs).1
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)) s0, one_mul]
    exact le_max_right _ _
  refine sweepBoundary n q G hq hn Δ _ ε Bs R hdeg' hb hbd hε hε1 hR ?_ Q₁ Q₂ α x
  have hΔh : 1 ≤ (Δ : ℝ) / h := (one_le_div hh).2 hhΔ
  have hL : log (2 * n / ε) = log 2 + log n - log ε := by
    rw [log_div (by positivity) hε.ne', log_mul two_ne_zero (by positivity)]
  have hle : log ε ≤ 0 := log_nonpos hε.le hε1
  have hln : log 2 ≤ log n := log_le_log two_pos hn'
  have hl2 : log ((n : ℝ) / 2) = log n - log 2 := log_div (by positivity) two_ne_zero
  have l2 := log_two_gt_d9
  norm_num at l2
  set L := log (2 * n / ε) with hLdef
  have hL0 : 0 ≤ L := by linarith only [hL, hle, hln, l2]
  set r := (Δ : ℝ) / h
  have h1 : (Δ : ℝ) * sigmaF n (fun s => max 1 (h * s)) ≤ r * L := by
    refine (mul_le_mul_of_nonneg_left hsig (Nat.cast_nonneg _)).trans ?_
    rw [show (Δ : ℝ) * ((1 + log ((n : ℝ) / 2)) / h) = r * (1 + log ((n : ℝ) / 2)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hL, hl2, hle, l2]) (by linarith only [hΔh])
  have h2 : L ≤ r * L := le_mul_of_one_le_left hL0 hΔh
  have h3 := mul_le_mul_of_nonneg_left hT (log_pos one_lt_two).le
  have h4 : 34 * (r * L) ≤ log 2 * (50 * r * L) := by
    have : 0 ≤ r * L := hL0.trans h2
    nlinarith only [mul_le_mul_of_nonneg_right l2.le this, this]
  linarith only [h1, h2, h3, h4]

/-- **Grid windows in `D` dimensions.** -/
theorem twoDesignBrickworkWindows : TwoDesignBrickworkWindows := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  set f : ℕ → ℝ := fun s => max 1 (GridD.fD D s / 2) with hfdef
  have hfD := GridD.admissible_fD (D := D) (L ^ D) hD
  have hf : AdmissibleF (L ^ D) f :=
    ⟨fun _ _ _ => le_max_left _ _, fun s t a b c =>
      max_le_max le_rfl (div_le_div_of_nonneg_right (hfD.2 s t a b c) zero_le_two)⟩
  refine advantage_le_of_windows hq hn S f hf hε hε1 (hasWindows_mono (fun B hB A hA => ?_) hW) ?_ Q₁ Q₂ x
  · obtain ⟨Mt, m1, m2, m3, m4⟩ := GridD.matchingBound_gridD hD hL B hB A hA
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    have h1 := hfD.1 (min A.card (L ^ D - A.card)) (by omega) (by omega)
    have h2 : Mt.card ≤ 2 * wallCost B A := by
      unfold wallCost
      rcases min_choice (minConf B A) (minConf B.reverse A) with h | h
      · rw [h]; exact card_le_two_mul_minConf _ A Mt m1 m2 m3
      · rw [h]
        exact card_le_two_mul_minConf _ A Mt (fun e he => List.mem_reverse.2 (m1 e he)) m2 m3
    have h3 : (Mt.card : ℝ) ≤ 2 * wallCost B A := by exact_mod_cast h2
    have h4 : (1 : ℝ) ≤ Mt.card := h1.trans m4
    have h5 : 0 < wallCost B A := by
      by_contra h0
      have e : wallCost B A = 0 := by omega
      rw [e, Nat.cast_zero] at h3
      linarith only [h3, h4]
    exact max_le (by exact_mod_cast h5) (by linarith only [h3, m4])
  · have hsig : sigmaF (L ^ D) f ≤ 2 * ((D : ℝ) ^ 2 * L / log 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (GridD.sigma_le (L := L) hD) zero_le_two)
      unfold sigmaF
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨s1, s2⟩ := mem_Icc.1 hs
      have h1 := hfD.1 s s1 s2
      have h0 : 0 < GridD.fD D s := by linarith only [h1]
      calc 1 / f s ≤ 1 / (GridD.fD D s / 2) := one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
        _ = 2 * (1 / GridD.fD D s) := by rw [one_div_div, mul_one_div]
    have l2 := log_two_gt_d9
    norm_num at l2
    have l0 : 0 < log 2 := log_pos one_lt_two
    rw [Nat.cast_pow]
    set Λ := log (2 * (L : ℝ) ^ D / ε) with hΛ
    have hΛ0 : 0 ≤ Λ := by
      refine log_nonneg ?_
      rw [le_div_iff₀ hε]
      have : (2 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast hn
      linarith only [this, hε1]
    set P := (D : ℝ) ^ 2 * L with hP
    have hP0 : 0 ≤ P := by positivity
    have h1 := mul_le_mul_of_nonneg_left hR l0.le
    have h2 : 32 * (P / log 2) ≤ log 2 * (67 * P) := by
      rw [← mul_div_assoc, div_le_iff₀ l0]
      have h3 : (0.48 : ℝ) ≤ log 2 * log 2 := by nlinarith only [l2]
      nlinarith only [mul_le_mul_of_nonneg_right h3 hP0, hP0]
    have h4 : 18 * Λ ≤ log 2 * (26 * Λ) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le hΛ0, hΛ0]
    have h5 : 67 * (D : ℝ) ^ 2 * L = 67 * P := by rw [hP]; ring
    rw [h5] at h1
    linarith only [hsig, h1, h2, h4]

/-- **`D`-dimensional brickwork, in depth.** -/
theorem twoDesignBrickwork : TwoDesignBrickwork := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT Q₁ Q₂ α _ _ x
  refine twoDesignBrickworkWindows L D q M (T / (2 * D)) S ε hD hL hq hε hε1
    (GridDBrick.hasWindows_brickwork hσ hS) ?_ Q₁ Q₂ α x
  have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  have h2 : (T : ℝ) < 2 * D * (((T / (2 * D) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have hD' : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
  have h3 := lt_of_mul_lt_mul_left (hT.trans_lt h2) hD'.le
  linarith only [h3]

/-- **One-dimensional brickwork.** -/
theorem twoDesignBrickworkLine : TwoDesignBrickworkLine := by
  intro L q T M _ σ S ε hL hq hε hε1 hσ hS hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ 1 := by rwa [pow_one]
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hW : HasWindows S (T / (2 * 1)) IsWindow :=
    hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB) (GridDBrick.hasWindows_brickwork hσ hS)
  have h1 : T < 2 * (T / (2 * 1) + 1) := by omega
  have h2 : (T : ℝ) < 2 * (((T / (2 * 1) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have h3 : max (3.11 * ((L : ℝ) - 2) + 4.49 * log (L / ε)) (17 * log (L / ε)) ≤ ((T / (2 * 1) : ℕ) : ℝ) := by
    linarith only [h2, hT]
  have hlog : 0 ≤ log (L / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hL'])
  have hcount : sameTypeCount (L ^ 1) q ε ≤ 17 * log (L / ε) := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hx : 1 + 1 / 8 ≤ ((q : ℝ) + 1) ^ 2 / (4 * q) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hq']
    have h4 : 2 / 17 ≤ log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
      refine le_trans ?_ (log_le_log (by norm_num) hx)
      have := le_log_one_add_of_nonneg (x := 1 / 8) (by norm_num)
      norm_num at this ⊢
      exact this
    have e : log ((L ^ 1 : ℕ) : ℝ) + log (1 / ε) = log (L / ε) := by
      rw [pow_one, ← log_mul (by positivity) (by positivity), mul_one_div]
    unfold sameTypeCount
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hlog
    rw [div_le_iff₀ (by linarith only [h4])]
    linarith only [h4]
  refine strongDesignUniversal (L ^ 1) q M _ S ε hn hq hε hε1 hW ?_ (hcount.trans ((le_max_right _ _).trans h3))
    Q₁ Q₂ α x
  rw [pow_one]
  exact (le_max_left _ _).trans h3

/-- **Hypercube blocks.** -/
theorem twoDesignHypercube : TwoDesignHypercube := by
  intro d q _ ε Bs R hd hq hε hε1 hR hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ 2 ^ d := le_self_pow (by omega) (by omega)
  have hf : AdmissibleF (2 ^ d) fun s => (s : ℝ) :=
    ⟨fun _ hs _ => Nat.one_le_cast.2 hs, fun _ _ _ hst _ => Nat.cast_le.2 hst⟩
  refine wallBlocks (2 ^ d) q hq hn _ ε Bs R hf hε hε1
    (hR.trans (countBlocks_mono (fun B hB ω hω A _ => ?_) Bs)) ?_ Q₁ Q₂ α x
  · obtain ⟨σ, hσ⟩ := hB ω hω
    rw [hσ]
    exact_mod_cast hypercubeWall d σ A
  · have hsig := sigma_id_le hn
    have l2 := log_two_gt_d9
    norm_num at l2
    have hn' : (2 : ℝ) ≤ (2 : ℝ) ^ d := le_self_pow₀ one_le_two (by omega)
    have e : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
    rw [e] at hsig ⊢
    set a := 1 + log ((2 : ℝ) ^ d / 2) with ha
    set Λ := log (2 * (2 : ℝ) ^ d / ε) with hΛ
    have ha0 : 0 ≤ a := by
      have : 0 ≤ log ((2 : ℝ) ^ d / 2) := log_nonneg (by rw [le_div_iff₀ two_pos]; linarith only [hn'])
      linarith only [ha, this]
    have hΛ0 : 0 ≤ Λ := by
      refine log_nonneg ?_
      rw [le_div_iff₀ hε]
      linarith only [hn', hε1]
    have h1 := mul_le_mul_of_nonneg_left hT (log_pos one_lt_two).le
    have h2 : 16 * a ≤ log 2 * (24 * a) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le ha0, ha0]
    have h3 : 18 * Λ ≤ log 2 * (26 * Λ) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le hΛ0, hΛ0]
    linarith only [hsig, h1, h2, h3]

/-- **Random matching layers.** -/
theorem twoDesignMatchings : TwoDesignMatchings := by
  intro n q _ ε R hq hn hε hε1 hR Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcount : R ≤ countBlocks (RandomSchedule.Charges (fun k => ((min k (n - k) : ℕ) : ℝ)) (1 / 4))
      (List.replicate R (matchingBlock n)) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using matchingBlock_charges hn)]
  refine blockCriterion n q hq hn _ (1 / 4) ε _ R
    (fun k a b => by exact_mod_cast (by omega : 1 ≤ min k (n - k))) (by norm_num) hε hε1 hcount ?_ Q₁ Q₂ α x
  have hsum := sum_inv_min_le hn
  simp only [one_div (((min _ _ : ℕ)) : ℝ)]
  have hL : log (2 * n / ε) = log 2 + log n - log ε := by
    rw [log_div (by positivity) hε.ne', log_mul two_ne_zero (by positivity)]
  have hle : log ε ≤ 0 := log_nonpos hε.le hε1
  have hl2 : log ((n : ℝ) / 2) = log n - log 2 := log_div (by positivity) two_ne_zero
  have l2 := log_two_gt_d9
  norm_num at l2
  linarith only [hsum, hR, hL, hle, hl2, l2]

end StrongDesign

end
