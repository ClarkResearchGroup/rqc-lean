import Designs.TwoCopies.VoterReduction.Coins
import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Steps.Laws
import Results.Weak.Relative.HigherMomentsBoundary

/-!
# Fixed circuits and random gates from the theorem on independent steps

This file derives `RelKDesign`, `RelRandomEdge`, `RelRandomEdgeBoundary` and `RelWindowsBoundary` from
`RelIndependentSteps` (`Results/Weak/Relative/HigherMoments.lean`), which is a hypothesis here.

## Main results

* `exists_runs_of_hasWindowsL`: disjoint windows of a gate list are contained in disjoint runs of consecutive positions.
* `isCrossingRun_fixed`: a run of a fixed circuit satisfies `IsCrossingRun` if one can give weights to some of its
  gates.
* `isRelativeDesign_circuitLaw_of_steps`: `RelIndependentSteps` for a fixed circuit with disjoint windows.
* `isCrossingRun_randomEdge`: one random gate satisfies `IsCrossingRun` with the bounds for its cut weights.
* **`relKDesign_of_steps`**, **`relRandomEdge_of_steps`**, **`relRandomEdgeBoundary_of_steps`**,
  **`relWindowsBoundary_of_steps`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw randomEdgeLaw)

variable {n q : ℕ}

/-! ## Fixed circuits -/

/-- Disjoint windows of a gate list are contained in disjoint runs `t j, …, t (j + 1) - 1` of consecutive positions. -/
theorem exists_runs_of_hasWindowsL {P : List (Edge n) → Prop} (K : ℕ) : ∀ l : List (Edge n), HasWindowsL l K P →
    ∃ t : ℕ → ℕ, Monotone t ∧ t K ≤ l.length ∧ ∀ j < K, ∃ (B : List (Edge n)) (s : ℕ), P B ∧ t j ≤ s ∧
      s + B.length ≤ t (j + 1) ∧ ∀ i < B.length, l[s + i]? = B[i]? := by
  induction K with
  | zero => exact fun l _ => ⟨fun _ => 0, monotone_const, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ K ih =>
    intro l hl
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 hl
    obtain ⟨t, ht, htK, hj⟩ := ih y hy
    refine ⟨fun j => if j = 0 then 0 else x.length + B.length + t (j - 1), ?_, ?_, ?_⟩
    · refine monotone_nat_of_le_succ fun j => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Nat.zero_le _
      · simp only [hj0.ne', Nat.succ_ne_zero, ite_false]
        have := ht (show j - 1 ≤ j + 1 - 1 by omega)
        omega
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, List.length_append]
      omega
    · intro j hjK
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · refine ⟨B, x.length, hB, Nat.zero_le _, ?_, fun i hi => ?_⟩
        · simp only [Nat.succ_ne_zero, ite_false]
          omega
        · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left hi]
      · obtain ⟨B', s, hB', h1, h2, h3⟩ := hj (j - 1) (by omega)
        rw [Nat.sub_add_cancel hj0] at h2
        refine ⟨B', x.length + B.length + s, hB', ?_, ?_, fun i hi => ?_⟩
        · simp only [hj0.ne', ite_false]
          omega
        · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          omega
        · rw [← h3 i hi, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          congr 1
          omega

/-- **A run of a fixed circuit.** The gates `b m`, `m : κ`, are at different positions `φ m` of the run `J`. If they
can be given weights `x m`, which may depend on `A`, as in `IsCrossingRun`, then the run satisfies `IsCrossingRun`. -/
theorem isCrossingRun_fixed {ι κ : Type*} [Fintype κ] {k : ℕ} {c h : ℝ} {S : ι → Edge n} {J : Finset ι}
    (b : κ → Edge n) (φ : κ → ι) (hφ : Function.Injective φ) (hJ : ∀ m, φ m ∈ J) (hS : ∀ m, S (φ m) = b m)
    (hx : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ∃ x : κ → ℝ, (∀ m, 0 ≤ x m ∧ x m ≤ 1) ∧
      (∀ v : Fin n, ∑ m with (b m).1.1 = v ∨ (b m).1.2 = v, x m ≤ 1) ∧
      max c (h * cutCap k A) ≤ ∑ m with IsConflict A (b m), x m) :
    IsCrossingRun k c h (fun i => pointStep (S i)) J := by
  classical
  intro A hA hA'
  obtain ⟨x, hx01, hsite, hcut⟩ := hx A hA hA'
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, z = Function.extend φ x 0 := ⟨_, rfl⟩
  have hzφ : ∀ m, z (φ m) = x m := fun m => by rw [hz]; exact hφ.extend_apply x 0 m
  have hz0 : ∀ i, (¬ ∃ m, φ m = i) → z i = 0 := fun i hi => by
    rw [hz, Function.extend_apply' _ _ _ hi]
    rfl
  have hz01 : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := fun i => by
    by_cases hi : ∃ m, φ m = i
    · obtain ⟨m, rfl⟩ := hi
      rw [hzφ]
      exact hx01 m
    · rw [hz0 i hi]
      exact ⟨le_rfl, zero_le_one⟩
  have hsum : ∀ (p : Edge n → Prop) [DecidablePred p],
      ∑ i ∈ J, ∑ e with p e, z i * pointStep (S i) e = ∑ m with p (b m), x m := by
    intro p _
    have h1 : ∀ i, ∑ e with p e, z i * pointStep (S i) e = if p (S i) then z i else 0 := fun i => by
      rw [Finset.sum_filter, ← sum_pointStep_mul (S i) fun e => if p e then z i else 0]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · exact mul_comm _ _
      · exact (mul_zero _).symm
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_filter]
    refine (Finset.sum_of_injOn φ hφ.injOn (fun m _ => hJ m) (fun i _ hi => ?_) fun m _ => ?_).symm
    · rw [hz0 i fun ⟨m, hm⟩ => hi ⟨m, Finset.mem_coe.2 (Finset.mem_univ m), hm⟩, ite_self]
    · rw [hS, hzφ]
  refine ⟨fun i e => z i * pointStep (S i) e, fun i e => ⟨mul_nonneg (hz01 i).1 (pointStep_nonneg _ _),
    mul_le_of_le_one_left (pointStep_nonneg _ _) (hz01 i).2⟩, fun v => ?_, ?_⟩
  · exact (hsum fun e => e.1.1 = v ∨ e.1.2 = v).trans_le (hsite v)
  · exact hcut.trans_eq (hsum (IsConflict A)).symm

/-- **The theorem on independent steps for fixed circuits.** Every window `B` has gates with weights `x m`, which may
depend on `A`, of total weight at most `1` at every site and at least `max c (h · cutCap k A)` across `A`. -/
theorem isRelativeDesign_circuitLaw_of_steps (H : RelIndependentSteps) {k L K : ℕ} {S : Fin L → Edge n} {c h ε : ℝ}
    {P : List (Edge n) → Prop} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 1 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c)
    (hh : 0 < h) (hkn : k ^ 8 ≤ q ^ n ∨ h * min (Real.log (2 * k)) n ≤ c) (hS : HasWindows S K P)
    (hP : ∀ B, P B → ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ∃ x : Fin B.length → ℝ,
      (∀ m, 0 ≤ x m ∧ x m ≤ 1) ∧ (∀ v : Fin n, ∑ m with (B.get m).1.1 = v ∨ (B.get m).1.2 = v, x m ≤ 1) ∧
      max c (h * cutCap k A) ≤ ∑ m with IsConflict A (B.get m), x m)
    (hK : 2 * 10 ^ 6 * Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ K) :
    IsRelativeDesign (circuitLaw q S) k ε := by
  obtain ⟨t, ht, htK, hj⟩ := exists_runs_of_hasWindowsL K _ ((hasWindows_iff S K P).1 hS)
  rw [List.length_ofFn] at htK
  have h1 : ∀ i, ∑ e, pointStep (S i) e ≤ 1 := fun i => (sum_pointStep _).le
  rw [← scheduleLaw_stepSchedule_single S (fun i => pointStep_nonneg _) h1]
  refine H q n k L K _ _ h1 t c h ε hq hn hk hε hε1 hc hh hkn ht htK (fun j hjK => ?_) hK
  obtain ⟨B, s, hB, h2, h3, h4⟩ := hj j hjK
  have hL : ∀ m : Fin B.length, s + m.1 < L := fun m => by
    have : t (j + 1) ≤ t K := ht (Nat.succ_le_of_lt hjK)
    have := m.2
    omega
  refine isCrossingRun_fixed (S := S) B.get (fun m => ⟨s + m.1, hL m⟩)
    (fun m m' h => Fin.ext (by simpa using h)) (fun m => ?_) (fun m => ?_) (hP B hB)
  · have := m.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have h5 := h4 m.1 m.2
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hL m), List.getElem?_eq_getElem m.2,
      List.getElem_ofFn] at h5
    exact Option.some.inj h5

/-- One gate across `A` gets the weight `1`. -/
theorem exists_single_weight {ι : Type*} [Fintype ι] (b : ι → Edge n) {A : Finset (Fin n)} {m₀ : ι}
    (hm : IsConflict A (b m₀)) {r : ℝ} (hr : r ≤ 1) : ∃ x : ι → ℝ, (∀ m, 0 ≤ x m ∧ x m ≤ 1) ∧
      (∀ v : Fin n, ∑ m with (b m).1.1 = v ∨ (b m).1.2 = v, x m ≤ 1) ∧ r ≤ ∑ m with IsConflict A (b m), x m := by
  classical
  have h0 : ∀ m, 0 ≤ (Pi.single m₀ 1 : ι → ℝ) m ∧ (Pi.single m₀ 1 : ι → ℝ) m ≤ 1 := fun m => by
    rw [Pi.single_apply]
    split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩]
  refine ⟨Pi.single m₀ 1, h0, fun v => ?_, ?_⟩
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => (h0 m).1).trans ?_
    rw [Finset.sum_pi_single']
    exact (ite_eq_left (Finset.mem_univ _)).le
  · rw [Finset.sum_pi_single']
    exact hr.trans_eq (ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ m₀, hm⟩)).symm

/-- `cutCap k A ≤ min(log (2k), n)`. -/
theorem cutCap_le_min (k : ℕ) (A : Finset (Fin n)) : cutCap k A ≤ min (Real.log (2 * k)) n := by
  refine le_min (min_le_right _ _) (((min_le_left _ _).trans (min_le_left _ _)).trans ?_)
  exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)

/-- `k ≥ 1` and `n ≥ 1` give `min(log (2k), n) > 0`. -/
theorem min_log_pos {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < min (Real.log (2 * k)) (n : ℝ) :=
  lt_min (log_two_mul_pos hk) (by exact_mod_cast hn)

/-- The count of `RelIndependentSteps` for `h = c / min(log (2k), n)` is at most the count of `RelRandomEdge`. -/
theorem steps_count_le {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {c ε : ℝ} (hc : 0 < c) :
    (k + Real.log n) / (c / min (Real.log (2 * k)) n) + Real.log (1 / ε) / c ≤ relCount k n ε / c := by
  have h0 := min_log_pos hk hn
  rw [div_div_eq_mul_div, ← add_div, relCount]
  refine div_le_div_of_nonneg_right ?_ hc.le
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (Real.log (2 * k)) (n : ℝ)) (Real.log_natCast_nonneg n)
  linarith only [h1]

/-- **Every architecture**: `RelKDesign` follows from `RelIndependentSteps` with `c = 1` and
`h = 1 / min(log (2k), n)`. One gate of the window across `A` gets the weight `1`. -/
theorem relKDesign_of_steps (H : RelIndependentSteps) : RelKDesign := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK
  have h0 := min_log_pos hk (by omega : 1 ≤ n)
  refine isRelativeDesign_circuitLaw_of_steps H (c := 1) (h := 1 / min (Real.log (2 * k)) n) hq hn hk hε hε1 one_pos
    (one_div_pos.2 h0) (Or.inr (one_div_mul_cancel h0.ne').le) hS (fun B hB A hA hA' => ?_) (le_trans ?_ hK)
  · obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hB fun h => h.elim hA.ne_empty hA'
    obtain ⟨m, rfl⟩ := List.mem_iff_get.1 he
    refine exists_single_weight B.get hc (max_le le_rfl ?_)
    rw [one_div_mul_eq_div, div_le_one h0]
    exact cutCap_le_min k A
  · have h1 := steps_count_le (ε := ε) hk (by omega : 1 ≤ n) one_pos
    rw [div_one (relCount k n ε)] at h1
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Real.log_natCast_nonneg q))

/-- **Fixed circuits, in terms of the gates across the boundaries of small sets**: `RelWindowsBoundary` follows from
`RelIndependentSteps` with `c = 1`. If `h · cutCap k A < 1`, then one gate across `A` gets the weight `1`. -/
theorem relWindowsBoundary_of_steps (H : RelIndependentSteps) : RelWindowsBoundary := by
  intro q hq
  refine ⟨2 * 10 ^ 6 * Real.log q, mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hq)),
    fun n k L K S h ε hn hk hkn hε hε1 hh hS hK => ?_⟩
  refine isRelativeDesign_circuitLaw_of_steps H (c := 1) (h := h) hq hn hk hε hε1 one_pos hh (Or.inl hkn) hS
    (fun B hB A hA hA' => ?_) (by rwa [div_one (Real.log (1 / ε))])
  obtain ⟨x, hx0, hsite, hcut⟩ := hB A hA hA'
  rcases le_total (h * cutCap k A) 1 with h1 | h1
  · have h2 : 0 < ∑ i with IsConflict A (B.get i), x i :=
      (mul_pos hh (one_half_pos.trans_le (half_le_cutCap hk hA hA'))).trans_le hcut
    obtain ⟨m, hm, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2.ne'
    exact exists_single_weight B.get (Finset.mem_filter.1 hm).2 (max_le le_rfl h1)
  · refine ⟨x, fun m => ⟨hx0 m, le_trans ?_ (hsite (B.get m).1.1)⟩, hsite, (max_eq_right h1).trans_le hcut⟩
    exact Finset.single_le_sum (f := x) (fun i _ => hx0 i) (Finset.mem_filter.2 ⟨Finset.mem_univ m, Or.inl rfl⟩)

/-! ## Random gates -/

/-- The weight of the pairs with exactly one end in `A`, in the form of `IsCutBoundE`. -/
theorem cutW_eq_sum_ite (w : Edge n → ℝ) (A : Finset (Fin n)) :
    cutW w A = ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
  unfold cutW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h₁ : e.1.1 ∈ A <;> by_cases h₂ : e.1.2 ∈ A <;> simp [IsConflict, h₁, h₂]

/-- **One random gate** satisfies `IsCrossingRun`, if `c` and `h · cutCap k A` are lower bounds for the weight of the
pairs across `A`. The selection is `w` itself. -/
theorem isCrossingRun_randomEdge {ι : Type*} {k : ℕ} {w : Edge n → ℝ} {c h : ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (hc : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → c ≤ cutW w A)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A) (i : ι) :
    IsCrossingRun k c h (fun _ : ι => w) {i} := by
  intro A hA hA'
  refine ⟨fun _ => w, fun _ e => ⟨h0 e, le_rfl⟩, fun x => ?_, ?_⟩
  · rw [Finset.sum_singleton, ← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => h0 e
  · rw [Finset.sum_singleton]
    exact max_le (hc A hA hA') (hcut A hA hA')

/-- **The theorem on independent steps for random gates.** Every gate is a run. -/
theorem isRelativeDesign_randomEdgeLaw_of_steps (H : RelIndependentSteps) {k T : ℕ} {w : Edge n → ℝ} {c h ε : ℝ}
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 1 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hh : 0 < h)
    (hkn : k ^ 8 ≤ q ^ n ∨ h * min (Real.log (2 * k)) n ≤ c) (hw : IsCutBoundE w c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A)
    (hT : 2 * 10 ^ 6 * Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ T) :
    IsRelativeDesign (randomEdgeLaw q w T) k ε := by
  have hw1 : ∀ _ : Fin T, ∑ e, w e ≤ 1 := fun _ => hw.2.1.le
  rw [← scheduleLaw_stepSchedule_const hw.1 hw.2.1 T (fun _ => hw.1) hw1]
  refine H q n k T T _ _ hw1 id c h ε hq hn hk hε hε1 hc hh hkn monotone_id le_rfl (fun j hj => ?_) hT
  have e : ({i | id j ≤ i.1 ∧ i.1 < id (j + 1)} : Finset (Fin T)) = {⟨j, hj⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, id]
    omega
  rw [e]
  exact isCrossingRun_randomEdge hw.1 hw.2.1
    (fun A hA hA' => (hw.2.2.2 A hA hA').trans_eq (cutW_eq_sum_ite w A).symm) hcut _

/-- **Random gates**: `RelRandomEdge` follows from `RelIndependentSteps` with `h = c / min(log (2k), n)`. -/
theorem relRandomEdge_of_steps (H : RelIndependentSteps) : RelRandomEdge := by
  intro q k n w c T ε hq hk hn hε hε1 hc hw hT
  have h0 := min_log_pos hk (by omega : 1 ≤ n)
  refine isRelativeDesign_randomEdgeLaw_of_steps H (h := c / min (Real.log (2 * k)) n) hq hn hk hε hε1 hc
    (div_pos hc h0) (Or.inr (div_mul_cancel₀ c h0.ne').le) hw (fun A hA hA' => ?_) (le_trans ?_ hT)
  · have h1 : c / min (Real.log (2 * k)) n * cutCap k A ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left (cutCap_le_min k A) hc.le
    exact (h1.trans (hw.2.2.2 A hA hA')).trans_eq (cutW_eq_sum_ite w A).symm
  · refine (mul_le_mul_of_nonneg_left (steps_count_le (ε := ε) hk (by omega : 1 ≤ n) hc)
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg q))).trans_eq ?_
    ring

/-- **Random gates, in terms of the boundaries of small sets**: `RelRandomEdgeBoundary` follows from
`RelIndependentSteps`. -/
theorem relRandomEdgeBoundary_of_steps (H : RelIndependentSteps) : RelRandomEdgeBoundary := by
  intro q hq
  refine ⟨2 * 10 ^ 6 * Real.log q, mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hq)),
    fun n k T w c h ε hn hk hkn hε hε1 hc hw hh hcut hT => ?_⟩
  exact isRelativeDesign_randomEdgeLaw_of_steps H hq hn hk hε hε1 hc hh (Or.inl hkn) hw hcut hT

end StrongKDesign

end
