import Designs.Weak.Relative.HigherMoments.RandomEdges.OneGate
import Designs.Weak.Relative.HigherMoments.Steps.CrossingWeight

/-!
# The gain of one run of steps

The steps `a, …, b - 1` form a run that satisfies `IsCrossingRun`. The run lowers exponential bounds on the squared
norms after the twirls of the blocks of a partition `P`.

## Main definitions

* `runPot k h P = potPhi P + h / 116 ∑ cutCap k A`, summed over the blocks `A` of `P`.
* `acrossWt w P`: the probability that a step with the distribution `w` has a gate between two blocks of `P`.

## Main results

* `hsN_partCE_stepAvg_le_of_merge`: one step improves a bound by the factor `1 - (1 - ρ) acrossWt w P`, if every gate
  between two blocks improves it by the factor `ρ`.
* `hsN_stepChan_run_le`: a run turns the bound `exp (β + runPot k h P)` into the bound `exp (β + potPhi P)`.
* `capGain_stepChan_run`: so a run has the gain `h / 580` in the sense of `CapGain`, for the potential
  `runPot k h`.
* `stepGain_stepChan_run`: a run improves exponential bounds at the rate `c / 4`, for every partition with at least two
  blocks.

**Proof idea.** Let `s` be the probability that the next step has a gate between two blocks of `P`. Such a gate lowers
the average of `exp (a potPhi)` by the factor `1 - a / 29`, and it also changes a second potential. For
`hsN_stepChan_run_le` this second potential is `1 / 116` times the sum over the blocks of `crossMin` for the remaining
steps of the run. It is at least `h / 116 ∑ cutCap k A` at the beginning of the run and zero at its end. One step
lowers it by at most `2 s / 116`, because a gate leads out of at most two blocks, and a gate between two blocks raises
it by at most `splitCost / 116`. The decrease of `potPhi` pays for both. For `stepGain_stepChan_run` the second
potential is `-a / 232` times the sum over the blocks `A` of `min(1, W A)`, where `W A` is the weight of the gates
across `A` in the first steps of the run. At the end of the run `W A ≥ c` for every nonempty block `A`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The potential before a run: `potPhi P` plus `h / 116` times the sum of `cutCap k A` over the blocks `A`. -/
def runPot (k : ℕ) (h : ℝ) (P : List (Finset (Fin n))) : ℝ :=
  potPhi P + h / 116 * ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, cutCap k A

theorem runPot_nonneg {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h) (P : List (Finset (Fin n))) : 0 ≤ runPot k h P := by
  refine add_nonneg (potPhi_nonneg P)
    (mul_nonneg (div_nonneg hh (by norm_num)) (Finset.sum_nonneg fun A _ => ?_))
  exact le_min (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (log_two_mul_pos hk).le

/-! ## One step -/

open Classical in
/-- The probability that a step with the distribution `w` has a gate between two different blocks of `P`. -/
def acrossWt (w : Edge n → ℝ) (P : List (Finset (Fin n))) : ℝ :=
  ∑ e, if ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A then 0 else w e

theorem acrossWt_nonneg {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (P : List (Finset (Fin n))) : 0 ≤ acrossWt w P := by
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  exacts [le_rfl, h0 e]

/-- A gate leads out of at most two blocks: the weights of the gates across the blocks of `P` have the sum at most
`2 acrossWt w P`. -/
theorem sum_map_conflict_le {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) {P : List (Finset (Fin n))} (hP : ValidP P) :
    (P.map fun A => ∑ e with IsConflict A e, w e).sum ≤ 2 * acrossWt w P := by
  classical
  have e1 : ∀ A : Finset (Fin n), ∑ e with IsConflict A e, w e =
      ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := fun A => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h₁ : e.1.1 ∈ A <;> by_cases h₂ : e.1.2 ∈ A <;> simp [IsConflict, h₁, h₂]
  rw [sum_map_eq_sum_blocks hP.1 (by simp [IsConflict]), Finset.sum_congr rfl fun A _ => e1 A,
    ← sum_conflictBlocks_eq, acrossWt, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs with h
  · obtain ⟨A, hA, h₁, h₂⟩ := h
    have h3 : conflictBlocks P e = ∅ := Finset.eq_empty_of_forall_notMem fun C hC => by
      obtain ⟨hC, hc⟩ := Finset.mem_filter.1 hC
      exact iter_not_conflict_inside hP hA h₁ h₂ (List.mem_toFinset.1 (Finset.mem_filter.1 hC).1) hc
    rw [h3, Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero]
  · have h3 : ((conflictBlocks P e).card : ℝ) ≤ 2 := by exact_mod_cast card_conflictBlocks_le hP e
    linarith only [mul_le_mul_of_nonneg_left h3 (h0 e)]

/-- **One step.** Let `F P = x ‖E_P V‖² + y`, and `F P ≤ G`. If for every gate between two blocks of `P` the average of
`F` over the merged partition and the partition after a failed merge is at most `ρ G`, then after one step with the
distribution `w` the bound for `P` is `(1 - (1 - ρ) acrossWt w P) G`. -/
theorem hsN_partCE_stepAvg_le_of_merge (hq : 2 ≤ q) (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {w : Edge n → ℝ}
    (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e ≤ 1) (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {x y : ℝ}
    (hx : 0 ≤ x) {P : List (Finset (Fin n))} (hP : ValidP P) {G ρ : ℝ} (hG : x * hsN (partCE t α P V) + y ≤ G)
    (hρ : ∀ (e : Edge n) A B R, P.Perm (A :: B :: R) → ValidP (A :: B :: R) → e.1.1 ∈ A → e.1.2 ∈ B →
      mergeP A.card B.card * (x * hsN (partCE t α ((A ∪ B) :: R) V) + y) +
        (1 - mergeP A.card B.card) * (x * hsN (partCE t α (keepGateP e A B R) V) + y) ≤ ρ * G) :
    x * hsN (partCE t α P (stepAvg t α w V)) + y ≤ (1 - (1 - ρ) * acrossWt w P) * G := by
  classical
  have hK := (mergeRec_procK t α hq V).affine hx y
  have hg : ∀ e, x * hsN (partCE t α P (gateCE t 0 α e V)) + y ≤
      G - (1 - ρ) * (if ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A then 0 else 1) * G := by
    intro e
    have e1 : ∀ Q, x * procK t α V ([] ++ [e]) Q + y = x * hsN (partCE t α Q (gateCE t 0 α e V)) + y := fun Q => by
      unfold procK
      rw [List.nil_append, chanList_cons, chanList_nil]
    rw [← e1]
    split_ifs with h
    · obtain ⟨A, hA, h₁, h₂⟩ := h
      rw [mul_zero, zero_mul, sub_zero]
      exact (hK.inside [] P e A hP hA h₁ h₂).trans hG
    · obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
      obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
      have hAB : A ≠ B := fun hAB => h ⟨A, hA, h₁, hAB ▸ h₂⟩
      have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      have h3 := (hK.perm _ _ _ hP hperm).trans_le
        ((hK.merge [] e A B R hP' h₁ h₂).trans (hρ e A B R hperm hP' h₁ h₂))
      linarith only [h3]
  have h2 := mul_le_mul_of_nonneg_left (hsN_partCE_stepAvg_le t α h0 h1 P V) hx
  have h3 := mul_le_mul_of_nonneg_left hG (sub_nonneg.2 h1)
  have h4 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hg e) (h0 e)
  have h5 : ∑ e, w e * (x * hsN (partCE t α P (gateCE t 0 α e V)) + y) =
      x * ∑ e, w e * hsN (partCE t α P (gateCE t 0 α e V)) + (∑ e, w e) * y := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h6 : ∑ e, w e * (G - (1 - ρ) * (if ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A then 0 else 1) * G) =
      (∑ e, w e) * G - (1 - ρ) * acrossWt w P * G := by
    rw [acrossWt, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [h5, h6] at h4
  linarith only [h2, h3, h4]

/-! ## The bound after a run -/

/-- The bounds during a run: after the steps before `j` the exponent contains `1 / 116` times the sum over the blocks of
`crossMin` for the remaining steps `j, …, b - 1` of the run. -/
theorem hsN_stepChan_run_claim (hq : 2 ≤ q) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {a b : ℕ} {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {β N : ℝ} (hN : 0 < N)
    (hY : ∀ P, ValidP P → hsN (partCE t α P (stepChan t α w a Y)) ≤
      Real.exp (β + potPhi P + 1 / 116 * (P.map fun A => crossMin w (Finset.Ico a b) A).sum) * N) :
    ∀ j, a ≤ j → j ≤ b → ∀ P, ValidP P → hsN (partCE t α P (stepChan t α w j Y)) ≤
      Real.exp (β + potPhi P + 1 / 116 * (P.map fun A => crossMin w (Finset.Ico j b) A).sum) * N := by
  intro j haj
  induction j, haj using Nat.le_induction with
  | base => exact fun _ => hY
  | succ j _ ih =>
    intro hjb P hP
    have ih' := ih (by omega)
    have hIco : Finset.Ico j b = insert j (Finset.Ico (j + 1) b) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : j ∉ Finset.Ico (j + 1) b := by simp
    have hs := acrossWt_nonneg (h0 j) P
    have hsum := sum_map_conflict_le (h0 j) hP
    -- the potential with and without step `j`
    have hstep : (P.map fun A => crossMin w (Finset.Ico j b) A).sum ≤
        (P.map fun A => crossMin w (Finset.Ico (j + 1) b) A).sum + 2 * acrossWt (w j) P := by
      refine le_trans ?_ (add_le_add le_rfl hsum)
      rw [← List.sum_map_add]
      refine List.sum_le_sum fun A _ => ?_
      rw [hIco]
      exact crossMin_insert_step_le h0 hnot A
    obtain ⟨S, hS⟩ : ∃ S, S = (P.map fun A => crossMin w (Finset.Ico (j + 1) b) A).sum := ⟨_, rfl⟩
    rw [← hS] at hstep ⊢
    obtain ⟨s, hs'⟩ : ∃ s, s = acrossWt (w j) P := ⟨_, rfl⟩
    rw [← hs'] at hstep hs
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (β + 1 / 116 * (S + 2 * s)) * N := ⟨_, rfl⟩
    have hE0 : 0 < E := by rw [hE]; exact mul_pos (Real.exp_pos _) hN
    have hEx : ∀ z : ℝ, E * Real.exp (1 * z) = Real.exp (β + 1 / 116 * (S + 2 * s) + z) * N := fun z => by
      rw [hE, Real.exp_add _ z, one_mul]
      ring
    have key := hsN_partCE_stepAvg_le_of_merge hq t α (h0 j) (h1 j) (stepChan t α w j Y) zero_le_one hP (y := 0)
      (G := E * Real.exp (1 * potPhi P)) (ρ := 1 - 1 / 29) ?_ ?_
    · rw [one_mul, add_zero, ← stepChan_succ, ← hs', hEx] at key
      refine key.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hN.le
      have h3 : 1 - (1 - (1 - 1 / 29)) * s ≤ Real.exp (-(s / 29)) := by
        linarith only [Real.add_one_le_exp (-(s / 29))]
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith only [hs]
    · rw [one_mul, add_zero, hEx]
      refine (ih' P hP).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
      linarith only [hstep]
    · intro e A B R hperm hP' h₁ h₂
      have hm := exp_potPhi_merge_le_add hP' h₁ h₂ zero_le_one le_rfl
      obtain ⟨hp0, hp1⟩ := mergeP_mem A.card B.card
      rw [(hperm.map _).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at hstep
      have hg0 := splitCost_nonneg A.card B.card
      have k1 : 1 * hsN (partCE t α ((A ∪ B) :: R) (stepChan t α w j Y)) + 0 ≤
          E * Real.exp (1 * potPhi ((A ∪ B) :: R)) := by
        rw [one_mul, add_zero, hEx]
        refine (ih' _ hP'.merge).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
        rw [List.map_cons, List.sum_cons]
        linarith only [hstep, crossMin_union_le h0 (Finset.Ico j b) A B]
      have k2 : 1 * hsN (partCE t α (keepGateP e A B R) (stepChan t α w j Y)) + 0 ≤
          E * Real.exp (1 * (potPhi (keepGateP e A B R) + splitCost A.card B.card / 58)) := by
        rw [one_mul, add_zero, hEx]
        refine (ih' _ (hP'.keepGate h₁ h₂)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
        have h3 := crossMin_keep_le h0 (Finset.Ico j b) h₁ h₂
        have h4 : ((keepGateP e A B R).map fun A => crossMin w (Finset.Ico j b) A).sum =
            crossMin w (Finset.Ico j b) (A.erase e.1.1) + (crossMin w (Finset.Ico j b) {e.1.1, e.1.2} +
              (crossMin w (Finset.Ico j b) (B.erase e.1.2) +
                (R.map fun A => crossMin w (Finset.Ico j b) A).sum)) := by
          simp only [keepGateP, List.map_cons, List.sum_cons]
        rw [h4]
        linarith only [hstep, h3, hg0]
      refine (add_le_add (mul_le_mul_of_nonneg_left k1 hp0)
        (mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 hp1))).trans ?_
      rw [iter_potPhi_perm hperm]
      have h5 := mul_le_mul_of_nonneg_left hm hE0.le
      linarith only [h5]

/-- **A run removes the sum over the blocks from the exponent.** -/
theorem hsN_stepChan_run_le (hq : 2 ≤ q) {k : ℕ} (_hk : 1 ≤ k) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h : ℝ} (hh : 0 ≤ h) {a b : ℕ} (hab : a ≤ b)
    (hJ : IsCrossingRun k c h w (Finset.Ico a b)) {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {β N : ℝ} (hN : 0 < N)
    (hY : ∀ P, ValidP P → hsN (partCE t α P (stepChan t α w a Y)) ≤ Real.exp (β + runPot k h P) * N) :
    ∀ P, ValidP P → hsN (partCE t α P (stepChan t α w b Y)) ≤ Real.exp (β + potPhi P) * N := by
  have h := hsN_stepChan_run_claim hq h0 h1 (a := a) (b := b) α Y (β := β) hN (fun P hP => ?_) b hab le_rfl
  · intro P hP
    have h3 := h P hP
    have h4 : (P.map fun A => crossMin w (Finset.Ico b b) A).sum = 0 := by
      simp only [Finset.Ico_self, crossMin_empty_run h0, List.map_const', List.sum_replicate, smul_zero]
    rwa [h4, mul_zero, add_zero] at h3
  · refine (hY P hP).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
    rw [sum_map_eq_sum_blocks hP.1 (crossMin_empty h0 _), runPot]
    have h3 : ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, h * cutCap k A ≤
        ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, crossMin w (Finset.Ico a b) A := by
      refine Finset.sum_le_sum fun A hA => ?_
      have hne := Finset.nonempty_iff_ne_empty.2 (Finset.mem_filter.1 hA).2
      by_cases hu : A = Finset.univ
      · have h4 : cutCap k A ≤ 0 := by
          unfold cutCap
          rw [hu, Finset.compl_univ, Finset.card_empty, Nat.cast_zero]
          exact (min_le_left _ _).trans (min_le_right _ _)
        exact (mul_nonpos_of_nonneg_of_nonpos hh h4).trans (crossMin_nonneg h0 _ A)
      · exact (le_max_right _ _).trans (hJ.le_crossMin hne hu)
    rw [← Finset.mul_sum] at h3
    linarith only [h3]

/-- **The gain of a run for the recursion in the number of copies**: `h / 580`, for the potential
`runPot k h` before and after the run. -/
theorem capGain_stepChan_run (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h : ℝ} (hh : 0 ≤ h) {a b : ℕ} (hab : a ≤ b)
    (hJ : IsCrossingRun k c h w (Finset.Ico a b)) :
    CapGain (q := q) (capLen q k) (h / 580) (runPot k h) (runPot k h)
      (fun t α _ _ => stepChan t α w a) fun t α _ _ => stepChan t α w b := by
  intro t α _ _ Y _ β N hN hY P hP B hB hmax
  refine (hsN_stepChan_run_le hq hk h0 h1 hh hab hJ α Y hN hY P hP).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have hcap : ∀ A : Finset (Fin n), 0 ≤ h * cutCap k A := fun A =>
    mul_nonneg hh (le_min (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (log_two_mul_pos hk).le)
  have h3 := mul_restCap_le_sum hq hk hh hcap (fun A _ _ => le_rfl) hP hB hmax
  rw [← Finset.mul_sum] at h3
  rw [runPot]
  linarith only [h3]

/-- The bounds during a run, at a weight `a ≤ 1` of the potential: after the steps before `j` the exponent has the gain
`v / 2` times the sum over the blocks `A` of `min(1, W A)`, where `W A` is the weight of the gates across `A` in the
steps `a₀, …, j - 1` and `v = a / 116`. -/
theorem stepChan_run_gain_claim (hq : 2 ≤ q) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {a₀ : ℕ} {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {x y a b v : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : v = a / 116)
    (hY : ∀ P, ValidP P → x * hsN (partCE t α P (stepChan t α w a₀ Y)) + y ≤ Real.exp (b + a * potPhi P)) :
    ∀ j, a₀ ≤ j → ∀ P, ValidP P → x * hsN (partCE t α P (stepChan t α w j Y)) + y ≤
      Real.exp (b + a * potPhi P - v / 2 * (P.map fun A => min 1 (crossWt w (Finset.Ico a₀ j) A ∅)).sum) := by
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hW0 : ∀ j A, 0 ≤ min 1 (crossWt w (Finset.Ico a₀ j) A ∅) := fun j A =>
    le_min zero_le_one (crossWt_nonneg h0 _ A ∅)
  have hW1 : ∀ j A, min 1 (crossWt w (Finset.Ico a₀ j) A ∅) ≤ 1 := fun j A => min_le_left _ _
  intro j haj
  induction j, haj using Nat.le_induction with
  | base =>
    intro P hP
    have h3 : (P.map fun A => min 1 (crossWt w (Finset.Ico a₀ a₀) A ∅)).sum = 0 := by
      simp [crossWt]
    rw [h3, mul_zero, sub_zero]
    exact hY P hP
  | succ j haj ih =>
    intro P hP
    have hIco : Finset.Ico a₀ (j + 1) = insert j (Finset.Ico a₀ j) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : j ∉ Finset.Ico a₀ j := by simp
    have hs := acrossWt_nonneg (h0 j) P
    have hsum := sum_map_conflict_le (h0 j) hP
    have hstep : (P.map fun A => min 1 (crossWt w (Finset.Ico a₀ (j + 1)) A ∅)).sum ≤
        (P.map fun A => min 1 (crossWt w (Finset.Ico a₀ j) A ∅)).sum + 2 * acrossWt (w j) P := by
      refine le_trans ?_ (add_le_add le_rfl hsum)
      rw [← List.sum_map_add]
      refine List.sum_le_sum fun A _ => ?_
      rw [hIco, crossWt_insert_step hnot]
      have h3 : 0 ≤ ∑ e with IsConflict A e, w j e := Finset.sum_nonneg fun e _ => h0 j e
      rcases min_choice 1 (crossWt w (Finset.Ico a₀ j) A ∅) with h | h <;> rw [h]
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right h3)
      · exact min_le_right _ _
    obtain ⟨S, hS⟩ : ∃ S, S = (P.map fun A => min 1 (crossWt w (Finset.Ico a₀ j) A ∅)).sum := ⟨_, rfl⟩
    rw [← hS] at hstep
    obtain ⟨s, hs'⟩ : ∃ s, s = acrossWt (w j) P := ⟨_, rfl⟩
    rw [← hs'] at hstep hs
    have key := hsN_partCE_stepAvg_le_of_merge hq t α (h0 j) (h1 j) (stepChan t α w j Y) hx hP (y := y)
      (G := Real.exp (b - v / 2 * S) * Real.exp (a * potPhi P)) (ρ := 1 - v) ?_ ?_
    · rw [← stepChan_succ, ← hs'] at key
      refine key.trans ?_
      have h3 : 1 - (1 - (1 - v)) * s ≤ Real.exp (-(v * s)) := by linarith only [Real.add_one_le_exp (-(v * s))]
      refine (mul_le_mul_of_nonneg_right h3 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith only [mul_le_mul_of_nonneg_left hstep hv0]
    · rw [← Real.exp_add]
      refine (ih P hP).trans_eq ?_
      rw [← hS]
      congr 1
      ring
    · intro e A B R hperm hP' h₁ h₂
      have hm := exp_potPhi_merge_le_add hP' h₁ h₂ ha ha'
      obtain ⟨hp0, hp1⟩ := mergeP_mem A.card B.card
      have hp1' := sub_nonneg.2 hp1
      rw [(hperm.map _).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at hS
      have hA1 := hW1 j A
      have hB1 := hW1 j B
      have hR : ∀ Q : List (Finset (Fin n)), ValidP Q →
          (R.map fun A => min 1 (crossWt w (Finset.Ico a₀ j) A ∅)).sum ≤
            (Q.map fun A => min 1 (crossWt w (Finset.Ico a₀ j) A ∅)).sum →
          x * hsN (partCE t α Q (stepChan t α w j Y)) + y ≤
            Real.exp (b - v / 2 * S) * Real.exp v * Real.exp (a * potPhi Q) := by
        intro Q hQ hle
        refine (ih Q hQ).trans ?_
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 : S - 2 ≤ (Q.map fun A => min 1 (crossWt w (Finset.Ico a₀ j) A ∅)).sum := by
          linarith only [hle, hS, hA1, hB1]
        linarith only [mul_le_mul_of_nonneg_left h3 hv0]
      have k1 := hR ((A ∪ B) :: R) hP'.merge (by
        rw [List.map_cons, List.sum_cons]
        exact le_add_of_nonneg_left (hW0 j _))
      have k2 := hR (keepGateP e A B R) (hP'.keepGate h₁ h₂) (by
        simp only [keepGateP, List.map_cons, List.sum_cons]
        linarith only [hW0 j (A.erase e.1.1), hW0 j {e.1.1, e.1.2}, hW0 j (B.erase e.1.2)])
      have k3 : Real.exp (a * potPhi (keepGateP e A B R)) ≤
          Real.exp (a * (potPhi (keepGateP e A B R) + splitCost A.card B.card / 58)) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) ha)
        exact div_nonneg (splitCost_nonneg _ _) (by norm_num)
      have hE := (mul_pos (Real.exp_pos (b - v / 2 * S)) (Real.exp_pos v)).le
      have h5 := mul_le_mul_of_nonneg_left
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left k3 hp1')).trans hm) hE
      -- `exp v (1 - 4 v) ≤ 1 - v`
      have h6 : Real.exp v * (1 - a / 29) ≤ 1 - v := by
        have h7 : Real.exp v * (1 - v) ≤ 1 := by
          have h8 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h8
          linarith only [h8]
        have hv1 : v ≤ 1 := by rw [hv]; linarith only [ha']
        have h9 := mul_le_mul_of_nonneg_right h7 (sub_nonneg.2 hv1)
        have h10 : 1 - a / 29 ≤ (1 - v) * (1 - v) := by
          rw [show a / 29 = 4 * v by rw [hv]; ring]
          linarith only [sq_nonneg v, hv0]
        have h11 := mul_le_mul_of_nonneg_left h10 (Real.exp_pos v).le
        linarith only [h9, h11]
      rw [iter_potPhi_perm hperm]
      have h7 := mul_le_mul_of_nonneg_left h6
        (mul_pos (Real.exp_pos (b - v / 2 * S)) (Real.exp_pos (a * potPhi (A :: B :: R)))).le
      have h8 := add_le_add (mul_le_mul_of_nonneg_left k1 hp0) (mul_le_mul_of_nonneg_left k2 hp1')
      linarith only [h5, h7, h8]

/-- **The gain of a run for partitions with at least two blocks**: the rate `c / 4`. -/
theorem stepGain_stepChan_run (hq : 2 ≤ q) (hn : 2 ≤ n) {k : ℕ} {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h : ℝ} (_hc : 0 ≤ c) {a b : ℕ} (hab : a ≤ b)
    (hJ : IsCrossingRun k c h w (Finset.Ico a b)) {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    StepGain (c / 4) 2 (fun P => hsN (partCE t α P (stepChan t α w a Y)))
      fun P => hsN (partCE t α P (stepChan t α w b Y)) := by
  intro x y a' b' hx ha ha' hY P hP h₂
  refine (stepChan_run_gain_claim hq h0 h1 α Y hx ha ha' rfl hY b hab P hP).trans (Real.exp_le_exp.2 ?_)
  have h3 : c * nBlocks P ≤ (P.map fun A => min 1 (crossWt w (Finset.Ico a b) A ∅)).sum := by
    have h4 : min 1 (crossWt w (Finset.Ico a b) (∅ : Finset (Fin n)) ∅) = 0 := by
      have h5 : crossWt w (Finset.Ico a b) (∅ : Finset (Fin n)) ∅ = 0 := by
        unfold crossWt
        simp [IsConflict]
      rw [h5, min_eq_right zero_le_one]
    rw [sum_map_eq_sum_blocks hP.1 h4, ← hP.card_blocks, mul_comm, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun A hA => ?_
    obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
    have hne := Finset.nonempty_iff_ne_empty.2 hne
    have hu : A ≠ Finset.univ := fun hu => hP.not_absorbed h₂ (List.mem_toFinset.1 hA) hne (Or.inr hu)
    refine le_min (hJ.le_one hn) ((le_max_left _ _).trans ((hJ.le_crossMin hne hu).trans ?_))
    refine (crossMin_le w _ A ∅).trans_eq ?_
    rw [Finset.card_empty, Nat.cast_zero, zero_add]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ a' / 116 / 2)
  linarith only [h4]

end StrongKDesign

end
