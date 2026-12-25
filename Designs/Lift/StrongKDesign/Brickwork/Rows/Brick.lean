import StrongDesign.Brickwork.GridDBrick
import StrongKDesign.Rows.Path

/-!
# Strong `k`-designs: brickwork sweeps are `(4D − 2)`-sweeps

A brickwork sweep on the box `{0..L−1}^D` is a period of `2D` consecutive layers (`StrongDesign.GridDBrick.period`).
Each layer consists of pairwise disjoint gates, so a site lies on at most `2D` gates of a sweep, and a gate of the
sweep shares a site with at most `2 (2D − 1) = 4D − 2` other gates of the sweep. Together with the window property of
a period (`StrongDesign.GridDBrick.isGridDWindow_period`) this makes every brickwork sweep a `(4D − 2)`-sweep, and
brickwork of depth `2Ds` has `s` windows of this type.

## Main results

* `IntervalProj.SiteLe D l`: every site lies on at most `D` gates of the list `l`; `IntervalProj.SiteLe.touch`,
  `IntervalProj.SiteLe.sublist`, `IntervalProj.SiteLe.reverse`.
* `card_filter_touches_le`: in a gate list whose sites each lie on at most `m` gates, a gate shares a site with at
  most `2m − 2` other gates.
* `period_isGSweep`: a brickwork sweep is a `(4D − 2)`-sweep.
* `hasWindows_brickwork_gSweep`: brickwork of depth `2Ds` has `s` windows that are `(4D − 2)`-sweeps.
* `middleBrickwork_of_middleGSweep`: `MiddleGSweep (L ^ D) q k (4D − 2) N η → MiddleBrickwork L D q k N η`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

variable {n : ℕ}

/-! ## Gates on a site -/

/-- The site `y` is an endpoint of the gate `e`. -/
def OnSite (y : Fin n) (e : Edge n) : Bool := decide (e.1.1 = y ∨ e.1.2 = y)

theorem card_filter_get {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun j : Fin l.length => p (l.get j) = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show (Finset.univ.filter fun j : Fin (l.length + 1) => p ((a :: l).get j) = true).card = _
    rw [Fin.card_filter_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.countP_cons]
    simp only [List.get_eq_getElem] at ih
    rw [ih]
    split_ifs <;> simp_all

theorem countP_onSite_le_one {l : List (Edge n)} (h : l.Pairwise GateDisjoint) (y : Fin n) :
    l.countP (OnSite y) ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.countP_cons]
    by_cases ha : OnSite y a = true
    · have : l.countP (OnSite y) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb
        have hd := h.1 b hb
        simp only [OnSite, decide_eq_true_eq] at ha ⊢
        unfold GateDisjoint at hd
        rcases ha with ha | ha <;> subst ha <;> tauto
      simp [this, ha]
    · simpa [ha] using ih h.2

theorem countP_onSite_period {L D : ℕ} (σ : ℕ → Fin D × Fin 2) (k : ℕ) (y : Fin (L ^ D)) :
    (period L D σ k).countP (OnSite y) ≤ 2 * D := by
  unfold period
  rw [List.flatMap_def, List.countP_flatten]
  have h := List.sum_le_length_nsmul
    (((List.range' (2 * D * k) (2 * D)).map fun t => brickLayer L D (σ t).1 (σ t).2).map
      (List.countP (OnSite y))) 1 (by
      intro c hc
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hc
      obtain ⟨t, -, rfl⟩ := hc
      exact countP_onSite_le_one (brickLayer_pairwise _ _) y)
  simpa using h

/-! ## Touching gates -/

/-- If every site lies on at most `m` gates of `B`, a gate of `B` shares a site with at most `2m − 2` other gates of
`B`. -/
theorem card_filter_touches_le {B : List (Edge n)} {m : ℕ} (hB : ∀ y, B.countP (OnSite y) ≤ m)
    (i : Fin B.length) (r : Fin B.length → Prop) [DecidablePred r] (hr : ∀ j, r j → j ≠ i) :
    (Finset.univ.filter fun j : Fin B.length => r j ∧ Touches (B.get i) (B.get j)).card ≤ 2 * m - 2 := by
  set A : Fin n → Finset (Fin B.length) := fun y => Finset.univ.filter fun j => OnSite y (B.get j) = true
  have hA : ∀ y, (A y).card ≤ m := fun y => (card_filter_get B (OnSite y)).trans_le (hB y)
  have hi1 : i ∈ A (B.get i).1.1 := by simp [A, OnSite]
  have hi2 : i ∈ A (B.get i).1.2 := by simp [A, OnSite]
  have hsub : (Finset.univ.filter fun j : Fin B.length => r j ∧ Touches (B.get i) (B.get j)) ⊆
      (A (B.get i).1.1).erase i ∪ (A (B.get i).1.2).erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hji := hr j hj.1
    simp only [Finset.mem_union, Finset.mem_erase, A, Finset.mem_filter, Finset.mem_univ, true_and, OnSite,
      decide_eq_true_eq]
    unfold Touches at hj
    rcases hj.2 with h | h | h | h
    · exact Or.inl ⟨hji, Or.inl h.symm⟩
    · exact Or.inl ⟨hji, Or.inr h.symm⟩
    · exact Or.inr ⟨hji, Or.inl h.symm⟩
    · exact Or.inr ⟨hji, Or.inr h.symm⟩
  have h1 := Finset.card_erase_of_mem hi1
  have h2 := Finset.card_erase_of_mem hi2
  have hc1 := hA (B.get i).1.1
  have hc2 := hA (B.get i).1.2
  have hp1 := Finset.card_pos.2 ⟨i, hi1⟩
  have hp2 := Finset.card_pos.2 ⟨i, hi2⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-! ## Brickwork sweeps -/

/-- A brickwork sweep (a period of `2D` layers) is a `(4D − 2)`-sweep. -/
theorem period_isGSweep {L D : ℕ} (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (k : ℕ) :
    IsGSweep (4 * D - 2) (period L D σ k) := by
  have hc : ∀ y, (period L D σ k).countP (OnSite y) ≤ 2 * D := countP_onSite_period σ k
  refine ⟨GridD.isWindow_of_gridD (by omega) (isGridDWindow_period hσ k), fun i => ⟨?_, ?_⟩⟩
  · have := card_filter_touches_le hc i (fun j => i < j) (fun j h => (ne_of_lt h).symm)
    omega
  · have := card_filter_touches_le hc i (fun j => j < i) (fun j h => ne_of_lt h)
    omega

theorem hasWindowsL_periods {L D : ℕ} (σ : ℕ → Fin D × Fin 2) : ∀ s k : ℕ,
    HasWindowsL ((List.range' (2 * D * k) (2 * D * s)).flatMap fun t => brickLayer L D (σ t).1 (σ t).2) s
      (fun B => ∃ k', B = period L D σ k')
  | 0, k => hasWindowsL_zero _ _
  | s + 1, k => by
    refine hasWindowsL_succ.2 ⟨[], period L D σ k, _, ⟨k, rfl⟩, hasWindowsL_periods σ s (k + 1), ?_⟩
    rw [show 2 * D * (s + 1) = 2 * D + 2 * D * s by ring, ← List.range'_append, List.flatMap_append, period,
      List.nil_append, show 2 * D * k + 1 * (2 * D) = 2 * D * (k + 1) by ring]

theorem hasWindowsL_le {l : List (Edge n)} {R R' : ℕ} {P : List (Edge n) → Prop} (h : HasWindowsL l R P)
    (hR : R' ≤ R) : HasWindowsL l R' P := by
  obtain ⟨l₁, l₂, rfl, -, h₂⟩ := hasWindowsL_split (R - R') R' l (by rwa [Nat.sub_add_cancel hR])
  exact hasWindowsL_prepend l₁ h₂

/-- Brickwork of depth `2Ds` has `s` windows that are `(4D − 2)`-sweeps. -/
theorem hasWindows_brickwork_gSweep {L D s M : ℕ} (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {T : Fin M → Edge (L ^ D)} (hT : List.ofFn T = brickwork L D (2 * D * s) σ) :
    HasWindows T s (IsGSweep (4 * D - 2)) := by
  rw [hasWindows_iff, hT, brickwork, List.range_eq_range']
  have := hasWindowsL_periods (L := L) σ s 0
  rw [Nat.mul_zero] at this
  exact hasWindowsL_mono this fun B ⟨k, hk⟩ => hk ▸ period_isGSweep hL hσ k

/-- TEX Theorem 7 for `(4D − 2)`-sweeps gives it for brickwork: `MiddleGSweep (L ^ D) q k (4D − 2) N η` implies
`MiddleBrickwork L D q k N η`, with the same `N` and `η`. -/
theorem middleBrickwork_of_middleGSweep {L D q k : ℕ} {N : ℝ → ℕ} {η : ℝ → ℝ}
    (h : MiddleGSweep (L ^ D) q k (4 * D - 2) N η) : MiddleBrickwork L D q k N η := by
  intro hD hL hq θ hθ0 hθ1 σ hσ s hs a b W T hW hT
  exact h (GridD.two_le_pow hD hL) hq (by omega) θ hθ0 hθ1 a b W T hW
    (hasWindowsL_le (hasWindows_brickwork_gSweep hL hσ hT) hs)

/-! ## Lists of gates of bounded degree -/

namespace IntervalProj

/-- Every site lies on at most `D` gates of the list. -/
def SiteLe (D : ℕ) (l : List (Edge n)) : Prop := ∀ y, l.countP (OnSite y) ≤ D

theorem SiteLe.sublist {D : ℕ} {l l' : List (Edge n)} (h : SiteLe D l) (hs : l'.Sublist l) : SiteLe D l' :=
  fun y => (hs.countP_le).trans (h y)

theorem SiteLe.reverse {D : ℕ} {l : List (Edge n)} (h : SiteLe D l) : SiteLe D l.reverse :=
  fun y => by rw [List.countP_reverse]; exact h y

/-- A gate shares a site with at most `2 D` later and at most `2 D` earlier gates. -/
theorem SiteLe.touch {D : ℕ} {l : List (Edge n)} (h : SiteLe D l) (i : Fin l.length) :
    (Finset.univ.filter fun j : Fin l.length => i < j ∧ Touches (l.get i) (l.get j)).card ≤ 2 * D ∧
      (Finset.univ.filter fun j : Fin l.length => j < i ∧ Touches (l.get i) (l.get j)).card ≤ 2 * D := by
  have h1 := card_filter_touches_le h i (fun j => i < j) (fun j h => (ne_of_lt h).symm)
  have h2 := card_filter_touches_le h i (fun j => j < i) (fun j h => ne_of_lt h)
  omega

end IntervalProj

end StrongKDesign
