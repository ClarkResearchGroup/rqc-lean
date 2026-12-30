import Designs.Weak.Relative.SecondMoments.SharpWindows.SwapFunctions

/-!
# Sets of swaps lose a factor `η` per window, seen from any site

Start from the sets `{x}`, one for every site `x`, and let the gates act by `swapStep`. For every site `a`, the total
weight of the sets that contain `a` and are not the whole register is at most `η^j` if the list contains `j` disjoint
windows (`sum_swapList_siteInd_le`), `η = 2q/(q²+1)`.

## Proof

Weights on sets are replaced by linear monotone functionals `Φ` on functions of sets (`PosFun`), so that a list of gates
acts on the functions and not on the weights. Let `ind a` be the indicator of the sets that contain `a` and are not
everything. If `Φ (ind b) ≤ M` for all `b`, then `Φ (L ind a) ≤ η M + (1 - η) Φ (1_L ind a)` for every list `L`, where
`1_L` is the indicator of the sets that no gate of `L` crosses (`swapList_siteInd_le`, by induction over the gates). For
a window the last term is zero.
-/

open Finset

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

variable {n : ℕ} {q : ℝ}

/-! ## Linear monotone functionals -/

/-- A linear and monotone functional on the functions of sets of sites. -/
structure PosFun (Φ : (Finset (Fin n) → ℝ) → ℝ) : Prop where
  /-- Linearity, for three terms. -/
  linear : ∀ (a b c : ℝ) (f g h : Finset (Fin n) → ℝ),
    Φ (fun S => a * f S + b * g S + c * h S) = a * Φ f + b * Φ g + c * Φ h
  /-- Monotonicity. -/
  mono : ∀ f g : Finset (Fin n) → ℝ, (∀ S, f S ≤ g S) → Φ f ≤ Φ g

namespace PosFun

variable {Φ : (Finset (Fin n) → ℝ) → ℝ}

theorem zero (h : PosFun Φ) : Φ (fun _ => 0) = 0 := by
  have := h.linear 0 0 0 (fun _ => 0) (fun _ => 0) fun _ => 0
  simpa using this

theorem smul (h : PosFun Φ) (a : ℝ) (f : Finset (Fin n) → ℝ) : Φ (fun S => a * f S) = a * Φ f := by
  have := h.linear a 0 0 f f f
  simpa using this

theorem sum (h : PosFun Φ) {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    Φ (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, Φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s hi ih =>
    have := h.linear 1 1 0 (f i) (fun S => ∑ i ∈ s, f i S) fun _ => 0
    simp only [one_mul, zero_mul, add_zero, ih] at this
    simp only [sum_insert hi, this]

end PosFun

theorem swapStep_mono (hq : 1 < q) (e : Edge n) {f g : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ g S) (S : Finset (Fin n)) :
    swapStep q e f S ≤ swapStep q e g S := by
  have h0 := (zero_lt_eta hq).le
  unfold swapStep
  split_ifs
  · exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (by linarith)
  · exact h S

theorem swapList_mono (hq : 1 < q) (L : List (Edge n)) : ∀ {f g : Finset (Fin n) → ℝ}, (∀ S, f S ≤ g S) →
    ∀ S, swapList q L f S ≤ swapList q L g S := by
  induction L with
  | nil => exact fun h => h
  | cons e L ih => exact fun h => ih (swapStep_mono hq e h)

theorem swapList_append (q : ℝ) (L L' : List (Edge n)) : ∀ f : Finset (Fin n) → ℝ,
    swapList q (L ++ L') f = swapList q L' (swapList q L f) := by
  induction L with
  | nil => exact fun f => rfl
  | cons e L ih => exact fun f => ih _

theorem PosFun.comp_swapList {Φ : (Finset (Fin n) → ℝ) → ℝ} (h : PosFun Φ) (hq : 1 < q) (L : List (Edge n)) :
    PosFun fun f => Φ (swapList q L f) where
  linear a b c f g k := by
    rw [← h.linear]
    congr 1
    funext S
    exact swapList_linear q L a b c f g k S
  mono f g hfg := h.mono _ _ (swapList_mono hq L hfg)

/-- The sum of the values at the one-site sets. -/
theorem posFun_sites : PosFun fun f : Finset (Fin n) → ℝ => ∑ x, f {x} where
  linear a b c f g k := by simp only [sum_add_distrib, mul_sum]
  mono f g h := sum_le_sum fun x _ => h _

/-! ## The indicators -/

/-- The indicator of the sets that contain the site `a` and are not the whole register. -/
def siteInd (a : Fin n) (S : Finset (Fin n)) : ℝ := if a ∈ S ∧ S ≠ univ then 1 else 0

theorem siteInd_nonneg (a : Fin n) (S : Finset (Fin n)) : 0 ≤ siteInd a S := by
  unfold siteInd
  split_ifs <;> norm_num

theorem siteInd_le_one (a : Fin n) (S : Finset (Fin n)) : siteInd a S ≤ 1 := by
  unfold siteInd
  split_ifs <;> norm_num

/-- The indicator of the sets that no gate of the list crosses. -/
def uncrossed : List (Edge n) → Finset (Fin n) → ℝ
  | [], _ => 1
  | e :: L, S => if IsConflict S e then 0 else uncrossed L S

theorem uncrossed_cons (e : Edge n) (L : List (Edge n)) (S : Finset (Fin n)) :
    uncrossed (e :: L) S = if IsConflict S e then 0 else uncrossed L S := rfl

theorem uncrossed_mem (L : List (Edge n)) (S : Finset (Fin n)) : 0 ≤ uncrossed L S ∧ uncrossed L S ≤ 1 := by
  induction L with
  | nil => simp [uncrossed]
  | cons e L ih =>
    rw [uncrossed_cons]
    split_ifs
    · norm_num
    · exact ih

theorem uncrossed_eq_zero {L : List (Edge n)} {S : Finset (Fin n)} (h : ∃ e ∈ L, IsConflict S e) :
    uncrossed L S = 0 := by
  induction L with
  | nil => simp at h
  | cons e L ih =>
    rw [uncrossed_cons]
    split_ifs with hc
    · rfl
    · refine ih ?_
      obtain ⟨e', he', h'⟩ := h
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd h' hc
      · exact ⟨e', he', h'⟩

/-- Sets that no gate crosses are not changed. -/
theorem uncrossed_mul_le (hq : 1 < q) (L : List (Edge n)) : ∀ {f : Finset (Fin n) → ℝ}, (∀ S, 0 ≤ f S) →
    ∀ S, uncrossed L S * f S ≤ swapList q L f S := by
  induction L with
  | nil => exact fun _ S => by simp [uncrossed, swapList]
  | cons e L ih =>
    intro f hf S
    have h0 := (zero_lt_eta hq).le
    have hf' : ∀ S, 0 ≤ swapStep q e f S := fun S => by
      unfold swapStep
      split_ifs
      · exact mul_nonneg (by linarith) (add_nonneg (hf _) (hf _))
      · exact hf S
    have h := ih hf' S
    have h1 := mul_nonneg (uncrossed_mem L S).1 (hf' S)
    simp only [uncrossed, swapList]
    split_ifs with hc
    · linarith
    · simpa only [swapStep, hc, ite_false] using h

/-- The indicator of the sets that the gate `e` crosses. -/
def crossed (e : Edge n) (S : Finset (Fin n)) : ℝ := if IsConflict S e then 1 else 0

theorem ne_univ_of_isConflict {S : Finset (Fin n)} {e : Edge n} (h : IsConflict S e) : S ≠ univ := by
  rintro rfl
  simp [IsConflict] at h

/-- One gate away from the site `a`. -/
private theorem swapStep_siteInd_other (hq : 1 < q) {e : Edge n} {a : Fin n} (h1 : a ≠ e.1.1) (h2 : a ≠ e.1.2)
    (S : Finset (Fin n)) :
    swapStep q e (siteInd a) S ≤ 1 * siteInd a S + -(1 - eta q) * (crossed e S * siteInd a S) + 0 * 0 := by
  have h0 := (zero_lt_eta hq).le
  unfold swapStep crossed
  split_ifs with hc
  · by_cases ha : a ∈ S
    · have e1 := siteInd_le_one a (insert e.1.1 (insert e.1.2 S))
      have e2 := siteInd_le_one a ((S.erase e.1.1).erase e.1.2)
      have e3 : siteInd a S = 1 := by simp [siteInd, ha, ne_univ_of_isConflict hc]
      rw [e3]
      nlinarith
    · have e1 : siteInd a (insert e.1.1 (insert e.1.2 S)) = 0 := by simp [siteInd, ha, h1, h2]
      have e2 : siteInd a ((S.erase e.1.1).erase e.1.2) = 0 := by simp [siteInd, ha]
      have e3 : siteInd a S = 0 := by simp [siteInd, ha]
      rw [e1, e2, e3]
      simp
  · linarith

/-- One gate at the site `a`: the site before the gate is one of the two sites of the gate. -/
private theorem swapStep_siteInd_end (hq : 1 < q) {e : Edge n} {a : Fin n} (h : a = e.1.1 ∨ a = e.1.2)
    (S : Finset (Fin n)) :
    swapStep q e (siteInd a) S ≤
      1 / 2 * siteInd e.1.1 S + 1 / 2 * siteInd e.1.2 S + -((1 - eta q) / 2) * crossed e S := by
  have h0 := (zero_lt_eta hq).le
  unfold swapStep crossed
  split_ifs with hc
  · have e1 := siteInd_le_one a (insert e.1.1 (insert e.1.2 S))
    have e2 : siteInd a ((S.erase e.1.1).erase e.1.2) = 0 := by
      rcases h with rfl | rfl <;> simp [siteInd]
    have hu := ne_univ_of_isConflict hc
    have e3 : siteInd e.1.1 S + siteInd e.1.2 S = 1 := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [siteInd, h1, h2, hu]
    rw [e2]
    nlinarith
  · have hiff : (e.1.1 ∈ S ↔ e.1.2 ∈ S) := by
      unfold IsConflict at hc
      tauto
    have e1 : siteInd e.1.1 S = siteInd e.1.2 S := by simp only [siteInd, hiff]
    rcases h with rfl | rfl <;> linarith

private theorem uncrossed_siteInd_end {e : Edge n} {a : Fin n} (h : a = e.1.1 ∨ a = e.1.2) (L : List (Edge n))
    (S : Finset (Fin n)) :
    uncrossed (e :: L) S * siteInd a S = 1 / 2 * (uncrossed L S * siteInd e.1.1 S) +
      1 / 2 * (uncrossed L S * siteInd e.1.2 S) + -(1 / 2) * (uncrossed L S * crossed e S) := by
  rw [uncrossed_cons, crossed]
  split_ifs with hc
  · have hu := ne_univ_of_isConflict hc
    have e3 : siteInd e.1.1 S + siteInd e.1.2 S = 1 := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [siteInd, h1, h2, hu]
    linear_combination (-(1 / 2) * uncrossed L S) * e3
  · have hiff : (e.1.1 ∈ S ↔ e.1.2 ∈ S) := by
      unfold IsConflict at hc
      tauto
    have e1 : siteInd e.1.1 S = siteInd e.1.2 S := by simp only [siteInd, hiff]
    rcases h with rfl | rfl <;> rw [e1] <;> ring

/-! ## Decay -/

/-- **Any list of gates.** The weight of the sets seen from `a` is at most `η M` plus `1 - η` times the weight of the
sets that no gate has crossed. -/
theorem swapList_siteInd_le (hq : 1 < q) {Φ : (Finset (Fin n) → ℝ) → ℝ} (hΦ : PosFun Φ) {M : ℝ}
    (hM : ∀ b, Φ (siteInd b) ≤ M) (L : List (Edge n)) : ∀ a : Fin n,
    Φ (swapList q L (siteInd a)) ≤ eta q * M + (1 - eta q) * Φ (fun S => uncrossed L S * siteInd a S) := by
  have h0 := (zero_lt_eta hq).le
  have h1 := (eta_lt_one' hq).le
  induction L with
  | nil =>
    intro a
    have := mul_le_mul_of_nonneg_left (hM a) h0
    simp only [swapList, uncrossed, one_mul]
    linarith
  | cons e L ih =>
    intro a
    have hL := hΦ.comp_swapList hq L
    -- the sets that no gate has crossed so far
    have hcr : ∀ f : Finset (Fin n) → ℝ, (∀ S, 0 ≤ f S) →
        Φ (fun S => uncrossed L S * f S) ≤ Φ (swapList q L f) := fun f hf =>
      hΦ.mono _ _ (uncrossed_mul_le hq L hf)
    have hc0 : ∀ S, 0 ≤ crossed e S := fun S => by unfold crossed; split_ifs <;> norm_num
    simp only [swapList]
    by_cases ha : a = e.1.1 ∨ a = e.1.2
    · have h2 := hL.mono _ _ (swapStep_siteInd_end hq ha)
      simp only [hL.linear] at h2
      have h3 := hcr _ hc0
      have h4 : Φ (fun S => uncrossed (e :: L) S * siteInd a S) =
          1 / 2 * Φ (fun S => uncrossed L S * siteInd e.1.1 S) + 1 / 2 * Φ (fun S => uncrossed L S * siteInd e.1.2 S) +
            -(1 / 2) * Φ (fun S => uncrossed L S * crossed e S) := by
        rw [← hΦ.linear]
        congr 1
        funext S
        exact uncrossed_siteInd_end ha L S
      rw [h4]
      have h5 := ih e.1.1
      have h6 := ih e.1.2
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ (1 - eta q) / 2)]
    · push Not at ha
      have h2 := hL.mono _ _ (swapStep_siteInd_other hq ha.1 ha.2)
      simp only [hL.linear 1 (-(1 - eta q)) 0 (siteInd a) (fun S => crossed e S * siteInd a S) fun _ => 0] at h2
      have h3 := hcr (fun S => crossed e S * siteInd a S) fun S => mul_nonneg (hc0 S) (siteInd_nonneg a S)
      have h4 : Φ (fun S => uncrossed (e :: L) S * siteInd a S) = 1 * Φ (fun S => uncrossed L S * siteInd a S) +
          -1 * Φ (fun S => uncrossed L S * (crossed e S * siteInd a S)) + 0 * Φ (fun _ => 0) := by
        rw [← hΦ.linear]
        congr 1
        funext S
        rw [uncrossed_cons, crossed]
        split_ifs <;> ring
      rw [h4]
      have h5 := ih a
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - eta q)]

/-- The list `L` lowers the weight of the sets seen from any site by a factor `η^j`, whatever the initial weights. -/
def Decays (q : ℝ) (L : List (Edge n)) (j : ℕ) : Prop :=
  ∀ Φ : (Finset (Fin n) → ℝ) → ℝ, PosFun Φ → ∀ M : ℝ, (∀ b, Φ (siteInd b) ≤ M) →
    ∀ a, Φ (swapList q L (siteInd a)) ≤ eta q ^ j * M

/-- No list of gates increases the weight. -/
theorem decays_zero (hq : 1 < q) (L : List (Edge n)) : Decays q L 0 := by
  intro Φ hΦ M hM a
  have h1 := (eta_lt_one' hq).le
  have h2 := swapList_siteInd_le hq hΦ hM L a
  have h3 : Φ (fun S => uncrossed L S * siteInd a S) ≤ Φ (siteInd a) :=
    hΦ.mono _ _ fun S => mul_le_of_le_one_left (siteInd_nonneg a S) (uncrossed_mem L S).2
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (hM a)) (by linarith : 0 ≤ 1 - eta q)
  rw [pow_zero]
  linarith

/-- A window gains a factor `η`. -/
theorem decays_window (hq : 1 < q) {W : List (Edge n)} (hW : IsWindow W) : Decays q W 1 := by
  intro Φ hΦ M hM a
  have h2 := swapList_siteInd_le hq hΦ hM W a
  have h3 : (fun S => uncrossed W S * siteInd a S) = fun _ => (0 : ℝ) := by
    funext S
    by_cases h : a ∈ S ∧ S ≠ univ
    · rw [uncrossed_eq_zero, zero_mul]
      refine Coins.exists_conflict_of_isWindow hW ?_
      rintro (h' | h')
      · exact notMem_empty a (h' ▸ h.1)
      · exact h.2 h'
    · simp [siteInd, h]
  rw [h3, hΦ.zero] at h2
  rw [pow_one]
  linarith

theorem Decays.append (hq : 1 < q) {L L' : List (Edge n)} {i j : ℕ} (h : Decays q L i) (h' : Decays q L' j) :
    Decays q (L ++ L') (i + j) := by
  intro Φ hΦ M hM a
  have := h _ (hΦ.comp_swapList hq L') (eta q ^ j * M) (fun b => h' Φ hΦ M hM b) a
  simp only [swapList_append]
  rw [pow_add, mul_assoc]
  exact this

/-- **Decay per window.** Start from all one-site sets. The weight of the sets that contain `a` and are not everything
is at most `η^j` after a list that contains `j` disjoint windows. -/
theorem sum_swapList_siteInd_le {L : List (Edge n)} {j : ℕ} (h : Decays q L j) (a : Fin n) :
    ∑ x, swapList q L (siteInd a) {x} ≤ eta q ^ j := by
  have h1 := h _ posFun_sites 1 (fun b => ?_) a
  · rwa [mul_one] at h1
  · have h2 : ∀ x : Fin n, siteInd b {x} ≤ if x = b then 1 else 0 := fun x => by
      unfold siteInd
      by_cases hx : x = b
      · rw [ite_eq_left hx]
        split_ifs <;> norm_num
      · rw [ite_eq_right hx, ite_eq_right]
        rintro ⟨h, -⟩
        exact hx (mem_singleton.1 h).symm
    refine (sum_le_sum fun x _ => h2 x).trans ?_
    simp

end StrongDesign.SharpWindows
