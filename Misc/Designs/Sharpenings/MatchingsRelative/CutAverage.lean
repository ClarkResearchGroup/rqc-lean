import Designs.Strong.Additive.SecondMoments.Matchings.MatchingLayer
import Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
import Misc.Designs.BlockEquilibration.RandomEdge.Labels

/-!
# Random perfect matchings, relative error: the average over cuts between parts

One layer of disjoint gates in the process on signed partitions (`tilt`, `SignChain/JointBlocks.lean`). A set `D` of
labels gives the set `labelSet Y D` of the sites with a label in `D`. `cutAvg r x S Y` is the average over all `D` of
`x ^ c`, `c` the number of gates of `S` across that set, restricted to sets for which neither side is too small.

## Main results

* `tilt_cutAvg_le`: the layer `S` turns `8 ^ parts * cutAvg` without gates into at most `8 ^ parts * cutAvg` with the
  gates of `S` and `x = 1 - γ`, `γ = ((q-1)/(q+1))²`, all multiplied by the weight `h`.
* `four_pow_parts_le`: if every part has fewer than `n - r` sites then `4 ^ parts ≤ 8 ^ parts * cutAvg`.

## Proof of the first result

Induction on the gates. Fix a gate between the parts `a ≠ b`. Let `N` be the contribution of the sets `D` that contain
both or none of `a, b` (`innerWt`) and `x C` that of the others (`crossWt`). The average after a merge is at most `2 N`,
after a move at most `N + C`. A merge loses a factor `8` and has probability at least `γ`.
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n : ℕ} {q : ℝ}

/-- The sites whose label lies in `D`. -/
def labelSet (Y : SLab n) (D : Finset (Fin n)) : Finset (Fin n) := univ.filter fun i => Y.l i ∈ D

/-- `x ^ c`, `c` the number of gates of `S` across `A`, if `r < |A| + c` and `r < n - |A| + c`; otherwise `0`. -/
def cutWt (r : ℕ) (x : ℝ) (S : List (Edge n)) (A : Finset (Fin n)) : ℝ :=
  if r < A.card + cnt A S ∧ r + A.card < n + cnt A S then x ^ cnt A S else 0

/-- The average of `cutWt` over the unions of parts of `Y`. -/
def cutAvg (r : ℕ) (x : ℝ) (S : List (Edge n)) (Y : SLab n) : ℝ :=
  (2 ^ n)⁻¹ * ∑ D : Finset (Fin n), cutWt r x S (labelSet Y D)

theorem mem_labelSet {Y : SLab n} {D : Finset (Fin n)} {s : Fin n} : s ∈ labelSet Y D ↔ Y.l s ∈ D := by
  simp [labelSet]

/-! ## One gate -/

/-- The summand of the sets `D` that contain both or none of the labels `a`, `b`. -/
private def innerWt (r : ℕ) (x : ℝ) (S : List (Edge n)) (X : SLab n) (a b : Fin n) (D : Finset (Fin n)) : ℝ :=
  if a ∈ D ↔ b ∈ D then cutWt r x S (labelSet X D) else 0

/-- The summand, without the factor `x` of the gate, of the sets `D` that contain exactly one of `a`, `b`. -/
private def crossWt (r : ℕ) (x : ℝ) (S : List (Edge n)) (X : SLab n) (a b : Fin n) (D : Finset (Fin n)) : ℝ :=
  if a ∈ D ↔ b ∈ D then 0 else
    if r < (labelSet X D).card + (cnt (labelSet X D) S + 1) ∧ r + (labelSet X D).card < n + (cnt (labelSet X D) S + 1)
    then x ^ cnt (labelSet X D) S else 0

private theorem cutWt_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) (S : List (Edge n)) (A : Finset (Fin n)) :
    0 ≤ cutWt r x S A := by
  unfold cutWt
  split_ifs
  exacts [pow_nonneg hx _, le_rfl]

private theorem innerWt_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) (S : List (Edge n)) (X : SLab n) (a b : Fin n)
    (D : Finset (Fin n)) : 0 ≤ innerWt r x S X a b D := by
  unfold innerWt
  split_ifs
  exacts [cutWt_nonneg hx _ _ _, le_rfl]

private theorem crossWt_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) (S : List (Edge n)) (X : SLab n) (a b : Fin n)
    (D : Finset (Fin n)) : 0 ≤ crossWt r x S X a b D := by
  unfold crossWt
  split_ifs
  exacts [le_rfl, pow_nonneg hx _, le_rfl]

private theorem cutWt_cons (r : ℕ) (x : ℝ) (e : Edge n) (S : List (Edge n)) (X : SLab n) (D : Finset (Fin n)) :
    cutWt r x (e :: S) (labelSet X D) =
      innerWt r x S X (X.l e.1.1) (X.l e.1.2) D + x * crossWt r x S X (X.l e.1.1) (X.l e.1.2) D := by
  have hc : IsConflict (labelSet X D) e ↔ ¬ (X.l e.1.1 ∈ D ↔ X.l e.1.2 ∈ D) := by
    simp only [IsConflict, mem_labelSet]
    tauto
  by_cases hD : X.l e.1.1 ∈ D ↔ X.l e.1.2 ∈ D
  · have e1 : innerWt r x S X (X.l e.1.1) (X.l e.1.2) D = cutWt r x S (labelSet X D) := ite_eq_left hD
    have e2 : crossWt r x S X (X.l e.1.1) (X.l e.1.2) D = 0 := ite_eq_left hD
    rw [e1, e2, mul_zero, add_zero]
    unfold cutWt
    rw [cnt_cons_neg S fun h => hc.1 h hD]
  · have e1 : innerWt r x S X (X.l e.1.1) (X.l e.1.2) D = 0 := ite_eq_right hD
    rw [e1, zero_add]
    unfold cutWt crossWt
    rw [ite_eq_right hD, cnt_cons_pos S (hc.2 hD), mul_ite, mul_zero, pow_succ']

/-- A move changes `labelSet` by at most one site, which no later gate of the layer touches. -/
private theorem cutWt_le_of_agree {r : ℕ} {x : ℝ} (hx : 0 ≤ x) {S : List (Edge n)} {A A' : Finset (Fin n)}
    {i : Fin n} (h : ∀ s, s ≠ i → (s ∈ A' ↔ s ∈ A)) (hS : ∀ g ∈ S, g.1.1 ≠ i ∧ g.1.2 ≠ i) :
    cutWt r x S A' ≤ if r < A.card + (cnt A S + 1) ∧ r + A.card < n + (cnt A S + 1) then x ^ cnt A S else 0 := by
  have hsub : ∀ B B' : Finset (Fin n), (∀ s, s ≠ i → (s ∈ B' ↔ s ∈ B)) → B'.card ≤ B.card + 1 := by
    intro B B' hB
    have h1 : B' ⊆ insert i B := fun s hs => by
      by_cases hsi : s = i
      · exact mem_insert.2 (Or.inl hsi)
      · exact mem_insert.2 (Or.inr ((hB s hsi).1 hs))
    exact (card_le_card h1).trans (card_insert_le i B)
  have h1 := hsub A A' h
  have h2 := hsub A' A fun s hs => (h s hs).symm
  have hc : cnt A' S = cnt A S := by
    unfold cnt
    refine List.countP_congr fun g hg => ?_
    simp only [h _ (hS g hg).1, h _ (hS g hg).2]
  unfold cutWt
  rw [hc]
  by_cases h3 : r < A'.card + cnt A S ∧ r + A'.card < n + cnt A S
  · have h4 : r < A.card + (cnt A S + 1) ∧ r + A.card < n + (cnt A S + 1) := ⟨by omega, by omega⟩
    rw [ite_eq_left h3, ite_eq_left h4]
  · rw [ite_eq_right h3]
    split_ifs
    exacts [pow_nonneg hx _, le_rfl]

private theorem cutWt_move_le {r : ℕ} {x : ℝ} (hx : 0 ≤ x) {S : List (Edge n)} (X : SLab n) {i j a b : Fin n}
    (hS : ∀ g ∈ S, g.1.1 ≠ i ∧ g.1.2 ≠ i) (D : Finset (Fin n))
    (h : (X.l i ∈ D ↔ X.l j ∈ D) ↔ (a ∈ D ↔ b ∈ D)) :
    cutWt r x S (labelSet (X.move i (X.l j)) D) ≤ innerWt r x S X a b D + crossWt r x S X a b D := by
  by_cases hD : a ∈ D ↔ b ∈ D
  · have e : labelSet (X.move i (X.l j)) D = labelSet X D := by
      ext s
      simp only [mem_labelSet, SLab.move]
      by_cases hs : s = i
      · rw [hs, Function.update_self]
        exact (h.2 hD).symm
      · rw [Function.update_of_ne hs]
    have e1 : innerWt r x S X a b D = cutWt r x S (labelSet X D) := ite_eq_left hD
    have e2 : crossWt r x S X a b D = 0 := ite_eq_left hD
    rw [e]
    linarith only [e1, e2]
  · have e1 : innerWt r x S X a b D = 0 := ite_eq_right hD
    have h1 := cutWt_le_of_agree (r := r) hx (A := labelSet X D) (A' := labelSet (X.move i (X.l j)) D)
      (fun s hs => by simp only [mem_labelSet, SLab.move, Function.update_of_ne hs]) hS
    rw [e1, zero_add]
    unfold crossWt
    rw [ite_eq_right hD]
    exact h1

/-- After the merge the set `D` gives a set of sites that `D` or `D ∆ {a}` gave before. -/
private theorem cutWt_merge_le {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (S : List (Edge n)) (X : SLab n) {a b : Fin n}
    (hab : a ≠ b) (D : Finset (Fin n)) :
    cutWt r x S (labelSet (X.merge a b) D) ≤ innerWt r x S X a b D + innerWt r x S X a b (symmDiff D {a}) := by
  have h2 : ∀ k, k ≠ a → (k ∈ symmDiff D {a} ↔ k ∈ D) := fun k hk => by simp [mem_symmDiff, hk]
  have key : ∀ D' : Finset (Fin n), (a ∈ D' ↔ b ∈ D) → (∀ k, k ≠ a → (k ∈ D' ↔ k ∈ D)) →
      cutWt r x S (labelSet (X.merge a b) D) = innerWt r x S X a b D' := fun D' h h' => by
    have e : labelSet (X.merge a b) D = labelSet X D' := by
      ext s
      simp only [mem_labelSet, SLab.merge]
      by_cases hs : X.l s = a
      · rw [ite_eq_left hs, hs]
        exact h.symm
      · rw [ite_eq_right hs]
        exact (h' _ hs).symm
    have e1 : innerWt r x S X a b D' = cutWt r x S (labelSet X D') := ite_eq_left (h.trans (h' b hab.symm).symm)
    rw [e, e1]
  by_cases h : a ∈ D ↔ b ∈ D
  · rw [key D h fun _ _ => Iff.rfl]
    exact le_add_of_nonneg_right (innerWt_nonneg hx _ _ _ _ _ _)
  · have h1 : a ∈ symmDiff D {a} ↔ b ∈ D := by
      have : a ∈ symmDiff D {a} ↔ a ∉ D := by simp [mem_symmDiff]
      tauto
    rw [key _ h1 h2]
    exact le_add_of_nonneg_left (innerWt_nonneg hx _ _ _ _ _ _)

/-- The averages after one gate between two parts, in terms of the contributions `N` and `x C` before it. -/
private theorem exists_cutAvg_split (r : ℕ) {x : ℝ} (hx : 0 ≤ x) {e : Edge n} {S : List (Edge n)}
    (hd : ∀ g ∈ S, GDisj e g) (X : SLab n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    ∃ N C : ℝ, 0 ≤ N ∧ 0 ≤ C ∧ cutAvg r x (e :: S) X = N + x * C ∧
      cutAvg r x S (X.merge (X.l e.1.1) (X.l e.1.2)) ≤ 2 * N ∧
      cutAvg r x S (X.move e.1.1 (X.l e.1.2)) ≤ N + C ∧ cutAvg r x S (X.move e.1.2 (X.l e.1.1)) ≤ N + C := by
  have h0 : (0 : ℝ) ≤ (2 ^ n)⁻¹ := by positivity
  have hmove : ∀ Y : SLab n, (∀ D, cutWt r x S (labelSet Y D) ≤
      innerWt r x S X (X.l e.1.1) (X.l e.1.2) D + crossWt r x S X (X.l e.1.1) (X.l e.1.2) D) →
      cutAvg r x S Y ≤ (2 ^ n)⁻¹ * ∑ D, innerWt r x S X (X.l e.1.1) (X.l e.1.2) D +
        (2 ^ n)⁻¹ * ∑ D, crossWt r x S X (X.l e.1.1) (X.l e.1.2) D := fun Y hY => by
    rw [← mul_add, ← sum_add_distrib]
    unfold cutAvg
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun D _ => hY D) h0
  refine ⟨(2 ^ n)⁻¹ * ∑ D, innerWt r x S X (X.l e.1.1) (X.l e.1.2) D,
    (2 ^ n)⁻¹ * ∑ D, crossWt r x S X (X.l e.1.1) (X.l e.1.2) D,
    mul_nonneg h0 (sum_nonneg fun D _ => innerWt_nonneg hx _ _ _ _ _ _),
    mul_nonneg h0 (sum_nonneg fun D _ => crossWt_nonneg hx _ _ _ _ _ _), ?_, ?_,
    hmove _ fun D => cutWt_move_le hx X (fun g hg => ⟨(hd g hg).1.symm, (hd g hg).2.1.symm⟩) D Iff.rfl,
    hmove _ fun D => cutWt_move_le hx X (fun g hg => ⟨(hd g hg).2.2.1.symm, (hd g hg).2.2.2.symm⟩) D Iff.comm⟩
  · unfold cutAvg
    simp only [cutWt_cons, sum_add_distrib, ← mul_sum]
    ring
  · have hinv : Function.Involutive fun D : Finset (Fin n) => symmDiff D {X.l e.1.1} := fun D => by
      ext s
      simp only [mem_symmDiff, mem_singleton]
      tauto
    have h1 : ∑ D, innerWt r x S X (X.l e.1.1) (X.l e.1.2) (symmDiff D {X.l e.1.1}) =
        ∑ D, innerWt r x S X (X.l e.1.1) (X.l e.1.2) D :=
      Equiv.sum_comp (Function.Involutive.toPerm _ hinv) (innerWt r x S X (X.l e.1.1) (X.l e.1.2))
    have h2 : ∑ D, cutWt r x S (labelSet (X.merge (X.l e.1.1) (X.l e.1.2)) D) ≤
        ∑ D, (innerWt r x S X (X.l e.1.1) (X.l e.1.2) D +
          innerWt r x S X (X.l e.1.1) (X.l e.1.2) (symmDiff D {X.l e.1.1})) :=
      sum_le_sum fun D _ => cutWt_merge_le hx S X hab D
    rw [sum_add_distrib, h1] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    unfold cutAvg
    linarith only [h3]

/-- The inequality for one gate: `h₁`, `h₂`, `h₃` are the weights after the merge and the two moves. -/
private theorem step_le {P Q N C γ w v h h₁ h₂ h₃ : ℝ} (hP : 0 ≤ P) (hQ : Q = P * 8) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hm : 0 ≤ w * h₁) (s1 : w * h₁ + v * h₂ + v * h₃ = h) (s2 : γ * h ≤ w * h₁) :
    w * (P * (2 * N) * h₁) + v * (Q * (N + C) * h₂) + v * (Q * (N + C) * h₃) ≤ Q * (N + (1 - γ) * C) * h := by
  have g1 : 0 ≤ P * (6 * (N * (w * h₁)) + 8 * (C * (w * h₁ - γ * h))) :=
    mul_nonneg hP (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hN hm))
      (mul_nonneg (by norm_num) (mul_nonneg hC (sub_nonneg.2 s2))))
  have g2 : Q * (N + (1 - γ) * C) * h -
      (w * (P * (2 * N) * h₁) + v * (Q * (N + C) * h₂) + v * (Q * (N + C) * h₃)) =
      P * (6 * (N * (w * h₁)) + 8 * (C * (w * h₁ - γ * h))) := by
    rw [hQ]
    linear_combination (-(P * 8 * (N + C))) * s1
  linarith only [g1, g2]

/-- **One layer.** For pairwise disjoint gates `S`, the mean of `8 ^ parts * cutAvg` after the layer is at most
`8 ^ parts` times the average of `(1 - γ) ^ (number of gates across the cut)`. -/
theorem tilt_cutAvg_le (hq : 1 < q) (r : ℕ) {S : List (Edge n)} (hS : S.Pairwise GDisj) (X : SLab n) :
    tilt q (fun Y => 8 ^ Y.parts * cutAvg r (1 - pPrime q) [] Y * Y.h q) S X ≤
      8 ^ X.parts * cutAvg r (1 - pPrime q) S X * X.h q := by
  have hx : 0 ≤ 1 - pPrime q := sub_nonneg.2 (pPrime_le_one hq)
  have hη0 : 0 ≤ eta q / 2 := (half_pos (zero_lt_eta hq)).le
  have hη1 : 0 ≤ (1 - eta q) / 2 := (half_pos (sub_pos.2 (eta_lt_one' hq))).le
  revert hS X
  induction S with
  | nil => exact fun _ X => le_rfl
  | cons e S ih =>
    intro hS X
    obtain ⟨hd, hS⟩ := List.pairwise_cons.1 hS
    simp only [tilt]
    split_ifs with hab
    · have h1 : cutAvg r (1 - pPrime q) (e :: S) X = cutAvg r (1 - pPrime q) S X := by
        unfold cutAvg
        simp only [cutWt_cons, hab, innerWt, crossWt, iff_self, ↓reduceIte, mul_zero, add_zero]
      rw [h1]
      exact ih hS X
    · obtain ⟨N, C, hN, hC, h1, c1, c2, c3⟩ := exists_cutAvg_split r hx hd X hab
      have p1 : (X.merge (X.l e.1.1) (X.l e.1.2)).parts + 1 = X.parts := SLab.parts_merge X (toGate e) hab
      have s1 := SLab.h_split hq X (toGate e) hab
      have s2 := SLab.h_merge_ge hq X (toGate e) hab
      simp only [toGate] at s1 s2
      have hmove : ∀ Y : SLab n, Y.parts ≤ X.parts → cutAvg r (1 - pPrime q) S Y ≤ N + C →
          8 ^ Y.parts * cutAvg r (1 - pPrime q) S Y * Y.h q ≤ 8 ^ X.parts * (N + C) * Y.h q := fun Y hY hY' => by
        refine mul_le_mul_of_nonneg_right ?_ (Y.h_nonneg hq)
        exact (mul_le_mul_of_nonneg_left hY' (by positivity)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hY) (add_nonneg hN hC))
      have t1 := (ih hS (X.merge (X.l e.1.1) (X.l e.1.2))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c1 (by positivity)) (SLab.h_nonneg hq _))
      have t2 := (ih hS (X.move e.1.1 (X.l e.1.2))).trans (hmove _ (SLab.parts_move X e.1.1 e.1.2) c2)
      have t3 := (ih hS (X.move e.1.2 (X.l e.1.1))).trans (hmove _ (SLab.parts_move X e.1.2 e.1.1) c3)
      have hm : 0 ≤ (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q := mul_nonneg hη1 (SLab.h_nonneg hq _)
      have hP1 : (8 : ℝ) ^ X.parts = 8 ^ (X.merge (X.l e.1.1) (X.l e.1.2)).parts * 8 := by rw [← p1, pow_succ]
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 hη1) (mul_le_mul_of_nonneg_left t2 hη0))
        (mul_le_mul_of_nonneg_left t3 hη0)).trans ?_
      rw [h1]
      exact step_le (by positivity) hP1 hN hC hm s1 s2

/-! ## Partitions without a giant part -/

private theorem cutWt_nil (r : ℕ) (x : ℝ) (A : Finset (Fin n)) :
    cutWt r x [] A = if r < A.card ∧ r + A.card < n then 1 else 0 := by
  simp [cutWt, cnt]

/-- If every part has fewer than `n - r` sites then a union of parts has more than `r` and fewer than `n - r`. -/
private theorem exists_labelSet {r : ℕ} (hr : 3 * r < n) (Y : SLab n) (hY : ∀ k, (Y.fib k).card < n - r) :
    ∃ D, r < (labelSet Y D).card ∧ r + (labelSet Y D).card < n := by
  by_contra! h
  have hfib : ∀ k, (Y.fib k).card ≤ r := fun k => by
    have e : labelSet Y {k} = Y.fib k := by
      ext s
      rw [mem_labelSet, SLab.mem_fib, mem_singleton]
    have h1 := h {k}
    have h2 := hY k
    rw [e] at h1
    by_contra h3
    have := h1 (by omega)
    omega
  have hall : ∀ D : Finset (Fin n), (labelSet Y D).card ≤ r := fun D => by
    induction D using Finset.induction_on with
    | empty => simp [labelSet]
    | insert k D _ ih =>
      have h0 : labelSet Y (insert k D) ⊆ Y.fib k ∪ labelSet Y D := fun s hs => by
        rw [mem_labelSet, mem_insert] at hs
        exact mem_union.2 (hs.imp SLab.mem_fib.2 mem_labelSet.2)
      have h1 := (card_le_card h0).trans (card_union_le _ _)
      have h2 := hfib k
      by_contra h3
      have := h (insert k D) (by omega)
      omega
  have h1 := hall univ
  have h2 : labelSet Y univ = univ := by simp [labelSet]
  rw [h2, card_univ, Fintype.card_fin] at h1
  omega

/-- At least `2 ^ (n - parts)` sets of labels give the same set of sites. -/
private theorem two_pow_le_card (Y : SLab n) (D₀ : Finset (Fin n)) :
    2 ^ (n - Y.parts) ≤ (univ.filter fun D => labelSet Y D = labelSet Y D₀).card := by
  have h1 : 2 ^ (n - Y.parts) = (((univ.image Y.l)ᶜ).powerset).card := by
    unfold SLab.parts
    rw [card_powerset, card_compl, Fintype.card_fin]
  rw [h1]
  refine card_le_card_of_injOn (fun E => symmDiff D₀ E) (fun E hE => ?_) fun E _ E' _ h => ?_
  · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    ext s
    have h2 : Y.l s ∉ E := fun h => mem_compl.1 (mem_powerset.1 (mem_coe.1 hE) h) (mem_image_of_mem _ (mem_univ s))
    simp only [mem_labelSet, mem_symmDiff]
    tauto
  · ext s
    have h2 := Finset.ext_iff.1 h s
    simp only [mem_symmDiff] at h2
    tauto

/-- **No giant part.** If every part has fewer than `n - r` sites, `3 r < n`, then `cutAvg` is at least
`2 ^ (-parts)`. -/
theorem four_pow_parts_le {r : ℕ} (hr : 3 * r < n) (x : ℝ) (Y : SLab n) (hY : ∀ k, (Y.fib k).card < n - r) :
    4 ^ Y.parts ≤ 8 ^ Y.parts * cutAvg r x [] Y := by
  obtain ⟨D₀, hD₀⟩ := exists_labelSet hr Y hY
  have h1 : (2 : ℝ) ^ (n - Y.parts) ≤ ∑ D, cutWt r x [] (labelSet Y D) := by
    calc (2 : ℝ) ^ (n - Y.parts) ≤ ((univ.filter fun D => labelSet Y D = labelSet Y D₀).card : ℝ) := by
          exact_mod_cast two_pow_le_card Y D₀
      _ = ∑ D ∈ univ.filter (fun D => labelSet Y D = labelSet Y D₀), (1 : ℝ) := by simp
      _ = ∑ D ∈ univ.filter (fun D => labelSet Y D = labelSet Y D₀), cutWt r x [] (labelSet Y D) :=
          sum_congr rfl fun D hD => by rw [(mem_filter.1 hD).2, cutWt_nil, ite_eq_left hD₀]
      _ ≤ ∑ D, cutWt r x [] (labelSet Y D) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ => ?_
          rw [cutWt_nil]
          split_ifs
          exacts [zero_le_one, le_rfl]
  have hp : Y.parts ≤ n := by
    have h2 : (univ.image Y.l).card ≤ (univ : Finset (Fin n)).card := card_image_le
    rw [card_univ, Fintype.card_fin] at h2
    exact h2
  have e1 : (2 : ℝ) ^ n = 2 ^ Y.parts * 2 ^ (n - Y.parts) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : (8 : ℝ) ^ Y.parts = 4 ^ Y.parts * 2 ^ Y.parts := by
    rw [← mul_pow]
    norm_num
  have key : ∀ a u v : ℝ, u ≠ 0 → v ≠ 0 → a = a * u * ((u * v)⁻¹ * v) := fun a u v hu hv => by
    calc a = a * (u * v * (u * v)⁻¹) := by rw [mul_inv_cancel₀ (mul_ne_zero hu hv), mul_one]
      _ = a * u * ((u * v)⁻¹ * v) := by ring
  calc (4 : ℝ) ^ Y.parts = 8 ^ Y.parts * ((2 ^ n)⁻¹ * 2 ^ (n - Y.parts)) := by
        rw [e1, e2]
        exact key _ _ _ (by positivity) (by positivity)
    _ ≤ 8 ^ Y.parts * cutAvg r x [] Y := by
        unfold cutAvg
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)

end StrongDesign

end
