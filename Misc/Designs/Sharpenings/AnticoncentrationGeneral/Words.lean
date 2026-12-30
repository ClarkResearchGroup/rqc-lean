import Designs.Weak.Relative.SecondMoments.Collision.Main
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.Slices
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.Statement

/-!
# Any connected words: the theorem for the label chain

`collisionRelativeWords` proves `CollisionRelativeWords`. The first `t` words make small blocks rare
(`looseRare_words`), the next `K` words are the slices of `exists_slices_weight`, and every further word gives a factor
`2q/(q² + 1)`. The proof is the one of `collisionRelative`, with `exists_slices_weight` in place of `exists_words`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open MainSteps

variable {n : ℕ} {q : ℝ}

/-- The words of a list act on the coefficients one after the other. -/
theorem applySlices_map_setAct (Ws : List (List (Gate n))) :
    ∀ c : Finset (Fin n) → ℝ, applySlices (Ws.map (setAct q)) c = setAct q Ws.flatten c := by
  induction Ws with
  | nil => exact fun _ => rfl
  | cons W Ws ih =>
    intro c
    have h : applySlices ((W :: Ws).map (setAct q)) c = applySlices (Ws.map (setAct q)) (setAct q W c) := rfl
    rw [h, ih, List.flatten_cons, setAct_append]

/-- Every connected word gives a factor `2u`. -/
theorem setAct_flatten_le (hq : 1 < q) (Ws : List (List (Gate n))) :
    (∀ W ∈ Ws, ConnectedWord W) → ∀ (c : Finset (Fin n) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ A, c A ≤ if Transient A then M else 0) →
        ∀ A, setAct q Ws.flatten c A ≤ if Transient A then (2 * moveRate q) ^ Ws.length * M else 0 := by
  have hu : 0 ≤ 2 * moveRate q := mul_nonneg zero_le_two (moveRate_pos hq).le
  induction Ws with
  | nil =>
    intro _ c M _ hc A
    have h : setAct q ([] : List (List (Gate n))).flatten c A = c A := rfl
    rw [h, List.length_nil, pow_zero, one_mul]
    exact hc A
  | cons W Ws ih =>
    intro hW c M hM hc A
    have h1 := setAct_transient_le hq W (hW W List.mem_cons_self) hM hc
    have h2 := ih (fun W' h => hW W' (List.mem_cons_of_mem _ h)) (setAct q W c) (2 * moveRate q * M)
      (mul_nonneg hu hM) h1 A
    have h3 : (2 * moveRate q) ^ Ws.length * (2 * moveRate q * M) = (2 * moveRate q) ^ (W :: Ws).length * M := by
      rw [List.length_cons]
      ring
    rw [h3] at h2
    rw [List.flatten_cons, setAct_append]
    exact h2

/-- The constants: after `t` words the point mass is close to Haar in terms of coefficients `G`, and after `K` more words
these are at most `runCost q`. -/
theorem exists_words_weight (hq : 2 ≤ q) :
    ∃ t K : ℕ, ∀ (n : ℕ) (Us Vs : List (List (Gate n))), 2 ≤ n → (∀ W ∈ Us, ConnectedWord W) →
      (∀ W ∈ Vs, ConnectedWord W) → Us.length = t → Vs.length = K → ∀ a : Config n,
      ∃ G : Finset (Fin n) → ℝ, (∀ A, setAct q Vs.flatten G A ≤ if Transient A then runCost q else 0) ∧
        ∀ (T : List (Gate n)) (b : Config n),
          |act q T (act q Us.flatten (pointDensity q a)) b - act q T (haarDensity q a) b| ≤
            ∑ B, 2 * kappaPow n q * G B * plusValue q T B := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨ζ, δ, hζ, hδ, _, hc⟩ := exists_charges hq1
  obtain ⟨K, c, η, hη, h⟩ := exists_slices_weight hq hζ hδ
  obtain ⟨t, ht⟩ := looseRare_words hq c hη
  refine ⟨t, K, fun n Us Vs hn hUs hVs hUl hVl a => ?_⟩
  subst hVl
  have hsupp : ∀ x, parity a ≠ parity x → act q Us.flatten (pointDensity q a) x = 0 := by
    intro x hx
    rw [act_pointDensity hq1, sched_parity hq1 _ hx, zero_div]
  obtain ⟨G, hG, hdev⟩ := h n (fun j => setAct q (Vs.get j)) (act q Us.flatten (pointDensity q a)) a hn
    (fun j => by
      obtain ⟨F, hF⟩ := sliceBound_word hq1 hζ.le hδ.le hc.le (hVs _ (List.get_mem Vs j))
      exact ⟨ListLaw.point F, hF⟩) (ht n Us hn hUl hUs a) hsupp
  refine ⟨G, fun A => ?_, hdev⟩
  have e : List.ofFn (fun j : Fin Vs.length => setAct q (Vs.get j)) = Vs.map (setAct q) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  have h1 := hG A
  rw [e, applySlices_map_setAct] at h1
  exact h1

/-- **The words act before the circuit.** -/
theorem relDev_flatten_append (hq : 2 ≤ q) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n m : ℕ) (Ws : List (List (Gate n))) (S : List (Gate n)), 2 ≤ n →
      (∀ W ∈ Ws, ConnectedWord W) → Ws.length = L₀ + m → ∀ a b : Config n, parity a = parity b →
        |relDev q (Ws.flatten ++ S) a b| ≤ C * (2 * q / (q ^ 2 + 1)) ^ m * relDev q S plus plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK1 : 1 ≤ runCost q := one_le_runCost hq1
  have hK0 : 0 ≤ runCost q := zero_le_one.trans hK1
  have hu : 2 * moveRate q = 2 * q / (q ^ 2 + 1) := by
    unfold moveRate
    exact (mul_div_assoc 2 q (q ^ 2 + 1)).symm
  have hu0 : 0 ≤ 2 * moveRate q := mul_nonneg zero_le_two (moveRate_pos hq1).le
  obtain ⟨t, K, hwords⟩ := exists_words_weight hq
  refine ⟨t + K, 16 * runCost q, by linarith only [hK1], ?_⟩
  intro n m Ws S hn hW hlen a b hab
  -- the three groups of words
  obtain ⟨Us, hUs⟩ : ∃ Us, Us = Ws.take t := ⟨_, rfl⟩
  obtain ⟨Vs, hVs⟩ : ∃ Vs, Vs = (Ws.drop t).take K := ⟨_, rfl⟩
  obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = (Ws.drop t).drop K := ⟨_, rfl⟩
  have hsplit : Ws = Us ++ (Vs ++ Rs) := by
    rw [hUs, hVs, hRs, List.take_append_drop, List.take_append_drop]
  have hUl : Us.length = t := by
    rw [hUs, List.length_take]
    omega
  have hVl : Vs.length = K := by
    rw [hVs, List.length_take, List.length_drop]
    omega
  have hRl : Rs.length = m := by
    rw [hRs, List.length_drop, List.length_drop]
    omega
  have hmem : ∀ W, W ∈ Us ∨ W ∈ Vs ∨ W ∈ Rs → ConnectedWord W := by
    intro W h
    refine hW W ?_
    rw [hsplit, List.mem_append, List.mem_append]
    exact h
  obtain ⟨G, hG, hdev⟩ := hwords n Us Vs hn (fun W h => hmem W (Or.inl h)) (fun W h => hmem W (Or.inr (Or.inl h)))
    hUl hVl a
  have hκ : 0 ≤ kappaPow n q := kappaPow_nonneg n hq1
  have hlist : Ws.flatten ++ S = Us.flatten ++ ((Vs.flatten ++ Rs.flatten) ++ S) := by
    rw [hsplit, List.flatten_append, List.flatten_append, List.append_assoc]
  have e1 : act q (Ws.flatten ++ S) (pointDensity q a) b - haarDensity q a b =
      act q ((Vs.flatten ++ Rs.flatten) ++ S) (act q Us.flatten (pointDensity q a)) b -
        act q ((Vs.flatten ++ Rs.flatten) ++ S) (haarDensity q a) b := by
    rw [hlist, act_append Us.flatten, act_haarDensity hq1]
  have h1 : |relDev q (Ws.flatten ++ S) a b| ≤
      ∑ B, 2 * kappaPow n q * G B * plusValue q ((Vs.flatten ++ Rs.flatten) ++ S) B := by
    refine (abs_relDev_le hq1 _ hab).trans ?_
    rw [e1]
    exact hdev _ b
  -- the words act on the coefficients
  have h2 : ∀ B, setAct q (Vs.flatten ++ Rs.flatten) G B ≤
      if Transient B then (2 * moveRate q) ^ m * runCost q else 0 := by
    intro B
    rw [setAct_append]
    have h := setAct_flatten_le hq1 Rs (fun W h => hmem W (Or.inr (Or.inr h))) _ _ hK0 hG B
    rw [hRl] at h
    exact h
  have h3 : ∑ B, 2 * kappaPow n q * G B * plusValue q ((Vs.flatten ++ Rs.flatten) ++ S) B =
      2 * kappaPow n q * ∑ B, setAct q (Vs.flatten ++ Rs.flatten) G B * plusValue q S B := by
    rw [← sum_setAct_mul hq1 (Vs.flatten ++ Rs.flatten) S G, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => mul_assoc _ _ _
  have h4 : ∑ B, setAct q (Vs.flatten ++ Rs.flatten) G B * plusValue q S B ≤
      (2 * moveRate q) ^ m * runCost q * ∑ B with Transient B, plusValue q S B := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun B _ => ?_
    have h5 := mul_le_mul_of_nonneg_right (h2 B) (plusValue_nonneg hq1 S B)
    by_cases hB : Transient B
    · rw [ite_eq_left hB] at h5 ⊢
      exact h5
    · rw [ite_eq_right hB] at h5 ⊢
      rw [zero_mul] at h5
      exact h5
  have h5 := transient_sum_le_relDev hq hn S
  have h6 : 0 ≤ 2 * ((2 * moveRate q) ^ m * runCost q) :=
    mul_nonneg zero_le_two (mul_nonneg (pow_nonneg hu0 m) hK0)
  rw [← hu]
  calc |relDev q (Ws.flatten ++ S) a b|
      ≤ 2 * kappaPow n q * ∑ B, setAct q (Vs.flatten ++ Rs.flatten) G B * plusValue q S B := h1.trans (le_of_eq h3)
    _ ≤ 2 * kappaPow n q * ((2 * moveRate q) ^ m * runCost q * ∑ B with Transient B, plusValue q S B) :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg zero_le_two hκ)
    _ = 2 * ((2 * moveRate q) ^ m * runCost q) * (kappaPow n q * ∑ B with Transient B, plusValue q S B) := by ring
    _ ≤ 2 * ((2 * moveRate q) ^ m * runCost q) * (8 * relDev q S plus plus) := mul_le_mul_of_nonneg_left h5 h6
    _ = 16 * runCost q * (2 * moveRate q) ^ m * relDev q S plus plus := by ring

/-- The reversed product of words. -/
theorem reverse_flatten_words (Ws : List (List (Gate n))) :
    Ws.flatten.reverse = (Ws.reverse.map List.reverse).flatten := by
  induction Ws with
  | nil => rfl
  | cons W Ws ih =>
    rw [List.flatten_cons, List.reverse_append, ih, List.reverse_cons, List.map_append, List.flatten_append]
    simp

/-- **Anticoncentration controls the relative error**, any connected words, label chain. -/
theorem collisionRelativeWords : CollisionRelativeWords := by
  intro q hq
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨L₀, C, hC, h⟩ := relDev_flatten_append hq
  refine ⟨L₀, C, hC, fun n m Ws S hn hW hlen a b hab => ⟨?_, ?_⟩⟩
  · have h1 : relDev q (S ++ Ws.flatten) a b =
        relDev q ((Ws.reverse.map List.reverse).flatten ++ S.reverse) b a := by
      rw [relDev_reverse hq1 _ hab, List.reverse_append, reverse_flatten_words]
    have h2 : relDev q S.reverse (plus : Config n) plus = relDev q S plus plus :=
      (relDev_reverse hq1 S (a := plus) (b := plus) rfl).symm
    have hW' : ∀ W ∈ Ws.reverse.map List.reverse, ConnectedWord W := by
      intro W hm
      obtain ⟨W', hW'', rfl⟩ := List.mem_map.1 hm
      exact connectedWord_reverse (hW W' (List.mem_reverse.1 hW''))
    have h3 := h n m (Ws.reverse.map List.reverse) S.reverse hn hW'
      (by rw [List.length_map, List.length_reverse, hlen]) b a hab.symm
    rw [h2, ← h1] at h3
    exact h3
  · exact h n m Ws S hn hW hlen a b hab

end BlockEquilibration.Collision

end
