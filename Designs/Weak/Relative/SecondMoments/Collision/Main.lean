import Designs.Weak.Relative.SecondMoments.Collision.BlockProducts
import Designs.Weak.Relative.SecondMoments.Collision.MainSteps
import Designs.Weak.Relative.SecondMoments.Collision.SiteOrder
import Designs.Weak.Relative.SecondMoments.Collision.Slices.CutCost
import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Loose
import Designs.Weak.Relative.SecondMoments.Collision.Statement
import Designs.Weak.Relative.SecondMoments.Collision.UnitAverage
import Designs.Weak.Relative.SecondMoments.Collision.Walks

/-!
# Collision probability and relative error: proof for the label chain

`collisionRelative` proves `CollisionRelative`: small blocks are rare after a constant number `t` of connected words
(`looseRare_words`), a constant number `K` of further words removes the cost of the cuts (`exists_slices_weight`), and
every additional word gives a factor `2q/(q² + 1)`. The words may all be different.

* `abs_relDev_le`: the relative deviation of the kernel is at most the deviation of the density of the point mass.
* `relDev_reverse`: exchanging the labels reverses the schedule.
* `sum_setAct_mul`: the words act on the coefficients, the remaining circuit on the basis functions.
* `exists_words_weight`: the first `t + K` words.
* `setAct_flatten_le`: the factor of the remaining words.
* `relDev_flatten_append`: the bound for the words before the circuit. The other order follows by reversal.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision.MainSteps

variable {n : ℕ} {q : ℝ}

/-! ## The relative deviation -/

private theorem ratio_eq {s p M : ℝ} (hp : p ≠ 0) (hM : M ≠ 0) : s / (p / M) - 1 = (s / p - p / M / p) * M := by
  have h1 : s / (p / M) = s / p * M := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  have h2 : p / M / p * M = 1 := by
    rw [div_div, mul_comm M p, ← div_div, div_self hp, one_div, inv_mul_cancel₀ hM]
  rw [sub_mul, h1, h2]

theorem sectorMass_pos (hq : 1 < q) (b : Config n) : 0 < sectorMass n q (parity b) := by
  unfold sectorMass
  exact Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩⟩

theorem sectorMass_le_one (hq : 1 < q) (s : ℝ) : sectorMass n q s ≤ 1 := by
  have hq0 : q ≠ 0 := by linarith only [hq]
  have h1 : ∑ y : Config n, piWeight q y = 1 := SLab.sum_piWeight q hq0
  unfold sectorMass
  refine le_trans ?_ (le_of_eq h1)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => (piWeight_pos hq y).le

/-- The Haar density at a label of equal parity. -/
theorem haarDensity_of_parity {a b : Config n} (hab : parity a = parity b) :
    haarDensity q a b = sectorWeight q b / piWeight q b := by
  have h : sectorKernel q a b = sectorWeight q b := ite_eq_left hab
  unfold haarDensity
  rw [h]

/-- The relative deviation is at most the deviation of the density of the point mass at `a` from the Haar density. -/
theorem abs_relDev_le (hq : 1 < q) (S : List (Gate n)) {a b : Config n} (hab : parity a = parity b) :
    |relDev q S a b| ≤ |act q S (pointDensity q a) b - haarDensity q a b| := by
  have hp : piWeight q b ≠ 0 := (piWeight_pos hq b).ne'
  have hM : 0 < sectorMass n q (parity b) := sectorMass_pos hq b
  have h1 : relDev q S a b =
      (act q S (pointDensity q a) b - haarDensity q a b) * sectorMass n q (parity b) := by
    rw [act_pointDensity hq, haarDensity_of_parity hab]
    unfold relDev
    rw [sectorWeight_eq]
    exact ratio_eq hp hM.ne'
  rw [h1, abs_mul, abs_of_pos hM]
  exact mul_le_of_le_one_right (abs_nonneg _) (sectorMass_le_one hq _)

/-- Exchanging the labels reverses the schedule. -/
theorem relDev_reverse (hq : 1 < q) (S : List (Gate n)) {a b : Config n} (hab : parity a = parity b) :
    relDev q S a b = relDev q S.reverse b a := by
  have hbal : piWeight q a * schedKernel q S a b = piWeight q b * schedKernel q S.reverse b a :=
    StrongDesign.sched_balance S a b
  have hsa : sectorWeight q a = piWeight q a / sectorMass n q (parity b) := by rw [sectorWeight_eq, hab]
  have hsb : sectorWeight q b = piWeight q b / sectorMass n q (parity b) := sectorWeight_eq q b
  have ha0 : sectorWeight q a ≠ 0 := (sectorWeight_pos hq a).ne'
  have hb0 : sectorWeight q b ≠ 0 := (sectorWeight_pos hq b).ne'
  have h : schedKernel q S a b / sectorWeight q b = schedKernel q S.reverse b a / sectorWeight q a := by
    rw [div_eq_div_iff hb0 ha0, hsa, hsb]
    linear_combination (sectorMass n q (parity b))⁻¹ * hbal
  unfold relDev
  rw [h]

/-! ## A word acting on coefficients -/

theorem setStep_smul (e : Gate n) (c : ℝ) (f : Finset (Fin n) → ℝ) : setStep q e (c • f) = c • setStep q e f := by
  funext A
  change setStep q e (c • f) A = c * setStep q e f A
  have h1 : ∀ B, (c • f) B = c * f B := fun B => rfl
  unfold setStep
  by_cases h : e.fst ∈ A ↔ e.snd ∈ A
  · rw [ite_eq_left h, ite_eq_left h, h1 A]
  · rw [ite_eq_right h, ite_eq_right h, h1, h1]
    ring

/-- The first part of a schedule moves the coefficients, the second part acts on the basis functions. -/
theorem sum_setAct_mul (hq : 1 < q) (V S : List (Gate n)) (c : Finset (Fin n) → ℝ) :
    ∑ B, c B * plusValue q (V ++ S) B = ∑ B, setAct q V c B * plusValue q S B := by
  have h1 : act q (V ++ S) (fun x => ∑ B, c B * setBasis q B x) plus = ∑ B, c B * plusValue q (V ++ S) B :=
    act_sum_apply (V ++ S) univ c (setBasis q) plus
  have h2 : act q S (fun x => ∑ B, setAct q V c B * setBasis q B x) plus =
      ∑ B, setAct q V c B * plusValue q S B := act_sum_apply S univ (setAct q V c) (setBasis q) plus
  rw [← h1, ← h2, act_append, act_sum_setBasis hq]

/-! ## Transient sets at `plus` -/

/-- The values at `plus` of the basis functions of transient sets, with the numerical constant. -/
theorem transient_sum_le_relDev (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Gate n)) :
    kappaPow n q * ∑ B with Transient B, plusValue q S B ≤ 8 * relDev q S (plus : Config n) plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have h0 : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
  have h1 : q⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos hq
  have h2 : q⁻¹ ^ (n - 1) ≤ q⁻¹ := pow_le_of_le_one h0 (by linarith only [h1]) (by omega)
  have h3 : 1 / 2 ≤ 1 - q⁻¹ := by linarith only [h1]
  have h4 : 1 / 2 ≤ 1 - q⁻¹ ^ (n - 1) := by linarith only [h1, h2]
  have hD : 1 / 4 ≤ (1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) := by
    calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
      _ ≤ (1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) :=
        mul_le_mul h3 h4 (by norm_num) (by linarith only [h3])
  have hD0 : 0 < (1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) := lt_of_lt_of_le (by norm_num) hD
  have h5 : kappaPow n q * ∑ B with Transient B, plusValue q S B ≤
      2 * relDev q S (plus : Config n) plus / ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1))) := transient_sum_le hq hn S
  have h6 : 0 ≤ kappaPow n q * ∑ B with Transient B, plusValue q S B :=
    mul_nonneg (kappaPow_nonneg n hq1) (Finset.sum_nonneg fun B _ => plusValue_nonneg hq1 S B)
  rw [le_div_iff₀ hD0] at h5
  have h7 : kappaPow n q * (∑ B with Transient B, plusValue q S B) * (1 / 4) ≤
      kappaPow n q * (∑ B with Transient B, plusValue q S B) * ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1))) :=
    mul_le_mul_of_nonneg_left hD h6
  linarith only [h5, h7]

end BlockEquilibration.Collision.MainSteps

namespace BlockEquilibration.Collision

open MainSteps

variable {n : ℕ} {q : ℝ}

/-! ## Connected words -/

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
theorem collisionRelative : CollisionRelative := by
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
