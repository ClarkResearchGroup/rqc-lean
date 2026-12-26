import Designs.Model.Windows
import Designs.Strong.Additive.HigherMoments.Matchings.SetAverages

/-!
# Connected windows in independent random matchings

Six independent matching layers are disconnected with probability at most `1/n`, by a union bound over the cuts. Hence many
layers contain many disjoint connected windows, except with a probability that is exponentially small in the number of
layers, with a rate that grows like `log n`.

## Main results

* `permAvg_noCross_sq_le`: a uniform matching has no gate across the cut `A` with probability at most `C(n, |A|)^(-1/2)`;
* `matchAvg_noWindow_le`: the probability for six layers;
* **`matchAvg_fail_le`**: `6 (2 R + m)` layers contain fewer than `R` windows with probability at most `(2/n)^m`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## One layer and one cut -/

/-- A set of positions that is a union of pairs `(2i, 2i + 1)`, up to the last position for odd `n`. -/
def PairSet (B : Finset (Fin n)) : Prop := ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → (i ∈ B ↔ j ∈ B)

/-- Half of the elements of a union of pairs, rounded down, are odd. -/
theorem card_odd_of_pairSet {B : Finset (Fin n)} (hB : PairSet B) :
    (B.filter fun x => x.val % 2 = 1).card = B.card / 2 := by
  classical
  have h := card_filter_add_card_filter_not (s := B) fun x : Fin n => x.val % 2 = 1
  have h1 : (B.filter fun x => x.val % 2 = 1).card ≤ (B.filter fun x => ¬ x.val % 2 = 1).card := by
    refine card_le_card_of_injOn (fun x => ⟨x.val - 1, by omega⟩) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨(hB ⟨x.val - 1, by omega⟩ x (by simp only; omega) (by simp only; omega)).2 h1, by simp only; omega⟩
    · have h1 := (mem_filter.1 hx).2
      have h2 := (mem_filter.1 hy).2
      have h3 := congrArg Fin.val hxy
      simp only at h3
      exact Fin.ext (by omega)
  have h2 : (B.filter fun x => ¬ x.val % 2 = 1).card ≤ (insert n ((B.filter fun x => x.val % 2 = 1).image Fin.val)).card := by
    refine card_le_card_of_injOn (fun x => x.val + 1) (fun x hx => ?_) fun x _ y _ hxy => Fin.ext (Nat.succ_injective hxy)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    by_cases hn : x.val + 1 < n
    · exact mem_insert_of_mem (mem_image.2 ⟨⟨x.val + 1, hn⟩,
        mem_filter.2 ⟨(hB x ⟨x.val + 1, hn⟩ (by omega) rfl).1 h1, by simp only; omega⟩, rfl⟩)
    · exact mem_insert.2 (.inl (by simp only; omega))
  have h3 := (card_insert_le n ((B.filter fun x => x.val % 2 = 1).image Fin.val)).trans
    (Nat.add_le_add_right card_image_le 1)
  omega

open Classical in
/-- The number of unions of pairs of size `s`. -/
def numPairSets (n s : ℕ) : ℕ := ((univ.powersetCard s).filter fun B : Finset (Fin n) => PairSet B).card

/-- At most `√C(n, s)` sets of size `s` are unions of pairs: `(B, B')` is determined by the even elements of `B` and the odd
elements of `B'`, which together are again `s` elements. -/
theorem numPairSets_sq_le (n s : ℕ) : numPairSets n s ^ 2 ≤ n.choose s := by
  classical
  have hc : n.choose s = ((univ : Finset (Fin n)).powersetCard s).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [numPairSets, sq, ← card_product, hc]
  set P := (univ.powersetCard s).filter fun B : Finset (Fin n) => PairSet B with hP
  have hmem : ∀ {B}, B ∈ P → B.card = s ∧ PairSet B := fun hB =>
    ⟨(mem_powersetCard.1 (mem_filter.1 hB).1).2, (mem_filter.1 hB).2⟩
  refine card_le_card_of_injOn
    (fun p => (p.1.filter fun x => ¬ x.val % 2 = 1) ∪ p.2.filter fun x => x.val % 2 = 1) ?_ ?_
  · rintro ⟨B, C⟩ h
    obtain ⟨hB, hC⟩ := mem_product.1 h
    have h1 := card_filter_add_card_filter_not (s := B) fun x : Fin n => x.val % 2 = 1
    rw [card_odd_of_pairSet (hmem hB).2, (hmem hB).1] at h1
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    refine (card_union_of_disjoint (disjoint_left.2 fun x hx hx' => ?_)).trans ?_
    · exact (mem_filter.1 hx).2 (mem_filter.1 hx').2
    · rw [card_odd_of_pairSet (hmem hC).2, (hmem hC).1]
      dsimp only
      omega
  · rintro ⟨B, C⟩ h ⟨B', C'⟩ h' he
    obtain ⟨hB, hC⟩ := mem_product.1 h
    obtain ⟨hB', hC'⟩ := mem_product.1 h'
    have he' : ∀ x : Fin n, (x ∈ B ∧ ¬ x.val % 2 = 1 ∨ x ∈ C ∧ x.val % 2 = 1) ↔
        (x ∈ B' ∧ ¬ x.val % 2 = 1 ∨ x ∈ C' ∧ x.val % 2 = 1) := fun x => by
      simpa only [mem_union, mem_filter] using Finset.ext_iff.1 he x
    have hBB : B = B' := by
      ext x
      by_cases hx : x.val % 2 = 1
      · have h1 : (⟨x.val - 1, by omega⟩ : Fin n).val % 2 = 0 := by simp only; omega
        have h2 : x.val = (⟨x.val - 1, by omega⟩ : Fin n).val + 1 := by simp only; omega
        have h3 := he' ⟨x.val - 1, by omega⟩
        rw [← (hmem hB).2 _ x h1 h2, ← (hmem hB').2 _ x h1 h2]
        simpa [h1] using h3
      · simpa [hx] using he' x
    -- the odd elements determine `C` up to the last position, and the size determines the rest
    have hCC : C = C' := by
      have h1 : ∀ x : Fin n, x.val + 1 ≠ n → (x ∈ C ↔ x ∈ C') := fun x hxn => by
        by_cases hx : x.val % 2 = 1
        · simpa [hx] using he' x
        · have h2 : (x.val + 1) % 2 = 1 := by omega
          have h3 := he' ⟨x.val + 1, by omega⟩
          rw [(hmem hC).2 x ⟨x.val + 1, by omega⟩ (by omega) rfl, (hmem hC').2 x ⟨x.val + 1, by omega⟩ (by omega) rfl]
          simpa [h2] using h3
      have key : ∀ {D D' : Finset (Fin n)}, D.card = D'.card → (∀ x : Fin n, x.val + 1 ≠ n → (x ∈ D ↔ x ∈ D')) →
          D ⊆ D' := fun {D D'} hc h x hx => by
        by_contra hx'
        have hxn : x.val + 1 = n := by
          by_contra hxn
          exact hx' ((h x hxn).1 hx)
        have h2 : D' ⊂ D := (ssubset_iff_of_subset fun y hy => (h y fun hy' => hx' (by
          rwa [show x = y from Fin.ext (by omega)])).2 hy).2 ⟨x, hx, hx'⟩
        exact (card_lt_card h2).ne' hc
      have hc : C.card = C'.card := (hmem hC).1.trans (hmem hC').1.symm
      exact (key hc h1).antisymm (key hc.symm fun x hx => (h1 x hx).symm)
    rw [hBB, hCC]

/-- No gate of the list has exactly one end in `A`. -/
def NoCross (A : Finset (Fin n)) (l : List (Edge n)) : Prop := ∀ e ∈ l, (e.1.1 ∈ A ↔ e.1.2 ∈ A)

open Classical in
/-- The indicator of `NoCross`. -/
def noCrossInd (A : Finset (Fin n)) (l : List (Edge n)) : ℝ := if NoCross A l then 1 else 0

/-- **One layer, one cut.** -/
theorem permAvg_noCross_sq_le (A : Finset (Fin n)) :
    permAvg n (fun σ => noCrossInd A (matchLayer σ)) ^ 2 ≤ (n.choose A.card : ℝ)⁻¹ := by
  classical
  have hc : (0 : ℝ) < n.choose A.card := by exact_mod_cast Nat.choose_pos (by simpa using card_le_univ A)
  have h1 : permAvg n (fun σ => noCrossInd A (matchLayer σ)) ≤ numPairSets n A.card / n.choose A.card := by
    have h2 : permAvg n (fun σ => noCrossInd A (matchLayer σ)) =
        permAvg n fun σ => noCrossInd A (matchLayer σ⁻¹) := by
      unfold permAvg
      exact congrArg _ (Equiv.sum_comp (Equiv.inv _) fun σ => noCrossInd A (matchLayer σ)).symm
    rw [h2]
    refine (permAvg_mono (g := fun σ => if PairSet (A.map σ.toEmbedding) then 1 else 0) fun σ => ?_).trans_eq ?_
    · have h3 : NoCross A (matchLayer σ⁻¹) → PairSet (A.map σ.toEmbedding) := fun h i j hi hij => by
        have h4 := h (matchGate σ⁻¹ ⟨i.val / 2, by omega⟩) (by
          rw [matchLayer_eq_ofFn]
          exact List.mem_ofFn.2 ⟨_, rfl⟩)
        have e1 : (⟨2 * (i.val / 2), by omega⟩ : Fin n) = i := Fin.ext (by simp only; omega)
        have e2 : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
        simp only [matchGate, e1, e2] at h4
        rw [mem_map_equiv, mem_map_equiv]
        exact h4
      unfold noCrossInd
      split_ifs with h h' h'
      exacts [le_rfl, absurd (h3 h) h', zero_le_one, le_rfl]
    · rw [permAvg_map_eq_setAvg A fun B => if PairSet B then 1 else 0, setAvg, sum_boole, card_powersetCard, card_univ,
        Fintype.card_fin, div_eq_inv_mul]
      rfl
  have h0 : 0 ≤ permAvg n fun σ => noCrossInd A (matchLayer σ) := by
    refine (permAvg_const (n := n) 0).symm.le.trans (permAvg_mono fun σ => ?_)
    unfold noCrossInd
    split_ifs <;> norm_num
  refine (pow_le_pow_left₀ h0 h1 2).trans ?_
  have h2 : (numPairSets n A.card : ℝ) ^ 2 ≤ n.choose A.card := by exact_mod_cast numPairSets_sq_le n A.card
  rw [div_pow, div_le_iff₀ (by positivity), sq (n.choose A.card : ℝ), inv_mul_cancel_left₀ hc.ne']
  exact h2

/-- The layers are independent. -/
theorem matchAvg_noCrossInd (A : Finset (Fin n)) (a : ℕ) :
    matchAvg n a (noCrossInd A) = permAvg n (fun σ => noCrossInd A (matchLayer σ)) ^ a := by
  classical
  induction a with
  | zero => rw [matchAvg_zero, pow_zero]; simp [noCrossInd, NoCross]
  | succ a ih =>
    have h : ∀ l l' : List (Edge n), noCrossInd A (l ++ l') = noCrossInd A l' * noCrossInd A l := fun l l' => by
      have h : NoCross A (l ++ l') ↔ NoCross A l ∧ NoCross A l' := by
        unfold NoCross
        simp only [List.mem_append, or_imp, forall_and]
      unfold noCrossInd
      by_cases h1 : NoCross A l <;> by_cases h2 : NoCross A l' <;> simp [h, h1, h2]
    rw [matchAvg_succ_right]
    simp_rw [h, mul_comm (noCrossInd A (matchLayer _)), permAvg_const_mul]
    rw [pow_succ, ← ih, mul_comm, ← matchAvg_const_mul]
    exact matchAvg_congr fun σ => mul_comm _ _

/-! ## Six layers -/

open Classical in
/-- The indicator that a gate list is not connected. -/
def noWindowInd (l : List (Edge n)) : ℝ := if IsWindow l then 0 else 1

theorem exists_noCross_of_not_isWindow {l : List (Edge n)} (hn : 0 < n) (h : ¬ IsWindow l) :
    ∃ A : Finset (Fin n), A.card ∈ Ico 1 n ∧ NoCross A l := by
  classical
  have h' : ¬ ∀ v, (gateGraph l).Reachable ⟨0, hn⟩ v := fun h' =>
    h ((SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨_, h'⟩)
  push Not at h'
  obtain ⟨v, hv⟩ := h'
  refine ⟨univ.filter fun w => (gateGraph l).Reachable ⟨0, hn⟩ w, mem_Ico.2 ⟨card_pos.2 ⟨⟨0, hn⟩, by simp⟩, ?_⟩, fun e he => ?_⟩
  · exact (card_lt_univ_of_notMem (x := v) (by simpa using hv)).trans_eq (Fintype.card_fin n)
  · have hadj : (gateGraph l).Adj e.1.1 e.1.2 := (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, he, rfl⟩, e.2⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

theorem le_choose_of_mem_Ico : ∀ {n s : ℕ}, s ∈ Ico 1 n → n ≤ n.choose s
  | 0, s, h => by simp at h
  | n + 1, s, h => by
    obtain ⟨h1, h2⟩ := mem_Ico.1 h
    obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    have h3 : 0 < n.choose s := Nat.choose_pos (by omega)
    rcases (by omega : s + 1 = n ∨ s + 1 < n) with rfl | h4
    · rw [Nat.choose_self, Nat.choose_succ_self_right]
    · have := le_choose_of_mem_Ico (mem_Ico.2 ⟨h1, h4⟩)
      omega

/-- **Six independent matching layers are disconnected with probability at most `1/n`.** -/
theorem matchAvg_noWindow_le (hn : 0 < n) : matchAvg n 6 noWindowInd ≤ 1 / n := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set g : ℕ → ℝ := fun s => if s ∈ Ico 1 n then ((n.choose s : ℝ)⁻¹) ^ 3 else 0 with hg
  have h1 : matchAvg n 6 noWindowInd ≤
      matchAvg n 6 fun l => ∑ A : Finset (Fin n), if A.card ∈ Ico 1 n then noCrossInd A l else 0 := by
    refine matchAvg_mono fun σ => ?_
    have h0 : ∀ A ∈ (univ : Finset (Finset (Fin n))), 0 ≤ if A.card ∈ Ico 1 n then noCrossInd A (matchSched σ) else 0 :=
      fun A _ => by unfold noCrossInd; split_ifs <;> norm_num
    unfold noWindowInd
    split_ifs with h
    · exact sum_nonneg h0
    · obtain ⟨A, hA, hA'⟩ := exists_noCross_of_not_isWindow hn h
      refine le_trans ?_ (single_le_sum h0 (mem_univ A))
      rw [ite_eq_left hA, noCrossInd, ite_eq_left hA']
  have h2 : ∀ A : Finset (Fin n), matchAvg n 6 (fun l => if A.card ∈ Ico 1 n then noCrossInd A l else 0) ≤ g A.card := by
    intro A
    simp only [hg]
    split_ifs with hA
    · refine (matchAvg_noCrossInd A 6).trans_le ?_
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (permAvg_noCross_sq_le A) 3
    · exact (matchAvg_const 0).le
  rw [matchAvg_sum] at h1
  refine h1.trans ((sum_le_sum fun A _ => h2 A).trans ?_)
  have h3 : ∑ A : Finset (Fin n), g A.card = ∑ s ∈ range (n + 1), n.choose s • g s := by
    have h := sum_powerset_apply_card g (x := (univ : Finset (Fin n)))
    rwa [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [h3, ← sum_subset (s₁ := Ico 1 n) (fun s hs => mem_range.2 (by have := mem_Ico.1 hs; omega))
    fun s _ hs => by simp only [hg, ite_eq_right hs, smul_zero]]
  have h4 : ∀ s ∈ Ico 1 n, n.choose s • g s ≤ ((n : ℝ)⁻¹) ^ 2 := by
    intro s hs
    have hc : (n : ℝ) ≤ n.choose s := by exact_mod_cast le_choose_of_mem_Ico hs
    have hc0 := hn0.trans_le hc
    simp only [hg, ite_eq_left hs]
    rw [nsmul_eq_mul, pow_succ', mul_inv_cancel_left₀ hc0.ne']
    exact pow_le_pow_left₀ (inv_nonneg.2 hc0.le) (inv_anti₀ hn0 hc) 2
  refine (sum_le_card_nsmul _ _ _ h4).trans ?_
  rw [Nat.card_Ico, nsmul_eq_mul, sq, ← mul_assoc, one_div]
  refine mul_le_of_le_one_left (inv_nonneg.2 hn0.le) ?_
  rw [← div_eq_mul_inv, div_le_one hn0]
  exact_mod_cast Nat.sub_le n 1

/-! ## Many windows -/

open Classical in
/-- The indicator that there are fewer than `R` disjoint windows. -/
def failInd (R : ℕ) (l : List (Edge n)) : ℝ := if HasWindowsL l R IsWindow then 0 else 1

theorem failInd_le_of {R R' : ℕ} {l l' : List (Edge n)} (h : HasWindowsL l R IsWindow → HasWindowsL l' R' IsWindow) :
    failInd R' l' ≤ failInd R l := by
  unfold failInd
  split_ifs with h1 h2 h2
  exacts [le_rfl, zero_le_one, absurd (h h2) h1, le_rfl]

/-- Fewer than `R` windows among `6 J` matching layers with probability at most `n^R (2/n)^J`. -/
theorem matchAvg_fail_le_mul (hn : 0 < n) (J R : ℕ) :
    matchAvg n (6 * J) (failInd R) ≤ (n : ℝ) ^ R * (2 / n) ^ J := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  induction J generalizing R with
  | zero =>
    rw [pow_zero, mul_one, mul_zero, matchAvg_zero]
    refine le_trans ?_ (one_le_pow₀ hn1)
    unfold failInd
    split_ifs <;> norm_num
  | succ J ih =>
    cases R with
    | zero =>
      refine (matchAvg_mono (G := fun _ => 0) fun σ => ?_).trans ((matchAvg_const 0).trans_le (by positivity))
      simp [failInd, hasWindowsL_zero]
    | succ R =>
      set y : ℝ := (n : ℝ) ^ R * (2 / n) ^ J with hy
      have hy0 : 0 ≤ y := by positivity
      rw [show 6 * (J + 1) = 6 + 6 * J by ring, matchAvg_append]
      have hstep : ∀ σ : Fin 6 → Equiv.Perm (Fin n),
          matchAvg n (6 * J) (fun l' => failInd (R + 1) (matchSched σ ++ l')) ≤ y + n * y * noWindowInd (matchSched σ) := by
        intro σ
        unfold noWindowInd
        split_ifs with h
        · rw [mul_zero, add_zero]
          exact (matchAvg_mono (F := fun l' => failInd (R + 1) (matchSched σ ++ l')) (G := failInd R) fun τ =>
            failInd_le_of fun h2 => hasWindowsL_succ.2 ⟨[], _, _, h, h2, rfl⟩).trans (ih R)
        · rw [mul_one, show n * y = (n : ℝ) ^ (R + 1) * (2 / n) ^ J by rw [hy, pow_succ]; ring]
          exact (matchAvg_mono (F := fun l' => failInd (R + 1) (matchSched σ ++ l')) (G := failInd (R + 1)) fun τ =>
            failInd_le_of (hasWindowsL_prepend _)).trans
            ((ih (R + 1)).trans (le_add_of_nonneg_left hy0))
      refine (matchAvg_mono (G := fun l => y + n * y * noWindowInd l) hstep).trans ?_
      rw [matchAvg_add, matchAvg_const, matchAvg_const_mul]
      have h6 := mul_le_mul_of_nonneg_left (matchAvg_noWindow_le hn) (mul_nonneg hn0.le hy0)
      refine (add_le_add le_rfl h6).trans (le_of_eq ?_)
      rw [hy, pow_succ, pow_succ]
      field_simp
      ring

/-- **Many windows**: `6 (2 R + m)` matching layers contain fewer than `R` disjoint windows with probability at most
`(2/n)^m`, for `n ≥ 4`. -/
theorem matchAvg_fail_le (hn : 4 ≤ n) (R m : ℕ) : matchAvg n (6 * (2 * R + m)) (failInd R) ≤ (2 / (n : ℝ)) ^ m := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  refine (matchAvg_fail_le_mul (by omega) _ R).trans ?_
  have h1 : (n : ℝ) ^ R * ((2 / n) ^ 2) ^ R ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
    nlinarith only [hn4]
  rw [pow_add, pow_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h1

end StrongKDesign

end
