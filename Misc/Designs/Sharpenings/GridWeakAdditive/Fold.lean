import Misc.Designs.Sharpenings.GridWeak.Final
import Misc.Designs.Sharpenings.GridWeakAdditive.RoundTrip

/-!
# Additive error of a circuit from the weights of small sets in one half of the round trip

`K = N M` layers followed by the same layers in reversed order are again a circuit in which each window of `N` layers
contains every edge. So `isRelativeDesign_of_shells` applies to this round trip, although its layers are not periodic.

* `foldLay`, `ShellGeom.fold`: the layers `0, …, K - 1, K - 1, …, 0`. `revLay`, `ShellGeom.rev`: the layers
  `K - 1, …, 0`.
* `wt_append_le`: the weight over two pieces of a circuit is at most the product of the weights over the pieces.
* `isWeakDesign_of_shells`: additive error `ε` of the first `N M` layers of a `ShellGeom`, from bounds on the weights of
  the sets in a box, in both directions.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open BlockEquilibration
open GridWeak
open StrongDesign.WeakRelativeLower (gateAct)
open ApproxDesign (IsWeakDesign IsRelativeDesign circuitLaw)

variable {n D R N q : ℕ}

/-- The layers `0, …, K - 1` followed by the same layers in reversed order. -/
def foldLay (lay : ℕ → List (Edge n)) (K t : ℕ) : List (Edge n) :=
  if t < K then lay t else if t < 2 * K then (lay (2 * K - 1 - t)).reverse else lay t

/-- The layers `K - 1, …, 0`. -/
def revLay (lay : ℕ → List (Edge n)) (K t : ℕ) : List (Edge n) :=
  if t < K then (lay (K - 1 - t)).reverse else lay t

theorem flatMap_revLay (lay : ℕ → List (Edge n)) (K : ℕ) :
    (List.range K).flatMap (revLay lay K) = ((List.range K).flatMap lay).reverse := by
  have h : (List.range K).reverse = (List.range K).map (K - 1 - ·) := by
    rw [List.range_eq_range', List.reverse_range', Nat.zero_add, ← List.range_eq_range']
  rw [List.reverse_flatMap, h, List.flatMap_map]
  exact List.flatMap_congr fun t ht => ite_eq_left (List.mem_range.1 ht)

theorem flatMap_foldLay (lay : ℕ → List (Edge n)) (K : ℕ) : (List.range (2 * K)).flatMap (foldLay lay K) =
    (List.range K).flatMap lay ++ ((List.range K).flatMap lay).reverse := by
  have h1 : (List.range K).flatMap (foldLay lay K) = (List.range K).flatMap lay :=
    List.flatMap_congr fun t ht => ite_eq_left (List.mem_range.1 ht)
  have h2 : ((List.range K).map (K + ·)).flatMap (foldLay lay K) =
      (List.range K).flatMap (revLay lay K) := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun t ht => ?_
    have ht' := List.mem_range.1 ht
    unfold foldLay revLay
    rw [ite_eq_right (by omega : ¬K + t < K), ite_eq_left (by omega : K + t < 2 * K), ite_eq_left ht',
      show 2 * K - 1 - (K + t) = K - 1 - t by omega]
  rw [two_mul, List.range_add, List.flatMap_append, h1, h2, flatMap_revLay]

private theorem pairwise_reverse_gates {l : List (Edge n)} (h : l.Pairwise GateDisjoint) :
    l.reverse.Pairwise GateDisjoint :=
  List.pairwise_reverse.2 (h.imp fun ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩)

/-- The round trip over `M` periods. -/
def fold (G : ShellGeom n D R N) (M : ℕ) : ShellGeom n D R N :=
  { G with
    lay := foldLay G.lay (N * M)
    lay_pairwise := fun t => by
      unfold foldLay
      split_ifs
      exacts [G.lay_pairwise t, pairwise_reverse_gates (G.lay_pairwise _), G.lay_pairwise t]
    lay_adj := fun t e he => by
      unfold foldLay at he
      split_ifs at he
      exacts [G.lay_adj t e he, G.lay_adj _ e (List.mem_reverse.1 he), G.lay_adj t e he]
    adj_gate := fun k x y h => by
      rcases lt_or_ge k M with hk | hk
      · obtain ⟨t, ht, e, he, hs⟩ := G.adj_gate k h
        have h1 : N * k + N ≤ N * M := Nat.mul_le_mul_left N hk
        refine ⟨t, ht, e, ?_, hs⟩
        rwa [foldLay, ite_eq_left (by omega : t < N * M)]
      rcases lt_or_ge k (2 * M) with hk2 | hk2
      · obtain ⟨t, ht, e, he, hs⟩ := G.adj_gate (2 * M - 1 - k) h
        have h1 : N * (2 * M - 1 - k) + N ≤ N * M :=
          Nat.mul_le_mul_left N (show 2 * M - 1 - k < M by omega)
        have h2 : N * k + (N * (2 * M - 1 - k) + N) = 2 * (N * M) := by
          rw [← Nat.mul_succ, ← Nat.mul_add, Nat.mul_left_comm]
          congr 1
          omega
        refine ⟨2 * (N * M) - 1 - t, by omega, e, ?_, hs⟩
        rw [foldLay, ite_eq_right (by omega : ¬2 * (N * M) - 1 - t < N * M),
          ite_eq_left (by omega : 2 * (N * M) - 1 - t < 2 * (N * M)),
          show 2 * (N * M) - 1 - (2 * (N * M) - 1 - t) = t by omega]
        exact List.mem_reverse.2 he
      · obtain ⟨t, ht, e, he, hs⟩ := G.adj_gate k h
        have h1 : N * (2 * M) ≤ N * k := Nat.mul_le_mul_left N hk2
        rw [Nat.mul_left_comm] at h1
        refine ⟨t, ht, e, ?_, hs⟩
        rwa [foldLay, ite_eq_right (by omega : ¬t < N * M), ite_eq_right (by omega : ¬t < 2 * (N * M))] }

/-- The first `M` periods in reversed order. -/
def rev (G : ShellGeom n D R N) (M : ℕ) : ShellGeom n D R N :=
  { G with
    lay := revLay G.lay (N * M)
    lay_pairwise := fun t => by
      unfold revLay
      split_ifs
      exacts [pairwise_reverse_gates (G.lay_pairwise _), G.lay_pairwise t]
    lay_adj := fun t e he => by
      unfold revLay at he
      split_ifs at he
      exacts [G.lay_adj _ e (List.mem_reverse.1 he), G.lay_adj t e he]
    adj_gate := fun k x y h => by
      rcases lt_or_ge k M with hk | hk
      · obtain ⟨t, ht, e, he, hs⟩ := G.adj_gate (M - 1 - k) h
        have h1 : N * (M - 1 - k) + N ≤ N * M := Nat.mul_le_mul_left N (show M - 1 - k < M by omega)
        have h2 : N * k + (N * (M - 1 - k) + N) = N * M := by
          rw [← Nat.mul_succ, ← Nat.mul_add]
          congr 1
          omega
        refine ⟨N * M - 1 - t, by omega, e, ?_, hs⟩
        rw [revLay, ite_eq_left (by omega : N * M - 1 - t < N * M),
          show N * M - 1 - (N * M - 1 - t) = t by omega]
        exact List.mem_reverse.2 he
      · obtain ⟨t, ht, e, he, hs⟩ := G.adj_gate k h
        have h1 : N * M ≤ N * k := Nat.mul_le_mul_left N hk
        refine ⟨t, ht, e, ?_, hs⟩
        rwa [revLay, ite_eq_right (by omega : ¬t < N * M)] }

private theorem cone_mono (c : List (Edge n)) {A B : Finset (Fin n)} (h : A ⊆ B) : cone c A ⊆ cone c B := by
  induction c generalizing A B with
  | nil => exact h
  | cons e c ih => exact ih (lcStep_mono e h)

private theorem pullback_subset_lcStep (e : Edge n) (A : Finset (Fin n)) {u v : Fin n}
    (h : (u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1)) : pullback A u v ⊆ lcStep e A := by
  intro x hx
  rw [pullback, mem_filter] at hx
  have hx := hx.2
  rw [mem_lcStep]
  unfold relabel at hx
  rw [Function.update_apply] at hx
  split_ifs at hx with hxu
  · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr ⟨Or.inr (hv ▸ hx), Or.inl (hxu.trans hu)⟩
    · exact Or.inr ⟨Or.inl (hv ▸ hx), Or.inr (hxu.trans hu)⟩
  · exact Or.inl hx

/-- **The weights of two pieces multiply.** -/
theorem wt_append_le {r θ : ℝ} (hr : 1 < r) (V W : List (Edge n)) (A : Finset (Fin n)) (hθ : 0 ≤ θ)
    (h : ∀ B : Finset (Fin n), B.Nonempty → B ⊆ cone V A → wt r W B ≤ θ) : wt r (V ++ W) A ≤ θ * wt r V A := by
  induction V generalizing A with
  | nil =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [wt_empty]
      exact mul_nonneg hθ (wt_empty r []).ge
    · have h1 : wt r ([] : List (Edge n)) A = 1 := ite_eq_right hA.ne_empty
      rw [List.nil_append, h1, mul_one]
      exact h A hA subset_rfl
  | cons e V ih =>
    have step : ∀ C ⊆ lcStep e A, wt r (V ++ W) C ≤ θ * wt r V C := fun C hC =>
      ih C fun B hB hBC => h B hB (hBC.trans (cone_mono V hC))
    have h1 := step _ (pullback_subset_lcStep e A (Or.inl ⟨rfl, rfl⟩))
    have h2 := step _ (pullback_subset_lcStep e A (Or.inr ⟨rfl, rfl⟩))
    have hc : 0 ≤ if Crosses A (e.1.1, e.1.2) then eta r else 1 := by
      split_ifs
      exacts [(zero_lt_eta hr).le, zero_le_one]
    rw [List.cons_append, wt_cons, wt_cons]
    unfold gateAct
    rw [mul_left_comm θ]
    refine mul_le_mul_of_nonneg_left ?_ hc
    linarith only [h1, h2]

/-- The round trip of a geometry `H`, with a bound `θ₁` on the last `P` periods of the first half and `θ₂` on the second
half. -/
private theorem isRelativeDesign_fold (H : ShellGeom n D R N) (hq : 2 ≤ q) (hn : 2 ≤ n) (hD : 1 ≤ D) (hN : 1 ≤ N)
    {w₁ w₂ P M m : ℕ} {B ε : ℝ} (hM : M = w₁ + w₂ + P) (hB : 2 * (rad m (2 * (N * M)) : ℝ) + 3 ≤ B) (hBR : B ≤ R)
    (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3) (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) (θ₁ θ₂ : Fin n → ℝ)
    (h₁ : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ H.box x (rad m (2 * (N * M)) - N * P) →
      wt q ((List.range' (N * (w₁ + w₂)) (N * P)).flatMap H.lay) A ≤ θ₁ x)
    (h₂ : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ H.box x (rad m (2 * (N * M)) - N * M) →
      wt q ((List.range (N * M)).flatMap H.lay).reverse A ≤ θ₂ x)
    (hθ : ∀ x, θ₁ x * θ₂ x ≤ 1 / 6) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsum : ∑ x, (9 * (θ₁ x * θ₂ x) + (1 / 3) ^ m) ≤ ε ^ 2 / 4) :
    IsRelativeDesign (circuitLaw q ((List.range (N * M)).flatMap H.lay ++
      ((List.range (N * M)).flatMap H.lay).reverse).get) 2 (ε ^ 2) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hK : N * M = N * (w₁ + w₂) + N * P := by rw [hM, Nat.mul_add]
  have hT₀ : 2 * (N * M) = N * (w₁ + w₂) + (N * P + N * M) := by omega
  have hrad : 2 * (N * M) ≤ rad m (2 * (N * M)) := by unfold rad; omega
  -- the last layers of the round trip
  have hlast : (List.range' (N * (w₁ + w₂)) (N * P + N * M)).flatMap (foldLay H.lay (N * M)) =
      (List.range' (N * (w₁ + w₂)) (N * P)).flatMap H.lay ++ ((List.range (N * M)).flatMap H.lay).reverse := by
    rw [flatMap_range'_add, ← hK]
    congr 1
    · refine List.flatMap_congr fun t ht => ite_eq_left ?_
      have := (List.mem_range'_1.1 ht).2
      omega
    · have h := flatMap_foldLay H.lay (N * M)
      have h0 : (List.range (N * M)).flatMap (foldLay H.lay (N * M)) = (List.range (N * M)).flatMap H.lay :=
        List.flatMap_congr fun t ht => ite_eq_left (List.mem_range.1 ht)
      rw [two_mul, List.range_eq_range', flatMap_range'_add, ← List.range_eq_range', Nat.zero_add, h0] at h
      exact List.append_cancel_left h
  have h0 : ∀ x, 0 ≤ θ₂ x := fun x => (wt_nonneg (n := n) hq1 _ {x}).trans
    (h₂ x {x} (singleton_nonempty x) (singleton_subset_iff.2 (H.mono x (Nat.zero_le _) (H.self_mem x))))
  have hbound : ∀ x, ∀ A : Finset (Fin n), A.Nonempty →
      A ⊆ (fold H M).box x (rad m (2 * (N * M)) - (N * P + N * M)) →
      wt q ((List.range' (N * (w₁ + w₂)) (N * P + N * M)).flatMap (fold H M).lay) A ≤ θ₁ x * θ₂ x := by
    intro x A hA hAbox
    change wt q ((List.range' (N * (w₁ + w₂)) (N * P + N * M)).flatMap (foldLay H.lay (N * M))) A ≤ _
    rw [hlast, mul_comm (θ₁ x)]
    have hbox : rad m (2 * (N * M)) - (N * P + N * M) + N * P = rad m (2 * (N * M)) - N * M := by omega
    refine (wt_append_le hq1 _ _ A (h0 x) fun C hC hCc => ?_).trans (mul_le_mul_of_nonneg_left ?_ (h0 x))
    · refine h₂ x C hC (hCc.trans ((cone_mono _ hAbox).trans ?_))
      rw [← hbox]
      exact cone_box H x _ _ _
    · exact h₁ x A hA (hAbox.trans (H.mono x (by omega)))
  have h := isRelativeDesign_of_shells (fold H M) hq hn hD hN (w₁ := w₁) (w₂ := w₂) (s := N * P + N * M) (m := m)
    (T₀ := 2 * (N * M)) (T := 2 * (N * M)) (B := B) (ε := ε ^ 2) hT₀ le_rfl hB hBR hw₁ hw₂ (fun x => θ₁ x * θ₂ x)
    hbound hθ (pow_pos hε 2) (pow_le_one₀ hε.le hε1) hsum
  rwa [show (fold H M).lay = foldLay H.lay (N * M) from rfl, flatMap_foldLay] at h

/-- **Additive error from the weights of small sets.** The circuit has `w₁ + w₂ + P` periods of `N` layers. `θ₁`
bounds the weight over `P` periods, the last ones forwards or the first ones backwards, and `θ₂` the weight over the
whole circuit, forwards or backwards. -/
theorem isWeakDesign_of_shells (G : ShellGeom n D R N) (hq : 2 ≤ q) (hn : 2 ≤ n) (hD : 1 ≤ D) (hN : 1 ≤ N)
    {w₁ w₂ P M m : ℕ} {B ε : ℝ} (hM : M = w₁ + w₂ + P) (hB : 2 * (rad m (2 * (N * M)) : ℝ) + 3 ≤ B) (hBR : B ≤ R)
    (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3) (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) (θ₁ θ₂ : Fin n → ℝ)
    (h₁ : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * P) →
      wt q ((List.range' (N * (w₁ + w₂)) (N * P)).flatMap G.lay) A ≤ θ₁ x)
    (h₁' : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * P) →
      wt q ((List.range (N * P)).flatMap G.lay).reverse A ≤ θ₁ x)
    (h₂ : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * M) →
      wt q ((List.range (N * M)).flatMap G.lay) A ≤ θ₂ x)
    (h₂' : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * M) →
      wt q ((List.range (N * M)).flatMap G.lay).reverse A ≤ θ₂ x)
    (hθ : ∀ x, θ₁ x * θ₂ x ≤ 1 / 6) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsum : ∑ x, (9 * (θ₁ x * θ₂ x) + (1 / 3) ^ m) ≤ ε ^ 2 / 4) :
    IsWeakDesign (circuitLaw q ((List.range (N * M)).flatMap G.lay).get) 2 ε := by
  -- the first period touches every site
  have hw : w₂ ≠ 0 := by
    intro h
    have hB3 : 3 ≤ B := le_trans (by linarith [(Nat.cast_nonneg (rad m (2 * (N * M))) : (0 : ℝ) ≤ _)]) hB
    have hBD : 1 ≤ B ^ D := one_le_pow₀ (by linarith)
    rw [h, pow_zero, mul_one] at hw₂
    linarith only [hw₂, hBD]
  have hNM : N * 1 ≤ N * M := Nat.mul_le_mul_left N (by omega)
  have htouch : EveryTouched ((List.range (N * M)).flatMap G.lay).get := by
    intro k
    obtain ⟨y, hy⟩ : ∃ y, G.adj k y := by
      by_cases h0 : k.1 = 0
      · obtain ⟨i, hi⟩ : ∃ i : Fin n, i.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
        have hi0 : i.1 ≠ 0 := by omega
        have h1 := G.par_lt i hi0
        have h2 := G.par_adj i hi0
        have h3 : G.par i = k := Fin.ext (by omega)
        rw [h3] at h2
        exact ⟨i, G.adj_symm h2⟩
      · exact ⟨G.par k, G.par_adj k h0⟩
    obtain ⟨t, ht, e, he, hes⟩ := G.adj_gate 0 hy
    obtain ⟨i, hi⟩ := List.get_of_mem (show e ∈ (List.range (N * M)).flatMap G.lay from
      List.mem_flatMap.2 ⟨t, List.mem_range.2 (by omega), he⟩)
    refine ⟨i, ?_⟩
    rw [hi]
    rcases ends_of_edgeSym hes with ⟨h1, -⟩ | ⟨-, h1⟩
    exacts [Or.inl h1, Or.inr h1]
  refine isWeakDesign_two_of_roundTrip hn hq _ htouch hε ?_ ?_
  · exact isRelativeDesign_fold G hq hn hD hN hM hB hBR hw₁ hw₂ θ₁ θ₂ h₁ h₂' hθ hε hε1 hsum
  · have hK : N * M = N * (w₁ + w₂) + N * P := by rw [hM, Nat.mul_add]
    have hV : (List.range' (N * (w₁ + w₂)) (N * P)).flatMap (revLay G.lay (N * M)) =
        ((List.range (N * P)).flatMap G.lay).reverse := by
      rw [← flatMap_revLay, List.range'_eq_map_range, List.flatMap_map]
      refine List.flatMap_congr fun t ht => ?_
      have ht' := List.mem_range.1 ht
      unfold revLay
      rw [ite_eq_left (by omega : N * (w₁ + w₂) + t < N * M), ite_eq_left ht',
        show N * M - 1 - (N * (w₁ + w₂) + t) = N * P - 1 - t by omega]
    have h := isRelativeDesign_fold (rev G M) hq hn hD hN hM hB hBR hw₁ hw₂ θ₁ θ₂
      (fun x A hA hAbox => by
        change wt q ((List.range' (N * (w₁ + w₂)) (N * P)).flatMap (revLay G.lay (N * M))) A ≤ _
        rw [hV]
        exact h₁' x A hA hAbox)
      (fun x A hA hAbox => by
        change wt q ((List.range (N * M)).flatMap (revLay G.lay (N * M))).reverse A ≤ _
        rw [flatMap_revLay, List.reverse_reverse]
        exact h₂ x A hA hAbox) hθ hε hε1 hsum
    rwa [show (rev G M).lay = revLay G.lay (N * M) from rfl, flatMap_revLay, List.reverse_reverse] at h

end StrongDesign.GridAdditive

end
