import StrongDesign.GridMatch

/-!
# Explicit depth bound for two-dimensional brickwork: proof

Proof of `GridBrickwork` (`GridStatement.lean`) from Corollary 3b (`DepthStatement.lean`) and Theorem 2
(`Statement.lean`).

## Main results

* `StrongDesign.Grid.sigma_le`: `Σ_f ≤ 14 L` for `f = fGrid` on the `L × L` grid (`n = L * L`).
* `StrongDesign.Grid.matchingBound_grid` (`GridMatch.lean`), `StrongDesign.Grid.iso_grid` (`GridIso.lean`):
  the matching bound of a grid window, from the edge isoperimetry of the grid.
* `StrongDesign.Grid.hasWindows_rev`: reversing a schedule with `R` grid windows gives one with `R` grid windows.
* `StrongDesign.Grid.tau_le`: `τ(S) ≤ ε` for `R ≥ 756 L + 97 log(L⁴/ε) + 510` grid windows.
* `StrongDesign.gridBrickwork_of`: `Corollary3b → Theorem2 → GridBrickwork`.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.Grid

/-! ## `fGrid` is admissible and `Σ_f ≤ 14 L` -/

theorem admissible_fGrid (n : ℕ) : AdmissibleF n fGrid := by
  refine ⟨fun s _ _ => le_max_left _ _, fun s t _ hst _ => ?_⟩
  have h : (s : ℝ) ≤ t := by exact_mod_cast hst
  unfold fGrid
  exact max_le_max le_rfl (by gcongr)

theorem sum_inv_sqrt_le : ∀ m : ℕ, ∑ s ∈ Finset.Icc 1 m, 1 / Real.sqrt s ≤ 2 * Real.sqrt m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := sum_inv_sqrt_le m
    have hb : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha := Real.sqrt_nonneg (m : ℝ)
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = m + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hsq' : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
    have : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt m := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m)]
    linarith

/-- `Σ_f ≤ 14 L` for `f = fGrid` and `n = L * L`. -/
theorem sigma_le (L : ℕ) : sigmaF (L * L) fGrid ≤ 14 * L := by
  unfold sigmaF
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have step : ∀ s ∈ Finset.Icc 1 (L * L / 2), 1 / fGrid s ≤ 7 * Real.sqrt 2 * (1 / Real.sqrt s) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
    have hpos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs1)
    unfold fGrid
    calc 1 / max 1 (Real.sqrt s / (7 * Real.sqrt 2))
        ≤ 1 / (Real.sqrt s / (7 * Real.sqrt 2)) :=
          one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = 7 * Real.sqrt 2 * (1 / Real.sqrt s) := by field_simp
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.mul_sum]
  have hm := sum_inv_sqrt_le (L * L / 2)
  have hmm : 2 * (L * L / 2) ≤ L * L := by omega
  have h3 : Real.sqrt 2 * Real.sqrt ((L * L / 2 : ℕ) : ℝ) ≤ L := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (2 : ℝ) * ((L * L / 2 : ℕ) : ℝ) ≤ L * L := by exact_mod_cast hmm
    nlinarith
  calc 7 * Real.sqrt 2 * ∑ s ∈ Finset.Icc 1 (L * L / 2), 1 / Real.sqrt s
      ≤ 7 * Real.sqrt 2 * (2 * Real.sqrt ((L * L / 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 14 * (Real.sqrt 2 * Real.sqrt ((L * L / 2 : ℕ) : ℝ)) := by ring
    _ ≤ 14 * L := by nlinarith

/-! ## Windows: lists with `R` windows, reversal -/

/-- `l = W₀ B₁ W₁ ⋯ B_R W_R` with every `B_k` satisfying `P` (the list form of `HasWindows`). -/
def HW {α : Type*} (l : List α) (R : ℕ) (P : List α → Prop) : Prop :=
  ∃ (W : Fin (R + 1) → List α) (Bw : Fin R → List α), (∀ k, P (Bw k)) ∧
    l = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten

theorem HW_succ {α : Type*} {l : List α} {R : ℕ} {P : List α → Prop} :
    HW l (R + 1) P ↔ ∃ W B l', l = W ++ B ++ l' ∧ P B ∧ HW l' R P := by
  constructor
  · rintro ⟨W, Bw, hP, h⟩
    refine ⟨W 0, Bw 0, _, ?_, hP 0, fun k => W k.succ, fun k => Bw k.succ, fun k => hP _, rfl⟩
    rw [List.ofFn_succ] at h
    simpa [List.append_assoc] using h
  · rintro ⟨W0, B, l', rfl, hB, W', Bw', hP', rfl⟩
    refine ⟨Fin.cons W0 W', Fin.cons B Bw', ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hB
      · simpa using hP' k
    · rw [List.ofFn_succ]
      simp [List.append_assoc]

theorem HW_append {α : Type*} {P : List α → Prop} (B W : List α) (hB : P B) :
    ∀ (R : ℕ) (l : List α), HW l R P → HW (l ++ B ++ W) (R + 1) P
  | 0, l, _ => HW_succ.2 ⟨l, B, W, rfl, hB, fun _ => W, Fin.elim0, fun k => k.elim0, by simp⟩
  | R + 1, l, h => by
    obtain ⟨W0, B0, l', rfl, hB0, hl'⟩ := HW_succ.1 h
    refine HW_succ.2 ⟨W0, B0, l' ++ B ++ W, by simp [List.append_assoc], hB0, ?_⟩
    exact HW_append B W hB R l' hl'

theorem HW_reverse {α : Type*} {P : List α → Prop} (hP : ∀ B, P B → P B.reverse) :
    ∀ (R : ℕ) (l : List α), HW l R P → HW l.reverse R P
  | 0, l, h => by
    obtain ⟨W, Bw, _, rfl⟩ := h
    exact ⟨fun _ => (W 0).reverse, Fin.elim0, fun k => k.elim0, by simp⟩
  | R + 1, l, h => by
    obtain ⟨W0, B0, l', rfl, hB0, hl'⟩ := HW_succ.1 h
    have := HW_append B0.reverse W0.reverse (hP _ hB0) R _ (HW_reverse hP R l' hl')
    simpa [List.reverse_append, List.append_assoc] using this

theorem ofFn_rev {n : ℕ} {α : Type*} (f : Fin n → α) : List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_reverse]
  congr 1
  ext
  simp
  omega

theorem isGridWindow_reverse {L : ℕ} {B : List (Edge (L * L))} (h : IsGridWindow L B) :
    IsGridWindow L B.reverse :=
  ⟨fun e he => h.1 e (List.mem_reverse.1 he), fun x y hxy => by
    obtain ⟨e, he, hs⟩ := h.2 x y hxy
    exact ⟨e, List.mem_reverse.2 he, hs⟩⟩

theorem hasWindows_rev {L M R : ℕ} (S : Fin M → Edge (L * L)) (h : HasWindows S R (IsGridWindow L)) :
    HasWindows (rev S) R (IsGridWindow L) := by
  have h1 : HW (List.ofFn S) R (IsGridWindow L) := h
  have h2 := HW_reverse (fun B hB => isGridWindow_reverse hB) R _ h1
  have h3 : List.ofFn (rev S) = (List.ofFn S).reverse := ofFn_rev S
  show HW (List.ofFn (rev S)) R (IsGridWindow L)
  rw [h3]; exact h2

/-! ## Grid windows are windows -/

theorem gridAdj_ne {L : ℕ} {x y : Fin (L * L)} (h : gridAdj L x y) : x ≠ y := by
  rintro rfl
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

theorem pos_of_fin {L : ℕ} (x : Fin (L * L)) : 0 < L :=
  Nat.pos_of_ne_zero fun h0 => by have := x.2; simp [h0] at this

theorem gridAdj_left {L : ℕ} (x : Fin (L * L)) (h : 0 < x.1 % L) :
    gridAdj L x ⟨x.1 - 1, by have := x.2; omega⟩ := by
  have hL := pos_of_fin x
  have hlt := Nat.mod_lt x.1 hL
  have hx := Nat.div_add_mod x.1 L
  have key : (x.1 - 1) / L = x.1 / L ∧ (x.1 - 1) % L = x.1 % L - 1 :=
    (Nat.div_mod_unique hL).2 ⟨by omega, by omega⟩
  left
  exact ⟨key.1.symm, Or.inr (by show (x.1 - 1) % L + 1 = x.1 % L; rw [key.2]; omega)⟩

theorem gridAdj_up {L : ℕ} (x : Fin (L * L)) (h : L ≤ x.1) :
    gridAdj L x ⟨x.1 - L, by have := x.2; omega⟩ := by
  have hL := pos_of_fin x
  have hlt := Nat.mod_lt x.1 hL
  have hx := Nat.div_add_mod x.1 L
  obtain ⟨a, ha⟩ : ∃ a, x.1 / L = a + 1 := ⟨x.1 / L - 1, by have := Nat.div_pos h hL; omega⟩
  have hLa : L * (x.1 / L) = L * a + L := by rw [ha]; ring
  have key : (x.1 - L) / L = a ∧ (x.1 - L) % L = x.1 % L :=
    (Nat.div_mod_unique hL).2 ⟨by omega, hlt⟩
  right
  exact ⟨key.2.symm, Or.inr (by simp only; omega)⟩

theorem adj_gate {L : ℕ} {B : List (Edge (L * L))} (hB : IsGridWindow L B) {x y : Fin (L * L)}
    (h : gridAdj L x y) : (gateGraph B).Adj x y := by
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, gridAdj_ne h⟩
  obtain ⟨e, he, hs⟩ := hB.2 x y h
  exact ⟨e, he, hs.symm⟩

theorem reach_zero {L : ℕ} (hL : 1 ≤ L) {B : List (Edge (L * L))} (hB : IsGridWindow L B) :
    ∀ k : ℕ, ∀ x : Fin (L * L), x.1 = k →
      (gateGraph B).Reachable x ⟨0, Nat.mul_pos hL hL⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx
    by_cases hk : k = 0
    · have : x = ⟨0, Nat.mul_pos hL hL⟩ := Fin.ext (by simp [hx, hk])
      rw [this]
    · by_cases hm : 0 < x.1 % L
      · refine (adj_gate hB (gridAdj_left x hm)).reachable.trans (ih (k - 1) (by omega) _ ?_)
        simp [hx]
      · have hx0 : x.1 % L = 0 := by omega
        have hLx : L ≤ x.1 := by
          have := Nat.div_add_mod x.1 L
          have hd : 0 < x.1 / L := by
            rcases Nat.eq_zero_or_pos (x.1 / L) with h0 | h0
            · rw [h0] at this; omega
            · exact h0
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * (x.1 / L) := Nat.mul_le_mul_left L hd
            _ ≤ x.1 := by omega
        refine (adj_gate hB (gridAdj_up x hLx)).reachable.trans (ih (k - L) (by omega) _ ?_)
        simp [hx]

theorem isWindow_of_grid {L : ℕ} (hL : 1 ≤ L) {B : List (Edge (L * L))} (hB : IsGridWindow L B) :
    IsWindow B :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨⟨0, Nat.mul_pos hL hL⟩, fun w => (reach_zero hL hB _ w rfl).symm⟩

theorem hasWindows_of_grid {L M R : ℕ} (hL : 2 ≤ L) (S : Fin M → Edge (L * L))
    (h : HasWindows S R (IsGridWindow L)) :
    HasWindows S R (fun B => IsWindow B ∧ MatchingBound (L * L) fGrid B) := by
  obtain ⟨W, Bw, hP, hS⟩ := h
  exact ⟨W, Bw, fun k => ⟨isWindow_of_grid (by omega) (hP k), matchingBound_grid hL _ (hP k)⟩, hS⟩

/-! ## Voter kernel rows -/

theorem voterGate_sum {n : ℕ} (q : ℕ) (e : Edge n) (D : Finset (Fin n)) :
    ∑ D', voterGate q e D D' = 1 := by
  unfold voterGate
  split_ifs with hc
  · set a : Finset (Fin n) := insert e.1.1 (insert e.1.2 D) with ha
    set b : Finset (Fin n) := (D.erase e.1.1).erase e.1.2 with hb
    have hab : a ≠ b := by
      intro h
      have h1 : e.1.1 ∈ a := by simp [ha]
      rw [h] at h1
      simp [hb] at h1
    have : ∀ D' : Finset (Fin n), (if D' = a then coefP q else if D' = b then 1 - coefP q else 0) =
        (if D' = a then coefP q else 0) + (if D' = b then 1 - coefP q else 0) := by
      intro D'
      by_cases h1 : D' = a
      · simp [h1, hab]
      · simp [h1]
    simp_rw [this]
    rw [Finset.sum_add_distrib]
    simp
  · simp

theorem list_prod_row_sum {X : Type*} [Fintype X] [DecidableEq X] (l : List (Matrix X X ℝ))
    (h : ∀ m ∈ l, ∀ D, ∑ D', m D D' = 1) : ∀ D, ∑ D', l.prod D D' = 1 := by
  induction l with
  | nil => intro D; simp [Matrix.one_apply]
  | cons m l ih =>
    intro D
    simp only [List.prod_cons, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ D', l.prod k D' = 1 := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    simp_rw [this, mul_one]
    exact h m List.mem_cons_self D

theorem voterKernel_row_sum {n M : ℕ} (q : ℕ) (S : Fin M → Edge n) (D : Finset (Fin n)) :
    ∑ D', voterKernel q S D D' = 1 := by
  unfold voterKernel
  refine list_prod_row_sum _ ?_ D
  intro m hm D
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
  exact voterGate_sum q _ D

theorem alphaAt_eq_alphaFrom {n M : ℕ} (q : ℕ) (S : Fin M → Edge n) (y : Fin n) :
    alphaAt q S y = alphaFrom q S {y} := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : y ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ y
    simp at this
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : Finset (Fin n) => Absorbed D)
    (fun D => voterKernel q S {y} D)
  have h2 : (Finset.univ.filter fun D : Finset (Fin n) => Absorbed D) = {∅, Finset.univ} := by
    ext D; rw [Finset.mem_filter]; simp [Absorbed]
  rw [h2, Finset.sum_pair hne, voterKernel_row_sum] at h1
  unfold alphaAt alphaFrom
  linarith

/-! ## Assembly -/

theorem everyTouched_of {n M R : ℕ} (hn : 2 ≤ n) (S : Fin M → Edge n) (hR : 1 ≤ R)
    (h : HasWindows S R IsWindow) : EveryTouched S := by
  obtain ⟨W, Bw, hP, hS⟩ := h
  intro k
  have hconn := hP ⟨0, hR⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ k := by
    by_cases h0 : k.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨p⟩ := hconn.preconnected k v
  cases p with
  | nil => exact absurd rfl hv.symm
  | cons hadj _ =>
    have hadj' := hadj
    unfold gateGraph at hadj'
    rw [SimpleGraph.fromEdgeSet_adj] at hadj'
    obtain ⟨e, he, hs⟩ := hadj'.1
    have hk : k = e.1.1 ∨ k = e.1.2 := by
      have : k ∈ edgeSym e := by rw [← hs]; exact Sym2.mem_mk_left _ _
      simpa [edgeSym] using this
    have hmem : e ∈ List.ofFn S := by
      rw [hS]
      refine List.mem_append_right _ (List.mem_flatten.2 ⟨Bw ⟨0, hR⟩ ++ W (Fin.succ ⟨0, hR⟩), ?_, ?_⟩)
      · exact List.mem_ofFn.2 ⟨⟨0, hR⟩, rfl⟩
      · exact List.mem_append_left _ he
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 hmem
    exact ⟨i, by rw [hi]; exact hk.imp Eq.symm Eq.symm⟩

theorem alphaAt_le (h3b : Corollary3b) {L q M R : ℕ} (S : Fin M → Edge (L * L)) (ε : ℝ) (hL : 2 ≤ L)
    (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : HasWindows S R (IsGridWindow L))
    (hR : 756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε) + 510 ≤ R) (y : Fin (L * L)) :
    alphaAt q S y ≤ ε / (L : ℝ) ^ 2 := by
  rw [alphaAt_eq_alphaFrom]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine h3b (L * L) q M R S {y} fGrid (ε / (L : ℝ) ^ 2) hq (by nlinarith)
    (admissible_fGrid _) (hasWindows_of_grid hL S hW) (by positivity) ?_ ?_
  · rw [div_le_one (by positivity)]
    nlinarith
  · have hlog : Real.log (((L * L : ℕ) : ℝ) / (ε / (L : ℝ) ^ 2)) = Real.log ((L : ℝ) ^ 4 / ε) := by
      congr 1
      push_cast
      field_simp
    rw [hlog]
    have := sigma_le L
    linarith

theorem tau_le (h3b : Corollary3b) (h2 : Theorem2) {L q M R : ℕ} [NeZero q] (S : Fin M → Edge (L * L))
    (ε : ℝ) (hL : 2 ≤ L) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : HasWindows S R (IsGridWindow L))
    (hR : 756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε) + 510 ≤ R) : tau (q := q) S ≤ ε := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log ((L : ℝ) ^ 4 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    have : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
    linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := by nlinarith
    exact_mod_cast this
  have hLL : 2 ≤ L * L := by nlinarith
  have hW' : HasWindows S R IsWindow := by
    obtain ⟨W, Bw, hP, hS⟩ := hW
    exact ⟨W, Bw, fun k => isWindow_of_grid (by omega) (hP k), hS⟩
  have hT := everyTouched_of hLL S hR1 hW'
  have ht := (h2 (L * L) q hq hLL M S hT).2.1
  refine ht.trans ?_
  calc ∑ y, alphaAt q S y ≤ ∑ _y : Fin (L * L), ε / (L : ℝ) ^ 2 :=
        Finset.sum_le_sum fun y _ => alphaAt_le h3b S ε hL hq hε hε1 hW hR y
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp

end StrongDesign.Grid

namespace StrongDesign

/-- 2D brickwork depth bound from Corollary 3b and Theorem 2. -/
theorem gridBrickwork_of (h3b : Corollary3b) (h2 : Theorem2) : GridBrickwork := by
  intro L q M R _ S ε hL hq hε hε1 hW hR
  exact ⟨Grid.tau_le h3b h2 S ε hL hq hε hε1 hW hR,
    Grid.tau_le h3b h2 (rev S) ε hL hq hε hε1 (Grid.hasWindows_rev S hW) hR⟩

end StrongDesign
