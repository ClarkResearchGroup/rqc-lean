import Misc.Designs.Architectures.Grid.GridMatch
import Designs.Model.TwoQueries.WindowLists
import Designs.TwoCopies.VoterReduction.ReductionProof
import Misc.Designs.Architectures.Grid.GridStatement
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.Theorem3b
import Misc.Designs.StrongDesign.WindowLists

/-!
# Explicit depth bound for two-dimensional brickwork: proof

Proof of `GridBrickwork` (`GridStatement.lean`) from Corollary 3b (`Misc/Designs/StrongDesign/DepthStatement.lean`) and Theorem 2
(`Designs/Model/TwoQueries/Statement.lean`).

## Main results

* `StrongDesign.Grid.sigma_le`: `Σ_f ≤ 14 L` for `f = fGrid` on the `L × L` grid (`n = L * L`).
* `StrongDesign.Grid.matchingBound_grid` (`GridMatch.lean`), `StrongDesign.Grid.iso_grid` (`GridIso.lean`):
  the matching bound of a grid window, from the edge isoperimetry of the grid.
* `StrongDesign.Grid.hasWindows_rev`: reversing a schedule with `R` grid windows gives one with `R` grid windows
  (the list lemmas `HW`, `HW_reverse` are in `Designs/Model/TwoQueries/WindowLists.lean`).
* `StrongDesign.Grid.tau_le`: `τ(S) ≤ ε` for `R ≥ 756 L + 97 log(L⁴/ε) + 510` grid windows.
* `StrongDesign.gridBrickwork_of`: `Corollary3b → Theorem2 → GridBrickwork`;
  `StrongDesign.gridBrickwork : GridBrickwork` with `corollary3b` and `theorem2`
  (`Designs/TwoCopies/VoterReduction/ReductionProof.lean`).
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

/-! ## Reversal -/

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

/-- 2D brickwork with explicit constants: `R ≥ 756 L + 97 log(L⁴/ε) + 510` grid windows give `τ(S), τ(S^rev) ≤ ε`. -/
theorem gridBrickwork : GridBrickwork := gridBrickwork_of corollary3b theorem2

end StrongDesign
