import PathGap.Brickwork
import PathGap.Contraction
import PathGap.Qubit.Statement
import RqcLean.Matrix.Projections.TwoProjections

/-!
# Qubits: orders two and three, three sites, and the reduction to the brickwork norm

## Main results

* **`threeSiteBound_two`**: for `q = 2` the three-site bound holds at every order `t ≤ 3`;
* **`qubitBrickwork_low`**, **`qubitGap_low`**, **`pathGap_two_low`**: the statements of `QubitBrickworkTheorem`,
  `QubitGapTheorem` and `QubitPathGapTheorem` at orders two and three;
* **`brickworkBound_three_iff`**: on three sites, for any `q`, `t` and `c ≥ 0`, the bound `‖E_even E_odd − G‖ ≤ c` is
  equivalent to the gap `1 − c` of the path Hamiltonian;
* **`isGreatest_pathGapAt_three`**: on three sites, if `c` is the norm of `E_even E_odd − G`, then the gap of the path
  Hamiltonian is `1 − c`. The hypothesis is that one of the two edge twirls differs from `G`; it holds for `q ≥ 2` and
  `t ≥ 2` (`exists_edgeTwirl_ne_globalTwirl`);
* **`qubitGapTheorem_of_brickwork`**, **`qubitPathGapTheorem_of_brickwork`**: `QubitBrickworkTheorem` implies
  `QubitGapTheorem` and `QubitPathGapTheorem`. `QubitBrickworkTheorem` is a hypothesis of these two results.
-/

open Matrix Rqc

noncomputable section

namespace PathGap

/-! ## The three-site bound at orders up to three -/

/-- The trace criterion at order three with exponent `1` for `q = 2`: the remainder is `12 / 100 ≤ 4 / 25`. -/
theorem traceCriterion_two_three : TraceCriterion 2 3 1 := by
  refine ⟨invGram 2, invGram_mul le_rfl, ?_⟩
  rw [pow_one, pow_one, trace_transfer_three le_rfl]
  norm_num [Nat.choose, Nat.factorial, overlapSq]

/-- **For `q = 2` the three-site bound holds at every order `t ≤ 3`.** -/
theorem threeSiteBound_two {t : ℕ} (ht : t ≤ 3) : ThreeSiteBound 2 t := by
  have h3 : ThreeSiteBound 2 3 :=
    threeSiteBound_of_traceCriterion le_rfl le_rfl (by norm_num) traceCriterion_two_three
  have h2 : ThreeSiteBound 2 2 := threeSiteBound_of_succ one_le_two h3
  have h1 : ThreeSiteBound 2 1 := threeSiteBound_of_succ one_le_two h2
  interval_cases t
  · exact threeSiteBound_of_succ one_le_two h1
  · exact h1
  · exact h2
  · exact h3

/-! ## The value -/

theorem two_mul_overlap_two : 2 * overlap 2 = 4 / 5 := by
  norm_num [overlap]

/-- Except for `n = 3` and `t ≥ 4`, `qubitCos n t` is `2 overlap(2) cos (π / n)`. -/
theorem qubitCos_of_not {n t : ℕ} (h : ¬(n = 3 ∧ 4 ≤ t)) : qubitCos n t = 2 * overlap 2 * Real.cos (Real.pi / n) := by
  rw [qubitCos, ite_eq_right h, two_mul_overlap_two]

theorem qubitCos_three {t : ℕ} (ht : 4 ≤ t) : qubitCos 3 t = 1 / 2 := ite_eq_left ⟨rfl, ht⟩

theorem qubitCos_nonneg {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : 0 ≤ qubitCos n t := by
  by_cases h : n = 3 ∧ 4 ≤ t
  · rw [qubitCos, ite_eq_left h]
    norm_num
  · have h' := two_mul_cos_path_nonneg (N := n - 1) (by omega) (overlap_nonneg 2)
    rw [qubitCos_of_not h]
    rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h'

theorem qubitCos_le (n t : ℕ) : qubitCos n t ≤ 4 / 5 := by
  rw [qubitCos]
  split_ifs
  · norm_num
  · linarith only [Real.cos_le_one (Real.pi / n)]

/-! ## Orders two and three -/

/-- **The brickwork norm for qubits at orders two and three.** -/
theorem qubitBrickwork_low {t n : ℕ} (ht : 2 ≤ t) (ht3 : t ≤ 3) (hn : 2 ≤ n) :
    IsLeast {c : ℝ | 0 ≤ c ∧ BrickworkBound 2 t n c} (qubitCos n t) := by
  have hv := qubitCos_of_not (n := n) (t := t) (by omega)
  refine ⟨⟨qubitCos_nonneg hn t, ?_⟩, fun c hc => ?_⟩
  · rw [hv]
    exact brickworkChainTheorem 2 t le_rfl (threeSiteBound_two ht3) n hn
  · have h := sharpTheorem 2 t n le_rfl ht hn _ (pathGapAt_of_brickworkBound hc.1 hc.2)
    linarith only [h, hv]

/-- **The gap of the path Hamiltonian for qubits at orders two and three.** -/
theorem qubitGap_low {t n : ℕ} (ht : 2 ≤ t) (ht3 : t ≤ 3) (hn : 2 ≤ n) :
    IsGreatest {Δ : ℝ | PathGapAt 2 t n Δ} (1 - qubitCos n t) := by
  rw [qubitCos_of_not (by omega)]
  exact ⟨chainTheorem 2 t le_rfl (threeSiteBound_two ht3) n hn, fun Δ hΔ => sharpTheorem 2 t n le_rfl ht hn Δ hΔ⟩

/-- **The path gap for qubits at orders two and three is `1/5`.** -/
theorem pathGap_two_low {k : ℕ} (hk : 2 ≤ k) (hk3 : k ≤ 3) : pathGap 2 k = 1 / 5 := by
  rw [pathGapValue 2 k le_rfl hk fun t _ htk => threeSiteBound_two (htk.trans hk3)]
  norm_num

/-! ## Three sites: the gap and the brickwork norm -/

section ThreeSites

variable {q t : ℕ}

/-- On three sites the layer of the even edges is the edge `(0, 1)`. -/
theorem layerTwirl_three_zero (X : Op 3 q t) : layerTwirl q t 3 0 X = edgeTwirl q t (n := 3) 0 X := by
  have h : (List.finRange (3 - 1)).filter (fun i => i.1 % 2 = 0) = [0] := by decide
  rw [layerTwirl, h]
  rfl

/-- On three sites the layer of the odd edges is the edge `(1, 2)`. -/
theorem layerTwirl_three_one (X : Op 3 q t) : layerTwirl q t 3 1 X = edgeTwirl q t (n := 3) 1 X := by
  have h : (List.finRange (3 - 1)).filter (fun i => i.1 % 2 = 1) = [1] := by decide
  rw [layerTwirl, h]
  rfl

/-- The gap inequality on three sites as an inequality for the two edge twirls. -/
theorem pathGapAt_three_iff {Δ : ℝ} : PathGapAt q t 3 Δ ↔ ∀ X : Op 3 q t,
    Δ * hsRe X (X - globalTwirlL q t 3 X) ≤
      hsRe X (X - edgeTwirlL q t (n := 3) 0 X) + hsRe X (X - edgeTwirlL q t (n := 3) 1 X) :=
  forall_congr' fun X => by
    rw [← Fin.sum_univ_two (fun i : Fin 2 => hsRe X (X - edgeTwirlL q t (n := 3) i X))]
    rfl

/-- An edge twirl fixes every operator that the global twirl fixes. -/
theorem edgeTwirlL_eq_self_of_globalTwirlL {n : ℕ} (i : Fin (n - 1)) {X : Op n q t} (h : globalTwirlL q t n X = X) :
    edgeTwirlL q t i X = X := by
  have h' := edgeTwirl_globalTwirl q t i X
  rwa [← globalTwirlL_apply, h] at h'

/-- **On three sites `‖E_even E_odd − G‖ ≤ c` is equivalent to the gap `1 − c`**, for every `c ≥ 0`. -/
theorem brickworkBound_three_iff {c : ℝ} (hc : 0 ≤ c) : BrickworkBound q t 3 c ↔ PathGapAt q t 3 (1 - c) := by
  refine ⟨pathGapAt_of_brickworkBound hc, fun h X => ?_⟩
  rw [layerTwirl_three_one, layerTwirl_three_zero]
  exact hs_norm_le_of_two_layer_gap (isHSProjection_edgeTwirlL q t (n := 3) 0)
    (isHSProjection_edgeTwirlL q t (n := 3) 1) (isHSProjection_globalTwirlL q t 3)
    (fun Y hY => ⟨edgeTwirlL_eq_self_of_globalTwirlL _ hY, edgeTwirlL_eq_self_of_globalTwirlL _ hY⟩) hc
    (pathGapAt_three_iff.1 h) X

/-- If one of the two edge twirls on three sites differs from the global twirl, then the gap is at most `1`. -/
theorem le_one_of_pathGapAt_three (hne : ∃ (i : Fin (3 - 1)) (X : Op 3 q t), edgeTwirl q t i X ≠ globalTwirl q t 3 X)
    {Δ : ℝ} (h : PathGapAt q t 3 Δ) : Δ ≤ 1 := by
  have h' := pathGapAt_three_iff.1 h
  have p := isHSProjection_edgeTwirlL q t (n := 3)
  have hG := isHSProjection_globalTwirlL q t 3
  obtain ⟨i, X, hX⟩ := hne
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with hi | hi
  · subst hi
    exact hs_two_layer_gap_le_one (p 0) (p 1) hG (fun Y hY => edgeTwirlL_eq_self_of_globalTwirlL _ hY) h' ⟨X, hX⟩
  · subst hi
    exact hs_two_layer_gap_le_one (p 1) (p 0) hG (fun Y hY => edgeTwirlL_eq_self_of_globalTwirlL _ hY)
      (fun Y => (h' Y).trans_eq (add_comm _ _)) ⟨X, hX⟩

/-- **On three sites the gap is `1 − c`, where `c` is the norm of `E_even E_odd − G`.** The hypothesis `hne` says that
the two edge twirls are not both equal to the global twirl. -/
theorem isGreatest_pathGapAt_three
    (hne : ∃ (i : Fin (3 - 1)) (X : Op 3 q t), edgeTwirl q t i X ≠ globalTwirl q t 3 X) {c : ℝ}
    (h : IsLeast {c : ℝ | 0 ≤ c ∧ BrickworkBound q t 3 c} c) : IsGreatest {Δ : ℝ | PathGapAt q t 3 Δ} (1 - c) := by
  refine ⟨pathGapAt_of_brickworkBound h.1.1 h.1.2, fun Δ hΔ => ?_⟩
  have h1 := le_one_of_pathGapAt_three hne hΔ
  have h2 : c ≤ 1 - Δ := h.2 ⟨by linarith only [h1],
    (brickworkBound_three_iff (by linarith only [h1])).2 (by rw [sub_sub_cancel]; exact hΔ)⟩
  linarith only [h2]

/-- For `q ≥ 2` and `t ≥ 2` the two edge twirls on three sites are not both equal to the global twirl. -/
theorem exists_edgeTwirl_ne_globalTwirl (hq : 2 ≤ q) (ht : 2 ≤ t) :
    ∃ (i : Fin (3 - 1)) (X : Op 3 q t), edgeTwirl q t i X ≠ globalTwirl q t 3 X := by
  by_contra! hne
  -- otherwise the constant `2` satisfies the gap inequality
  have h2 : PathGapAt q t 3 2 := pathGapAt_three_iff.2 fun X => by
    rw [edgeTwirlL_apply, edgeTwirlL_apply, hne 0 X, hne 1 X, globalTwirlL_apply, two_mul]
  have h := sharpTheorem q t 3 hq ht (by norm_num) 2 h2
  have h0 := two_mul_cos_path_nonneg (N := 2) (by norm_num) (overlap_nonneg q)
  have hN : ((2 : ℕ) : ℝ) + 1 = (3 : ℕ) := by norm_num
  rw [hN] at h0
  linarith only [h, h0]

end ThreeSites

/-! ## The reduction to the brickwork norm -/

/-- For qubits, `t ≥ 2` and `n ≥ 2`, the value of the brickwork norm gives the value of the gap. -/
theorem qubitGap_of_brickwork {t n : ℕ} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsLeast {c : ℝ | 0 ≤ c ∧ BrickworkBound 2 t n c} (qubitCos n t)) :
    IsGreatest {Δ : ℝ | PathGapAt 2 t n Δ} (1 - qubitCos n t) := by
  by_cases h3 : n = 3 ∧ 4 ≤ t
  · obtain ⟨rfl, -⟩ := h3
    exact isGreatest_pathGapAt_three (exists_edgeTwirl_ne_globalTwirl le_rfl ht) h
  · refine ⟨pathGapAt_of_brickworkBound h.1.1 h.1.2, fun Δ hΔ => ?_⟩
    rw [qubitCos_of_not h3]
    exact sharpTheorem 2 t n le_rfl ht hn Δ hΔ

/-- For qubits and `k ≥ 2`, the bounds `‖E_even E_odd − G‖ ≤ qubitCos n t` for `4 ≤ t ≤ k` and `n ≥ 2` give the value
`1/5` of the path gap of order `k`. Orders `t ≤ 3` need no hypothesis. -/
theorem pathGap_two_of_brickworkBound {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ t, 4 ≤ t → t ≤ k → ∀ n, 2 ≤ n → BrickworkBound 2 t n (qubitCos n t)) : pathGap 2 k = 1 / 5 := by
  have e : 1 - 2 * overlap 2 = 1 / 5 := by
    rw [two_mul_overlap_two]
    norm_num
  refine IsGreatest.csSup_eq ⟨fun t _ htk n hn => ?_, fun Δ hΔ => ?_⟩
  · have hb : BrickworkBound 2 t n (qubitCos n t) := by
      rcases Nat.lt_or_ge t 4 with h4 | h4
      · rw [qubitCos_of_not (by omega)]
        exact brickworkChainTheorem 2 t le_rfl (threeSiteBound_two (by omega)) n hn
      · exact h t h4 htk n hn
    refine (pathGapAt_of_brickworkBound (qubitCos_nonneg hn t) hb).mono ?_
    linarith only [qubitCos_le n t]
  · rw [← e]
    exact le_one_sub_two_overlap le_rfl fun n hn => hΔ 2 one_le_two hk n hn

/-- **`QubitBrickworkTheorem` implies `QubitGapTheorem`.** -/
theorem qubitGapTheorem_of_brickwork (h : QubitBrickworkTheorem) : QubitGapTheorem :=
  fun t n ht hn => qubitGap_of_brickwork ht hn (h t n ht hn)

/-- **`QubitBrickworkTheorem` implies `QubitPathGapTheorem`.** -/
theorem qubitPathGapTheorem_of_brickwork (h : QubitBrickworkTheorem) : QubitPathGapTheorem :=
  fun _ hk => pathGap_two_of_brickworkBound hk fun t ht _ n hn => (h t n (by omega) hn).1.2

end PathGap

end
