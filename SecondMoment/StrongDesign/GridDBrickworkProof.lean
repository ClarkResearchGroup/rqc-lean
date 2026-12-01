import StrongDesign.GridDProof

/-!
# Brickwork on a `D`-dimensional grid in depth: proof

Proofs of `GridDBrickworkDepth`, `GridDBrickworkDepthMeas` and `GridDBrickworkDepthLower` (`GridDStatement.lean`)
from the window and lightcone results of `GridDProof.lean`.

## Main results

* `StrongDesign.GridDBrick.gridDAdj_brickGate`, `StrongDesign.GridDBrick.brickLayer_pairwise`: a brickwork gate is a
  grid edge, and the gates of one layer are pairwise disjoint; so brickwork of depth `T` is layered of depth `T`.
* `StrongDesign.GridDBrick.isGridDWindow_period`: under `IsBrickOrder`, the `2D` layers `2Dk, …, 2Dk + 2D − 1` form a
  `D`-grid window (the grid edge `{x, x + L^i}` is in the layer of type `(i, digit_i(x) % 2)`), so brickwork of depth
  `T` has `⌊T/(2D)⌋` windows (`hasWindows_brickwork`).
* `StrongDesign.GridDBrick.depth_bound`: `T ≥ 2D (432 D³ L + 97 log(L^(2D)/ε) + 511)` gives
  `⌊T/(2D)⌋ ≥ 432 D³ L + 97 log(L^(2D)/ε) + 510`.
* `StrongDesign.gridDBrickworkDepth`, `StrongDesign.gridDBrickworkDepthMeas`, `StrongDesign.gridDBrickworkDepthLower`.
-/

noncomputable section

namespace StrongDesign.GridDBrick

variable {L D : ℕ}

/-! ## Gates and layers -/

theorem symm_brickGate_snd (i : Fin D) (x : Fin (L ^ D)) (h : x.1 / L ^ i.1 % L + 1 < L) :
    finFunctionFinEquiv.symm (brickGate L D i x h).1.2 =
      Function.update (finFunctionFinEquiv.symm x) i ⟨x.1 / L ^ i.1 % L + 1, h⟩ := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (finFunctionFinEquiv_update_succ i x h).symm

theorem gridDAdj_brickGate (i : Fin D) (x : Fin (L ^ D)) (h : x.1 / L ^ i.1 % L + 1 < L) :
    gridDAdj L D (brickGate L D i x h).1.1 (brickGate L D i x h).1.2 := by
  rw [GridD.gridDAdj_iff, symm_brickGate_snd]
  refine ⟨i, fun j hj => (Function.update_of_ne hj _ _).symm, Or.inl ?_⟩
  simp [brickGate, finFunctionFinEquiv_symm_apply_val]

theorem mem_brickLayer {i : Fin D} {p : Fin 2} {e : Edge (L ^ D)} (he : e ∈ brickLayer L D i p) :
    ∃ x h, x.1 / L ^ i.1 % L % 2 = p.1 ∧ e = brickGate L D i x h := by
  unfold brickLayer at he
  rw [List.mem_filterMap] at he
  obtain ⟨x, -, hx⟩ := he
  by_cases hc : x.1 / L ^ i.1 % L % 2 = p.1 ∧ x.1 / L ^ i.1 % L + 1 < L
  · rw [dite_eq_left hc] at hx
    exact ⟨x, hc.2, hc.1, (Option.some_inj.1 hx).symm⟩
  · rw [dite_eq_right hc] at hx
    cases hx

theorem brickGate_mem {i : Fin D} {p : Fin 2} {x : Fin (L ^ D)} (hp : x.1 / L ^ i.1 % L % 2 = p.1)
    (h : x.1 / L ^ i.1 % L + 1 < L) : brickGate L D i x h ∈ brickLayer L D i p := by
  unfold brickLayer
  rw [List.mem_filterMap]
  exact ⟨x, List.mem_finRange x, by rw [dite_eq_left ⟨hp, h⟩]⟩

theorem digit_add {i x : ℕ} (h : x / L ^ i % L + 1 < L) : (x + L ^ i) / L ^ i % L = x / L ^ i % L + 1 := by
  have hp : 0 < L ^ i := pow_pos (by omega) _
  rw [Nat.add_div_right _ hp, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt h]

theorem brickGate_disjoint {i : Fin D} {p : Fin 2} {x x' : Fin (L ^ D)} (hxx : x < x')
    (hp : x.1 / L ^ i.1 % L % 2 = p.1) (h : x.1 / L ^ i.1 % L + 1 < L)
    (hp' : x'.1 / L ^ i.1 % L % 2 = p.1) (h' : x'.1 / L ^ i.1 % L + 1 < L) :
    GateDisjoint (brickGate L D i x h) (brickGate L D i x' h') := by
  have hlt : x.1 < x'.1 := hxx
  have hpar : x.1 + L ^ i.1 ≠ x'.1 := by
    intro he
    have := digit_add (i := i.1) h
    rw [he] at this
    omega
  unfold GateDisjoint brickGate
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> have := congrArg Fin.val he <;> simp only at this <;> omega

theorem brickLayer_pairwise (i : Fin D) (p : Fin 2) : (brickLayer L D i p).Pairwise GateDisjoint := by
  unfold brickLayer
  refine (List.pairwise_lt_finRange _).filterMap _ ?_
  intro x x' hxx b hb b' hb'
  by_cases hc : x.1 / L ^ i.1 % L % 2 = p.1 ∧ x.1 / L ^ i.1 % L + 1 < L
  · by_cases hc' : x'.1 / L ^ i.1 % L % 2 = p.1 ∧ x'.1 / L ^ i.1 % L + 1 < L
    · rw [dite_eq_left hc] at hb
      rw [dite_eq_left hc'] at hb'
      rw [← Option.some_inj.1 hb, ← Option.some_inj.1 hb']
      exact brickGate_disjoint hxx hc.1 hc.2 hc'.1 hc'.2
    · rw [dite_eq_right hc'] at hb'
      cases hb'
  · rw [dite_eq_right hc] at hb
    cases hb

theorem gridDAdj_of_mem_brickLayer {i : Fin D} {p : Fin 2} {e : Edge (L ^ D)} (he : e ∈ brickLayer L D i p) :
    gridDAdj L D e.1.1 e.1.2 := by
  obtain ⟨x, h, -, rfl⟩ := mem_brickLayer he
  exact gridDAdj_brickGate i x h

/-! ## Depth -/

theorem brickwork_layered {T M : ℕ} {σ : ℕ → Fin D × Fin 2} {S : Fin M → Edge (L ^ D)}
    (hS : List.ofFn S = brickwork L D T σ) : IsLayered S T := by
  refine ⟨(List.range T).map fun t => brickLayer L D (σ t).1 (σ t).2, by simp, ?_, ?_⟩
  · intro M hM
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hM
    exact brickLayer_pairwise _ _
  · rw [hS, brickwork, List.flatMap_def]

theorem gridDAdj_of_brickwork {T M : ℕ} {σ : ℕ → Fin D × Fin 2} {S : Fin M → Edge (L ^ D)}
    (hS : List.ofFn S = brickwork L D T σ) (k : Fin M) : gridDAdj L D (S k).1.1 (S k).1.2 := by
  have hk : S k ∈ brickwork L D T σ := by rw [← hS]; simp
  unfold brickwork at hk
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 hk
  exact gridDAdj_of_mem_brickLayer ht

/-! ## Windows -/

theorem order_periodic {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (t : ℕ) :
    ∀ m, σ (t + 2 * D * m) = σ t
  | 0 => by simp
  | m + 1 => by
    rw [show t + 2 * D * (m + 1) = t + 2 * D * m + 2 * D by ring, hσ.1, order_periodic hσ t m]

/-- The `2D` layers of period `k`. -/
def period (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (k : ℕ) : List (Edge (L ^ D)) :=
  (List.range' (2 * D * k) (2 * D)).flatMap fun t => brickLayer L D (σ t).1 (σ t).2

theorem exists_gate_period {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (k : ℕ) {x y : Fin (L ^ D)}
    {i : Fin D} (hj : ∀ j, j ≠ i → finFunctionFinEquiv.symm x j = finFunctionFinEquiv.symm y j)
    (hs : (finFunctionFinEquiv.symm x i).1 + 1 = (finFunctionFinEquiv.symm y i).1) :
    ∃ e ∈ period L D σ k, edgeSym e = s(x, y) := by
  have hy := (finFunctionFinEquiv.symm y i).2
  rw [finFunctionFinEquiv_symm_apply_val] at hy
  rw [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val] at hs
  have h : x.1 / L ^ i.1 % L + 1 < L := by omega
  have hye : y = (brickGate L D i x h).1.2 := by
    apply finFunctionFinEquiv.symm.injective
    rw [symm_brickGate_snd]
    funext j
    by_cases hji : j = i
    · subst hji
      apply Fin.ext
      simp only [Function.update_self, finFunctionFinEquiv_symm_apply_val]
      omega
    · rw [Function.update_of_ne hji, hj j hji]
  obtain ⟨t, ht, hta⟩ := hσ.2 (i, ⟨x.1 / L ^ i.1 % L % 2, by omega⟩)
  refine ⟨brickGate L D i x h, ?_, by rw [hye]; rfl⟩
  unfold period
  rw [List.mem_flatMap]
  refine ⟨t + 2 * D * k, ?_, ?_⟩
  · rw [List.mem_range'_1]
    omega
  · rw [order_periodic hσ, hta]
    exact brickGate_mem rfl h

theorem isGridDWindow_period {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (k : ℕ) :
    IsGridDWindow L D (period L D σ k) := by
  refine ⟨fun e he => ?_, fun x y hxy => ?_⟩
  · unfold period at he
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 he
    exact gridDAdj_of_mem_brickLayer ht
  · obtain ⟨i, hj, hs | hs⟩ := (GridD.gridDAdj_iff x y).1 hxy
    · exact exists_gate_period hσ k hj hs
    · obtain ⟨e, he, hes⟩ := exists_gate_period hσ k (fun j hji => (hj j hji).symm) hs
      exact ⟨e, he, hes.trans (Sym2.eq_swap)⟩

theorem hw_brick {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) : ∀ (R k T' : ℕ), 2 * D * R ≤ T' →
    Grid.HW ((List.range' (2 * D * k) T').flatMap fun t => brickLayer L D (σ t).1 (σ t).2) R
      (IsGridDWindow L D)
  | 0, k, T', _ => ⟨fun _ => (List.range' (2 * D * k) T').flatMap fun t => brickLayer L D (σ t).1 (σ t).2,
      Fin.elim0, fun k => k.elim0, by simp⟩
  | R + 1, k, T', hT => by
    have h1 : 2 * D * (R + 1) = 2 * D * R + 2 * D := by ring
    refine Grid.HW_succ.2 ⟨[], period L D σ k, _, ?_, isGridDWindow_period hσ k,
      hw_brick hσ R (k + 1) (T' - 2 * D) (by omega)⟩
    conv_lhs => rw [show T' = 2 * D + (T' - 2 * D) by omega]
    rw [← List.range'_append, List.flatMap_append, period,
      List.nil_append, show 2 * D * k + 1 * (2 * D) = 2 * D * (k + 1) by ring]

theorem hasWindows_brickwork {T M : ℕ} {σ : ℕ → Fin D × Fin 2} {S : Fin M → Edge (L ^ D)}
    (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ) :
    HasWindows S (T / (2 * D)) (IsGridDWindow L D) := by
  have := hw_brick (L := L) hσ (T / (2 * D)) 0 T (Nat.mul_div_le T (2 * D))
  rw [Nat.mul_zero, ← List.range_eq_range'] at this
  show Grid.HW _ _ _
  rw [hS]
  exact this

/-! ## Arithmetic -/

theorem depth_bound (hD : 1 ≤ D) {T : ℕ} {ε : ℝ}
    (hT : 864 * (D : ℝ) ^ 4 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T) :
    432 * (D : ℝ) ^ 3 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ ((T / (2 * D) : ℕ) : ℝ) := by
  have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  have h2 : (T : ℝ) < 2 * D * (((T / (2 * D) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set R : ℝ := ((T / (2 * D) : ℕ) : ℝ)
  set thr : ℝ := 432 * (D : ℝ) ^ 3 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510
  have he : 864 * (D : ℝ) ^ 4 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D =
      2 * D * (thr + 1) := by
    simp only [thr]
    ring
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_left (show R + 1 < thr + 1 by linarith) (show (0 : ℝ) < 2 * D by linarith)
  linarith

end StrongDesign.GridDBrick

namespace StrongDesign

open GridDBrick

/-- `D`-dimensional brickwork in depth: `T ≥ 864 D⁴ L + 194 D log(L^(2D)/ε) + 1022 D` gives `τ(S), τ(S^rev) ≤ ε`. -/
theorem gridDBrickworkDepth : GridDBrickworkDepth := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT
  exact gridDBrickwork L D q M (T / (2 * D)) S ε hD hL hq hε hε1 (hasWindows_brickwork hσ hS) (depth_bound hD hT)

/-- `D`-dimensional brickwork in depth, in measurable error. -/
theorem gridDBrickworkDepthMeas : GridDBrickworkDepthMeas := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT
  exact gridDBrickworkMeas L D q M (T / (2 * D)) S ε hD hL hq hε hε1 (hasWindows_brickwork hσ hS)
    (depth_bound hD hT)

/-- Brickwork of depth `T < D (L − 1)` gives `τ(S), τ(S^rev) ≥ 1 − q^{−2}`. -/
theorem gridDBrickworkDepthLower : GridDBrickworkDepthLower := by
  intro L D q T M _ σ S hq hS hT
  exact gridDLightcone L D q M T S hq (gridDAdj_of_brickwork hS) (brickwork_layered hS) hT

end StrongDesign
