import StrongKDesign.Interval
import StrongKDesign.BrickworkStatement

/-!
# Strong `k`-designs from `D`-dimensional brickwork: the block decomposition

Brickwork of depth `T` is cut into the interval layout of `StrongKDesign/Interval.lean`. Under a periodic layer
order (`IsBrickOrder`) every block that starts at a multiple of `2D` layers is again brickwork in the same order
(`brickwork_add`, `brickwork_shift`), so all `L` blocks are `brickwork L D (2D s_L) σ` and all `M` blocks are
`brickwork L D (2D s_M) σ`. The `L` blocks get `s_2 ≤ ε_L` and `m ≤ ε_L` from `brickworkDepth_k2`
(`StrongKDesign/Bridge2.lean`), and the pairs `L M`, `M L` get `a→_k ≤ θ` from the hypothesis `MiddleBrickwork`.

## Main definitions

* `brickSeg L D T σ`: brickwork of depth `T` as a segment.
* `blocks L D σ sL sM`: the blocks `L₀ M₁ L₂ …`: even blocks have `s_L` sweeps, odd blocks `s_M` sweeps.

## Main results

* `seg_eq_iff`, `ofFn_seg_cat`: segments are equal iff their gate lists are; the gate list of `s.cat t` is the
  concatenation.
* `brickwork_add`, `brickwork_shift`: brickwork of depth `a + b` is brickwork of depth `a` followed by brickwork of
  depth `b` in the shifted order, which is the same order when `a` is a multiple of `2D`.
* `ofFn_run_blocks`: the first `j` blocks are brickwork of `⌈j/2⌉ s_L + ⌊j/2⌋ s_M` sweeps.
* `brickwork_kDesign_blocks`: the theorem with explicit block sizes `s_L`, `s_M`: if
  `s_L ≥ 78 D² L + 97 log(L^(2D)/ε_L) + 511`, `s_M ≥ N θ` and `T ≥ 2D ((k − 1) s_L + (k − 2) s_M)`, brickwork of
  depth `T` has strong `k`-error `≤ ε` (with `ε_L = min(ladder κ ε (k − 2), η θ)`, `θ = ladder κ ε (k − 3) / 2`).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Segments as gate lists -/

theorem seg_eq_iff {s t : Seg n} : s = t ↔ List.ofFn s.2 = List.ofFn t.2 := by
  obtain ⟨a, S⟩ := s
  obtain ⟨b, T⟩ := t
  exact List.ofFn_inj'.symm

theorem ofFn_seg_cat (s t : Seg n) : List.ofFn (s.cat t).2 = List.ofFn s.2 ++ List.ofFn t.2 :=
  List.ofFn_fin_append _ _

theorem mErrLe_mono {a : ℕ} {S : Fin a → Edge n} {ε ε' : ℝ} (h : MErrLe (q := q) S ε) (hε : ε ≤ ε') :
    MErrLe (q := q) S ε' :=
  ⟨fun α Ω _ _ _ t => (h.1 α Ω t).trans hε, fun α Ω _ _ _ t => (h.2 α Ω t).trans hε⟩

/-! ## Brickwork splits into brickwork -/

variable {L D : ℕ}

theorem brickwork_add (a b : ℕ) (σ : ℕ → Fin D × Fin 2) :
    brickwork L D (a + b) σ = brickwork L D a σ ++ brickwork L D b (fun t => σ (a + t)) := by
  simp only [brickwork, List.range_add, List.flatMap_append, List.flatMap_map]

theorem brickwork_shift {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (m : ℕ) :
    (fun t => σ (2 * D * m + t)) = σ := by
  funext t
  rw [Nat.add_comm]
  exact GridDBrick.order_periodic hσ t m

/-- Brickwork of depth `T` as a segment. -/
def brickSeg (L D T : ℕ) (σ : ℕ → Fin D × Fin 2) : Seg (L ^ D) :=
  ⟨(brickwork L D T σ).length, (brickwork L D T σ).get⟩

theorem ofFn_brickSeg (T : ℕ) (σ : ℕ → Fin D × Fin 2) : List.ofFn (brickSeg L D T σ).2 = brickwork L D T σ :=
  List.ofFn_get _

/-- The blocks of the interval layout: block `i` is brickwork of `s_L` sweeps for even `i` (an `L` block) and of
`s_M` sweeps for odd `i` (an `M` block). -/
def blocks (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (sL sM : ℕ) (i : ℕ) : Seg (L ^ D) :=
  if i % 2 = 0 then brickSeg L D (2 * D * sL) σ else brickSeg L D (2 * D * sM) σ

theorem blocks_even (σ : ℕ → Fin D × Fin 2) (sL sM i : ℕ) :
    blocks L D σ sL sM (2 * i) = brickSeg L D (2 * D * sL) σ := by
  simp only [blocks, show 2 * i % 2 = 0 by omega, ↓reduceIte]

theorem blocks_odd (σ : ℕ → Fin D × Fin 2) (sL sM i : ℕ) :
    blocks L D σ sL sM (2 * i + 1) = brickSeg L D (2 * D * sM) σ := by
  simp only [blocks, show (2 * i + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]

theorem ofFn_blocks (σ : ℕ → Fin D × Fin 2) (sL sM i : ℕ) :
    List.ofFn (blocks L D σ sL sM i).2 =
      if i % 2 = 0 then brickwork L D (2 * D * sL) σ else brickwork L D (2 * D * sM) σ := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [blocks_even, ofFn_brickSeg]
    simp only [show 2 * m % 2 = 0 by omega, ↓reduceIte]
  · rw [blocks_odd, ofFn_brickSeg]
    simp only [show (2 * m + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]

/-- The first `j` blocks are brickwork of `⌈j/2⌉ s_L + ⌊j/2⌋ s_M` sweeps. -/
theorem ofFn_run_blocks {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (sL sM : ℕ) (j : ℕ) :
    List.ofFn (run (blocks L D σ sL sM) 0 j).2 = brickwork L D (2 * D * ((j + 1) / 2 * sL + j / 2 * sM)) σ := by
  induction j with
  | zero => simp [run, Seg.nil, brickwork]
  | succ j ih =>
    rw [run, ofFn_seg_cat, ih, ofFn_blocks, Nat.zero_add]
    split_ifs with hj
    · have h1 : (j + 1 + 1) / 2 = (j + 1) / 2 + 1 := by omega
      have h2 : (j + 1) / 2 = j / 2 := by omega
      rw [show 2 * D * ((j + 1 + 1) / 2 * sL + (j + 1) / 2 * sM) =
          2 * D * ((j + 1) / 2 * sL + j / 2 * sM) + 2 * D * sL by rw [h1, h2]; ring,
        brickwork_add, brickwork_shift hσ]
    · have h1 : (j + 1 + 1) / 2 = (j + 1) / 2 := by omega
      have h2 : (j + 1) / 2 = j / 2 + 1 := by omega
      rw [show 2 * D * ((j + 1 + 1) / 2 * sL + (j + 1) / 2 * sM) =
          2 * D * ((j + 1) / 2 * sL + j / 2 * sM) + 2 * D * sM by rw [h1, h2]; ring,
        brickwork_add, brickwork_shift hσ]

/-! ## The theorem with explicit block sizes -/

/-- The `L` blocks: `s_L ≥ 78 D² L + 97 log(L^(2D)/ε') + 511` sweeps give `s_2 ≤ ε'` and `m ≤ ε'`. -/
theorem brickSeg_k2 (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {ε' : ℝ} (hε : 0 < ε') (hε1 : ε' ≤ 1) {sL : ℕ}
    (hsL : 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε') + 511 ≤ sL) :
    SErrLe (lawAvg (q := q) (brickSeg L D (2 * D * sL) σ).2) 2 ε' ∧
      MErrLe (q := q) (brickSeg L D (2 * D * sL) σ).2 ε' := by
  have : NeZero q := ⟨by omega⟩
  refine brickworkDepth_k2 L D q (2 * D * sL) _ σ _ ε' hD hL hq hε hε1 hσ (ofFn_brickSeg _ σ) ?_
  have hD' : (0 : ℝ) ≤ D := by positivity
  push_cast
  nlinarith only [hsL, hD']

/-- Strong `k`-designs from brickwork with explicit block sizes. With `θ = ladder κ ε (k − 3) / 2` and
`ε_L = min(ladder κ ε (k − 2), η θ)`: if `s_L ≥ 78 D² L + 97 log(L^(2D)/ε_L) + 511`, `s_M ≥ N θ` and the depth is
`T ≥ 2D ((k − 1) s_L + (k − 2) s_M)`, then brickwork of depth `T` has strong `k`-error at most `ε`. -/
theorem brickwork_kDesign_blocks {k T M : ℕ} (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k)
    {κ ε : ℝ} (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {N : ℝ → ℕ} {η : ℝ → ℝ}
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich (L ^ D) q j) (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (ladder κ ε (k - 3) / 2)) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {S : Fin M → Edge (L ^ D)} (hS : List.ofFn S = brickwork L D T σ) {sL sM : ℕ}
    (hsL : 78 * (D : ℝ) ^ 2 * L +
      97 * Real.log ((L : ℝ) ^ (2 * D) / min (ladder κ ε (k - 2)) (η (ladder κ ε (k - 3) / 2))) + 511 ≤ sL)
    (hsM : N (ladder κ ε (k - 3) / 2) ≤ sM) (hT : 2 * D * ((k - 1) * sL + (k - 2) * sM) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε := by
  set θ := ladder κ ε (k - 3) / 2 with hθ
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  have hθ0 : 0 < θ := by
    have := ladder_pos (by linarith : (0 : ℝ) < κ) hε0 (k - 3); linarith
  have hθ1 : θ ≤ 1 / 2 := by
    have := ladder_le_one hκ1 hε0.le hε1 (k - 3); linarith
  -- the `L` blocks
  set ε' := min (ladder κ ε (k - 2)) (η θ)
  have hε'0 : 0 < ε' := lt_min (ladder_pos (by linarith) hε0 _) hη
  have hε'1 : ε' ≤ 1 := (min_le_left _ _).trans (ladder_le_one hκ1 hε0.le hε1 _)
  have hLb := brickSeg_k2 (q := q) hD hL hq hσ hε'0 hε'1 hsL
  have hLs : SErrLe (lawAvg (q := q) (brickSeg L D (2 * D * sL) σ).2) 2 (ladder κ ε (k - 2)) :=
    sErrLe_mono hLb.1 (min_le_left _ _)
  have hLm : MErrLe (q := q) (brickSeg L D (2 * D * sL) σ).2 (η θ) := mErrLe_mono hLb.2 (min_le_right _ _)
  have hMb := hMid hD hL hq θ hθ0 hθ1 σ hσ sM hsM
  -- the circuit of the first `2k − 3` blocks
  have hrun : SErrLe (lawAvg (q := q) (run (blocks L D σ sL sM) 0 (2 * k - 3)).2) k ε := by
    refine interval_ladder (by omega) hκ hε0.le hε1 (blocks L D σ sL sM) hOS (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_)
    · rw [blocks_even]; exact hLs
    · rw [blocks_even, blocks_odd]
      exact (hMb _ _ _ _ hLm (ofFn_brickSeg _ σ)).1
    · rw [blocks_odd, show 2 * i + 2 = 2 * (i + 1) by ring, blocks_even]
      exact (hMb _ _ _ _ hLm (ofFn_brickSeg _ σ)).2
  -- the rest of the circuit fires afterwards
  set P := (k - 1) * sL + (k - 2) * sM
  have hsplit : (⟨M, S⟩ : Seg (L ^ D)) =
      (run (blocks L D σ sL sM) 0 (2 * k - 3)).cat (brickSeg L D (T - 2 * D * P) (fun t => σ (2 * D * P + t))) := by
    rw [seg_eq_iff, ofFn_seg_cat, ofFn_run_blocks hσ, ofFn_brickSeg,
      show (2 * k - 3 + 1) / 2 = k - 1 by omega, show (2 * k - 3) / 2 = k - 2 by omega, ← brickwork_add,
      Nat.add_sub_cancel' hT]
    exact hS
  show SErrLe (lawAvg (q := q) (⟨M, S⟩ : Seg (L ^ D)).2) k ε
  rw [hsplit]
  exact sErrLe_cat_right _ _ hrun

end StrongKDesign
