import Misc.Designs.StrongKDesign.Recursion
import Misc.Designs.StrongKDesign.Hyp

/-!
# Strong `k`-designs: the interval layout

Plan `Notes/plans/ANALYSIS.md` §2.1 (E1), TEX (`Notes/02_12_strong_designs_brickwork_arbitrary.tex`) Theorem 8.
The circuit is a sequence of blocks in firing order, `L₀ M₁ L₂ M₃ … L_{2k−4}` (`2k − 3` blocks; even indices are
`L` blocks, odd indices are `M` blocks). Nothing here depends on the architecture: a block is any schedule
(`Seg n`), so the results apply to brickwork in any dimension and to any other gate pattern.

Every run of `2r − 3` consecutive blocks that starts (and ends) at an `L` block has strong `r`-error at most
`ε_r` (`interval_sErrLe`, by induction on `r`). The step from `r − 1` to `r` is `sErrLe_level`: the run is the
first two blocks `L M` followed by an `(r−1)`-run, and also an `(r−1)`-run followed by the last two blocks `M L`.
The inputs are: each `L` block has strong 2-error at most `ε_2`, and each pair `L M` (resp. `M L`) has parallel
forward error `a→_k ≤ θ` (resp. for its inverse law), as TEX Theorem 7 provides; and TEX Proposition 6 as the
hypothesis `OneSidedSandwich`.

## Main definitions

* `run B i j`: the concatenation of the blocks `B i, B (i+1), …, B (i+j−1)`, in firing order.

## Main results

* `interval_sErrLe`: the induction, for an arbitrary sequence of accuracies `e`.
* `interval_ladder`: the full circuit `run B 0 (2k − 3)` has `s_k ≤ ε`, with the ladder `ε_{r−1} = ε_r²/κ`,
  `κ ≥ 136`, `ε_2 = ladder κ ε (k − 2)` and `θ = ladder κ ε (k − 3) / 2`.
* `interval_gSweep`: the same with the middle inputs supplied by `MiddleGSweep` (TEX Theorem 7): each `L` block has
  `m ≤ η θ` and each `M` block contains `N θ` disjoint `g`-sweeps.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Runs of blocks -/

/-- The run of `j` consecutive blocks `B i, …, B (i + j − 1)`, in firing order. -/
def run (B : ℕ → Seg n) (i : ℕ) : ℕ → Seg n
  | 0 => Seg.nil
  | j + 1 => (run B i j).cat (B (i + j))

theorem run_add (B : ℕ → Seg n) (i j l : ℕ) : run B i (j + l) = (run B i j).cat (run B (i + j) l) := by
  induction l with
  | zero => simp [run, Seg.cat_nil]
  | succ l ih =>
    show run B i ((j + l) + 1) = (run B i j).cat ((run B (i + j) l).cat (B (i + j + l)))
    rw [run, ih, Seg.cat_assoc, Nat.add_assoc]

theorem run_one (B : ℕ → Seg n) (i : ℕ) : run B i 1 = B i := by
  simp [run, Seg.nil_cat]

theorem run_two (B : ℕ → Seg n) (i : ℕ) : run B i 2 = (B i).cat (B (i + 1)) := by
  show (run B i 1).cat (B (i + 1)) = _
  rw [run_one]

/-! ## The induction -/

/-- The interval layout, for arbitrary accuracies `e m` (the accuracy of runs of `2m + 1` blocks, i.e. of level
`r = m + 2`). The blocks `B 0, …, B (N − 1)` are used. -/
theorem interval_sErrLe {k N : ℕ} (B : ℕ → Seg n) (e : ℕ → ℝ) (θ : ℝ)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j)
    (hL : ∀ i, 2 * i < N → SErrLe (lawAvg (q := q) (B (2 * i)).2) 2 (e 0))
    (hW : ∀ i, 2 * i + 2 < N → AFwdLe (lawAvg (q := q) ((B (2 * i)).cat (B (2 * i + 1))).2) k θ)
    (hW' : ∀ i, 2 * i + 2 < N → AFwdLe (lawInvAvg (q := q) ((B (2 * i + 1)).cat (B (2 * i + 2))).2) k θ)
    (he : ∀ m, m + 3 ≤ k → θ + 2 * e m + 4 * Real.sqrt (2 * e m) ≤ e (m + 1)) :
    ∀ m, m + 2 ≤ k → ∀ i, 2 * i + 2 * m + 1 ≤ N →
      SErrLe (lawAvg (q := q) (run B (2 * i) (2 * m + 1)).2) (m + 2) (e m) := by
  intro m
  induction m with
  | zero =>
    intro _ i hi
    rw [show 2 * 0 + 1 = 1 from rfl, run_one]
    exact hL i (by omega)
  | succ m ih =>
    intro hm i hi
    have hm' : m + 2 ≤ k := by omega
    have hk1 : m + 3 - 1 = m + 2 := by omega
    have h₁ : run B (2 * i) (2 * (m + 1) + 1) =
        (Seg.nil.cat ((B (2 * i)).cat (B (2 * i + 1)))).cat (run B (2 * (i + 1)) (2 * m + 1)) := by
      rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by ring, run_add, run_two, Seg.nil_cat,
        show 2 * i + 2 = 2 * (i + 1) by ring]
    have h₂ : run B (2 * i) (2 * (m + 1) + 1) =
        ((run B (2 * i) (2 * m + 1)).cat ((B (2 * (i + m) + 1)).cat (B (2 * (i + m) + 2)))).cat Seg.nil := by
      rw [Seg.cat_nil, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, run_add, run_two,
        show 2 * i + (2 * m + 1) = 2 * (i + m) + 1 by ring]
    refine sErrLe_mono (sErrLe_level (k := m + 3) (by omega) (hOS _ (by omega) hm) _ _ _ _ _ h₁ h₂
      ?_ ?_ ?_ ?_) (he m hm)
    · rw [hk1]; exact ih hm' (i + 1) (by omega)
    · exact aFwdLe_mono_k (hW i (by omega)) hm
    · rw [hk1]; exact ih hm' i (by omega)
    · exact aFwdLe_mono_k (hW' (i + m) (by omega)) hm

/-! ## With the accuracy ladder -/

/-- The interval layout with the ladder `ε_{r−1} = ε_r²/κ`, `κ ≥ 136`. The circuit is the `2k − 3` blocks
`run B 0 (2k − 3)`. Inputs: each `L` block (even index) has strong 2-error at most `ε_2 = ladder κ ε (k − 2)`;
each pair `L M` has `a→_k ≤ θ` and each pair `M L` has `a→_k ≤ θ` for its inverse law, with
`θ = ladder κ ε (k − 3) / 2 = ε_3 / 2`. Then the circuit has strong `k`-error at most `ε`. -/
theorem interval_ladder {k : ℕ} (hk : 2 ≤ k) {κ ε : ℝ} (hκ : 136 ≤ κ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (B : ℕ → Seg n)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j)
    (hL : ∀ i, 2 * i < 2 * k - 3 → SErrLe (lawAvg (q := q) (B (2 * i)).2) 2 (ladder κ ε (k - 2)))
    (hW : ∀ i, 2 * i + 2 < 2 * k - 3 →
      AFwdLe (lawAvg (q := q) ((B (2 * i)).cat (B (2 * i + 1))).2) k (ladder κ ε (k - 3) / 2))
    (hW' : ∀ i, 2 * i + 2 < 2 * k - 3 →
      AFwdLe (lawInvAvg (q := q) ((B (2 * i + 1)).cat (B (2 * i + 2))).2) k (ladder κ ε (k - 3) / 2)) :
    SErrLe (lawAvg (q := q) (run B 0 (2 * k - 3)).2) k ε := by
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  have h := interval_sErrLe (N := 2 * k - 3) B (fun m => ladder κ ε (k - 2 - m)) (ladder κ ε (k - 3) / 2) hOS
    (by simpa using hL) hW hW' ?_ (k - 2) (by omega) 0 (by omega)
  · rw [show 2 * 0 = 0 from rfl, show 2 * (k - 2) + 1 = 2 * k - 3 by omega,
      show k - 2 + 2 = k by omega, show k - 2 - (k - 2) = 0 by omega, ladder_zero] at h
    exact h
  · intro m hm
    have hj : k - 2 - m = (k - 2 - (m + 1)) + 1 := by omega
    show _ ≤ ladder κ ε (k - 2 - (m + 1))
    rw [hj, ladder_succ]
    refine ladder_step_le_of_le hκ (ladder_nonneg (by linarith) hε0 _) (ladder_le_one hκ1 hε0 hε1 _) ?_
    have := ladder_antitone hκ1 hε0 hε1 (show k - 2 - (m + 1) ≤ k - 3 by omega)
    linarith

/-- The interval layout with the middle inputs from TEX Theorem 7 (`MiddleGSweep`): each `L` block (even index)
has strong 2-error at most `ladder κ ε (k − 2)` and `m ≤ η θ`, and each `M` block (odd index) contains `N θ`
disjoint `g`-sweeps, where `θ = ladder κ ε (k − 3) / 2`. Then the circuit `run B 0 (2k − 3)` has strong
`k`-error at most `ε`. -/
theorem interval_gSweep {k g : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) {κ ε : ℝ}
    (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {Nf : ℝ → ℕ} {η : ℝ → ℝ}
    (hMid : MiddleGSweep n q k g Nf η) (B : ℕ → Seg n)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j)
    (hL : ∀ i, 2 * i < 2 * k - 3 → SErrLe (lawAvg (q := q) (B (2 * i)).2) 2 (ladder κ ε (k - 2)))
    (hLm : ∀ i, 2 * i < 2 * k - 3 → MErrLe (q := q) (B (2 * i)).2 (η (ladder κ ε (k - 3) / 2)))
    (hM : ∀ i, 2 * i + 1 < 2 * k - 3 → HasWindows (B (2 * i + 1)).2 (Nf (ladder κ ε (k - 3) / 2)) (IsGSweep g)) :
    SErrLe (lawAvg (q := q) (run B 0 (2 * k - 3)).2) k ε := by
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  have hθ0 : 0 < ladder κ ε (k - 3) / 2 := by
    have := ladder_pos (by linarith : (0 : ℝ) < κ) hε0 (k - 3); linarith
  have hθ1 : ladder κ ε (k - 3) / 2 ≤ 1 / 2 := by
    have := ladder_le_one hκ1 hε0.le hε1 (k - 3); linarith
  refine interval_ladder hk hκ hε0.le hε1 B hOS hL (fun i hi => ?_) (fun i hi => ?_)
  · exact (hMid hn hq hg _ hθ0 hθ1 _ _ (B (2 * i)).2 (B (2 * i + 1)).2 (hLm i (by omega))
      (hM i (by omega))).1
  · have hL' := hLm (i + 1) (by omega)
    rw [show 2 * (i + 1) = 2 * i + 2 by ring] at hL'
    exact (hMid hn hq hg _ hθ0 hθ1 _ _ (B (2 * i + 2)).2 (B (2 * i + 1)).2 hL' (hM i (by omega))).2

end StrongKDesign
