import Designs.Graphs.GridDBrick
import Designs.Model.MiddleStatement
import Designs.Model.MiddleWinStatement
import Designs.KCopies.Averages.EntropyToError
import Designs.KCopies.Averages.GateRules
import Designs.Graphs.ReverseSweeps

/-!
# The `(1,1)` error of a reversed random circuit

The law of the reversed gate list `rev W` is the inverse law of `W`, and `MErrLe` bounds the `(1,1)` error for the law
and for its inverse. So a bound for `W` is a bound for `rev W`. This gives the mirror half (`W` reversed, then the
schedule reversed) of the middle statements from the forward half; see `Designs/Graphs/ReverseSweeps.lean`. The corresponding
reduction for brickwork, `middleBrickwork_of_entropy`, is in
`Misc/Designs/StrongKDesign/Brickwork/Middle/Reduction.lean`.

## Main results

* `mErrLe_rev`: `MErrLe W ε → MErrLe (rev W) ε`.
* `middleWinAt_of_entropy`: `MiddleWinAt` from the forward entropy bound `EntropyLe`, for a window class closed under
  reversal.
* `middleGSweep_of_entropy`: `MiddleGSweep` from the forward entropy bound `EntropyLe` for every schedule with
  `N θ` windows that are `g`-sweeps.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The law of `rev W` is the inverse law of `W` and conversely, so `m(ν_{rev W}) = m(ν_W)`. -/
theorem mErrLe_rev {L : ℕ} {W : Fin L → Edge n} {ε : ℝ} (h : MErrLe (q := q) W ε) : MErrLe (q := q) (rev W) ε := by
  refine ⟨?_, ?_⟩
  · rw [← lawInvAvg_eq_lawAvg_rev]; exact h.2
  · rw [lawInvAvg_eq_lawAvg_rev, show rev (rev W) = W from funext fun k => by simp [rev]]; exact h.1

/-! ## The mirror half -/

section Mirror

variable {k g : ℕ}

/-- **`MiddleWinAt` from the forward entropy bound.** For a reversal-closed window class `Pw`: if for every gate
list `l` with `N` windows in `Pw`, every seed `W` with `m(ν_W) ≤ η` and every sector `p + p' ≤ k`, the channel
"the gates of `W`, then `l`" satisfies `D(Φρ‖E Φρ) ≤ 2θ²`, then `MiddleWinAt n q k Pw θ N η`. The mirror half is
the forward bound for `rev W` and the reversed schedule. -/
theorem middleWinAt_of_entropy {Pw : List (Edge n) → Prop} (hrev : ∀ B, Pw B → Pw B.reverse) {θ : ℝ}
    (hθ : 0 ≤ θ) {N : ℕ} {η : ℝ}
    (h : ∀ l : List (Edge n), HasWindowsL l N Pw → ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W η →
      ∀ p p', p + p' ≤ k → EntropyLe n q p p' (List.ofFn W ++ l) θ) :
    MiddleWinAt n q k Pw θ N η := by
  intro a b W T hW hT
  have hT' : HasWindowsL (List.ofFn T) N Pw := (hasWindows_iff T N Pw).1 hT
  refine middle_of_Drel W T k hθ (fun p p' hpp => ?_) (fun p p' hpp => ?_)
  · exact h _ hT' a W hW p p' hpp
  · have hW' : (List.ofFn W).reverse = List.ofFn (rev W) := (ofFn_comp_rev' W).symm
    rw [hW']
    exact h _ (hasWindowsL_reverse hrev hT') a (rev W) (mErrLe_rev hW) p p' hpp

/-- **`MiddleGSweep` from the forward entropy bound.** Suppose that for `2 ≤ n`, `2 ≤ q`, `1 ≤ g`, `0 < θ ≤ 1/2`,
every gate list `l` with `N θ` windows that are `g`-sweeps, every `W` with `m(ν_W) ≤ η θ` and every sector
`p + p' ≤ k`, the channel "the gates of `W`, then `l`" satisfies `D(Φρ‖E Φρ) ≤ 2θ²`. Then
`MiddleGSweep n q k g N η`. The mirror half is the forward bound for `rev W` and the reversed schedule. -/
theorem middleGSweep_of_entropy (N : ℝ → ℕ) (η : ℝ → ℝ)
    (h : 2 ≤ n → 2 ≤ q → 1 ≤ g → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
      ∀ l : List (Edge n), HasWindowsL l (N θ) (IsGSweep g) →
      ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W (η θ) →
      ∀ p p', p + p' ≤ k → EntropyLe n q p p' (List.ofFn W ++ l) θ) :
    MiddleGSweep n q k g N η := by
  intro hn hq hg θ hθ hθ2 a b W T hW hT
  refine middle_of_Drel W T k hθ.le (fun p p' hpp => ?_) (fun p p' hpp => ?_)
  · exact h hn hq hg θ hθ hθ2 _ hT a W hW p p' hpp
  · have hW' : (List.ofFn W).reverse = List.ofFn (rev W) := (ofFn_comp_rev' W).symm
    rw [hW']
    exact h hn hq hg θ hθ hθ2 _ (hasWindowsL_reverse (fun B hB => isGSweep_reverse hB) hT) a (rev W)
      (mErrLe_rev hW) p p' hpp

end Mirror

end StrongKDesign
