import Designs.Strong.Additive.HigherMoments.Criteria.Levels
import Designs.Strong.Additive.HigherMoments.Criteria.Ordinary
import Designs.Graphs.Brickwork
import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import Mathlib.Basic.Real.Basic
import Designs.Constants.Basic
import Designs.Strong.Additive.HigherMoments.Criteria.ReversedCircuit

/-!
# The middle conclusion for a window class, from the pair-removal levels

`MiddleWinAt n q k Pw θ N η` (`Designs/Model/MiddleWinStatement.lean`) is the body of `MiddleGSweep` at one
`θ`, for a class `Pw` of windows instead of all `g`-sweeps. This file is the interface for bounds that hold for a
window class `Pw ⊆ IsGSweep g` closed under reversal: it assembles the middle conclusion from a count `N₀` after
which the ordinary sectors (`p = 0` or `p' = 0`) and the `Q` sectors are within `midTmin k θ`, and from an abstract
coherence step `CohStep` of rate `a` (`Levels.lean`). The pair-removal levels then cost
`midJ k · lvlN a k θ` further windows.

## Main results

* `exists_sweepSeq_of`: a list with `R ≥ 1` windows in `Pw` is `x ++ S.list R` for a `SweepSeq` whose windows are
  all in `Pw`;
* `middleWinAt_of_entropy`: `MiddleWinAt` from the forward entropy bound (the mirror half by reversal);
* `MiddleWinAt.mono`: monotone in the window count and the seed accuracy;
* `MiddleGSweep.middleWinAt`: `MiddleGSweep` gives `MiddleWinAt` for every class of `g`-sweeps;
* **`middleWinAt_of_levels`**: `MiddleWinAt n q k Pw θ (N₀ + midJ k · lvlN a k θ) η` from the ordinary and `Q`
  sectors after `N₀` windows and the coherence step.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ}

/-- A gate list with `R ≥ 1` windows in a class `Pw` of `g`-sweeps is a prefix followed by the first `R` windows
(with their trailing gates) of a `SweepSeq` all of whose windows are in `Pw`. -/
theorem exists_sweepSeq_of {Pw : List (Edge n) → Prop} (hPw : ∀ B, Pw B → IsGSweep g B) {R : ℕ} (hR : 1 ≤ R)
    {l : List (Edge n)} (h : HasWindowsL l R Pw) :
    ∃ (x : List (Edge n)) (S : SweepSeq n g), l = x ++ S.list R ∧ ∀ s, Pw (S.win s) := by
  obtain ⟨W, Bw, hB, rfl⟩ := h
  let Bn : ℕ → List (Edge n) := fun s => Bw ⟨min s (R - 1), by omega⟩
  let Wn : ℕ → List (Edge n) := fun s => if hs : s < R then W ⟨s + 1, by omega⟩ else []
  let S : SweepSeq n g := ⟨Bn, Wn, fun s => hPw _ (hB _)⟩
  have key : ∀ m, S.list m = (List.ofFn fun k : Fin m => Bn k ++ Wn k).flatten := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [SweepSeq.list_succ, ih, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil, List.append_nil]
      rfl
  refine ⟨W 0, S, ?_, fun s => hB ⟨min s (R - 1), by omega⟩⟩
  rw [key R]
  congr 3
  funext j
  have hj := j.2
  have e1 : Bn j = Bw j := by
    simp only [Bn]
    congr 1
    exact Fin.ext (by simp only; omega)
  have e2 : Wn j = W j.succ := by
    simp only [Wn, hj, dite_true]
    rfl
  rw [e1, e2]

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

/-- `MiddleWinAt` is monotone: more windows and a more accurate seed. -/
theorem MiddleWinAt.mono {Pw : List (Edge n) → Prop} {θ : ℝ} {N N' : ℕ} {η η' : ℝ}
    (h : MiddleWinAt n q k Pw θ N η) (hN : N ≤ N') (hη : η' ≤ η) : MiddleWinAt n q k Pw θ N' η' :=
  fun a b W T hW hT => h a b W T (mErrLe_mono hW hη)
    ((hasWindows_iff T N Pw).2 (hasWindowsL_le ((hasWindows_iff T N' Pw).1 hT) hN))

/-- `MiddleGSweep` gives the middle conclusion for every class of `g`-sweeps, at every admissible `θ`. -/
theorem MiddleGSweep.middleWinAt {N : ℝ → ℕ} {η : ℝ → ℝ} (h : MiddleGSweep n q k g N η) (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hg : 1 ≤ g) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {Pw : List (Edge n) → Prop}
    (hPw : ∀ B, Pw B → IsGSweep g B) : MiddleWinAt n q k Pw θ (N θ) (η θ) :=
  fun a b W T hW hT => h hn hq hg θ hθ hθ2 a b W T hW
    ((hasWindows_iff T (N θ) (IsGSweep g)).2 (hasWindowsL_mono ((hasWindows_iff T (N θ) Pw).1 hT) hPw))

/-- **Middle theorem from the levels, for a window class `Pw` and a count `N₀` of the ordinary and `Q` part.**
Let `Pw` be a reversal-closed class of `g`-sweeps, `0 < θ ≤ 1/2`, `a ≥ 0`, `N₀ ≥ 1`. Suppose that for every seed
`W` with `m(ν_W) ≤ η` and every `SweepSeq` `S` with windows in `Pw`, from window `N₀` on: the ordinary sectors
(`hord`) and the `Q` sectors (`hQ`) of the list `W ++ S.list s` are within `midTmin k θ`, and every mixed sector
satisfies the coherence step with rate `a` and error `midTmin k θ` (`hcoh`). Then
`MiddleWinAt n q k Pw θ (N₀ + midJ k · lvlN a k θ) η`. -/
theorem middleWinAt_of_levels {Pw : List (Edge n) → Prop} (hPw : ∀ B, Pw B → IsGSweep g B)
    (hrev : ∀ B, Pw B → Pw B.reverse) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {a η : ℝ} (ha : 0 ≤ a) {N₀ : ℕ}
    (hN₀ : 1 ≤ N₀)
    (hord : ∀ (b : ℕ) (W : Fin b → Edge n), MErrLe (q := q) W η → ∀ S : SweepSeq n g, (∀ s, Pw (S.win s)) →
      ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s →
        SecLe n q p p' (List.ofFn W ++ S.list s) (midTmin k θ))
    (hQ : ∀ (b : ℕ) (W : Fin b → Edge n), MErrLe (q := q) W η → ∀ S : SweepSeq n g, (∀ s, Pw (S.win s)) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → QSecLe n q r r' (List.ofFn W ++ S.list s) (midTmin k θ))
    (hcoh : ∀ (b : ℕ) (W : Fin b → Edge n), MErrLe (q := q) W η → ∀ S : SweepSeq n g, (∀ s, Pw (S.win s)) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s →
        CohStep n q r r' a (List.ofFn W ++ S.list s) (S.win s) (midTmin k θ)) :
    MiddleWinAt n q k Pw θ (N₀ + midJ k * lvlN a k θ) η := by
  refine middleWinAt_of_entropy hrev hθ.le fun l hl b W hW p p' hpk => ?_
  obtain ⟨x, S, rfl, hS⟩ := exists_sweepSeq_of hPw (by omega : 1 ≤ N₀ + midJ k * lvlN a k θ) hl
  have hl' : List.ofFn W ++ (x ++ S.list (N₀ + midJ k * lvlN a k θ)) =
      List.ofFn (cat W x.get) ++ S.list (N₀ + midJ k * lvlN a k θ) := by
    rw [show List.ofFn (cat W x.get) = List.ofFn W ++ List.ofFn x.get from List.ofFn_fin_append W x.get,
      List.ofFn_get, List.append_assoc]
  rw [hl']
  have hW' : MErrLe (q := q) (cat W x.get) η := mErrLe_cat_right W x.get hW
  have hT : midTmin k θ ≤ 2 * θ ^ 2 := midTmin_le_midT hθ
  by_cases hs : p = 0 ∨ p' = 0
  · exact (hord _ (cat W x.get) hW' S hS p p' hs hpk _ (by omega)).mono hT
  · exact entropyLe_mixed_of_cohStep ha hθ hθ2 _ S (hord _ (cat W x.get) hW' S hS)
      (hQ _ (cat W x.get) hW' S hS) (hcoh _ (cat W x.get) hW' S hS) (by omega) (by omega) hpk le_rfl

end StrongKDesign

end
