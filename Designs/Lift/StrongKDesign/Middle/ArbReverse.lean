import StrongKDesign.Middle.ArbBase
import StrongDesign.StrongAssembly
import StrongKDesign.ArbProof
import StrongKDesign.Brickwork.Middle.Reduction

/-!
# Reversed `g`-sweeps and the mirror half of `MiddleGSweep`

Brief `Notes/plans/ARB_BRIEF.md`, track T3. The reverse of a `g`-sweep is a `g`-sweep: the gate graph is unchanged
(`gateGraph_reverse`), and reversing the list swaps the counts of later and earlier touching gates. So the mirror
half of `MiddleGSweep` (`StrongKDesign/Hyp.lean`) is the forward entropy bound applied to `rev W` and the reversed
schedule, as for brickwork (`middleBrickwork_of_entropy`).

## Main results

* `isGSweep_reverse`: `IsGSweep g B → IsGSweep g B.reverse`;
* `hasWindowsL_reverse`: windows of a reversed list;
* `middleGSweep_of_entropy`: `MiddleGSweep` from the forward entropy bound `EntropyLe` for every schedule with
  `N θ` windows that are `g`-sweeps.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ}

/-- The reverse of a `g`-sweep is a `g`-sweep. -/
theorem isGSweep_reverse {B : List (Edge n)} (h : IsGSweep g B) : IsGSweep g B.reverse := by
  refine ⟨isWindow_reverse h.1, fun i => ?_⟩
  have hl : B.reverse.length = B.length := List.length_reverse
  let e : Fin B.reverse.length ≃ Fin B.length := (finCongr hl).trans Fin.revPerm
  have he : ∀ j, (e j).1 = B.length - 1 - j.1 := fun j => by
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
    omega
  have hget : ∀ j, B.reverse.get j = B.get (e j) := fun j => by
    simp only [List.get_eq_getElem, List.getElem_reverse, he]
  have hlt : ∀ a b : Fin B.reverse.length, a < b ↔ e b < e a := fun a b => by
    rw [Fin.lt_def, Fin.lt_def, he, he]
    have := a.2
    have := b.2
    omega
  have key : ∀ (P : Fin B.length → Prop) [DecidablePred P],
      (Finset.univ.filter fun j => P (e j)).card = (Finset.univ.filter P).card := by
    intro P _
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  obtain ⟨h1, h2⟩ := h.2 (e i)
  refine ⟨le_of_eq_of_le ?_ h2, le_of_eq_of_le ?_ h1⟩
  · rw [← key fun j0 => j0 < e i ∧ Touches (B.get (e i)) (B.get j0)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, hlt]
  · rw [← key fun j0 => e i < j0 ∧ Touches (B.get (e i)) (B.get j0)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, hlt]

/-- Reversing a list with `R` windows satisfying a reversal-closed `P` gives a list with `R` such windows. -/
theorem hasWindowsL_reverse {l : List (Edge n)} {R : ℕ} {P : List (Edge n) → Prop}
    (hP : ∀ B, P B → P B.reverse) (h : HasWindowsL l R P) : HasWindowsL l.reverse R P :=
  Grid.HW_reverse hP R l h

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

end StrongKDesign
