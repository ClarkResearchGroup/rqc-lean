import Designs.Model.Windows
import Designs.Operational.AdditiveFromRelative
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Weak.ConnectedBlocks.Statement
import Designs.Weak.Relative.SecondMoments.SharpWindows.Design

/-!
# Additive error of every circuit, by the number of connected blocks

Proof of `AdditiveDesignConnectedBlocks` (`Statement.lean`). The circuit `S` followed by its reversal has twice as many
connected blocks as `S`, because a reversed block connects the same sites. With `2 R` blocks it has relative error `ε²`
(`relativeDesignSharpWindows`), and this gives additive error `ε` of `S` (`additiveOfRelativeCircuit`).

## Main results

* `hasWindowsL_concat`: `a` blocks followed by `b` blocks are `a + b` blocks.
* `hasWindows_append_rev`: a circuit with `R` connected blocks, followed by its reversal, has `2 R` connected blocks.
* **`additiveDesignConnectedBlocks : AdditiveDesignConnectedBlocks`**.
-/

noncomputable section

namespace StrongDesign

open Real
open StrongKDesign (HasWindowsL hasWindowsL_succ hasWindowsL_prepend hasWindows_iff)

variable {n : ℕ}

/-- A list with `a` blocks followed by a list with `b` blocks has `a + b` blocks. -/
theorem hasWindowsL_concat {P : List (Edge n) → Prop} {l' : List (Edge n)} {b : ℕ} (h' : HasWindowsL l' b P) :
    ∀ (a : ℕ) {l : List (Edge n)}, HasWindowsL l a P → HasWindowsL (l ++ l') (b + a) P
  | 0, l, _ => hasWindowsL_prepend l h'
  | a + 1, l, h => by
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    exact hasWindowsL_succ.2 ⟨x, B, y ++ l', hB, hasWindowsL_concat h' a hy, by simp only [List.append_assoc]⟩

/-- A circuit with `R` connected blocks, followed by its reversal, has `2 R` connected blocks. -/
theorem hasWindows_append_rev {L R : ℕ} {S : Fin L → Edge n} (h : HasWindows S R IsWindow) :
    HasWindows (Fin.append S (rev S)) (R + R) IsWindow := by
  rw [hasWindows_iff, List.ofFn_fin_append]
  exact hasWindowsL_concat (P := IsWindow) (hasWindows_rev_of (P := IsWindow) (fun _ => isWindow_reverse) h) R h

/-- **Every circuit, additive error**: `(log (n/ε²) + log (1 + log n)) / (2 log ((q² + 1)/(2q))) + 55` disjoint
connected blocks give additive error at most `ε` for two parallel queries to `U`. -/
theorem additiveDesignConnectedBlocks : AdditiveDesignConnectedBlocks := by
  intro n q L R S ε hq hn hε hε1 hW hR
  refine ApproxDesign.additiveOfRelativeCircuit n q L S 2 ε (by omega) hε.le ?_
  refine relativeDesignSharpWindows n q (L + L) (R + R) _ (ε ^ 2) hq hn (by positivity)
    (pow_le_one₀ hε.le hε1) (hasWindows_append_rev hW) ?_
  have h2 : (log (n / ε ^ 2) + log (1 + log n)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) =
      2 * ((log (n / ε ^ 2) + log (1 + log n)) / (2 * log (((q : ℝ) ^ 2 + 1) / (2 * q)))) := by ring
  rw [h2]
  push_cast
  linarith only [hR]

end StrongDesign
