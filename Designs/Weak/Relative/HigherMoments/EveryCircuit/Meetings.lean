import Designs.Weak.Relative.HigherMoments.EveryCircuit.SmallSets
import Designs.Weak.Relative.HigherMoments.OneCopy.OneGate

/-!
# Two waiting ends meet at a gate

In the proof for every fixed circuit, comparisons of pairs of sites are carried through the circuit. A gate `{x, y}`
between two waiting sites removes both from the comparisons. There are three cases: `x` and `y` are the two ends of one
comparison; `x` belongs to a comparison `{x, r}` that has to be bounded and `y` to one, `{y, r'}`, that is known to be
small; both comparisons are known to be small. In the last two cases a comparison of `r` with `r'` is left.

The sites need not be averaged, and the four sites `x`, `y`, `r`, `r'` are different.

## Main results

* **`gate_ends_eq`**: `P (L + V_{x,y})^r P = L^r P`.
* **`exists_end_middle_le`**: `P (L + V_{x,r})^τ (L + V_{y,r'})^(-s) P ≤ C (L + V_{r,r'})^τ P`, if `s ≥ c τ`. The
  exponent `τ` is kept.
* **`exists_middle_middle_le`**: `P (L + V_{x,r})^(-s) (L + V_{y,r'})^(-s) P ≤ C (L + V_{r,r'})^(-c s) P`.

**Proofs.** Let `W = {x, y, r, r'}`. Its Casimir operator commutes with all others here and with `P`.

*End and middle.* `V_{x,r} ≤ q⁴ V_W` replaces the first factor by `(L + V_W)^τ`. The inequality for one gate
(`exists_gate_shiftRpow_le`) replaces the second by `(L + V_S)^(-s) P` with `S = {x, y, r'}`. Then
`exists_region_small_pos_le` for `U = {r, r'}` and `S`, and `P` commutes with `V_{r,r'}`.

*Middle and middle.* Call the left side `F`. By the inequality for one gate and `V ≥ 0`, `F ≤ C (L + V_{x,y,r})^(-s)`
and `F ≤ C (L + V_{x,y,r'})^(-s)`. By `exists_region_small_neg_le` for `U = {x, y, r}` and `S = {x, y, r'}` the first is
at most `C (L + V_W)^(-s) (1 + V_S)^(b s)`. So `F` is bounded by an increasing and by a decreasing function of `V_S`.
As `F` commutes with `V_W`, it is enough to bound `⟨ψ, F ψ⟩` for eigenvectors `ψ` of `V_W` with an eigenvalue `w`. Let
`p` be the spectral projection to `1 + V_S ≤ (L + w)^(1/(2b))`. Then `F ≤ 2 p F p + 2 (1 - p) F (1 - p)`, and both terms
are at most `C (L + w)^(-s/(2b))`. Finally `V_{r,r'} ≤ q⁴ V_W`. (An inequality between logarithms alone would not be
enough, because the exponential function is not operator monotone. Here everything is compared with a function of `V_W`,
which commutes with `F`.)
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow)

/-- **Two ends of one comparison meet**: the factor becomes a number. -/
theorem gate_ends_eq {q : ℕ} (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L) {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (x y : Fin n) (r : ℝ) :
    hsCLM (regionCE t 0 α {x, y}) * shiftRpow L (regionV q t α {x, y}) r * hsCLM (regionCE t 0 α {x, y}) =
      (L ^ r) • hsCLM (regionCE t 0 α {x, y}) := by
  sorry

/-- **An end meets the middle of a path.** -/
theorem exists_end_middle_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) :
    ∃ C c s₀ : ℝ, 1 ≤ C ∧ 1 ≤ c ∧ 0 < s₀ ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {x y r r' : Fin n},
      [x, y, r, r'].Nodup → ∀ τ s : ℝ, 0 ≤ τ → c * τ ≤ s → s ≤ s₀ →
        hsCLM (regionCE t 0 α {x, y}) * (shiftRpow L (regionV q t α {x, r}) τ *
            shiftRpow L (regionV q t α {y, r'}) (-s)) * hsCLM (regionCE t 0 α {x, y}) ≤
          C • (shiftRpow L (regionV q t α {r, r'}) τ * hsCLM (regionCE t 0 α {x, y})) := by
  sorry

/-- **Two middle parts of a path meet.** The new exponent is a fixed fraction of the old one. -/
theorem exists_middle_middle_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) :
    ∃ C c s₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < s₀ ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {x y r r' : Fin n}, [x, y, r, r'].Nodup → ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
        hsCLM (regionCE t 0 α {x, y}) * (shiftRpow L (regionV q t α {x, r}) (-s) *
            shiftRpow L (regionV q t α {y, r'}) (-s)) * hsCLM (regionCE t 0 α {x, y}) ≤
          C • (shiftRpow L (regionV q t α {r, r'}) (-(c * s)) * hsCLM (regionCE t 0 α {x, y})) := by
  sorry

end StrongKDesign

end
