import Designs.Strong.Relative.DegreeDecay.Blocks
import RqcLean.Haar.Weingarten.SiteRegions

/-!
# Intervals of a chain as regions

Links between the intervals `chainInterval n a b` of a chain of `n` sites, the averages over the gates of a brickwork
layer, and the splittings `splitReg S q` that define the Casimir operator `regionCas` and the projections `rowProj` of a
region.

## Main definition

* `IntervalDecay C a b`: on an eigenvector with eigenvalue `2^m v` of the Casimir operator of an interval of `m` qubits,
  the quadratic form of the two layers inside the interval is at most `C 2^(a m) (1 + v)^(-b)`.

## Main results

* `regionCopiesTwirl_splitReg`: the Haar average over a set of sites in the two notations;
* `chainInterval_union`, `disjoint_chainInterval`, `card_chainInterval`: intervals;
* `regionCas_edgeTwirlL_comm`: the Casimir operator of an interval commutes with the average over an edge inside it or
  disjoint from it;
* `exists_gateSplitting`: the splitting of an interval into a shorter interval and the two sites of its last edge.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten
open PathGap (Op edgeTwirlL)

variable {n q t : ℕ}

/-- **The bound for one interval of a qubit chain**, with the other sites as spectators. The interval `[s, s + m)`
starts at an even site. If `X` is an operator on `j` copies and an eigenvector of the Casimir operator of the interval
with eigenvalue `2^m v`, then `⟨X, T X⟩ ≤ C 2^(a m) (1 + v)^(-b) ⟨X, X⟩`, where `T = L₀ L₁ L₀` for the two layers of
gates inside the interval. -/
def IntervalDecay (C a b : ℝ) : Prop :=
  ∀ n j s m : ℕ, Even s → 2 ≤ m → s + m ≤ n → ∀ v : ℝ, 0 ≤ v → ∀ X : Op n 2 j,
    regionCas (splitReg (chainInterval n s (s + m)) 2) X = (((2 : ℝ) ^ m * v : ℝ) : ℂ) • X →
      hsRe X (intervalSandwich 2 j n s (s + m) X) ≤ C * ((2 : ℝ) ^ m) ^ a * (1 + v) ^ (-b) * hsRe X X

theorem regionCopiesTwirl_splitReg (q t : ℕ) (S : Finset (Fin n)) :
    regionCopiesTwirl (t := t) (splitReg S q) = PathGap.regionTwirl q t S := by
  sorry

theorem disjoint_chainInterval {a b c d : ℕ} (h : b ≤ c) : Disjoint (chainInterval n a b) (chainInterval n c d) := by
  sorry

theorem chainInterval_union {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    chainInterval n a b ∪ chainInterval n b c = chainInterval n a c := by
  sorry

theorem card_chainInterval {a b : ℕ} (hb : b ≤ n) : (chainInterval n a b).card = b - a := by
  sorry

/-- The Casimir operator of an interval commutes with the average over an edge inside it or disjoint from it. -/
theorem regionCas_edgeTwirlL_comm {a b : ℕ} (hb : b ≤ n) {e : Fin (n - 1)}
    (he : (a ≤ e.1 ∧ e.1 + 1 < b) ∨ e.1 + 1 < a ∨ b ≤ e.1) (X : Op n q t) :
    regionCas (splitReg (chainInterval n a b) q) (edgeTwirlL q t e X) =
      edgeTwirlL q t e (regionCas (splitReg (chainInterval n a b) q) X) := by
  sorry

/-- **The last edge of an interval.** The sites `[s, s + i + 1)` split into `[s, s + i - 1)` and the two sites of the
edge `(s + i - 1, s + i)`. The four clauses identify the matrices on `[s, s + i - 1)`, on `[s, s + i)` and on
`[s, s + i + 1)`, and the gates on the edge. -/
theorem exists_gateSplitting {s i : ℕ} (hi : 1 ≤ i) (h : s + i < n) :
    ∃ (e : Reg n q ≃ (SiteReg (chainInterval n s (s + i - 1)) q × (Fin q × Fin q)) ×
        CompReg (chainInterval n s (s + i + 1)) q)
      (f : (SiteReg (chainInterval n s (s + i - 1)) q × Fin q) ≃ SiteReg (chainInterval n s (s + i)) q)
      (f' : (SiteReg (chainInterval n s (s + i - 1)) q × (Fin q × Fin q)) ≃ SiteReg (chainInterval n s (s + i + 1)) q),
      (∀ M, embFst (nestEquiv e (Equiv.refl _)) M = embFst (splitReg (chainInterval n s (s + i - 1)) q) M) ∧
      (∀ M, embFst (nestEquiv e (Equiv.prodAssoc _ (Fin q) (Fin q)).symm) (M.submatrix f f) =
        embFst (splitReg (chainInterval n s (s + i)) q) M) ∧
      (∀ M, embFst e (M.submatrix f' f') = embFst (splitReg (chainInterval n s (s + i + 1)) q) M) ∧
      ∀ u, embFst e (embSnd (Equiv.refl _) u) = PathGap.gateAt ⟨s + i - 1, by omega⟩ u := by
  sorry

end StrongKDesign

end
