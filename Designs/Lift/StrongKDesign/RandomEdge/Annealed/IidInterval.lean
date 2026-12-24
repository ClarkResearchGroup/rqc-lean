import StrongKDesign.Sandwich.Assembly3
import StrongKDesign.ArbProof
import StrongKDesign.RandomEdge.Annealed.Chan

/-!
# Lengths of runs of consecutive blocks

A circuit of i.i.d. gates is cut into blocks of lengths `ℓ 0, ℓ 1, …`. The law of a run of consecutive blocks depends
only on its total length `runLen ℓ i j = Σ_{t < j} ℓ (i + t)`, the number of gates of the blocks `i, …, i + j − 1`.

* `runLen_add`, `runLen_one`, `runLen_two`. The interval layout that uses them is
  `StrongKDesign/RandomEdge/Exp/IntervalW.lean`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Run lengths -/

/-- The number of gates of the `j` consecutive blocks `i, …, i + j − 1` of lengths `ℓ`. -/
def runLen (ℓ : ℕ → ℕ) (i j : ℕ) : ℕ := ∑ t ∈ Finset.range j, ℓ (i + t)

theorem runLen_add (ℓ : ℕ → ℕ) (i j l : ℕ) : runLen ℓ i (j + l) = runLen ℓ i j + runLen ℓ (i + j) l := by
  unfold runLen
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem runLen_one (ℓ : ℕ → ℕ) (i : ℕ) : runLen ℓ i 1 = ℓ i := by
  simp [runLen]

theorem runLen_two (ℓ : ℕ → ℕ) (i : ℕ) : runLen ℓ i 2 = ℓ i + ℓ (i + 1) := by
  simp [runLen, Finset.sum_range_succ]

end StrongKDesign
