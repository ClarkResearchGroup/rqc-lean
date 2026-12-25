import Designs.TwoCopies.MeasurableError.Statement
import Designs.Model.WindowsStatement

/-!
# The staircase on the path: definition

This file imports only Mathlib (through `Designs/Model/WindowsStatement.lean` and the Statement files of
`StrongDesign`). The staircase is a concrete schedule on the path; `Staircase.lean` proves that it is a `1`-sweep. The
rows of TEX Corollary 10 (`Notes/02_12_strong_designs_brickwork_arbitrary.tex`), with their window counts and window
types, are in `Misc/Designs/StrongKDesign/Rows/Statement.lean`.

## Main definitions

* `stairGate`, `stair`: the staircase `(0,1), (1,2), …, (n−2, n−1)` on the path, a `1`-sweep.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## A concrete path schedule -/

/-- The gate on the sites `i, i + 1` of the path `0 — 1 — ⋯ — (n − 1)`. -/
def stairGate (n : ℕ) (i : Fin (n - 1)) : Edge n :=
  ⟨(⟨i.1, by have := i.2; omega⟩, ⟨i.1 + 1, by have := i.2; omega⟩), by
    intro h; have := congrArg Fin.val h; simp at this⟩

/-- The staircase `(0,1), (1,2), …, (n−2, n−1)` on the path: a `1`-sweep. -/
def stair (n : ℕ) : List (Edge n) := List.ofFn (stairGate n)

end StrongKDesign
