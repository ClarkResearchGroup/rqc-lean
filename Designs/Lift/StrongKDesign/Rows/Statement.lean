import StrongDesign.MeasurableStatement
import StrongKDesign.ArbStatement

/-!
# Strong `k`-designs on arbitrary architectures: the rows of TEX Corollary 10, window counts and window types

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Corollary 10; plan `Notes/plans/ANALYSIS.md`
§4(b). This file imports only Mathlib (through `StrongKDesign/ArbStatement.lean` and the Statement files of
`StrongDesign`).

Each row of TEX Corollary 10 instantiates `ArbWindowsK` (TEX Theorem 9, interval form) with a window type `P` whose
windows are `g`-sweeps and with the `k = 2` input `K2Windows` supplied by a proved strong 2-design theorem of
`StrongDesign` in measurable error. This file holds the data of the rows: the `k = 2` window counts and the window
types. The `k = 2` inputs are proved in `StrongKDesign/Rows/Path.lean` (`k2Windows_path`) and
`StrongKDesign/Rows/Expander.lean` (`k2Windows_expander`); brickwork sweeps are shown to be `(4D − 2)`-sweeps in
`StrongKDesign/Rows/Brick.lean`. The row statements with a hypothetical middle count (`PathRowK`, `ExpanderRowK`,
`PathStairK`, `PathBrickK`) are in `Misc/StrongKDesign/Rows/Statement.lean`.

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
