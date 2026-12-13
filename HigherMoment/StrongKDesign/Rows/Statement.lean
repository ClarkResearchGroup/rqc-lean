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

* `pathR₂`: the `k = 2` window count of the path/cycle row, TEX's Theorem 3a in the numeric form of
  `StrongDesignUniversalMeas`, `R₂ ε' = max(3.11 (n − 2) + 4.49 log(n/ε'), sameTypeCount n q ε')`. It holds on any
  architecture whose windows are `g`-sweeps.
* `expanderR₂`, `ExpanderSweep`: the `k = 2` window count of the bounded-degree expander row
  (`StrongDesignExpansionMeas`), `R₂ ε' = max(4 (1 + m0U q 1)/(cU q 1 · h) · (2 log n + log(n/ε')), sameTypeCount n q ε')`,
  and its window type, a `g`-sweep with wall-cost expansion `h`.
* `stairGate`, `stair`: the staircase `(0,1), (1,2), …, (n−2, n−1)` on the path, a `1`-sweep.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The `k = 2` window count of the path/cycle row: `max(3.11 (n − 2) + 4.49 log(n/ε'), sameTypeCount n q ε')`. -/
def pathR₂ (n q : ℕ) (ε' : ℝ) : ℝ :=
  max (3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε')) (sameTypeCount n q ε')

/-- The `k = 2` window count of the expander row:
`max(4 (1 + m0U q 1)/(cU q 1 · h) · (2 log n + log(n/ε')), sameTypeCount n q ε')`. -/
def expanderR₂ (n q : ℕ) (h ε' : ℝ) : ℝ :=
  max (4 * (1 + m0U q 1) / (cU q 1 * h) * (2 * Real.log n + Real.log (n / ε'))) (sameTypeCount n q ε')

/-- The window type of the expander row: a `g`-sweep whose wall cost at every non-absorbed set `A` is at least
`h · min(|A|, n − |A|)`. -/
def ExpanderSweep (n g : ℕ) (h : ℝ) (B : List (Edge n)) : Prop :=
  IsGSweep g B ∧ ∀ A : Finset (Fin n), ¬ Absorbed A → h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)

/-! ## A concrete path schedule -/

/-- The gate on the sites `i, i + 1` of the path `0 — 1 — ⋯ — (n − 1)`. -/
def stairGate (n : ℕ) (i : Fin (n - 1)) : Edge n :=
  ⟨(⟨i.1, by have := i.2; omega⟩, ⟨i.1 + 1, by have := i.2; omega⟩), by
    intro h; have := congrArg Fin.val h; simp at this⟩

/-- The staircase `(0,1), (1,2), …, (n−2, n−1)` on the path: a `1`-sweep. -/
def stair (n : ℕ) : List (Edge n) := List.ofFn (stairGate n)

end StrongKDesign
