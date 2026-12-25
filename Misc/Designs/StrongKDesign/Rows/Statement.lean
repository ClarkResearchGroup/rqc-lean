import Designs.Graphs.StaircaseStatement
import Designs.TwoCopies.MeasurableError.Statement
import Designs.Model.WindowsStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Designs.TwoCopies.ConflictCounts.WallCostStatement

/-!
# Strong `k`-designs on arbitrary architectures: the rows of TEX Corollary 10, statements (superseded)

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Corollary 10; plan `Notes/plans/ANALYSIS.md`
§4(b). This file imports only Mathlib (through the main-line Statement file `Designs/Graphs/StaircaseStatement.lean`,
which defines the staircase `stair`). The proofs are in `Misc/Designs/StrongKDesign/Rows/Proof.lean`.

Each row instantiates `ArbWindowsK` (TEX Theorem 9, interval form) with a window type `P` whose windows are
`g`-sweeps and with the `k = 2` input `K2Windows` supplied by a proved strong 2-design theorem of `StrongDesign` in
measurable error. The count is in windows; `k − 1` blocks `L` of `⌈R₂ ε_L⌉₊` windows and `k − 2` blocks `M` of
`N θ` windows. Constants as in `Misc/Designs/StrongKDesign/ArbStatement.lean`: `ε_L = kEpsL κ ε k η`, `θ = kTheta κ ε k`.

These rows are special cases of `ArbWindowsK` combined with the `k = 2` inputs `k2Windows_path`
(`Misc/Designs/StrongKDesign/Rows/Path.lean`) and `k2Windows_expander` (`Misc/Designs/StrongKDesign/Graph/Rows/Expander.lean`). They are
superseded by `WindowsKDesign` (`Results/Strong/Additive/HigherMoments/Criteria.lean`), which has no
hypothesis on the middle.

## Main definitions

* `pathR₂`, `expanderR₂`: the `k = 2` window counts of the two rows.
* `ExpanderSweep n g h`: the window type of the expander row, a `g`-sweep with wall-cost expansion `h`.

## Main statements

* `PathRowK` (row "path / cycle"): the `k = 2` input is
  `StrongDesignUniversalMeas`, `R₂ ε' = (16 ⌊n/2⌋ + 18 log(2n/ε'))/log 2`. It holds on any
  architecture whose windows are `g`-sweeps. On a path or an even cycle a brickwork sweep (two layers) is a
  `2`-sweep of depth 2 (TEX `(g, τ) = (2, 2)`; an odd cycle needs three layers), so the leading term is
  `(k − 1) · 11.6 n` windows.
* `PathStairK`: `PathRowK` for a concrete schedule, `R` staircases `(0,1), (1,2), …, (n−2, n−1)` on the path
  (`stair`, a `1`-sweep). It shows that the window hypothesis of `PathRowK` is met by actual circuits.
* `PathBrickK`: `PathRowK` for brickwork on the path, counted in brickwork sweeps (pairs of layers), each a `2`-sweep.
* `ExpanderRowK` (row "bounded-degree expander"): the windows are `g`-sweeps with wall-cost expansion `h`
  (block criterion), `R₂ ε' = (16 (1 + log n)/h + 18 log(2n/ε'))/log 2`.

All are conditional on `MiddleGSweep n q k g N η` (TEX Theorem 7), a hypothesis of the statements. TEX
Proposition 6 (`OneSidedSandwich n q j`), which the proofs use at the levels `3 ≤ j ≤ k`, is proved for all
`n, q, j` (`oneSidedSandwich`, `Misc/Designs/StrongKDesign/Sandwich/Assembly3.lean`) and is not a hypothesis.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Window counts and window types -/

/-- The `k = 2` window count of the path/cycle row: `(16 ⌊n/2⌋ + 18 log(2n/ε'))/log 2`. -/
def pathR₂ (n _q : ℕ) (ε' : ℝ) : ℝ :=
  (16 * ((n / 2 : ℕ) : ℝ) + 18 * Real.log (2 * n / ε')) / Real.log 2

/-- The `k = 2` window count of the expander row: `(16 (1 + log n)/h + 18 log(2n/ε'))/log 2`. -/
def expanderR₂ (n _q : ℕ) (h ε' : ℝ) : ℝ :=
  (16 * ((1 + Real.log n) / h) + 18 * Real.log (2 * n / ε')) / Real.log 2

/-- The window type of the expander row: a `g`-sweep whose wall cost at every non-absorbed set `A` is at least
`h · min(|A|, n − |A|)`. -/
def ExpanderSweep (n g : ℕ) (h : ℝ) (B : List (Edge n)) : Prop :=
  IsGSweep g B ∧ ∀ A : Finset (Fin n), ¬ Absorbed A → h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)

/-! ## The rows -/

/-- TEX Corollary 10, row "path / cycle", in interval form: a schedule containing
`R ≥ (k − 1)(pathR₂ n q ε_L + 1) + (k − 2) N θ` disjoint consecutive `g`-sweeps has strong `k`-error `≤ ε`. -/
def PathRowK : Prop :=
  ∀ (n q k g : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleGSweep n q k g N η →
    0 < η (kTheta κ ε k) → HasWindows S R (IsGSweep g) →
    ((k : ℝ) - 1) * (pathR₂ n q (kEpsL κ ε k η) + 1) + ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- TEX Corollary 10, row "bounded-degree expander", in interval form: a schedule containing
`R ≥ (k − 1)(expanderR₂ n q h ε_L + 1) + (k − 2) N θ` disjoint consecutive `g`-sweeps with wall-cost expansion `h`
has strong `k`-error `≤ ε`. -/
def ExpanderRowK : Prop :=
  ∀ (n q k g : ℕ) (h κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < h → h ≤ 1 → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleGSweep n q k g N η →
    0 < η (kTheta κ ε k) → HasWindows S R (ExpanderSweep n g h) →
    ((k : ℝ) - 1) * (expanderR₂ n q h (kEpsL κ ε k η) + 1) + ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-! ## A concrete path schedule -/

/-- `PathRowK` for the concrete schedule of `R` staircases on the path (`g = 1`): `R ≥ (k − 1)(pathR₂ n q ε_L + 1)
+ (k − 2) N θ` staircases give strong `k`-error `≤ ε`. -/
def PathStairK : Prop :=
  ∀ (n q k : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleGSweep n q k 1 N η →
    0 < η (kTheta κ ε k) → List.ofFn S = (List.replicate R (stair n)).flatten →
    ((k : ℝ) - 1) * (pathR₂ n q (kEpsL κ ε k η) + 1) + ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-! ## Brickwork on the path -/

/-- `PathRowK` for brickwork on the path of `L` sites (`D = 1`; the sites are `Fin (L ^ 1)`): `2s` layers that
alternate between the two bond parities (`IsBrickOrder 1 σ`, either parity first) form `s` brickwork sweeps, each a
`2`-sweep. `s ≥ (k − 1)(pathR₂ L q ε_L + 1) + (k − 2) N θ` sweeps give strong `k`-error `≤ ε`. -/
def PathBrickK : Prop :=
  ∀ (L q k : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (σ : ℕ → Fin 1 × Fin 2) (s M : ℕ) (S : Fin M → Edge (L ^ 1)),
    2 ≤ L → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleGSweep L q k 2 N η →
    0 < η (kTheta κ ε k) → IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 (2 * s) σ →
    ((k : ℝ) - 1) * (pathR₂ L q (kEpsL κ ε k η) + 1) + ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
