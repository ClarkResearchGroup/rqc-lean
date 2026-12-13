import StrongKDesign.Rows.Statement

/-!
# Strong `k`-designs on arbitrary architectures: the rows of TEX Corollary 10, statements (superseded)

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Corollary 10; plan `Notes/plans/ANALYSIS.md`
§4(b). This file imports only Mathlib (through the main-line Statement file `StrongKDesign/Rows/Statement.lean`,
which keeps the window counts `pathR₂`, `expanderR₂`, the window type `ExpanderSweep` and the staircase `stair`).
The proofs are in `Misc/StrongKDesign/Rows/Proof.lean`.

Each row instantiates `ArbWindowsK` (TEX Theorem 9, interval form) with a window type `P` whose windows are
`g`-sweeps and with the `k = 2` input `K2Windows` supplied by a proved strong 2-design theorem of `StrongDesign` in
measurable error. The count is in windows; `k − 1` blocks `L` of `⌈R₂ ε_L⌉₊` windows and `k − 2` blocks `M` of
`N θ` windows. Constants as in `StrongKDesign/ArbStatement.lean`: `ε_L = kEpsL κ ε k η`, `θ = kTheta κ ε k`.

These rows are special cases of `ArbWindowsK` combined with the main-line `k = 2` inputs `k2Windows_path`
(`StrongKDesign/Rows/Path.lean`) and `k2Windows_expander` (`StrongKDesign/Rows/Expander.lean`); with the middle
count supplied explicitly they are superseded by `ArbWindowsKGapP` (`StrongKDesign/ArbGapPinchStatement.lean`).

## Main statements

* `PathRowK` (row "path / cycle"): the `k = 2` input is TEX's Theorem 3a in the numeric form of
  `StrongDesignUniversalMeas`, `R₂ ε' = max(3.11 (n − 2) + 4.49 log(n/ε'), sameTypeCount n q ε')`. It holds on any
  architecture whose windows are `g`-sweeps. On a path or an even cycle a brickwork sweep (two layers) is a
  `2`-sweep of depth 2 (TEX `(g, τ) = (2, 2)`; an odd cycle needs three layers), so the leading term is
  `(k − 1) · 3.11 n` windows.
* `PathStairK`: `PathRowK` for a concrete schedule, `R` staircases `(0,1), (1,2), …, (n−2, n−1)` on the path
  (`stair`, a `1`-sweep). It shows that the window hypothesis of `PathRowK` is met by actual circuits.
* `PathBrickK`: `PathRowK` for brickwork on the path, counted in brickwork sweeps (pairs of layers), each a `2`-sweep.
* `ExpanderRowK` (row "bounded-degree expander"): the windows are `g`-sweeps with wall-cost expansion `h`
  (`StrongDesignExpansionMeas`), `R₂ ε' = max(4 (1 + m0U q 1)/(cU q 1 · h) · (2 log n + log(n/ε')), sameTypeCount n q ε')`.

All are conditional on `MiddleGSweep n q k g N η` (TEX Theorem 7), a hypothesis of the statements. TEX
Proposition 6 (`OneSidedSandwich n q j`), which the proofs use at the levels `3 ≤ j ≤ k`, is proved for all
`n, q, j` (`oneSidedSandwich`, `StrongKDesign/Sandwich/Assembly3.lean`) and is not a hypothesis.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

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
