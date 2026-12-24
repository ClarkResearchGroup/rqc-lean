import StrongKDesign.Defs

/-!
# Strong `k`-designs: the analytic inputs, as hypotheses

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Proposition 6 (one-sided sandwiching) and Theorem 7
(middle segments); plan `Notes/plans/ANALYSIS.md` §4(a). This file imports only Mathlib (through
`StrongKDesign/Defs.lean` and the Statement files of `StrongDesign`). Nothing is proved in this file: it holds
propositions that other files take as hypotheses or prove. Each is stated so that it is implied by the corresponding
statement of the notes; the docstrings say how. `MiddleGSweep` is proved for every `q ≥ 2`, `k ≥ 1` with the count
`NarbP` and the seed accuracy `etaArbP` (`middleGSweepGapP`, `StrongKDesign/ArbGapPinchFree.lean`). `OneSidedSandwich`
is proved for all `n, q, k` (`oneSidedSandwich`, `Misc/StrongKDesign/Sandwich/Assembly3.lean`).

## Main definitions

* `Touches`, `IsGSweep g B`: a `g`-sweep (TEX Def. 3): the gate graph of `B` is connected (`IsWindow`, a spanning
  tree), and every gate shares a site with at most `g` later and at most `g` earlier gates of `B`. Repeated
  firings of one edge are counted separately (TEX counts a run of repeats once), so this is the stronger
  condition, and the hypotheses below are weaker than TEX's. Brickwork sweeps are `(4D − 2)`-sweeps: each site
  carries at most one gate of each of the `2D` layers.
* `OneSidedSandwich n q k`: TEX Proposition 6, both parts, with the constant `η + 2δ + 4√(2δ)`.
* `MiddleGSweep n q k g N η`: TEX Theorem 7 and its mirror, for `g`-sweeps, with the sweep count `N θ` and the
  target `η θ` for `m(ν_W)` as parameters; the conclusion is `a→_k ≤ θ` (half norm).
* `MiddleBrickwork L D q k N η`: the same for `s ≥ N θ` brickwork sweeps on the box `{0..L−1}^D`; implied by
  `MiddleGSweep (L ^ D) q k (4D − 2) N η` (`StrongKDesign/Brickwork/Rows/Brick.lean`).

## Norms and the constants of the notes

All errors are in the half norm (`Defs.lean`). TEX states Proposition 6 in the full norm:
`s_full ≤ a_full + 2δ_full + 4√(2δ_full)`. With `x_full = 2 x` this reads `s ≤ a + 2δ + 4√δ` in the half norm,
which implies the form `s ≤ a + 2δ + 4√(2δ)` used here. So `OneSidedSandwich` follows from TEX Proposition 6, and
the accuracy ladder `δ = ε²/κ` of TEX applies to it verbatim.

TEX Theorem 7 gives `a→_full ≤ √(2θ_T)` from `N_k(θ_T, g)` sweeps and `m_full(ν_W) ≤ c_{k,q} θ_T²/n²`. For the half
norm target `θ` take `θ_T = 2θ²` (then `√(2θ_T)/2 = θ`); `θ ≤ 1/2` gives `θ_T ≤ 1/2 < 1`. So `MiddleGSweep` holds
with `N θ = N_k(2θ², g)` and `η θ = c_{k,q} (2θ²)² / (2n²)` whenever TEX Theorem 7 holds with these constants.

## Non-vacuity

The hypotheses are meant to be true, so that results assuming them are not vacuous. They are restricted to the
settings of the notes: `2 ≤ n`, `2 ≤ q` and `1 ≤ g` (for `n = 1` the empty schedule has a connected gate graph, and
`MiddleGSweep` would claim that the identity is a design), `0 < θ ≤ 1/2`, and the sweep conditions of Theorem 7.
The error predicates are not trivially satisfied: the empty schedule violates `SErrLe` and `MErrLe` below
`1 − q^{−n}` (`StrongKDesign/Sanity.lean`).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Sweeps -/

/-- The edges `e` and `f` share a site. -/
def Touches (e f : Edge n) : Prop :=
  e.1.1 = f.1.1 ∨ e.1.1 = f.1.2 ∨ e.1.2 = f.1.1 ∨ e.1.2 = f.1.2

instance (e f : Edge n) : Decidable (Touches e f) := by
  unfold Touches; infer_instance

/-- A `g`-sweep: the gates span a connected graph, and each gate shares a site with at most `g` later and at most
`g` earlier gates (repeats counted separately). -/
def IsGSweep (g : ℕ) (B : List (Edge n)) : Prop :=
  IsWindow B ∧ ∀ i : Fin B.length,
    (Finset.univ.filter fun j : Fin B.length => i < j ∧ Touches (B.get i) (B.get j)).card ≤ g ∧
    (Finset.univ.filter fun j : Fin B.length => j < i ∧ Touches (B.get i) (B.get j)).card ≤ g

/-! ## TEX Proposition 6 -/

/-- One-sided sandwiching (TEX Proposition 6), for `U = A V B` with `B` firing first (the schedule
`cat (cat B V) A`) and a word `w` of length at most `k`:
(i) if the last letter is `U` or `Ū`, the error on `w` is at most `η + 2δ + 4√(2δ)` when `s_{k−1}(ν_A) ≤ δ` and
`a→_k(ν_V) ≤ η`, with no assumption on `B`;
(ii) if the last letter is `U†` or `Uᵀ`, the same holds when `s_{k−1}(ν_B) ≤ δ` and `a→_k(ν_V†) ≤ η`, with no
assumption on `A`. -/
def OneSidedSandwich (n q k : ℕ) : Prop :=
  ∀ (a v b : ℕ) (A : Fin a → Edge n) (V : Fin v → Edge n) (B : Fin b → Edge n) (δ η : ℝ) (r : ℕ)
    (w : Word (r + 1)), r + 1 ≤ k →
    ((w (Fin.last r) = .fwd ∨ w (Fin.last r) = .conj) →
      SErrLe (lawAvg (q := q) A) (k - 1) δ → AFwdLe (lawAvg (q := q) V) k η →
      WordErrLe (lawAvg (q := q) (cat (cat B V) A)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ))) ∧
    ((w (Fin.last r) = .adj ∨ w (Fin.last r) = .trans) →
      SErrLe (lawAvg (q := q) B) (k - 1) δ → AFwdLe (lawInvAvg (q := q) V) k η →
      WordErrLe (lawAvg (q := q) (cat (cat B V) A)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)))

/-! ## TEX Theorem 7 -/

/-- Middle segments (TEX Theorem 7 and its mirror) for `g`-sweeps, with the sweep count `N θ` and the target `η θ`
as parameters. Let `0 < θ ≤ 1/2`, let `T` contain `N θ` disjoint consecutive `g`-sweeps (extra gates allowed
before, between and after them), and let `m(ν_W) ≤ η θ`. If `W` fires first (`V = cat W T`), then
`a→_k(ν_V) ≤ θ`; if `W` fires last (`V = cat T W`), then `a→_k(ν_V†) ≤ θ`. -/
def MiddleGSweep (n q k g : ℕ) (N : ℝ → ℕ) (η : ℝ → ℝ) : Prop :=
  2 ≤ n → 2 ≤ q → 1 ≤ g → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
    ∀ (a b : ℕ) (W : Fin a → Edge n) (T : Fin b → Edge n), MErrLe (q := q) W (η θ) →
      HasWindows T (N θ) (IsGSweep g) →
      AFwdLe (lawAvg (q := q) (cat W T)) k θ ∧ AFwdLe (lawInvAvg (q := q) (cat T W)) k θ

/-- Middle segments on `D`-dimensional brickwork: `T` is `s ≥ N θ` sweeps (`2Ds` layers in a periodic order, which
need not start at layer type `σ 0 = (0, 0)`), and `m(ν_W) ≤ η θ`. Then `a→_k(ν_{cat W T}) ≤ θ` and
`a→_k(ν_{cat T W}†) ≤ θ`. Brickwork sweeps are `(4D − 2)`-sweeps, so this follows from
`MiddleGSweep (L ^ D) q k (4 * D - 2) N η` (`middleBrickwork_of_middleGSweep`,
`StrongKDesign/Brickwork/Rows/Brick.lean`). -/
def MiddleBrickwork (L D q k : ℕ) (N : ℝ → ℕ) (η : ℝ → ℝ) : Prop :=
  1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
    ∀ (σ : ℕ → Fin D × Fin 2), IsBrickOrder D σ → ∀ s : ℕ, N θ ≤ s →
    ∀ (a b : ℕ) (W : Fin a → Edge (L ^ D)) (T : Fin b → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
      List.ofFn T = brickwork L D (2 * D * s) σ →
      AFwdLe (lawAvg (q := q) (cat W T)) k θ ∧ AFwdLe (lawInvAvg (q := q) (cat T W)) k θ

end StrongKDesign
