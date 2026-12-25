import ApproxDesign.Statement
import BlockEquilibration.BrickworkCircuitStatement
import BlockEquilibration.BrickworkLowerStatement
import StrongDesign.GridDStatement

/-!
# Random circuits as approximate 2-designs: statements

The main theorems on 2-designs from random circuits, stated with the operational definitions of `Statement.lean`. The
proofs are in `Circuits.lean`; they convert theorems of `StrongDesign` and `BlockEquilibration`. The hypotheses and the
constants are those of the theorems converted.

## Setting

`n` qudits of dimension `q`. A schedule `S : Fin L → Edge n` lists the pairs of sites on which the gates act, first gate
first; the gates are independent Haar unitaries in `U(q²)`. `circuitLaw q S` is the law of the resulting unitary, and
`randomEdgeLaw q w T` that of `T` gates on independent random pairs drawn from `w`. A *window* is a stretch of gates
that connects all sites, and `HasWindows S R P` says that `S` contains `R` disjoint stretches with the property `P`.

## Main statements

Relative error (Bob queries only `U`):
* `RelativeWindows`: `(2/log((q+1)²/4q)) log(n/ε)` windows suffice, for every architecture.
* `RelativeWindowsBound`: after `K` windows, no outcome is more than a factor `1/(1 - (n-2) θ^K)` more likely under one
  of the two ensembles than under the other.
* `RelativeBrickwork`, `RelativeBrickworkLower`: upper and lower bounds on the depth of 1D brickwork.

Strong designs (Bob queries any of `U, Uᵀ, U†, Ū`):
* `StrongWindows`: `O(n + log(1/ε))` windows suffice, for every architecture.
* `StrongWall`: the number of windows in terms of the wall time.
* `StrongGridBrickwork`, `StrongGridBrickworkLower`: depth of brickwork on the `D`-dimensional grid.
* `StrongHypercube`: hypercube blocks.
* `StrongRandomEdges`: independent random pairs of sites.
* `StrongLightconeLower`, `StrongLogDepthLower`: too shallow a circuit is not a strong design.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign
open BlockEquilibration (theta brickDelta wallRate)

variable {n : ℕ}

/-! ## The law of a random circuit -/

/-- The law of the circuit `S` with independent Haar gates: the probability of a set `A` of unitaries is the probability
that `circuit S g` lies in `A`. -/
def circuitLaw (q : ℕ) {L : ℕ} (S : Fin L → Edge n) : Measure (UG (Reg n q)) :=
  ((gateMeasure q L).map (circuit S)).comap Subtype.val

/-- The law of a circuit of `T` gates on independent random pairs of sites, each drawn with the probabilities `w`. -/
def randomEdgeLaw (q : ℕ) (w : Edge n → ℝ) (T : ℕ) : Measure (UG (Reg n q)) :=
  ∑ S : Fin T → Edge n, ENNReal.ofReal (schedWeight w S) • circuitLaw q S

/-- `S` as a list of gates of `BlockEquilibration`, where the last gate to act comes first. -/
def gateList {L : ℕ} (S : Fin L → Edge n) : List (BlockEquilibration.Gate n) :=
  (List.ofFn fun k => (⟨(S k).1.1, (S k).1.2, (S k).2⟩ : BlockEquilibration.Gate n)).reverse

/-! ## Relative error -/

/-- `O(log(n/ε))` windows give a relative-error 2-design, for every architecture. -/
def RelativeWindows : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    2 / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) * (Real.log n + Real.log (1 / ε)) ≤ R →
    IsRelativeDesign (circuitLaw q S) 2 ε

/-- After `K` windows, the probabilities of every outcome under the circuit and under Haar are within a factor
`1 - δ` of each other, `δ = (n - 2) θ^K` with `θ = 4q/(q+1)²`. -/
def RelativeWindowsBound : Prop :=
  ∀ (n q L K : ℕ) (S : Fin L → Edge n), 2 ≤ n → 2 ≤ q → 1 ≤ K → HasWindows S K IsWindow →
    ((n : ℝ) - 2) * theta q ^ K < 1 → ∀ x : Experiment (Reg n q) 2, x.Forward → ∀ o,
      (1 - ((n : ℝ) - 2) * theta q ^ K) * x.prob (haar (Reg n q)) o ≤ x.prob (circuitLaw q S) o ∧
      (1 - ((n : ℝ) - 2) * theta q ^ K) * x.prob (circuitLaw q S) o ≤ x.prob (haar (Reg n q)) o

/-- 1D brickwork with `2P` layers, `K` of the `P` periods being used as burn-in: relative error `ε` as soon as
`((1 + θ^K)^(n-2) - 1) θ^(2(P-K)-1) ≤ ε/(1+ε)`. -/
def RelativeBrickwork : Prop :=
  ∀ (n q L P K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 4 ≤ n → 2 ≤ q → 1 ≤ K → K < P → 0 < ε →
    gateList S = BlockEquilibration.brickwork n (2 * P) → brickDelta n q P K ≤ ε / (1 + ε) →
    IsRelativeDesign (circuitLaw q S) 2 ε

/-- 1D brickwork with `T` layers has relative error `ε` only if `T` is of order `log(n/ε)`. -/
def RelativeBrickworkLower : Prop :=
  ∀ (n q L T : ℕ) (S : Fin L → Edge n) (ε : ℝ), Even n → 4 ≤ n → 2 ≤ q → 1 ≤ T → 0 < ε →
    gateList S = BlockEquilibration.brickwork n T → IsRelativeDesign (circuitLaw q S) 2 ε →
    Real.log (4 * ((q : ℝ) ^ 2 - 1) * (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 /
      (((q : ℝ) ^ 2 + 1) * n * ε)) / Real.log (1 / wallRate n 1 q) ≤ T

/-! ## Strong designs: upper bounds -/

/-- `O(n + log(1/ε))` windows give a strong 2-design, for every architecture. -/
def StrongWindows : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε) ≤ R → sameTypeCount n q ε ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- The number of windows `B_k` in terms of their wall time. -/
def StrongWall : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (W : Fin (R + 1) → List (Edge n)) (B : Fin R → List (Edge n)) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 → (∀ k, IsWindow (B k)) →
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => B k ++ W k.succ).flatten →
    27 * wallTime n B + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- Brickwork of depth `T` on the `D`-dimensional grid of side `ℓ`: depth `O(ℓ + log(ℓ/ε))` for fixed `D`. -/
def StrongGridBrickwork : Prop :=
  ∀ (ℓ D q T L : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin L → Edge (ℓ ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ ℓ → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork ℓ D T σ →
    156 * (D : ℝ) ^ 3 * ℓ + 194 * D * Real.log ((ℓ : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- Hypercube on `2^d` sites; a block has one layer in each of the `d` directions. -/
def StrongHypercube : Prop :=
  ∀ (d q L R : ℕ) (S : Fin L → Edge (2 ^ d)) (ε : ℝ), 1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∃ σ : Equiv.Perm (Fin d), B = hcBlock d σ) →
    4 * (1 + m0U q 1) / cU q 1 * (2 * Real.log ((2 : ℝ) ^ d) + Real.log ((2 : ℝ) ^ d / ε)) ≤ R →
    sameTypeCount (2 ^ d) q ε ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- Gates on independent random pairs, where every set `A` of sites is cut with probability at least `c |A| (n - |A|)`. -/
def StrongRandomEdges : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (c ε : ℝ), 2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < c →
    (∀ A : Finset (Fin n), ¬ Absorbed A → c * (A.card * (n - A.card : ℝ)) ≤ cutW w A) → 0 < ε → ε ≤ 1 →
    ∀ T : ℕ, randMixedTime n q c ε ≤ T → randSameTime n q c ε ≤ T →
    IsStrongDesign (randomEdgeLaw q w T) 2 ε

/-! ## Strong designs: lower bounds -/

/-- If the backward lightcone of some site misses a site, the circuit is not a strong 2-design for `ε < 1 - 1/q²`. -/
def StrongLightconeLower : Prop :=
  ∀ (n q L : ℕ) (S : Fin L → Edge n) (y : Fin n) (ε : ℝ), 2 ≤ q → EveryTouched S → lightcone S {y} ≠ Finset.univ →
    ε < 1 - 1 / (q : ℝ) ^ 2 → ¬ IsStrongDesign (circuitLaw q S) 2 ε

/-- No architecture of depth `R` with `2^R < n` is a strong 2-design for `ε < 1 - 1/q²`. -/
def StrongLogDepthLower : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → EveryTouched S → IsLayered S R → 2 ^ R < n →
    ε < 1 - 1 / (q : ℝ) ^ 2 → ¬ IsStrongDesign (circuitLaw q S) 2 ε

/-- Brickwork of depth `T < D (ℓ - 1)` on the grid is not a strong 2-design for `ε < 1 - 1/q²`. -/
def StrongGridBrickworkLower : Prop :=
  ∀ (ℓ D q T L : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin L → Edge (ℓ ^ D)) (ε : ℝ), 2 ≤ q → EveryTouched S →
    List.ofFn S = brickwork ℓ D T σ → T < D * (ℓ - 1) → ε < 1 - 1 / (q : ℝ) ^ 2 →
    ¬ IsStrongDesign (circuitLaw q S) 2 ε

end ApproxDesign
