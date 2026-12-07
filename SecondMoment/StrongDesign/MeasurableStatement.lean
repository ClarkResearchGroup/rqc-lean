import StrongDesign.StrongStatement
import StrongDesign.BlockFreeStatement
import StrongDesign.TheoremVStatement
import StrongDesign.RandomStrongStatement

/-!
# Measurable error of strong 2-designs: statements

Note: `StrongDesign/note/measurable_error.md` (2026-12-01). This file imports only Mathlib (through the other Statement
files of `StrongDesign`) and is an audit surface; the proofs are in `StrongDesign/ProofMeasurable.lean`.

The *measurable error* of an ensemble (Schuster, Ma, Lombardi, Brandão, Huang; used in arXiv:2608.13491, Eq. (4))
is the largest trace distance between the averaged output states of an adaptive experiment that queries the unitary
`k` times, each query being one of `U, Uᵀ, U†, Ū`, with arbitrary processing and memory between the queries. Here
`k = 2`. An experiment of this kind (`Comb`) has an ancilla `α`, an input state `ρ`, a trace-preserving channel
(Kraus family `K : κ → …`, `∑ⱼ Kⱼ† Kⱼ = 1`) on the system and the ancilla between the two queries, and a final
measurement with finitely many outcomes (a POVM `M : Ω → …`). Processing before the first query is part of `ρ`,
processing after the second is part of `M`, and intermediate measurements with classical feed-forward are channels.
`measErr` is the total variation distance of the outcome distributions under the circuit ensemble and under Haar;
its supremum over all measurements is half the trace norm of the difference of the averaged output states, so the
`Err^full` of the paper is `2 sup measErr` and its half-norm `Err` is `sup measErr`.

The `Experiment`s of `Statement.lean` (unitary between the queries, two outcomes) are special combs. The point of this
file is the converse: every comb is dominated by an `Experiment` (a unitary dilation of the channel with ancilla
`α ⊕ α × κ`, and the outcome set split by the sign of the difference of probabilities), so the strong-additive bounds
on `advantage` of this project are bounds on the measurable error.

## Main statements

* `MeasurableEquivalence`: for every schedule and query pair, `advantage ≤ ε` for all experiments iff
  `measErr ≤ ε` for all combs.
* `AnnMeasurableReduction`: the same transfer (one direction) for the i.i.d.-edge ensemble of
  `RandomEdgeStatement.lean`.
* `StrongDesignTheoremMeas`, `StrongDesignUniversalMeas`, `StrongDesignGridMeas`, `StrongDesignBoundedDegreeMeas`,
  `StrongDesignWallMeas`, `StrongDesignBlockFreeMeas`, `StrongDesignExpansionMeas`, `StrongDesignHypercubeMeas`,
  `StrongDesignRandomEdgeMeas`, `StrongDesignRandomEdgeDegMeas`: the hypotheses of the strong-design theorems of
  `StrongStatement.lean`,
  `WallStatement.lean`, `BlockFreeStatement.lean`, `TheoremVStatement.lean`, `RandomStrongStatement.lean` give
  measurable error `≤ ε` (`MeasErrLe`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- A two-query adaptive experiment with a channel between the queries and a finite-outcome measurement: ancilla `α`,
input state `ρ`, Kraus family `K` (trace preserving), POVM `M`. -/
structure Comb (n q : ℕ) (α κ Ω : Type*) [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] where
  ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ
  ρ_psd : ρ.PosSemidef
  ρ_trace : ρ.trace = 1
  K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ
  K_tp : ∑ j, (K j)ᴴ * K j = 1
  M : Ω → Matrix (Reg n q × α) (Reg n q × α) ℂ
  M_psd : ∀ o, (M o).PosSemidef
  M_sum : ∑ o, M o = 1

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

/-- Output state `∑ⱼ Yⱼ ρ Yⱼ†` with `Yⱼ = (Q₂ U ⊗ 1) Kⱼ (Q₁ U ⊗ 1)`. -/
def combOutput (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  ∑ j, ((Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * c.K j * (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ))) * c.ρ *
    ((Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * c.K j * (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ)))ᴴ

/-- Probability of the outcome `o`. -/
def combProb (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) : ℝ :=
  (c.M o * combOutput Q₁ Q₂ c U).trace.re

/-- Measurable error of the comb: total variation distance of its outcome distributions under the circuit
ensemble and under Haar. -/
def measErr {L : ℕ} (S : Fin L → Edge n) (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) : ℝ :=
  tv (fun o => ∫ g, combProb Q₁ Q₂ c (circuit S g) o ∂gateMeasure q L)
    (fun o => ∫ U, combProb Q₁ Q₂ c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q))

/-- Measurable error of the comb against the i.i.d.-edge ensemble of `T` gates. -/
def annMeasErr (w : Edge n → ℝ) (T : ℕ) (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) : ℝ :=
  tv (fun o => ∑ S : Fin T → Edge n, schedWeight w S * ∫ g, combProb Q₁ Q₂ c (circuit S g) o ∂gateMeasure q T)
    (fun o => ∫ U, combProb Q₁ Q₂ c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q))

/-- The schedule `S` is a strong `ε`-approximate 2-design in measurable error: every two-query comb, of any query
types, has measurable error at most `ε`. -/
def MeasErrLe {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) : Prop :=
  ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : Comb n q α κ Ω), measErr S Q₁ Q₂ c ≤ ε

/-! ## The transfer -/

/-- For every schedule and query pair, the best advantage over `Experiment`s and the measurable error over `Comb`s
have the same upper bounds. -/
def MeasurableEquivalence : Prop :=
  ∀ (n q L : ℕ) (S : Fin L → Edge n) (Q₁ Q₂ : Query) (ε : ℝ),
    (∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε) ↔
      ∀ (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
        (c : Comb n q α κ Ω), measErr S Q₁ Q₂ c ≤ ε

/-- The transfer for the i.i.d.-edge ensemble. -/
def AnnMeasurableReduction : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (T : ℕ) (Q₁ Q₂ : Query) (ε : ℝ),
    (∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε) →
      ∀ (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
        (c : Comb n q α κ Ω), annMeasErr w T Q₁ Q₂ c ≤ ε

/-! ## Strong designs in measurable error -/

/-- `StrongDesignTheorem` in measurable error. -/
def StrongDesignTheoremMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (f : ℕ → ℝ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    AdmissibleF n f → HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B) →
    54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R →
    MeasErrLe (q := q) S ε

/-- `StrongDesignUniversal` in measurable error. -/
def StrongDesignUniversalMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → 3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε) ≤ R → sameTypeCount n q ε ≤ R →
    MeasErrLe (q := q) S ε

/-- `StrongDesignGrid` in measurable error. -/
def StrongDesignGridMeas : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L * L)) (ε : ℝ), 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridWindow L) →
    756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε) + 510 ≤ R →
    MeasErrLe (q := q) S ε

/-- `StrongDesignBoundedDegree` in measurable error. -/
def StrongDesignBoundedDegreeMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (lam ε : ℝ) (L R : ℕ)
    (S : Fin L → Edge n),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam → lam < (q : ℝ) ^ 2 →
    0 < ε → ε ≤ 1 → (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) →
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        rhoW q lam Δ (omegaDeg lam Δ) ≤ R →
    sameTypeCount n q ε ≤ R →
    MeasErrLe (q := q) S ε

/-- `StrongDesignWall` in measurable error. -/
def StrongDesignWallMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (W : Fin (R + 1) → List (Edge n))
    (Bw : Fin R → List (Edge n)) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 → (∀ k, IsWindow (Bw k)) →
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten →
    27 * wallTime n Bw + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R →
    MeasErrLe (q := q) S ε

/-- `StrongDesignBlockFree` in measurable error. -/
def StrongDesignBlockFreeMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    27 * crossSum S + (97 * Real.log ((n : ℝ) ^ 2 / ε) + 510) * crossTime S 1 ≤ L →
    MeasErrLe (q := q) S ε

/-- `StrongDesignExpansion` in measurable error. -/
def StrongDesignExpansionMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (h ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < h → h ≤ 1 →
    0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)) →
    4 * (1 + m0U q 1) / (cU q 1 * h) * (2 * Real.log n + Real.log (n / ε)) ≤ R → sameTypeCount n q ε ≤ R →
    MeasErrLe (q := q) S ε

/-- `StrongDesignHypercube` in measurable error. -/
def StrongDesignHypercubeMeas : Prop :=
  ∀ (d q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge (2 ^ d)) (ε : ℝ), 1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∃ σ : Equiv.Perm (Fin d), B = hcBlock d σ) →
    4 * (1 + m0U q 1) / cU q 1 * (2 * Real.log ((2 : ℝ) ^ d) + Real.log ((2 : ℝ) ^ d / ε)) ≤ R →
    sameTypeCount (2 ^ d) q ε ≤ R →
    MeasErrLe (q := q) S ε

/-- `StrongDesignRandomEdge` in measurable error. -/
def StrongDesignRandomEdgeMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (chat ε : ℝ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ, randMixedTime n q chat ε ≤ T → randSameTime n q chat ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
      (c : Comb n q α κ Ω), annMeasErr w T Q₁ Q₂ c ≤ ε

/-- `StrongDesignRandomEdgeDeg` in measurable error. -/
def StrongDesignRandomEdgeDegMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Edge n → ℝ) (Δ : ℕ) (lam wmin ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam →
    lam < (q : ℝ) ^ 2 → 0 < wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        (cU q lam * kappaB q lam wmin (omegaDeg lam Δ)) ≤ T →
    randSameTimeCut n q wmin ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
      (c : Comb n q α κ Ω), annMeasErr w T Q₁ Q₂ c ≤ ε

end StrongDesign
