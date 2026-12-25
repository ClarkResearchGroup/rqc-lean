import Mathlib

/-!
# Positive-operator lemmas (note §2): statements

Note: `NewEigenvalues/note/main.tex`, §2 (layer A). This file imports only Mathlib and is the audit
surface for §2. Proofs are in `Misc/NewEigenvalues/PositiveOp/Proof.lean`.

## Main definitions

* `PosInf f`: `inf f > 0`.
* `PosOp X`: a positive operator `K` on a subspace `D` of bounded real functions on `X` (the note's
  `𝓑(X)`, or the bounded Borel functions). Linearity is only required on `D`, so integral operators
  such as the note's `𝒦_k` fit.

## Main statements

* `MinMaxRatio` (Lemma 2.1, min/max ratio): an eigenvalue with an eigenfunction of positive infimum
  is `≥ 0`, below every `c` with `K w ≤ c w`, `inf w > 0`, and above every `c` with `K w ≥ c w`,
  `0 ≤ w ≢ 0`.
* `Uniqueness` (Corollary 2.2).
* `Domination` (Lemma 2.3, first claim): `α φ ≤ K φ` with `0 ≤ φ ≢ 0` gives `α ≤ c` whenever
  `K w ≤ c w`, `inf w > 0` (this is `α ≤ sup Kw/w`).
* `DominationPow`, `DominationSpectral`, `DominationRadius` (Lemma 2.3, second claim): `α^n φ ≤ ‖φ‖ K^n 1`, and `α` is below
  the limit of `(sup K^n 1)^{1/n}`. For a positive operator on bounded functions containing the
  constants, `sup K^n 1 = ‖K^n‖`, so this is the note's `α ≤ lim ‖K^n‖^{1/n}`.
-/

open Filter Topology

noncomputable section

namespace NewEigenvalues

universe u

/-- `f` has positive infimum. -/
def PosInf {X : Type u} (f : X → ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ f x

/-- A positive operator on a space `D` of bounded real functions on `X`. -/
structure PosOp (X : Type u) where
  /-- The domain: a space of bounded functions (all of `𝓑(X)`, or the bounded Borel functions). -/
  D : Submodule ℝ (X → ℝ)
  bdd : ∀ f ∈ D, ∃ C : ℝ, ∀ x, |f x| ≤ C
  /-- The operator. -/
  K : D →ₗ[ℝ] D
  pos : ∀ f : D, (∀ x, 0 ≤ (f : X → ℝ) x) → ∀ x, 0 ≤ ((K f : D) : X → ℝ) x

/-- Lemma 2.1 (min/max ratio). -/
def MinMaxRatio : Prop :=
  ∀ (X : Type u) [Nonempty X] (P : PosOp X) (f : P.D) (r : ℝ),
    PosInf (f : X → ℝ) → P.K f = r • f →
      0 ≤ r ∧
      (∀ (w : P.D) (c : ℝ), PosInf (w : X → ℝ) →
          (∀ x, ((P.K w : P.D) : X → ℝ) x ≤ c * (w : X → ℝ) x) → r ≤ c) ∧
      (∀ (w : P.D) (c : ℝ), (∀ x, 0 ≤ (w : X → ℝ) x) → (∃ x, (w : X → ℝ) x ≠ 0) →
          (∀ x, c * (w : X → ℝ) x ≤ ((P.K w : P.D) : X → ℝ) x) → c ≤ r)

/-- Corollary 2.2 (uniqueness of the eigenvalue with a positive eigenfunction). -/
def Uniqueness : Prop :=
  ∀ (X : Type u) [Nonempty X] (P : PosOp X) (f f' : P.D) (r r' : ℝ),
    PosInf (f : X → ℝ) → PosInf (f' : X → ℝ) → P.K f = r • f → P.K f' = r' • f' → r = r'

/-- Lemma 2.3 (domination), first claim. -/
def Domination : Prop :=
  ∀ (X : Type u) (P : PosOp X) (φ : P.D) (α : ℝ),
    (∀ x, 0 ≤ (φ : X → ℝ) x) → (∃ x, (φ : X → ℝ) x ≠ 0) → 0 ≤ α →
    (∀ x, α * (φ : X → ℝ) x ≤ ((P.K φ : P.D) : X → ℝ) x) →
      ∀ (w : P.D) (c : ℝ), PosInf (w : X → ℝ) →
        (∀ x, ((P.K w : P.D) : X → ℝ) x ≤ c * (w : X → ℝ) x) → α ≤ c

/-- Lemma 2.3, second claim, at finite `n`: `α^n φ ≤ C K^n 1` for every upper bound `C` of `φ`. -/
def DominationPow : Prop :=
  ∀ (X : Type u) (P : PosOp X) (φ : P.D) (α : ℝ) (one : P.D),
    (one : X → ℝ) = 1 → (∀ x, 0 ≤ (φ : X → ℝ) x) → 0 ≤ α →
    (∀ x, α * (φ : X → ℝ) x ≤ ((P.K φ : P.D) : X → ℝ) x) →
      ∀ (C : ℝ), (∀ x, (φ : X → ℝ) x ≤ C) → ∀ (n : ℕ) (x : X),
        α ^ n * (φ : X → ℝ) x ≤ C * (((P.K ^ n) one : P.D) : X → ℝ) x

/-- Lemma 2.3, second claim: `α ≤ lim_n (sup K^n 1)^{1/n}` (whenever the limit exists). -/
def DominationRadius : Prop :=
  ∀ (X : Type u) (P : PosOp X) (φ : P.D) (α : ℝ) (one : P.D) (ρ : ℝ),
    (one : X → ℝ) = 1 → (∀ x, 0 ≤ (φ : X → ℝ) x) → (∃ x, (φ : X → ℝ) x ≠ 0) → 0 ≤ α →
    (∀ x, α * (φ : X → ℝ) x ≤ ((P.K φ : P.D) : X → ℝ) x) →
    Tendsto (fun n : ℕ => (⨆ x, (((P.K ^ n) one : P.D) : X → ℝ) x) ^ (1 / (n : ℝ))) atTop (𝓝 ρ) →
      α ≤ ρ

/-- Lemma 2.3, second claim, limit-free: `α^n ≤ sup K^n 1 = ‖K^n‖` for every `n ≥ 1` (so `α` is at
most the spectral radius `inf_n ‖K^n‖^{1/n}`). -/
def DominationSpectral : Prop :=
  ∀ (X : Type u) (P : PosOp X) (φ : P.D) (α : ℝ) (one : P.D),
    (one : X → ℝ) = 1 → (∀ x, 0 ≤ (φ : X → ℝ) x) → (∃ x, (φ : X → ℝ) x ≠ 0) → 0 ≤ α →
    (∀ x, α * (φ : X → ℝ) x ≤ ((P.K φ : P.D) : X → ℝ) x) →
      ∀ n : ℕ, 1 ≤ n → α ^ n ≤ ⨆ x, (((P.K ^ n) one : P.D) : X → ℝ) x

end NewEigenvalues
