import StrongKDesign.Defs

/-!
# Strong `k`-designs with relative error: definitions

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

Relative error is two-sided: `(1 − ε) Φ_Haar ≤ Φ ≤ (1 + ε) Φ_Haar` in completely positive order. The error is strong if
this holds for the twirls by `R_{p,p'}(U) = U^{⊗p} ⊗ Ū^{⊗p'}` (`parRep`) in every sector `p + p' ≤ k`. The completely
positive order of the twirls is the PSD order of their Choi matrices.

## Main definitions

* `secChoi p p' avg`: the matrix `J[s, s'] = avg (U ↦ R(U)_s · conj R(U)_{s'})`, the Choi matrix of the twirl
  `X ↦ avg R(U) X R(U)†`. Here `s = (row, column)`, and `avg` is the complex expectation of an ensemble. `haarAvgC` is
  the one of Haar.
* `circuitAvgC q l`: the complex expectation of the circuit with gate list `l`.
* `StrongRelLe avg k ε`: `(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in PSD order for the Choi matrices `J` of the ensemble and `J₀`
  of Haar, in every sector `p + p' ≤ k`.
* `StrongRelProbLe μ k ε`: in every adaptive experiment with at most `k` queries, each one of `U, Uᵀ, U†, Ū`, the
  probability of every outcome is within a factor `1 ± ε` of its Haar value. The operations between the queries may
  depend on earlier outcomes; the word of query types is fixed in advance, as in `SErrLe`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The Choi matrix of the twirl `X ↦ avg R(U) X R(U)†` with `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}`, for an ensemble given by its
complex expectation `avg`. The indices are pairs (row, column) of `R(U)`. -/
def secChoi (p p' : ℕ) (avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ) :
    Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ :=
  Matrix.of fun s s' => avg fun U => parRep p p' U s.1 s.2 * star (parRep p p' U s'.1 s'.2)

/-- The complex expectation of the circuit with gate list `l` and independent Haar gates. `lawAvg l.get` is the real
one. -/
def circuitAvgC (q : ℕ) (l : List (Edge n)) : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ :=
  fun F => ∫ g, F (circuit l.get g) ∂gateMeasure q l.length

/-- The complex expectation of the Haar ensemble on `U(q^n)`. -/
def haarAvgC (n q : ℕ) : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ :=
  fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

/-- **Strong relative error `ε` at order `k`**: `(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in PSD order for the Choi matrices `J` of
the ensemble and `J₀` of Haar, in every sector `p + p' ≤ k`. -/
def StrongRelLe (avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ p p' : ℕ, p + p' ≤ k →
    (secChoi p p' avg - ((1 - ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q)).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q) - secChoi p p' avg).PosSemidef

/-- **Relative error `ε` against adaptive experiments**: for every word of at most `k` queries `U, Uᵀ, U†, Ū`, every
experiment and every outcome, the probability is within a factor `1 ± ε` of its Haar value. -/
def StrongRelProbLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ r ≤ k, ∀ w : Word r, ∀ (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : KComb n q r α κ Ω) (o : Ω),
    |(μ fun U => kProb w c U o) - (haarLaw fun U => kProb w c U o)| ≤ ε * (haarLaw fun U => kProb w c U o)

end StrongKDesign

end
