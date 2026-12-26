import Designs.Strong.Relative.MatchingDesign
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Operational.RelativeForms

/-!
# Earlier hypotheses of the relative-error lower bounds

The lower bounds in `Designs/LowerBounds/RelativeInK/` and `Designs/LowerBounds/RelativeMixed/` assume one half of a
relative error,
the upper bound by `C` times Haar. They are stated with `SecRelUpper` (`Designs/Model/RelativeErrorStatement.lean`).
`IidChoiLe` and `MixedRelLe` are the definitions that they used before; no other result uses them.

## Main results

* `iidChoiLe_iff_secRelUpper`: `IidChoiLe q k w T C` is the upper bound `C` in the sector `(k, 0)` for `T` random edges.
* `mixedRelLe_iff_secRelUpper`: `MixedRelLe μ C` is the upper bound `C` in the sector `(1, 1)`.
* `iidChoiLe_of_weakRelLe`, `mixedRelLe_of_strongRelLe`: weak relative error `ε` of order `k`, resp. strong relative
  error `ε` of order `k ≥ 2`, implies the hypothesis with `C = 1 + ε`.
* `secChoi_circuitAvgC_one_one`, `secChoi_matchAvgC_one_one`: `mixedChoi` of a fixed circuit and of random matchings,
  with the complex averages `circuitAvgC` and `matchAvgC`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The upper half of the relative error with constant `C`: `C · haarChoi k − iidChoi k w T` is positive
semidefinite, where `iidChoi k w T` is the `k`-fold Choi matrix of `T` Haar gates on i.i.d. pairs drawn from `w`. -/
def IidChoiLe {n : ℕ} (q k : ℕ) (w : Edge n → ℝ) (T : ℕ) (C : ℝ) : Prop :=
  (((C : ℝ) : ℂ) • haarChoi (n := n) (q := q) k - iidChoi (q := q) k w T).PosSemidef

/-- The Choi matrix of `Y ↦ 𝔼_μ R(U) Y R(U)ᴴ` with `R(U) = U ⊗ Ū`: the entry at `(k, l)` is
`𝔼_μ [R(U)_k · conj (R(U)_l)]`. It is `secChoi 1 1 (cAvg μ)` by definition. -/
def mixedChoi (μ : Avg n q) : Matrix (MixedIdx n q) (MixedIdx n q) ℂ :=
  Matrix.of fun k l => cAvg μ fun U => parRep 1 1 U k.1 k.2 * star (parRep 1 1 U l.1 l.2)

/-- The channel of `U ⊗ Ū` for `μ` is at most `C` times the Haar one in completely positive order:
`mixedChoi μ ≤ C · mixedChoi haarLaw` in the positive semidefinite order. -/
def MixedRelLe (μ : Avg n q) (C : ℝ) : Prop :=
  ((C : ℂ) • mixedChoi (haarLaw : Avg n q) - mixedChoi μ).PosSemidef

/-- `IidChoiLe` is the upper bound in the sector `(k, 0)` for the law of the random circuit. -/
theorem iidChoiLe_iff_secRelUpper (k : ℕ) (w : Edge n → ℝ) (T : ℕ) (C : ℝ) :
    IidChoiLe q k w T C ↔ SecRelUpper (iidLawW n q w T) k 0 C := by
  rw [secRelUpper_zero_iff, choiT_iidLawW]
  exact Iff.rfl

/-- Weak relative error `ε` of order `k` implies `IidChoiLe` with `C = 1 + ε`. -/
theorem iidChoiLe_of_weakRelLe {k : ℕ} {w : Edge n → ℝ} {T : ℕ} {ε : ℝ} (h : WeakRelLe (iidLawW n q w T) k ε) :
    IidChoiLe q k w T (1 + ε) :=
  (iidChoiLe_iff_secRelUpper k w T (1 + ε)).2 (h k le_rfl).2

/-- `mixedChoi` is the Choi matrix of the sector `(1, 1)`. -/
theorem mixedChoi_eq_secChoi (μ : Avg n q) : mixedChoi μ = secChoi 1 1 (cAvg μ) := rfl

/-- `MixedRelLe` is the upper bound in the sector `(1, 1)`. -/
theorem mixedRelLe_iff_secRelUpper (μ : Avg n q) (C : ℝ) : MixedRelLe μ C ↔ SecRelUpper μ 1 1 C := Iff.rfl

/-- Strong relative error `ε` of order `k ≥ 2` implies `MixedRelLe` with `C = 1 + ε`. -/
theorem mixedRelLe_of_strongRelLe {μ : Avg n q} {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (h : StrongRelLe μ k ε) :
    MixedRelLe μ (1 + ε) :=
  (h 1 1 hk).2

/-- The Choi matrix of a fixed circuit in the sector `p = p' = 1`. -/
theorem secChoi_circuitAvgC_one_one (l : List (Edge n)) :
    secChoi 1 1 (circuitAvgC q l) = mixedChoi (lawAvg (q := q) l.get) :=
  (secChoi_lawAvg 1 1 l.get).symm

/-- The Choi matrix of independent random matchings in the sector `p = p' = 1`. -/
theorem secChoi_matchAvgC_one_one (n q T : ℕ) : secChoi 1 1 (matchAvgC n q T) = mixedChoi (matchLaw n q T) :=
  (secChoi_matchLaw n q 1 1 T).symm

end StrongKDesign

end
