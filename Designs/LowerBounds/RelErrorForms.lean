import LowerBounds.RelativeMixed.Statement
import LowerBounds.RelativeOrder.Statement
import StrongKDesign.RelDesign.ErrorForms

/-!
# The hypotheses of the relative-error lower bounds in the common form

The lower bounds in `RelativeOrder/` and `RelativeMixed/` assume one half of a relative error, the upper bound by `C`
times Haar. Both hypotheses are cases of `SecRelUpper` (`StrongKDesign/RelErrorStatement.lean`).

## Main results

* `iidChoiLe_iff_secRelUpper`: `IidChoiLe q k w T C` is the upper bound `C` in the sector `(k, 0)` for `T` random edges.
* `mixedRelLe_iff_secRelUpper`: `MixedRelLe μ C` is the upper bound `C` in the sector `(1, 1)`.
* `iidChoiLe_of_weakRelLe`, `mixedRelLe_of_strongRelLe`: weak relative error `ε` of order `k`, resp. strong relative
  error `ε` of order `k ≥ 2`, implies the hypothesis with `C = 1 + ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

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

end StrongKDesign

end
