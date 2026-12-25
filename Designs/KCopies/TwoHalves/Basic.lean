import RqcLean.Channel.Cascade.Moments
import Designs.Model.ErrorStatement

/-!
# The two-block lift: polynomial degree

Interface between the files of the two-block lift. The group is the unitary group of the register. A function on it
has *bidegree* `(a, b)` if it is a linear combination of entries of `U^{⊗a} ⊗ Ū^{⊗b}` (`degSpan a b`). A representation
`τ` *carries the degrees up to `k`* if every function of bidegree `(a, b)` with `a + b ≤ k` is a coefficient of `τ`.

## Main definitions

* `degSpan a b`: the span of the entries of `parRep a b`, as functions on `UG (Reg n q)`.
* `CarriesDeg τ k`: `degSpan a b ≤ coeffs τ` whenever `a + b ≤ k`.
* `ChargeReg n q k`: one sector `PReg n q (chP k Δ) (chP' k Δ)` for each charge `d = Δ − k ∈ [−k, k]`. Its two degrees
  have difference `d` and sum `k` or `k − 1`, whichever has the parity of `d`, so every bidegree `(a, b)` with
  `a + b ≤ k` and `a − b = d` fits into it after padding with pairs `U ⊗ Ū`.
-/

open Matrix Rqc.Cascade

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- Functions of bidegree `(a, b)` on the unitary group: the span of the entries of `U^{⊗a} ⊗ Ū^{⊗b}`. -/
def degSpan (n q a b : ℕ) : Submodule ℂ (UG (Reg n q) → ℂ) :=
  Submodule.span ℂ (Set.range fun x : PReg n q a b × PReg n q a b =>
    fun U : UG (Reg n q) => parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ) x.1 x.2)

/-- `τ` carries every bidegree `(a, b)` with `a + b ≤ k`. -/
def CarriesDeg {Y : Type} [Fintype Y] [DecidableEq Y] (τ : UG (Reg n q) →* unitaryGroup Y ℂ) (k : ℕ) : Prop :=
  ∀ a b, a + b ≤ k → degSpan n q a b ≤ coeffs τ

/-- Number of copies of `U` in the sector of charge `Δ − k`. -/
def chP (k : ℕ) (Δ : Fin (2 * k + 1)) : ℕ := (Δ : ℕ) / 2

/-- Number of copies of `Ū` in the sector of charge `Δ − k`. -/
def chP' (k : ℕ) (Δ : Fin (2 * k + 1)) : ℕ := k - ((Δ : ℕ) + 1) / 2

/-- The register of the direct sum of the `2k + 1` charge sectors. -/
abbrev ChargeReg (n q k : ℕ) := Σ Δ : Fin (2 * k + 1), PReg n q (chP k Δ) (chP' k Δ)

end StrongKDesign

end
