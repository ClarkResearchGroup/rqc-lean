import Designs.Weak.Relative.HigherMoments.Merging.LowerCopies

/-!
# Removing copies from a partition with several large blocks

`hsN_partCE_add_le` (`Merging/LowerCopies.lean`) removes `h` of `h + t` copies for a partition with one large block `B`,
at the price `q^(2 h |Bᶜ|)`: every site outside of `B` costs a constant factor per copy. Here a block `A ≠ B` costs only
`min(|A|, m)` such factors, where `q^m ≥ 2 k²`.

## Main results

* `restCap m B P`: the sum of `min(|A|, m)` over the blocks `A ≠ B` of `P`.
* `partCE_cpLe_headTail_list`: the twirls of several large blocks in all copies are at most a constant times the product
  of the same twirls of the first `h` copies and of the last `t` copies.
* **`exists_removal_const`**: `‖E_P Z‖² ≤ exp (C τ h) ‖E_P (dropCopies Z)‖²` for `Z ⪰ 0` on `h + t ≤ k` copies, if
  `h + t ≤ τ h`, `2 k² ≤ q^m`, `2 k² ≤ q^|B|` and `restCap m B P ≤ τ`. `C` depends on `q` only.

**Proof idea.** Call a block large if it has at least `m` sites, or if it is `B`. The twirl of a large block in all copies
is at most `3 (h + t choose h)` times independent twirls of the block in the first `h` and in the last `t` copies
(`Rqc.Weingarten.regionTwirl_cpLe_split`). In the first `h` copies the twirls of the large blocks compose to at most
`κ^(number - 1)` times the twirl of their union (`relIdx_partCE_comp_cpLe`), and this is at most `2 q^(2 h s)` times the
global twirl, where `s` is the number of sites in small blocks (`Rqc.Weingarten.regionTwirl_cpLe_extend`). The logarithms
of the binomial coefficient and of `κ` are at most of order `h log (2k)`, hence of order `h m`. The small blocks are not
changed.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The sum of `min(|A|, m)` over the blocks `A` of `P` other than `B`. -/
def restCap (m : ℕ) (B : Finset (Fin n)) (P : List (Finset (Fin n))) : ℕ := ((P.erase B).map fun A => min A.card m).sum

/-- **Removing `h` of `h + t ≤ k` copies, several large blocks.** There is a constant `C > 0`, which depends on `q` only,
such that for every partition `P` with a block `B`, `2 k² ≤ q^|B|`, and for every `m` with `2 k² ≤ q^m`, the squared norm
after the twirls of the blocks is at most `exp (C τ h)` times the same quantity for `dropCopies Z` on `t` copies, if
`h + t ≤ τ h` and `restCap m B P ≤ τ`. -/
theorem exists_removal_const (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (n k m h t : ℕ) (τ : ℝ) (α : Type) [Fintype α]
    [DecidableEq α] (P : List (Finset (Fin n))) (B : Finset (Fin n))
    (Z : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ),
    h + t ≤ k → 1 ≤ h → 2 * k ^ 2 ≤ q ^ m → 1 ≤ τ → ((h + t : ℕ) : ℝ) ≤ τ * h → ValidP P → B ∈ P →
    2 * k ^ 2 ≤ q ^ B.card → (restCap m B P : ℝ) ≤ τ → Z.PosSemidef →
    hsN (partCE (h + t) α P Z) ≤ Real.exp (C * τ * h) *
      hsN (partCE t ((Fin h → Reg n q) × α) P (dropCopies h t α Z)) := by
  sorry

end StrongKDesign

end
