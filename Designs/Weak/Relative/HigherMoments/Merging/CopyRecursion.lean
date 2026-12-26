import Designs.Weak.Relative.HigherMoments.Merging.Iterate

/-!
# Relative-error `k`-designs: recursion in the number of copies

The first phase of the iteration (`Merging/Iterate.lean`) for families of functions of partitions that are indexed by
the number `d ≤ k` of copies.

## Main results

* `CopyFamily`: the hypotheses. Each function improves exponential bounds at every step (`StepGain`), and removing one of
  `d + 1` copies costs a factor `(d+1)²` per block.
* `CopyFamily.exists_start`: after `3500000000 (k L / r 0 + L (J + 1) X)` steps, `L = log (2 k)`, all functions of the
  family are at most `exp (16 L + Φ(P) / 200000)`.
* **`CopyFamily.singlesP_le`**: after `4000000000 (k L / r 0 + L (J + 1) X + log (1 / ε) / r 0)` steps they are at most
  `1 + ε` at the partition into single sites.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Functions `F j P` of the step `j` and the partition `P`, sorted by the number `d ≤ k` of copies. Without copies, and
on partitions with one block, they are at most `1`. Removing one of `d + 1` copies costs a factor `(d+1)²` per block, and
each of the first `N` steps improves exponential bounds at the rate `r l` for partitions with at least `2 R l`
blocks. -/
structure CopyFamily (n k J N : ℕ) (R : ℕ → ℕ) (r : ℕ → ℝ)
    (Fam : ℕ → (ℕ → List (Finset (Fin n)) → ℝ) → Prop) : Prop where
  zero : ∀ F, Fam 0 F → ∀ j P, ValidP P → F j P ≤ 1
  one_block : ∀ d F, Fam d F → ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1
  lower : ∀ d < k, ∀ F, Fam (d + 1) F → ∃ F', Fam d F' ∧
    ∀ j P, ValidP P → F j P ≤ ((d + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * F' j P
  gain : ∀ d F, Fam d F → ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (F j) (F (j + 1))

variable {n k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} {Fam : ℕ → (ℕ → List (Finset (Fin n)) → ℝ) → Prop}

/-- **The first phase.** After `N₁ ≤ 3500000000 (k L / r 0 + L (J + 1) X)` steps, with `L = log (2 k)`, every function of
the family is at most `exp (16 L + Φ(P) / 200000)`. The number `N₁` may depend on the number of copies. -/
theorem CopyFamily.exists_start (h : CopyFamily n k J N R r Fam) (hR : RateScales n J R r X) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hN : 3500000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X)) ≤ N) {d : ℕ} (hd : d ≤ k) :
    ∃ N₁ : ℕ, (N₁ : ℝ) ≤ 3500000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X)) ∧
      ∀ F, Fam d F → ∀ P, ValidP P → F N₁ P ≤ Real.exp (16 * Real.log (2 * k) + 1 / 200000 * potPhi P) := by
  sorry

/-- **The number of steps for a family with at most `k` copies.** After
`4000000000 (k L / r 0 + L (J + 1) X + log (1 / ε) / r 0)` steps, with `L = log (2 k)`, every function of the family is at
most `1 + ε` at the partition into single sites. -/
theorem CopyFamily.singlesP_le (h : CopyFamily n k J N R r Fam) (hR : RateScales n J R r X) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 4000000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X) + Real.log (1 / ε) / r 0) ≤ N)
    {d : ℕ} (hd : d ≤ k) {F : ℕ → List (Finset (Fin n)) → ℝ} (hF : Fam d F) : F N (singlesP n) ≤ 1 + ε := by
  sorry

end StrongKDesign

end
