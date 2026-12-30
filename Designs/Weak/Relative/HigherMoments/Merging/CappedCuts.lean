import Designs.Model.GraphWeightStatement
import Designs.Weak.Relative.HigherMoments.Merging.CappedCopies

/-!
# Boundaries of the blocks of a partition

Elementary inequalities between `cutCap k A = min(|A|, |Aᶜ|, log (2k))`, which occurs in the statements, and
`restCap m B P`, the sum of `min(|A|, m)` over the blocks `A ≠ B`, which occurs in the proofs, for `m = capLen q k`.

## Main results

* `capLen q k`: the smallest `m` with `2 k² ≤ q^m`; `capLen_le`: it is at most `5 log (2k)`.
* **`mul_restCap_le_sum`**: if `h · cutCap k A ≤ f A` for every nonempty proper set, then `h · restCap m B P` is at most five
  times the sum of `f` over the nonempty blocks of `P`, for a largest block `B`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The smallest `m` with `2 k² ≤ q^m`. -/
def capLen (q k : ℕ) : ℕ := Nat.clog q (2 * k ^ 2)

theorem le_pow_capLen (hq : 2 ≤ q) (k : ℕ) : 2 * k ^ 2 ≤ q ^ capLen q k := Nat.le_pow_clog (by omega) _

/-- `capLen q k ≤ 5 log (2k)`. -/
theorem capLen_le (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) : (capLen q k : ℝ) ≤ 5 * Real.log (2 * k) := by
  sorry

theorem one_le_capLen (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ capLen q k :=
  Nat.clog_pos (by omega) (by nlinarith only [hk])

/-- For a set with at most half of the sites, `min(|A|, m) ≤ 5 cutCap k A`. -/
theorem min_capLen_le (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin n)} (hA : A.card ≤ Aᶜ.card) :
    ((min A.card (capLen q k) : ℕ) : ℝ) ≤ 5 * cutCap k A := by
  sorry

/-- `cutCap k A ≥ 1/2` for a nonempty proper set. -/
theorem half_le_cutCap {k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) :
    1 / 2 ≤ cutCap k A := by
  sorry

/-- **The boundaries of the blocks.** If `h · cutCap k A ≤ f A` for every nonempty proper set `A` and `f ≥ 0`, then for a
largest block `B` of `P` the number `restCap (capLen q k) B P`, times `h / 5`, is at most the sum of `f` over the nonempty
blocks of `P`. -/
theorem mul_restCap_le_sum (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h) {f : Finset (Fin n) → ℝ}
    (hf0 : ∀ A, 0 ≤ f A) (hf : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ f A)
    {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P) (hmax : ∀ A ∈ P, A.card ≤ B.card) :
    h / 5 * restCap (capLen q k) B P ≤ ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, f A := by
  sorry

end StrongKDesign

end
