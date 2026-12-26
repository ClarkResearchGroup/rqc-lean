import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement

/-!
# Strong 2-designs: criteria for arbitrary circuits

Bob makes two queries, each to `U`, `Uᵀ`, `U†` or `Ū`, and has to tell the circuit from a Haar random unitary. `U` and
`Uᵀ` are called forward queries, `U†` and `Ū` backward ones. The advantage of an experiment is the difference between
the probabilities of its outcome for the circuit and for Haar. The schedule of the circuit may be random
(`RandomSchedule`; a fixed schedule is a special case), and the gates are independent Haar unitaries.

The influence of the site `u` on the site `v` (`RandomSchedule.influence`) measures how far an operator `O` on `u` has
spread: it is the mean squared Hilbert–Schmidt norm of the part of `U† O U` that acts nontrivially on `v`, divided by
the same quantity for `O` on `u`. Its value for a Haar unitary is `haarInfluence n q`, which is close to `1 - 1/q²`.
The deficit of a pair of sites is this value minus the influence.

* `InfluenceUpper`, `InfluenceLower`: for one forward and one backward query the largest advantage is, up to a factor
  of order `n²`, the largest deficit over all pairs of sites.
* `ConnectivityTheorem`: for two queries in the same direction it is enough that independent blocks cross every cut.
* `BlockCriterion`: one condition on independent random blocks that is enough for every pair of queries.
* `InfluenceTime`: the 2-design time equals the time in which a local operator spreads to every site, up to a
  logarithm.
* `StrongDesignUniversal`: corollary for a fixed schedule on any graph; the number of windows is linear in `n`.

The statements in this file, and `TreeDesignLower` in `Trees.lean`, are about the advantage of two-query experiments.
The other theorems on strong 2-designs are stated with `ApproxDesign.IsStrongDesign` for `2` queries.
-/

noncomputable section

namespace StrongDesign

/-- **Influence criterion, upper bound.** With one forward and one backward query the advantage of every experiment is
at most `(q² + 1)/(q² - 1)` times the sum, over all ordered pairs of sites `(u, v)` including `u = v`, of the Haar
value of the influence minus the influence of `u` on `v`. -/
def InfluenceUpper : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ), NotScalar a →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        X.advantage Q₁ Q₂ x ≤
          ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) * ∑ u, ∑ v, (haarInfluence n q - X.influence a u v)

/-- **Influence criterion, lower bound.** For one forward and one backward query and every pair of sites `u, v`, some
experiment has advantage at least the Haar value of the influence minus the influence of `u` on `v`. -/
def InfluenceLower : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ), NotScalar a →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward → ∀ u v : Fin n,
      ∃ x : Experiment n q (Reg n q), haarInfluence n q - X.influence a u v ≤ X.advantage Q₁ Q₂ x

/-- **Connectivity criterion.** For two queries in the same direction, let at least `R` of the independent blocks `Bs`
cross every cut of the sites with probability at least `c`. Then every advantage is at most
`(n - 1) (1 - c (q - 1)² / (2 (q² + 1)))^R`. The other blocks are arbitrary. -/
def ConnectivityTheorem : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (Bs : List (RandomSchedule n)) (R : ℕ) (c : ℝ), 0 ≤ c →
    R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          ((n : ℝ) - 1) * (1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)))) ^ R

/-- **Independent random blocks.** The condition `Charges g β` on a block is about a set `D` of sites that changes
with the gates: at a gate with exactly one site in `D`, either both of its sites join `D` or both leave it, and this
costs `1 / g |D|`. From every set other than the empty and the full one, the least possible total cost over the block,
cut off at `1`, must have expectation at least `β`, for the block and for its reversal.

If at least `R` of the independent blocks `Bs` satisfy this and `β R ≥ 8 ∑_{0<k<n} 1/g(k) + 18 log (2n/ε)`, then every
two-query experiment has advantage at most `ε`. The other blocks are arbitrary. -/
def BlockCriterion : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (g : ℕ → ℝ) (β ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    (∀ k, 1 ≤ k → k < n → 1 ≤ g k) → 0 ≤ β → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (RandomSchedule.Charges g β) Bs →
    8 * ∑ k ∈ Finset.Ico 1 n, 1 / g k + 18 * Real.log (2 * n / ε) ≤ β * R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ε

/-- The 2-design time is the time in which a local operator spreads to every site, up to a logarithm. Let `B` be a
random block and `a` any one-site operator that is not a scalar.
* If `τ` independent copies of `B` have advantage at most `1/2` for one pair of queries of opposite directions, then
  after these `τ` copies `a` placed at any site has influence at least `1/4` on every other site.
* If the influences are at least `1/4` after `τ` copies, then every number
  `T ≥ τ (72 log (n²/ε) + 1)` of copies has advantage at most `ε` for every two-query experiment. -/
def InfluenceTime : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (B : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ) (τ : ℕ),
    NotScalar a → 1 ≤ τ →
    (∀ P₁ P₂ : Query, P₁.forward ≠ P₂.forward →
      (∀ x : Experiment n q (Reg n q), (RandomSchedule.concat (List.replicate τ B)).advantage P₁ P₂ x ≤ 1 / 2) →
      (RandomSchedule.concat (List.replicate τ B)).Influences (1 / 4) a) ∧
    ((RandomSchedule.concat (List.replicate τ B)).Influences (1 / 4) a →
      ∀ (ε : ℝ) (T : ℕ), 0 < ε → ε ≤ 1 → τ * (72 * Real.log (n ^ 2 / ε) + 1) ≤ T →
        ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
          (RandomSchedule.concat (List.replicate T B)).advantage Q₁ Q₂ x ≤ ε)

/-- **Any fixed schedule.** Let the schedule contain `R` disjoint windows of consecutive gates, such that the gates of
each window connect all sites. If `R log 2 ≥ 16 ⌊n/2⌋ + 18 log (2n/ε)`, which holds for `R ≥ 11.6 n + 26 log (2n/ε)`,
then every two-query experiment has advantage at most `ε`. Gates between the windows are arbitrary. -/
def StrongDesignUniversal : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → 16 * ((n / 2 : ℕ) : ℝ) + 18 * Real.log (2 * n / ε) ≤ Real.log 2 * R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign

end
