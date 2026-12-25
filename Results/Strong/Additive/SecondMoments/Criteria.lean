import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement

/-!
# Strong 2-designs: criteria for arbitrary circuits

Bob makes two queries, each to `U`, `Uᵀ`, `U†` or `Ū`, and has to tell the circuit from a Haar random unitary. His
advantage is the total variation distance of the outcome distributions. The schedule of the circuit is random
(`RandomSchedule`) and the gates are independent Haar unitaries.

* `InfluenceUpper`, `InfluenceLower`: for one forward and one backward query the advantage is, up to a factor of order
  `n²`, the largest deficit of the influences of local operators at one site on another site.
* `ConnectivityTheorem`: for two queries in the same direction it is enough that independent blocks cross every cut.
* `BlockCriterion`: a bound for every pair of queries in terms of independent random blocks.
* `InfluenceTime`: the 2-design time equals the time in which a local operator spreads to every site, up to a
  logarithm.
* `StrongDesignUniversal`: corollary for a fixed schedule on any graph, linear in `n`.

These statements bound the advantage of two-query experiments. The theorems in the other files of this folder use
`ApproxDesign.IsStrongDesign`, the definition for any number of queries.
-/

noncomputable section

namespace StrongDesign

/-- **Influence criterion, upper bound.** With one forward and one backward query the advantage is at most
`(q² + 1)/(q² - 1)` times the total deficit of the pair influences. -/
def InfluenceUpper : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ), NotScalar a →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        X.advantage Q₁ Q₂ x ≤
          ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) * ∑ u, ∑ v, (haarInfluence n q - X.influence a u v)

/-- **Influence criterion, lower bound.** For every pair of sites some experiment has advantage at least the deficit. -/
def InfluenceLower : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ), NotScalar a →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward → ∀ u v : Fin n,
      ∃ x : Experiment n q (Reg n q), haarInfluence n q - X.influence a u v ≤ X.advantage Q₁ Q₂ x

/-- **Connectivity criterion.** With two queries in the same direction, `R` independent blocks that each cross every
cut with probability at least `c` suffice. The other blocks of `Bs` are arbitrary. -/
def ConnectivityTheorem : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (Bs : List (RandomSchedule n)) (R : ℕ) (c : ℝ), 0 ≤ c →
    R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          ((n : ℝ) - 1) * (1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2))) ^ R

/-- **Independent random blocks.** The blocks of `Bs` without the property `Charges g β` are arbitrary. -/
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
* If the influences are at least `1/4` after `τ` copies, then `τ (72 log (n²/ε) + 1)` copies have advantage at most
  `ε` for every two-query experiment. -/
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

/-- Strong 2-design for any architecture: `R` disjoint connected windows with
`R log 2 ≥ 16 ⌊n/2⌋ + 18 log(2n/ε)` (about `11.6 n + 26 log(2n/ε)`) give advantage `≤ ε` for every two-query
experiment. -/
def StrongDesignUniversal : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → 16 * ((n / 2 : ℕ) : ℝ) + 18 * Real.log (2 * n / ε) ≤ Real.log 2 * R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign

end
