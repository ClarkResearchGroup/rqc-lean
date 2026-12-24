import StrongDesign.DepthStatement

/-!
# Two criteria for approximate 2-designs: influence and connectivity

This file imports only Mathlib (through `StrongDesign.DepthStatement`) and is an audit surface. It states two theorems
about circuits of Haar two-site gates whose schedule is fixed or random, for experiments with two queries.

## Main definitions

* `RandomSchedule n`: a finitely supported random list of edges (the first edge fires first). `fixed S` is a
  deterministic schedule and `concat Bs` runs independent random blocks one after the other.
* `RandomSchedule.advantage`: distinguishing advantage of an experiment between the circuit ensemble and Haar.
* `RandomSchedule.influence X a x y`: for the operator `O` that acts as `a` on the site `x`, and `A = U† O U`,
  `E ‖A - E_y A‖² / ‖O - E_x O‖²`, where `E_y` replaces the site `y` by its normalized trace. It is the part of the
  evolved operator that acts nontrivially on `y`, relative to the part of `O` that acts nontrivially on `x`.
* `haarInfluence n q = (1 - q⁻²)/(1 - q⁻²ⁿ)`: its value for a Haar unitary on the whole register.

## Main statements

* `InfluenceIndependent`: the influence is the same for every `a` that is not a multiple of the identity.
* `InfluenceUpper`: with one forward and one backward query, the advantage is at most
  `(q² + 1)/(q² - 1) · ∑_{x,y} (haarInfluence - influence)`.
* `InfluenceLower`: for every pair `x, y` some experiment has advantage at least `haarInfluence - influence`.
* `InfluenceLowerSet`: the same for a set of target sites.
* `ConnectivityTheorem`: with two queries in the same direction, `R` independent blocks that each cross every cut with
  probability at least `c` give advantage at most `(n - 1)(1 - c (q - 1)²/(2 (q + 1)²))^R`.
* `ConnectivityWindows`: if the blocks are connected with probability one, the bound is `(n - 1)(4q/(q + 1)²)^R`.
* `InfluenceBlocks`: if every pair influence of each of `R` independent blocks is at least `c`, all query types have
  advantage at most `n² (1 - c (q - 1)²/(2 (q + 1)²))^R`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## Random schedules -/

/-- A finitely supported random schedule: the list `sched ω` of edges has probability `prob ω`. -/
structure RandomSchedule (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  sum_prob : ∑ ω, prob ω = 1
  sched : Ω → List (Edge n)

attribute [instance] RandomSchedule.fintypeΩ

namespace RandomSchedule

/-- Expectation of a function of the schedule. -/
def mean (X : RandomSchedule n) (f : List (Edge n) → ℝ) : ℝ := ∑ ω, X.prob ω * f (X.sched ω)

/-- The deterministic schedule `S`. -/
def fixed (S : List (Edge n)) : RandomSchedule n where
  Ω := Unit
  prob _ := 1
  prob_nonneg _ := zero_le_one
  sum_prob := by simp
  sched _ := S

/-- `X` followed by an independent `Y`. -/
def append (X Y : RandomSchedule n) : RandomSchedule n where
  Ω := X.Ω × Y.Ω
  prob ω := X.prob ω.1 * Y.prob ω.2
  prob_nonneg ω := mul_nonneg (X.prob_nonneg _) (Y.prob_nonneg _)
  sum_prob := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, X.sum_prob, Y.sum_prob]
  sched ω := X.sched ω.1 ++ Y.sched ω.2

/-- Independent blocks, run one after the other. -/
def concat : List (RandomSchedule n) → RandomSchedule n
  | [] => fixed []
  | B :: Bs => B.append (concat Bs)

/-- Distinguishing advantage of the experiment between the circuit ensemble and Haar. -/
def advantage (X : RandomSchedule n) {α : Type*} [Fintype α] [DecidableEq α] (Q₁ Q₂ : Query)
    (x : Experiment n q α) : ℝ :=
  |X.mean (fun S => ∫ g, accept Q₁ Q₂ x (circuit S.get g) ∂ gateMeasure q S.length) -
    ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q)|

end RandomSchedule

/-! ## Influence -/

/-- The operator on the register that acts as `a` on the site `x`. -/
def siteOp (x : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun i j => if ∀ k, k ≠ x → i k = j k then a (i x) (j x) else 0

/-- `E_y A`: the site `y` of `A` is replaced by its normalized trace, `(tr_y A) ⊗ 1_y / q`. -/
def siteAvg (y : Fin n) (A : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun i j =>
    if i y = j y then (∑ c, A (Function.update i y c) (Function.update j y c)) / (q : ℂ) else 0

/-- Squared Hilbert–Schmidt norm. -/
def hsSq (A : Matrix (Reg n q) (Reg n q) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- `E ‖A - E_y A‖² / ‖O - E_x O‖²` for `O` acting as `a` on `x` and `A = U† O U`. -/
def RandomSchedule.influence (X : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ) (x y : Fin n) : ℝ :=
  X.mean (fun S => ∫ g, hsSq ((circuit S.get g)ᴴ * siteOp x a * circuit S.get g -
      siteAvg y ((circuit S.get g)ᴴ * siteOp x a * circuit S.get g)) ∂ gateMeasure q S.length) /
    hsSq (siteOp (n := n) x a - siteAvg x (siteOp x a))

/-- `a` is not a multiple of the identity. -/
def NotScalar (a : Matrix (Fin q) (Fin q) ℂ) : Prop := ∀ c : ℂ, a ≠ c • 1

/-- The influence of a Haar unitary on the whole register, `(1 - q⁻²)/(1 - q⁻²ⁿ)`. -/
def haarInfluence (n q : ℕ) : ℝ := (1 - 1 / (q : ℝ) ^ 2) / (1 - 1 / (q : ℝ) ^ (2 * n))

/-- The influence seen by a mixed pair with last query `Q₂`. For `Q₂ ∈ {U†, Uᵀ}` the operator at `x` evolves to
`U† O U`; for `Q₂ ∈ {U, Ū}` it evolves to `U O U†`, and the roles of the two sites are exchanged. -/
def RandomSchedule.influenceFor (X : RandomSchedule n) (Q₂ : Query) (a : Matrix (Fin q) (Fin q) ℂ)
    (x y : Fin n) : ℝ :=
  match Q₂ with
  | .adj => X.influence a x y
  | .trans => X.influence a x y
  | .fwd => X.influence a y x
  | .conj => X.influence a y x

/-! ## Conditions on a block -/

open Classical in
/-- Every cut of the sites is crossed by some gate with probability at least `c`. -/
def RandomSchedule.CrossesCuts (c : ℝ) (B : RandomSchedule n) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
    c ≤ B.mean fun S => if ∃ e ∈ S, IsConflict A e then 1 else 0

/-- The gates of the block connect all sites, with probability one. -/
def RandomSchedule.AlwaysConnected (B : RandomSchedule n) : Prop := ∀ ω, B.prob ω ≠ 0 → IsWindow (B.sched ω)

/-- Every site influences every other site by at least `c`. -/
def RandomSchedule.Influences (c : ℝ) (a : Matrix (Fin q) (Fin q) ℂ) (B : RandomSchedule n) : Prop :=
  ∀ x y : Fin n, x ≠ y → c ≤ B.influence a x y

open Classical in
/-- Number of blocks with the property `P`. -/
def countBlocks (P : RandomSchedule n → Prop) (Bs : List (RandomSchedule n)) : ℕ := Bs.countP fun B => decide (P B)

/-! ## Statements -/

/-- The influence does not depend on the operator. -/
def InfluenceIndependent : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → ∀ (X : RandomSchedule n) (a b : Matrix (Fin q) (Fin q) ℂ),
    NotScalar a → NotScalar b → ∀ x y : Fin n, X.influence a x y = X.influence b x y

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

/-- The lower bound for a set `V` of target sites. -/
def InfluenceLowerSet : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ), NotScalar a →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward → ∀ (u : Fin n) (V : Finset (Fin n)),
      ∃ x : Experiment n q (Reg n q),
        1 - 1 / (q : ℝ) ^ (2 * V.card) - ∑ v ∈ V, X.influenceFor Q₂ a u v ≤ X.advantage Q₁ Q₂ x

/-- **Connectivity criterion.** With two queries in the same direction, `R` independent blocks that each cross every
cut with probability at least `c` suffice. The other blocks of `Bs` are arbitrary. -/
def ConnectivityTheorem : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (Bs : List (RandomSchedule n)) (R : ℕ) (c : ℝ), 0 ≤ c →
    R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          ((n : ℝ) - 1) * (1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2))) ^ R

/-- The connectivity criterion for blocks that are always connected, for example fixed connected blocks. -/
def ConnectivityWindows : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (Bs : List (RandomSchedule n)) (R : ℕ),
    R ≤ countBlocks RandomSchedule.AlwaysConnected Bs →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ((n : ℝ) - 1) * (4 * q / ((q : ℝ) + 1) ^ 2) ^ R

/-- **Block form.** If every pair influence of each of `R` independent blocks is at least `c`, then experiments with
any two queries have small advantage; for a mixed pair the rate is `1 - c (1 - q⁻²)`. -/
def InfluenceBlocks : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (Bs : List (RandomSchedule n)) (R : ℕ) (c : ℝ), 0 ≤ c →
    ∀ a : Matrix (Fin q) (Fin q) ℂ, NotScalar a → R ≤ countBlocks (RandomSchedule.Influences c a) Bs →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          (n : ℝ) ^ 2 * (1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2))) ^ R ∧
        (Q₁.forward ≠ Q₂.forward → (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          (n : ℝ) ^ 2 * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R)

end StrongDesign
