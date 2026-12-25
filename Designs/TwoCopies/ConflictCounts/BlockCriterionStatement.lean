import Designs.Model.TwoQueries.CriteriaStatement
import Designs.TwoCopies.ConflictCounts.WallCostStatement

/-!
# Strong 2-designs from independent random blocks: statements

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface. It states
one theorem for circuits made of independent blocks of gates, fixed or random, and its main special cases.

## Main definitions

* `minCharge g S A`: run the biased voter model through the gates of `S` from the set `A`. Each gate that has exactly
  one endpoint in the current set `D` (a conflict) costs `1 / g |D|`, and at a conflict `D` gains the other endpoint or
  loses the one it has. `minCharge` is the least total cost over all outcomes.
* `RandomSchedule.Charges g β B`: from every nontrivial set, the expectation of `min(1, minCharge)` over the block `B` is
  at least `β`, and the same for the reversed block.
* `edgeBlock w`: the block that consists of one random edge with law `w`.

## Main statements

* `BlockCriterion`: if `R` of the independent blocks satisfy `Charges g β` for some `g ≥ 1`, and
  `β R ≥ 8 ∑_{0<k<n} 1/g(k) + 18 log (2n/ε)`, every two-query experiment has advantage at most `ε`.
* `BlockCriterionTypical`: with `log (8n/(ε δ))` in place of `log (2n/ε)`, a schedule sampled once is, with probability at
  least `1 - δ`, a strong 2-design with error `ε`.
* `WallBlocks`: blocks that always meet at least `f(min(|A|, n-|A|))` conflicts from `A`: about
  `23 ∑_{s ≤ n/2} 1/f(s) + 26 log (2n/ε)` blocks.
* `SweepBoundary`: blocks that fire every edge of a connected graph of maximum degree `Δ` in which at least `b(s)` edges
  leave every set with `s` sites on its smaller side: about `23 Δ ∑_{s ≤ n/2} 1/b(s) + 26 log (2n/ε)` blocks.
* `RandomEdgeBoundary`: independent random edges for which every set of `k` sites has boundary weight at least
  `φ(k) ≥ c`: `8 ∑_{0<k<n} 1/φ(k) + (18/c) log (2n/ε)` gates.
* `InfluenceTime`: for copies of one random block, the 2-design time is the time in which a local operator spreads to
  every site, up to the factor `72 log (n²/ε) + 1`.
-/

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- The least total cost of the conflicts along a run of the voter model from `A`; a conflict at `D` costs `1 / g |D|`. -/
def minCharge (g : ℕ → ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [], _ => 0
  | e :: S, D =>
    if IsConflict D e then
      1 / g D.card + min (minCharge g S (insert e.1.1 (insert e.1.2 D))) (minCharge g S ((D.erase e.1.1).erase e.1.2))
    else minCharge g S D

/-- From every nontrivial set, the block and its reversal have expected truncated cost at least `β`. -/
def RandomSchedule.Charges (g : ℕ → ℝ) (β : ℝ) (B : RandomSchedule n) : Prop :=
  ∀ A : Finset (Fin n), ¬ Absorbed A →
    β ≤ B.mean (fun S => min 1 (minCharge g S A)) ∧ β ≤ B.mean (fun S => min 1 (minCharge g S.reverse A))

/-- One random edge with law `w`. -/
def edgeBlock (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) : RandomSchedule n where
  Ω := Edge n
  prob := w
  prob_nonneg := h0
  sum_prob := h1
  sched e := [e]

/-- The schedule `S` has advantage at most `ε` for every two-query experiment. -/
def IsStrongTwoDesign (q : ℕ) [NeZero q] (S : List (Edge n)) (ε : ℝ) : Prop :=
  ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S.get Q₁ Q₂ x ≤ ε

/-! ## The criterion -/

/-- **Independent random blocks.** The blocks of `Bs` without the property `Charges g β` are arbitrary. -/
def BlockCriterion : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (g : ℕ → ℝ) (β ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    (∀ k, 1 ≤ k → k < n → 1 ≤ g k) → 0 ≤ β → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (RandomSchedule.Charges g β) Bs →
    8 * ∑ k ∈ Finset.Ico 1 n, 1 / g k + 18 * Real.log (2 * n / ε) ≤ β * R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ε

open Classical in
/-- **Typical samples.** One schedule sampled from the independent blocks fails to be a strong 2-design with error `ε`
with probability at most `δ`. -/
def BlockCriterionTypical : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (g : ℕ → ℝ) (β ε δ : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    (∀ k, 1 ≤ k → k < n → 1 ≤ g k) → 0 ≤ β → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    R ≤ countBlocks (RandomSchedule.Charges g β) Bs →
    8 * ∑ k ∈ Finset.Ico 1 n, 1 / g k + 18 * Real.log (8 * n / (ε * δ)) ≤ β * R →
    (RandomSchedule.concat Bs).mean (fun S => if IsStrongTwoDesign q S ε then 0 else 1) ≤ δ

/-! ## Special cases -/

/-- Blocks that always meet at least `f(min(|A|, n - |A|))` conflicts from `A`, in either orientation. -/
def WallBlocks : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (f : ℕ → ℝ) (ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    AdmissibleF n f → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (fun B => ∀ ω, B.prob ω ≠ 0 → ∀ A : Finset (Fin n), ¬ Absorbed A →
      f (min A.card (n - A.card)) ≤ wallCost (B.sched ω) A) Bs →
    16 * sigmaF n f + 18 * Real.log (2 * n / ε) ≤ Real.log 2 * R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ε

/-- Sweeps of a graph of maximum degree `Δ`, in terms of its edge boundaries. -/
def SweepBoundary : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ q → 2 ≤ n →
    ∀ (Δ : ℕ) (b : ℕ → ℝ) (ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    (∀ v, G.degree v ≤ Δ) → AdmissibleF n b →
    (∀ A : Finset (Fin n), ¬ Absorbed A →
      b (min A.card (n - A.card)) ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card) →
    0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => ∀ ω, B.prob ω ≠ 0 → CoversG G (B.sched ω)) Bs →
    16 * (Δ * sigmaF n b) + 18 * Real.log (2 * n / ε) ≤ Real.log 2 * R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ε

/-- Independent random edges, in terms of the boundary weights. -/
def RandomEdgeBoundary : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (φ : ℕ → ℝ)
    (c ε : ℝ) (T : ℕ), 0 < c → (∀ k, 1 ≤ k → k < n → c ≤ φ k) →
    (∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A) → 0 < ε → ε ≤ 1 →
    8 * ∑ k ∈ Finset.Ico 1 n, 1 / φ k + 18 / c * Real.log (2 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))).advantage Q₁ Q₂ x ≤ ε

/-! ## The influence criterion is exact up to a logarithm -/

/-- The 2-design time is the time in which a local operator spreads to every site, up to a logarithm. Let `B` be a random
block and `a` any one-site operator that is not a scalar.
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

end StrongDesign
