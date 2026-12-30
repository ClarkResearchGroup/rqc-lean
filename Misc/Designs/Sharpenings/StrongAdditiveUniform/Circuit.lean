import Misc.Designs.Sharpenings.StrongAdditiveUniform.BellWalk
import Misc.Designs.Sharpenings.StrongAdditiveUniform.LightCone

/-!
# What the shared argument uses about a random circuit

A `Circuit` consists of independent random steps: a layer of gates on a random perfect matching, or one gate on a random pair of
sites. The proof that the coefficient of `log n` does not depend on `k` uses the circuit only through the properties below.
Each of them is a statement with explicit numbers.

## Main definitions

* `Grows`: a nonempty support has more than `x` sites after `T` steps, except with probability `δ`;
* `Stays`: a support with more than `y` sites has more than `x` sites after up to `T` steps, except with probability `δ`;
* `EntropyDecays`, `EntropyDecaysFwd`: the relative entropy to the Haar average is at most `e` after `T₀` steps;
* `CompDecays`: the recursion for the components on small sets of sites;
* `Merges`: one step lowers the potential of a partition of the sites;
* `HasGap`: the squared Hilbert-Schmidt distance to the Haar average decreases by the factor `g` in every step.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n : ℕ}

/-- **A circuit with independent random steps.** `many T` is the law of `T` steps. -/
structure Circuit (n : ℕ) where
  /-- One step. -/
  one : SiteLaw n
  /-- `T` steps. -/
  many : ℕ → SiteLaw n
  /-- The average over `T` steps is the `T`-th iterate of the average over one step. -/
  ch_many : ∀ (q p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (T : ℕ) (X : SecOp n q p p' α),
    (many T).ch q p p' α X = (one.ch q p p' α)^[T] X

/-- Layers of gates on random perfect matchings. -/
def matchCircuit (n : ℕ) : Circuit n where
  one := matchSL n 1
  many := matchSL n
  ch_many q p p' α _ _ T X := by rw [iterate_matchSL, ch_matchSL]

/-- Gates on random pairs of sites. -/
def pairCircuit (hn : 2 ≤ n) : Circuit n where
  one := pairSL hn 1
  many := pairSL hn
  ch_many q p p' α _ _ T X := by rw [iterate_pairSL, ch_pairSL]

namespace Circuit

variable (𝒞 : Circuit n) (q : ℕ)

/-- The average operator after `T` steps. -/
def run (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (T : ℕ) (X : SecOp n q p p' α) : SecOp n q p p' α :=
  (𝒞.many T).ch q p p' α X

/-- The mean of a function of the support after one step, for `k = 2`. -/
def suppStep (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) : ℝ :=
  ∑ ω, 𝒞.one.wt ω * suppEx q (𝒞.one.gates ω) fun φ => F (φ V)

/-- A nonempty support has more than `x` sites after `T` steps, except with probability `δ`. -/
def Grows (T : ℕ) (x δ : ℝ) : Prop := ∀ V : Finset (Fin n), V.Nonempty → (𝒞.suppStep q)^[T] (smallInd x) V ≤ δ

/-- A support with more than `y` sites has more than `x` sites after up to `T` steps, except with probability `δ`. -/
def Stays (T : ℕ) (y x δ : ℝ) : Prop :=
  ∀ s ≤ T, ∀ V : Finset (Fin n), y < V.card → (𝒞.suppStep q)^[s] (smallInd x) V ≤ δ

/-- **Entropy decay in the mixed sectors.** If the weights of the Bell pairs on at most `ℓ` sites are at most three times the
uniform ones after `a` steps and any further gates, the relative entropy to the Haar average is at most `e` after `T₀` more
steps. -/
def EntropyDecays (k ℓ T₀ : ℕ) (e : ℝ) : Prop :=
  ∀ (r r' : ℕ), (r + 1) + (r' + 1) ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ₀ : SecOp n q (r + 1) (r' + 1) α),
    ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a : ℕ,
        (∀ (l : List (Edge n)) (S : Finset (Fin n)), S.card ≤ ℓ → (bellK α S *
          chanList (r + 1) (r' + 1) α l (𝒞.run q (r + 1) (r' + 1) α a (Rqc.mixId δ ρ₀))).trace.re ≤ 3 * bellU q S) →
        ∀ T, T₀ ≤ T → Rqc.Drel (𝒞.run q (r + 1) (r' + 1) α (a + T) (Rqc.mixId δ ρ₀))
          (haarCE (r + 1) (r' + 1) α (Rqc.mixId δ ρ₀)) ≤ e

/-- **Entropy decay for copies of one kind.** No condition on Bell pairs is needed. -/
def EntropyDecaysFwd (k T₀ : ℕ) (e : ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ₀ : SecOp n q p 0 α),
    ρ₀ ∈ Rqc.stateSet (PReg n q p 0 × α) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T, T₀ ≤ T →
      Rqc.Drel (𝒞.run q p 0 α T (Rqc.mixId δ ρ₀)) (haarCE p 0 α (Rqc.mixId δ ρ₀)) ≤ e

/-- **The recursion for the components.** If all components on `w ≤ J` sites are at most `z ^ w` at every time, the squares of
those on `w ≤ J'` sites have a sum of at most `D` after `T` steps. -/
def CompDecays (t J J' : ℕ) (z D : ℝ) (T : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) (π : Equiv.Perm (Fin t)) (N : ℝ), 0 < N →
    (∀ (s : ℕ) (B : Finset (Fin n)), 1 ≤ B.card → B.card ≤ J → compNorm π B (𝒞.run q t 0 α s Z) ≤ z ^ B.card * N) →
      ∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then compNorm π B (𝒞.run q t 0 α T Z) ^ 2 else 0) ≤ D * N ^ 2

/-- **Merging.** One step lowers the potential `crossPot` of a partition by `μ` times the number of separated pairs per site. The
statement allows for an additive constant `D`. -/
def Merges (t : ℕ) (μ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) (a b D N : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ D → 0 < N →
    (∀ P, ValidP P → hsN (partCE t α P Z) ≤ (D + Real.exp (b + a * crossPot P)) * N) →
      ∀ P, ValidP P →
        hsN (partCE t α P (𝒞.one.ch q t 0 α Z)) ≤ (D + Real.exp (b + a * crossPot P - a * μ * sepRho P)) * N

/-- **The gap.** The squared distance to the Haar average decreases by the factor `g` in every step. -/
def HasGap (k : ℕ) (g : ℝ) : Prop :=
  ∀ p p' : ℕ, p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α] (X : SecOp n q p p' α) (T : ℕ),
    hsN (𝒞.run q p p' α T X - haarCE p p' α X) ≤ g ^ T * hsN X

variable {𝒞 q}

theorem run_eq_iterate {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) (X : SecOp n q p p' α) :
    𝒞.run q p p' α T X = (𝒞.one.ch q p p' α)^[T] X := 𝒞.ch_many q p p' α T X

theorem run_zero {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (X : SecOp n q p p' α) : 𝒞.run q p p' α 0 X = X :=
  run_eq_iterate 0 X

theorem run_add {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (s T : ℕ) (X : SecOp n q p p' α) :
    𝒞.run q p p' α (s + T) X = 𝒞.run q p p' α T (𝒞.run q p p' α s X) := by
  rw [run_eq_iterate, run_eq_iterate, run_eq_iterate, Nat.add_comm, Function.iterate_add_apply]

theorem run_succ {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) (X : SecOp n q p p' α) :
    𝒞.run q p p' α (T + 1) X = 𝒞.one.ch q p p' α (𝒞.run q p p' α T X) := by
  rw [run_eq_iterate, run_eq_iterate, Function.iterate_succ_apply']

end Circuit

theorem run_matchCircuit {q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) (X : SecOp n q p p' α) :
    (matchCircuit n).run q p p' α T X = matchOut p p' α n T X := by
  show (matchSL n T).ch q p p' α X = _
  rw [ch_matchSL]

theorem run_pairCircuit (hn : 2 ≤ n) {q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) (X : SecOp n q p p' α) :
    (pairCircuit hn).run q p p' α T X = annChanW p p' α (unifW n) T X := by
  show (pairSL hn T).ch q p p' α X = _
  rw [ch_pairSL]

end StrongKDesign.UnifAdd

end
