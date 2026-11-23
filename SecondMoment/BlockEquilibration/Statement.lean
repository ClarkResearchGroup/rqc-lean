import Mathlib

/-!
# Relative-error equilibration in connected blocks: statement

Audit surface for the theorem of the draft *Relative-error equilibration in logarithmically many
connected blocks* (31 October 2026). Imports only Mathlib. The proof is in
`BlockEquilibration/Main.lean`.

One correction to the draft: Theorem 1 needs `1 ≤ K`. For `n = 2`, `K = 0` the schedule is empty,
`δ = 0` and `P_S` is the identity, which is not within a factor `1` of `π_s`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-- Configurations `x ∈ {±1}ⁿ`, with `true` for `+1`. -/
abbrev Config (n : ℕ) := Fin n → Bool

/-- The value of a coordinate in `{±1}`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- `χ(x) = ∏ᵢ xᵢ`. -/
def parity {n : ℕ} (x : Config n) : ℝ := ∏ i, spin (x i)

/-- The product measure `π(x) = ∏ᵢ (1 + xᵢ/q)/2`. -/
def piWeight {n : ℕ} (q : ℝ) (x : Config n) : ℝ := ∏ i, (1 + spin (x i) / q) / 2

/-- `π_s(τ) = π(τ | χ = χ(τ))`, the conditional measure on the sector of `τ`. -/
def sectorWeight {n : ℕ} (q : ℝ) (τ : Config n) : ℝ :=
  piWeight q τ / ∑ y : Config n with parity y = parity τ, piWeight q y

/-- A gate acts on a pair of distinct sites. -/
structure Gate (n : ℕ) where
  fst : Fin n
  snd : Fin n
  ne : fst ≠ snd

/-- `x^e`: both coordinates of the pair flipped. -/
def Gate.flip {n : ℕ} (e : Gate n) (x : Config n) : Config n :=
  fun k => if k = e.fst ∨ k = e.snd then !x k else x k

/-- The kernel `P_e`: stay at `x` or move to `x^e`, in proportion to `π`. -/
def gateKernel {n : ℕ} (q : ℝ) (e : Gate n) : Matrix (Config n) (Config n) ℝ := fun x y =>
  (if y = x then piWeight q x / (piWeight q x + piWeight q (e.flip x)) else 0) +
  (if y = e.flip x then piWeight q (e.flip x) / (piWeight q x + piWeight q (e.flip x)) else 0)

/-- `P_S = P_{e₁} ⋯ P_{e_m}`: the head of the list fires first. -/
def schedKernel {n : ℕ} (q : ℝ) (S : List (Gate n)) : Matrix (Config n) (Config n) ℝ :=
  (S.map (gateKernel q)).prod

/-- The graph on the sites whose edges are the pairs of a list of gates. -/
def gateGraph {n : ℕ} (W : List (Gate n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {z | ∃ e ∈ W, z = s(e.fst, e.snd)}

/-- Positions `a, …, b` of `S` form a window: their gates give a connected graph on all sites. -/
def IsWindow {n : ℕ} (S : List (Gate n)) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < S.length ∧ (gateGraph ((S.drop a).take (b + 1 - a))).Connected

/-- `S` contains `K` pairwise disjoint windows. -/
def HasDisjointWindows {n : ℕ} (S : List (Gate n)) (K : ℕ) : Prop :=
  ∃ w : Fin K → ℕ × ℕ, (∀ k, IsWindow S (w k).1 (w k).2) ∧
    ∀ k l, k ≠ l → Disjoint (Finset.Icc (w k).1 (w k).2) (Finset.Icc (w l).1 (w l).2)

/-- `K(S)`, the largest number of pairwise disjoint windows of `S`. -/
def windowNumber {n : ℕ} (S : List (Gate n)) : ℕ := sSup {K | HasDisjointWindows S K}

/-- `θ = 4q/(q+1)²`. -/
def theta (q : ℝ) : ℝ := 4 * q / (q + 1) ^ 2

/-- `δ = (n-2) θ^K`. -/
def delta (n : ℕ) (q : ℝ) (K : ℕ) : ℝ := ((n : ℝ) - 2) * theta q ^ K

/-- `ε(S)`: the largest relative deviation over pairs of states of equal parity. -/
def relError {n : ℕ} (q : ℝ) (S : List (Gate n)) : ℝ :=
  ⨆ p : {p : Config n × Config n // parity p.1 = parity p.2},
    |schedKernel q S p.1.1 p.1.2 / sectorWeight q p.1.2 - 1|

/-- **Theorem 1**, for any `K ≥ 1` disjoint windows (in particular `K = K(S)`). -/
def MainTheorem : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S : List (Gate n)) (K : ℕ), 2 ≤ n → 1 < q → 1 ≤ K →
    HasDisjointWindows S K → delta n q K < 1 →
    ∀ σ τ : Config n, parity σ = parity τ →
      1 - delta n q K ≤ schedKernel q S σ τ / sectorWeight q τ ∧
      schedKernel q S σ τ / sectorWeight q τ ≤ 1 / (1 - delta n q K)

/-- The bound on `ε(S)` in Theorem 1, with `K = K(S)`. -/
def RelErrorBound : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S : List (Gate n)), 2 ≤ n → 1 < q → 1 ≤ windowNumber S →
    delta n q (windowNumber S) < 1 →
    relError q S ≤ delta n q (windowNumber S) / (1 - delta n q (windowNumber S))

/-- **Corollary 2**: `C_q (log n + log (1/ε))` connected blocks give relative error `ε`. -/
def DepthCorollary : Prop :=
  ∀ (n : ℕ) (q ε : ℝ) (S : List (Gate n)), 2 ≤ n → 1 < q → 0 < ε → ε ≤ 1 →
    2 / Real.log ((q + 1) ^ 2 / (4 * q)) * (Real.log n + Real.log (1 / ε)) ≤ windowNumber S →
    relError q S ≤ ε

end BlockEquilibration
