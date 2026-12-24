import Mathlib

/-!
# The spectral gap of the path Hamiltonian of random two-site gates: statements

This file imports only Mathlib and is the audit surface: it defines every object from scratch and states the results
as propositions. The proofs are in `PathGap/Chain.lean`, `PathGap/Sharp.lean` and `PathGap/Value.lean`.

## Setting

The open path `0 — 1 — ⋯ — (n − 1)` carries one qudit of dimension `q` per site; the register has the basis
`Reg n q = Fin n → Fin q`. Operators on `t` copies of the register are matrices indexed by `Fin t → Reg n q`, with the
Hilbert–Schmidt pairing `re tr (Xᴴ Y)`. On them act two twirls:

* `edgeTwirl q t i X = ∫ (u^{⊗t}) X (u^{⊗t})ᴴ du`, with `u` a Haar unitary on the sites `i, i + 1`;
* `globalTwirl q t n X = ∫ (U^{⊗t}) X (U^{⊗t})ᴴ dU`, with `U` a Haar unitary on the whole register.

Both are orthogonal projections, and the path Hamiltonian is `∑_i (id − edgeTwirl i)`.

## Statements

Write `overlap q = q / (q² + 1)`.

* `PathGapAt q t n Δ`: the path Hamiltonian on `n` sites and `t` copies is at least `Δ (id − globalTwirl)`.
* `pathGap q k`: the largest `Δ` that works for all orders `1 ≤ t ≤ k` and all lengths `n ≥ 2`.
* `ThreeSiteBound q t`: on three sites, `‖E₁ E₀ − G‖ ≤ overlap q` for the two edge twirls `E₀, E₁` and the global
  twirl `G`. **This is a hypothesis of `ChainTheorem` and `PathGapValue`.** For `q ≥ 3` it is proved at every order `t`
  (`threeSiteTheorem` in `PathGap/Main.lean`), and `PathGap/MainStatement.lean` states the resulting theorems without
  the hypothesis. For `q = 2` numerics give `‖E₁ E₀ − G‖ = 1/2 > 2/5` at `t = 4`, and a violation at one order persists
  at higher orders (tensor with the identity on the extra copies). So for `q = 2` the two conditional theorems have
  content only at orders up to 3.
* `ChainTheorem`: the three-site bound at order `t` gives gap at least `1 − 2 overlap(q) cos (π / n)` at order `t`, for
  every length `n ≥ 2`.
* `SharpTheorem`: for `t ≥ 2` no larger constant is possible. No hypothesis is needed.
* `PathGapValue`: if the three-site bound holds for all orders `1 ≤ t ≤ k`, and `k ≥ 2`, then
  `pathGap q k = (q − 1)² / (q² + 1)`.
-/

open Matrix MeasureTheory

noncomputable section

namespace PathGap

/-! ## Unitary groups and Haar measure -/

/-- The unitary group of `ℂ^ι`. -/
abbrev UG (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.unitaryGroup ι ℂ

instance instCompactSpaceUG (ι : Type*) [Fintype ι] [DecidableEq ι] : CompactSpace (UG ι) := by
  refine isCompact_iff_compactSpace.mp ?_
  let K : Set (Matrix ι ι ℂ) := {U | ∀ i j, U i j ∈ Metric.closedBall (0:ℂ) 1}
  have hK : IsCompact K := by
    have hK' : K = Set.pi Set.univ (fun _ : ι => Set.pi Set.univ
        (fun _ : ι => Metric.closedBall (0:ℂ) 1)) := by
      ext U
      simp only [K, Set.mem_ofPred_eq]
      exact ⟨fun h => Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => h i j,
        fun h i j => Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j⟩
    rw [hK']
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix ι ι ℂ)) ?_
  intro U hU i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

/-- Haar probability measure on `U(ι)`. -/
def haar (ι : Type*) [Fintype ι] [DecidableEq ι] : Measure (UG ι) := Measure.haarMeasure ⊤

/-! ## The register, copies and gates -/

/-- Basis of the register of `n` qudits of dimension `q`. -/
abbrev Reg (n q : ℕ) := Fin n → Fin q

/-- Operators on `t` copies of the register. -/
abbrev Op (n q t : ℕ) := Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ

/-- `V^{⊗t}`: `(V^{⊗t})_{x y} = ∏_c V_{x_c y_c}`. -/
def copies {ι : Type*} (t : ℕ) (V : Matrix ι ι ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun x y => ∏ c, V (x c) (y c)

/-- The left site `i` of the edge `(i, i + 1)`. -/
def siteL {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1, by have := i.2; omega⟩

/-- The right site `i + 1` of the edge `(i, i + 1)`. -/
def siteR {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1 + 1, by have := i.2; omega⟩

/-- A two-site gate `u` acting on the sites `i, i + 1` of the register, and as the identity on the other sites. -/
def gateAt {n q : ℕ} (i : Fin (n - 1)) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y =>
    if ∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k then u (x (siteL i), x (siteR i)) (y (siteL i), y (siteR i)) else 0

/-! ## The twirls -/

/-- The twirl over a Haar gate on the edge `(i, i + 1)`: `X ↦ ∫ u^{⊗t} X (u^{⊗t})ᴴ du`, entrywise. -/
def edgeTwirl (q t : ℕ) {n : ℕ} (i : Fin (n - 1)) (X : Op n q t) : Op n q t :=
  Matrix.of fun x y => ∫ u : UG (Fin q × Fin q),
    (copies t (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * X *
      (copies t (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))ᴴ) x y ∂haar (Fin q × Fin q)

/-- The twirl over a Haar unitary on the whole register: `X ↦ ∫ U^{⊗t} X (U^{⊗t})ᴴ dU`, entrywise. -/
def globalTwirl (q t n : ℕ) (X : Op n q t) : Op n q t :=
  Matrix.of fun x y => ∫ U : UG (Reg n q),
    (copies t (U : Matrix (Reg n q) (Reg n q) ℂ) * X * (copies t (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ) x y
      ∂haar (Reg n q)

/-! ## The gap -/

/-- The path Hamiltonian on `n` sites and `t` copies satisfies `∑_i (id − E_i) ≥ Δ (id − G)` for the Hilbert–Schmidt
pairing: `Δ re tr (Xᴴ (X − G X)) ≤ ∑_i re tr (Xᴴ (X − E_i X))` for every operator `X`. -/
def PathGapAt (q t n : ℕ) (Δ : ℝ) : Prop :=
  ∀ X : Op n q t, Δ * (Xᴴ * (X - globalTwirl q t n X)).trace.re ≤
    ∑ i : Fin (n - 1), (Xᴴ * (X - edgeTwirl q t i X)).trace.re

/-- The path gap of order `k`: the supremum of the `Δ` for which `PathGapAt q t n Δ` holds for all orders `1 ≤ t ≤ k`
and all lengths `n ≥ 2`. -/
def pathGap (q k : ℕ) : ℝ := sSup {Δ : ℝ | ∀ t, 1 ≤ t → t ≤ k → ∀ n, 2 ≤ n → PathGapAt q t n Δ}

/-- `q / (q² + 1)`, the largest nontrivial overlap of two neighbouring edge twirls at second order. -/
def overlap (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1)

/-- **The three-site bound** at order `t`: on three sites, `‖(E₁ E₀ − G) X‖ ≤ overlap q ‖X‖` in Hilbert–Schmidt norm,
where `E₀, E₁` are the twirls on the edges `(0, 1)`, `(1, 2)` and `G` is the global twirl. It is a hypothesis of
`ChainTheorem` and `PathGapValue`. For `q ≥ 3` it is proved in `PathGap/Main.lean` (`threeSiteTheorem`); numerically it
fails for `q = 2`, `t ≥ 4` (see the module docstring). -/
def ThreeSiteBound (q t : ℕ) : Prop :=
  ∀ X : Op 3 q t,
    ((edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X) - globalTwirl q t 3 X)ᴴ *
      (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X) - globalTwirl q t 3 X)).trace.re ≤
    overlap q ^ 2 * (Xᴴ * X).trace.re

/-! ## The theorems -/

/-- The three-site bound at order `t` implies the gap `1 − 2 overlap(q) cos (π / n)` at order `t` and every length. -/
def ChainTheorem : Prop :=
  ∀ q t : ℕ, 2 ≤ q → ThreeSiteBound q t → ∀ n, 2 ≤ n →
    PathGapAt q t n (1 - 2 * overlap q * Real.cos (Real.pi / n))

/-- For `t ≥ 2` the constant `1 − 2 overlap(q) cos (π / n)` cannot be improved. -/
def SharpTheorem : Prop :=
  ∀ q t n : ℕ, 2 ≤ q → 2 ≤ t → 2 ≤ n → ∀ Δ : ℝ, PathGapAt q t n Δ →
    Δ ≤ 1 - 2 * overlap q * Real.cos (Real.pi / n)

/-- The value of the path gap of order `k ≥ 2`, given the three-site bound up to order `k`. The hypothesis
is proved for `q ≥ 3` (`threeSiteTheorem` in `PathGap/Main.lean`) and numerically fails for `q = 2`, `k ≥ 4`. -/
def PathGapValue : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 2 ≤ k → (∀ t, 1 ≤ t → t ≤ k → ThreeSiteBound q t) →
    pathGap q k = ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)

end PathGap

end
