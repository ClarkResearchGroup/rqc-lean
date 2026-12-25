import Designs.Model.TwoQueries.WindowStatement

/-!
# One Lyapunov function for the voter model on every graph: statements (windows)

Note: `Designs/TwoCopies/note/unified.md` (2026-11-22), Sections 1, 2 and 4. This file imports only Mathlib (through
`Designs.Model.TwoQueries.WindowStatement`) and is an audit surface. The i.i.d.-edge results of the same note are in
`Designs/Model/TwoQueries/RandomEdgeStatement.lean` (Lemma B(b)) and
`Misc/Designs/StrongDesign/RandomEdge/Statement.lean` (Theorem U, Lemma B(a)).

For a connected graph `G`, a parameter `1 ≤ λ < q²` and a centre `o`, the weight of a site is
`k_o(z) = λ^{−dist(o, z)}`; `massW`, `defW`, `volW` are the weight inside `V`, outside `V`, and in total.
With `γ = (q² − λ)/(q² + 1)`, `m₀ = 2/γ`, `c = γ/(2 + γ)`, the function `ψ(M) = 1/(m₀ + M)` of the mass decreases in
expectation by at least `c k_o(j)/(m₀ + M)²` at every conflict on an edge of `G` (Lemma A).

## Main statements

* `LemmaA`: the one-conflict inequality, for every centre `o` (also `o ∉ V`).
* `OmegaDegree`: for maximum degree `≤ Δ` and `λ > Δ − 1`, `volW o ≤ 1 + Δ/(λ − Δ + 1)` for every centre.
* `TheoremW`: if every gate of `S` is an edge of `G` and `S` contains `R` blocks, each firing every edge of `G` at
  least once, then `alpha(S, V) ≤ Ω² λ^{diam} (1 − ρ)^R`, `ρ = c(m₀ + 1)/(4 λ Δ Ω² (m₀ + Ω))`, where `Ω` bounds every
  `volW o`. No bound on how often an edge fires in a block; gates between blocks are arbitrary edges of `G`.
* `TheoremWTau`: with `Ω = 1 + Δ/(λ − Δ + 1)` (`Δ − 1 < λ`), `R ≥ (diam log λ + 2 log Ω + log(n/ε))/ρ` gives
  `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- Weight `k_o(z) = λ^{−dist(o, z)}` of the site `z` seen from the centre `o`. -/
def kWt (G : SimpleGraph (Fin n)) (lam : ℝ) (o z : Fin n) : ℝ := lam⁻¹ ^ G.dist o z

/-- Mass `M_o(V) = ∑_{z ∈ V} k_o(z)`. -/
def massW (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ := ∑ z ∈ V, kWt G lam o z

/-- Deficit `D_o(V) = ∑_{z ∉ V} k_o(z)`. -/
def defW (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ := ∑ z ∈ Vᶜ, kWt G lam o z

/-- Weighted volume `Ω_o = ∑_z k_o(z)`. -/
def volW (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) : ℝ := ∑ z, kWt G lam o z

/-- `γ = (q² − λ)/(q² + 1)`. -/
def gamU (q : ℕ) (lam : ℝ) : ℝ := ((q : ℝ) ^ 2 - lam) / ((q : ℝ) ^ 2 + 1)

/-- `m₀ = 2/γ`. -/
def m0U (q : ℕ) (lam : ℝ) : ℝ := 2 / gamU q lam

/-- `c = γ/(2 + γ)`. -/
def cU (q : ℕ) (lam : ℝ) : ℝ := gamU q lam / (2 + gamU q lam)

/-- The contraction rate of Theorem W, `ρ = c (m₀ + 1)/(4 λ Δ Ω² (m₀ + Ω))`. -/
def rhoW (q : ℕ) (lam : ℝ) (Δ : ℕ) (Ω : ℝ) : ℝ :=
  cU q lam * (m0U q lam + 1) / (4 * lam * Δ * Ω ^ 2 * (m0U q lam + Ω))

/-- The volume bound for maximum degree `Δ`: `Ω = 1 + Δ/(λ − Δ + 1)`. -/
def omegaDeg (lam : ℝ) (Δ : ℕ) : ℝ := 1 + Δ / (lam - Δ + 1)

/-- A block fires every edge of `G` at least once. -/
def CoversG (G : SimpleGraph (Fin n)) (B : List (Edge n)) : Prop :=
  ∀ x y, G.Adj x y → ∃ e ∈ B, edgeSym e = s(x, y)

/-- Lemma A: at a conflict on the edge `{i, j}` of `G` (`i ∈ V`, `j ∉ V`), for every centre `o`,
`p ψ(M_o(V + j)) + (1 − p) ψ(M_o(V − i)) ≤ ψ(M_o(V)) − c k_o(j)/(m₀ + M_o(V))²`, `ψ(M) = 1/(m₀ + M)`. -/
def LemmaA : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (o i j : Fin n) (V : Finset (Fin n)),
    2 ≤ q → G.Connected → 1 ≤ lam → lam < (q : ℝ) ^ 2 → G.Adj i j → i ∈ V → j ∉ V →
    coefP q / (m0U q lam + massW G lam o (insert j V)) +
        (1 - coefP q) / (m0U q lam + massW G lam o (V.erase i)) ≤
      1 / (m0U q lam + massW G lam o V) - cU q lam * kWt G lam o j / (m0U q lam + massW G lam o V) ^ 2

/-- Volume bound for maximum degree `Δ`: `Ω_o ≤ 1 + Δ/(λ − Δ + 1)` when `Δ − 1 < λ`. -/
def OmegaDegree : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (lam : ℝ) (o : Fin n),
    G.Connected → (∀ v, G.degree v ≤ Δ) → (Δ : ℝ) - 1 < lam → 1 ≤ lam →
    volW G lam o ≤ omegaDeg lam Δ

/-- Theorem W: gates on edges of `G`, `R` blocks each firing every edge of `G`; then
`alpha(S, V) ≤ Ω² λ^{diam G} (1 − ρ)^R`. -/
def TheoremW : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (lam Ω : ℝ) (L R : ℕ)
    (S : Fin L → Edge n) (V : Finset (Fin n)),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → lam < (q : ℝ) ^ 2 →
    (∀ o, volW G lam o ≤ Ω) → (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) →
    alphaFrom q S V ≤ Ω ^ 2 * lam ^ G.diam * (1 - rhoW q lam Δ Ω) ^ R

/-- Theorem W, explicit form for maximum degree `Δ` with `Δ − 1 < λ < q²`: with `Ω = 1 + Δ/(λ − Δ + 1)`,
`R ≥ (diam log λ + 2 log Ω + log(n/ε))/ρ` blocks give `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. -/
def TheoremWTau : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (lam ε : ℝ) (L R : ℕ)
    (S : Fin L → Edge n),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam → lam < (q : ℝ) ^ 2 →
    0 < ε → ε ≤ 1 → (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) →
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        rhoW q lam Δ (omegaDeg lam Δ) ≤ R →
    tau (q := q) S ≤ ε ∧ tau (q := q) (rev S) ≤ ε

end StrongDesign
