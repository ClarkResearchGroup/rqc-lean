import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.WeightStatement

/-!
# The potential `1/(m₀ + M_o)`: statements of Lemma A and Lemma B(b)

Note: `Designs/TwoCopies/note/unified.md` (2026-11-22), Sections 2 and 3. The main line uses the weights of
`Designs/TwoCopies/WeightFunction/MovingWeights.lean` instead.

With `γ = (q² − λ)/(q² + 1)`, `m₀ = 2/γ`, `c = γ/(2 + γ)`, the function `ψ(M) = 1/(m₀ + M)` of the mass `M_o(V)`
decreases in expectation by at least `c k_o(j)/(m₀ + M)²` at every conflict on an edge of `G` (Lemma A).

## Main statements

* `LemmaA`: the one-conflict inequality, for every centre `o` (also `o ∉ V`).
* `LemmaBb`: `κ = (w_min/Ω) min(1, λ/(m₀ + 1))` is a lower bound for the isoperimetric ratio (`KappaBound`), for `w`
  supported on the edges of a connected `G`, `1 ≤ λ < q²`, `Ω ≥ volW o` for every `o`, and `w_min` a lower bound on the
  weights of the unordered edges of `G`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- The endpoint of a conflict that is outside `V`. -/
def outer (V : Finset (Fin n)) (e : Edge n) : Fin n := if e.1.1 ∈ V then e.1.2 else e.1.1

/-- Outer boundary `B_o(V) = ∑_{e conflict at V} w_e k_o(outer endpoint)`. -/
def boundaryW (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => IsConflict V e), w e * kWt G lam o (outer V e)

/-- `κ` is a lower bound for the isoperimetric ratio of Theorem U. -/
def KappaBound (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (q : ℕ) (lam κ : ℝ) : Prop :=
  ∀ (o : Fin n) (V : Finset (Fin n)), ¬ Absorbed V → 1 ≤ massW G lam o V →
    κ * ((m0U q lam + massW G lam o V) * defW G lam o V) ≤ boundaryW G w lam o V * (m0U q lam + volW G lam o)

/-- Lemma A: at a conflict on the edge `{i, j}` of `G` (`i ∈ V`, `j ∉ V`), for every centre `o`,
`p ψ(M_o(V + j)) + (1 − p) ψ(M_o(V − i)) ≤ ψ(M_o(V)) − c k_o(j)/(m₀ + M_o(V))²`, `ψ(M) = 1/(m₀ + M)`. -/
def LemmaA : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (o i j : Fin n) (V : Finset (Fin n)),
    2 ≤ q → G.Connected → 1 ≤ lam → lam < (q : ℝ) ^ 2 → G.Adj i j → i ∈ V → j ∉ V →
    coefP q / (m0U q lam + massW G lam o (insert j V)) +
        (1 - coefP q) / (m0U q lam + massW G lam o (V.erase i)) ≤
      1 / (m0U q lam + massW G lam o V) - cU q lam * kWt G lam o j / (m0U q lam + massW G lam o V) ^ 2

/-- Lemma B(b): `w_min ≤ w(x, y) + w(y, x)` on the edges of `G` and `Ω ≥ volW o` give
`κ = (w_min/Ω) min(1, λ/(m₀ + 1))`. -/
def LemmaBb : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω wmin : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → 1 ≤ lam → lam < (q : ℝ) ^ 2 → (∀ o, volW G lam o ≤ Ω) →
    0 ≤ wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    KappaBound G w q lam (kappaB q lam wmin Ω)

end StrongDesign
