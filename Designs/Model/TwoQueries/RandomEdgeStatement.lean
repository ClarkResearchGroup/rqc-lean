import Designs.Model.TwoQueries.WeightStatement

/-!
# Gates on independently sampled edges: statements

Notes: `Designs/TwoCopies/note/random_edges.md` (the annealed reduction) and `Designs/TwoCopies/note/unified.md`
(Theorem U, Lemma B), both 2026-11-22. This file imports only Mathlib (through
`Designs.Model.TwoQueries.WeightStatement`) and is an audit surface.

Model: `w : Edge n → ℝ` is a probability vector on ordered edges; gate `t` acts on an independent edge `e_t ∼ w` and is
Haar on `U(q²)`. The ensemble of length `T` averages the circuit ensemble of each schedule `S : Fin T → Edge n` with
weight `∏_t w(S t)` (`annAdvantage`). The annealed voter model is the voter model with a fresh `w`-edge at each step,
`annVoter q w = ∑_e w_e · voterGate q e`; `abarFrom q w T V` is the probability that it is not absorbed after `T` steps.
An unordered edge `{x, y}` has weight `w(x, y) + w(y, x)`.

## Main statements

* `AnnealedReduction`: every mixed-type experiment (one forward and one backward query) has advantage at most
  `∑_y abarFrom q w T {y}` against the i.i.d. ensemble (Theorems 1 and 2, averaged).
* `LemmaBb`: `κ = (w_min/Ω) min(1, λ/(m₀ + 1))` is a lower bound for the isoperimetric ratio (`KappaBound`), for `w`
  supported on the edges of a connected `G`, `1 ≤ λ < q²`, `Ω ≥ volW o` for every `o`, and `w_min` a lower bound on the
  weights of the unordered edges of `G`.

Theorem U, Lemma B(a) and the explicit forms (`TheoremU`, `LemmaBa`, `TheoremUTau`, `TheoremUSparsestTau`) are stated in
`Misc/Designs/StrongDesign/RandomEdge/Statement.lean`.

Propositions R1, R4 and K1 of the note (`PropR1`, `PropR4`, `CompleteK1`, `CompleteK1Tau`; superseded) are stated in
`Misc/Designs/StrongDesign/RandomEdgeStatement.lean`.

Same-type experiments (R5, K2 of the note) are not stated: they go through the sign chain of `theta_channel.md`, which
is not formalized.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The i.i.d. ensemble and the annealed voter model -/

/-- The edge with its endpoints swapped. -/
def edgeSwap (e : Edge n) : Edge n := ⟨(e.1.2, e.1.1), e.2.symm⟩

/-- Probability `∏_t w(S t)` of the schedule `S`. -/
def schedWeight (w : Edge n → ℝ) {T : ℕ} (S : Fin T → Edge n) : ℝ := ∏ t, w (S t)

/-- Advantage of an experiment between the i.i.d. ensemble of length `T` and Haar. -/
def annAdvantage [NeZero q] (w : Edge n → ℝ) (T : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (Q₁ Q₂ : Query) (x : Experiment n q α) : ℝ :=
  |(∑ S : Fin T → Edge n, schedWeight w S * ∫ g, accept Q₁ Q₂ x (circuit S g) ∂ gateMeasure q T) -
    ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q)|

/-- One step of the annealed voter model. -/
def annVoter (q : ℕ) (w : Edge n → ℝ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := ∑ e, w e • voterGate q e

/-- `ᾱ_V(T)`: the annealed voter started at `V` is not absorbed after `T` steps. -/
def abarFrom (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) : ℝ :=
  ∑ D ∈ Finset.univ.filter (fun D => ¬ Absorbed D), (annVoter q w ^ T) V D

/-- `w` is a probability vector on ordered edges, supported on the edges of `G`. -/
def IsSampling (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∀ e, w e ≠ 0 → G.Adj e.1.1 e.1.2

instance (A : Finset (Fin n)) (e : Edge n) : Decidable (IsConflict A e) := by unfold IsConflict; infer_instance

/-- Weight of the edges leaving `A`, `w(∂A) = ∑_{e conflict at A} w_e` (both orientations). -/
def cutW (w : Edge n → ℝ) (A : Finset (Fin n)) : ℝ := ∑ e ∈ Finset.univ.filter (fun e => IsConflict A e), w e

/-- The endpoint of a conflict that is outside `V`. -/
def outer (V : Finset (Fin n)) (e : Edge n) : Fin n := if e.1.1 ∈ V then e.1.2 else e.1.1

/-- Outer boundary `B_o(V) = ∑_{e conflict at V} w_e k_o(outer endpoint)`. -/
def boundaryW (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => IsConflict V e), w e * kWt G lam o (outer V e)

/-- `κ` is a lower bound for the isoperimetric ratio of Theorem U. -/
def KappaBound (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (q : ℕ) (lam κ : ℝ) : Prop :=
  ∀ (o : Fin n) (V : Finset (Fin n)), ¬ Absorbed V → 1 ≤ massW G lam o V →
    κ * ((m0U q lam + massW G lam o V) * defW G lam o V) ≤ boundaryW G w lam o V * (m0U q lam + volW G lam o)

/-- The bound of Lemma B(b), `κ = (w_min/Ω) min(1, λ/(m₀ + 1))`. -/
def kappaB (q : ℕ) (lam wmin Ω : ℝ) : ℝ := wmin / Ω * min 1 (lam / (m0U q lam + 1))

/-! ## Statements -/

/-- Theorems 1 and 2 for the i.i.d. ensemble: mixed-type advantage `≤ ∑_y ᾱ_y(T)`. -/
def AnnealedReduction : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (T : ℕ) (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        annAdvantage (q := q) w T Q₁ Q₂ x ≤ ∑ y, abarFrom q w T {y}

/-- Lemma B(b): `w_min ≤ w(x, y) + w(y, x)` on the edges of `G` and `Ω ≥ volW o` give
`κ = (w_min/Ω) min(1, λ/(m₀ + 1))`. -/
def LemmaBb : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω wmin : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → 1 ≤ lam → lam < (q : ℝ) ^ 2 → (∀ o, volW G lam o ≤ Ω) →
    0 ≤ wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    KappaBound G w q lam (kappaB q lam wmin Ω)

end StrongDesign
