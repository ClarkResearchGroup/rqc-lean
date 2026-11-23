import StrongDesign.UnifiedStatement

/-!
# Gates on independently sampled edges: statements

Notes: `StrongDesign/note/random_edges.md` (R1, R4, K1, the annealed reduction) and `StrongDesign/note/unified.md`
(Theorem U, Lemma B), both 2026-11-22. This file imports only Mathlib (through `StrongDesign.UnifiedStatement`) and is
an audit surface.

Model: `w : Edge n → ℝ` is a probability vector on ordered edges; gate `t` acts on an independent edge `e_t ∼ w` and is
Haar on `U(q²)`. The ensemble of length `T` averages the circuit ensemble of each schedule `S : Fin T → Edge n` with
weight `∏_t w(S t)` (`annAdvantage`). The annealed voter model is the voter model with a fresh `w`-edge at each step,
`annVoter q w = ∑_e w_e · voterGate q e`; `abarFrom q w T V` is the probability that it is not absorbed after `T` steps.
An unordered edge `{x, y}` has weight `w(x, y) + w(y, x)`.

## Main statements

* `AnnealedReduction`: every mixed-type experiment (one forward and one backward query) has advantage at most
  `∑_y abarFrom q w T {y}` against the i.i.d. ensemble (Theorems 1 and 2, averaged).
* `TheoremU`: for `w` supported on the edges of a connected `G`, `1 ≤ λ < q²`, `Ω ≥ volW o` for every `o`, and `κ`
  a lower bound for the isoperimetric ratio `B_o(V)(m₀ + Ω_o)/((m₀ + M_o(V)) D_o(V))` over centres `o` and
  non-absorbed `V` with `M_o(V) ≥ 1`: `abarFrom q w T V ≤ Ω² λ^{diam} (1 − c κ)^T`.
* `LemmaBa` (`λ = 1`): the sparsest cut `ĉ` gives `κ = ĉ (n + m₀)/(1 + m₀)`; `LemmaBb`: `κ = (w_min/Ω) min(1, λ/(m₀+1))`,
  `w_min` a lower bound on the weights of the unordered edges of `G`.
* `TheoremUTau` (maximum degree `Δ`, `Δ − 1 < λ < q²`) and `TheoremUSparsestTau` (`λ = 1`): the advantage of every
  mixed-type experiment is at most `ε` once `T` exceeds an explicit threshold.
* `PropR1`: `abar_y ≤ q^{n−2}(1 − (1 − η) c_G)^T`, `c_G` the minimum cut weight; `PropR4`:
  `abar_y ≤ (n − 1)² (1 − κ₀ n ĉ)^T`, `κ₀ = min((2/3)(2 drift − 1), (1 − p/2)(n − 1)/n)`.
* `CompleteK1`: on the complete graph with uniform ordered pairs, `q = 2`, `n ≥ 107`:
  `abar_y ≤ 501 (n − 1)² (1 − 1/(n − 1))^T`; `CompleteK1Tau`: `T ≥ (n − 1)(3 log n + log(1/ε) + 6.3)` gives
  advantage `≤ ε`.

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

/-- The bound of Lemma B(a), `κ = ĉ (n + m₀)/(1 + m₀)` (at `λ = 1`). -/
def kappaA (n q : ℕ) (chat : ℝ) : ℝ := chat * (n + m0U q 1) / (1 + m0U q 1)

/-- `drift = 2p − 1`. -/
def drift (q : ℕ) : ℝ := 2 * coefP q - 1

/-- `κ₀ = min((2/3)(2 drift − 1), (1 − p/2)(n − 1)/n)` of R4. -/
def kappa0 (n q : ℕ) : ℝ := min (2 / 3 * (2 * drift q - 1)) ((1 - coefP q / 2) * (n - 1) / n)

/-! ## Statements -/

/-- Theorems 1 and 2 for the i.i.d. ensemble: mixed-type advantage `≤ ∑_y ᾱ_y(T)`. -/
def AnnealedReduction : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (T : ℕ) (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        annAdvantage (q := q) w T Q₁ Q₂ x ≤ ∑ y, abarFrom q w T {y}

/-- Theorem U: `ᾱ_V(T) ≤ Ω² λ^{diam G} (1 − c κ)^T`. -/
def TheoremU : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω κ : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → 1 ≤ lam → lam < (q : ℝ) ^ 2 →
    (∀ o, volW G lam o ≤ Ω) → KappaBound G w q lam κ →
    ∀ (T : ℕ) (V : Finset (Fin n)), abarFrom q w T V ≤ Ω ^ 2 * lam ^ G.diam * (1 - cU q lam * κ) ^ T

/-- Lemma B(a): at `λ = 1`, a sparsest-cut bound `ĉ |A| (n − |A|) ≤ w(∂A)` gives `κ = ĉ (n + m₀)/(1 + m₀)`. -/
def LemmaBa : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (chat : ℝ), 2 ≤ q → 2 ≤ n → IsSampling G w → 0 ≤ chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    KappaBound G w q 1 (kappaA n q chat)

/-- Lemma B(b): `w_min ≤ w(x, y) + w(y, x)` on the edges of `G` and `Ω ≥ volW o` give
`κ = (w_min/Ω) min(1, λ/(m₀ + 1))`. -/
def LemmaBb : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω wmin : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → 1 ≤ lam → lam < (q : ℝ) ^ 2 → (∀ o, volW G lam o ≤ Ω) →
    0 ≤ wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    KappaBound G w q lam (kappaB q lam wmin Ω)

/-- Theorem U, explicit form for maximum degree `Δ`, `Δ − 1 < λ < q²`: with `Ω = 1 + Δ/(λ − Δ + 1)` and
`κ = (w_min/Ω) min(1, λ/(m₀ + 1))`, `T ≥ (diam log λ + 2 log Ω + log(n/ε))/(c κ)` gives mixed-type advantage
`≤ ε`. -/
def TheoremUTau : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Edge n → ℝ) (Δ : ℕ) (lam wmin ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam →
    lam < (q : ℝ) ^ 2 → 0 < wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        (cU q lam * kappaB q lam wmin (omegaDeg lam Δ)) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

/-- Theorem U at `λ = 1` (small lightcone): `T ≥ (2 log n + log(n/ε))/(c ĉ (n + m₀)/(1 + m₀))` gives mixed-type
advantage `≤ ε`, for any probability vector `w` with sparsest cut `ĉ > 0`. -/
def TheoremUSparsestTau : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (chat ε : ℝ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (2 * Real.log n + Real.log (n / ε)) / (cU q 1 * kappaA n q chat) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

/-- Proposition R1: with `c_G ≤ w(∂A)` for every non-absorbed `A`, `ᾱ_y(T) ≤ q^{n−2} (1 − (1 − η) c_G)^T`. -/
def PropR1 : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (cG : ℝ), 2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    (∀ A : Finset (Fin n), ¬ Absorbed A → cG ≤ cutW w A) →
    ∀ (T : ℕ) (y : Fin n), abarFrom q w T {y} ≤ (q : ℝ) ^ (n - 2) * (1 - (1 - coefEta q) * cG) ^ T

/-- Proposition R4: with the sparsest cut `ĉ`, `ᾱ_y(T) ≤ (n − 1)² (1 − κ₀ n ĉ)^T`. -/
def PropR4 : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (chat : ℝ), 2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 ≤ chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    ∀ (T : ℕ) (y : Fin n), abarFrom q w T {y} ≤ ((n : ℝ) - 1) ^ 2 * (1 - kappa0 n q * n * chat) ^ T

/-- K1: complete graph, uniform ordered pairs, `q = 2`, `n ≥ 107`: `ᾱ_y(T) ≤ 501 (n − 1)² (1 − 1/(n − 1))^T`. -/
def CompleteK1 : Prop :=
  ∀ (n : ℕ), 107 ≤ n → ∀ (T : ℕ) (y : Fin n),
    abarFrom 2 (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) T {y} ≤
      501 * ((n : ℝ) - 1) ^ 2 * (1 - 1 / ((n : ℝ) - 1)) ^ T

/-- K1, advantage form: `T ≥ (n − 1)(3 log n + log(1/ε) + 6.3)` uniform pairs give mixed-type advantage `≤ ε`. -/
def CompleteK1Tau : Prop :=
  ∀ (n : ℕ), 107 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ T : ℕ,
    ((n : ℝ) - 1) * (3 * Real.log n + Real.log (1 / ε) + 6.3) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n 2 α),
        annAdvantage (q := 2) (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) T Q₁ Q₂ x ≤ ε

end StrongDesign
