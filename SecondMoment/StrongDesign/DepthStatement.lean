import StrongDesign.Statement

/-!
# Depth bounds for the biased voter model: statements of Theorems 3a, 3b, 3b' and 4

Note: `StrongDesign/note/depth_proofs.md` (2026-11-22). This file imports only Mathlib (through
`StrongDesign.Statement`) and is the audit surface for the depth bounds; `Theorem 2` (`Statement.lean`) turns them into
bounds on `τ`.

The voter model is `voterKernel q S` of `Statement.lean` (firing order; a conflict, i.e. a gate with exactly one
endpoint in the current set, makes both endpoints join w.p. `p = q²/(q²+1)` and leave otherwise).
`alphaFrom q S V` is the probability that the voter started at `V` is neither empty nor full at the end;
`alphaFrom q S {y} = alphaAt q S y`.

## Main definitions

* `IsWindow B`: the graph of the gate list `B` is connected; `HasWindows S R P`: `S = W₀ B₁ W₁ ⋯ B_R W_R` with every
  `B_k` satisfying `P` and the `W_k` arbitrary.
* `MatchingBound n f B`: for every non-absorbed `A`, `B` contains `f(min(|A|, n − |A|))` pairwise disjoint conflicts
  at `A` (the boundary matching number of note §4); `sigmaF`, `bandCount` are `Σ_f` and `H(b)`.
* `IsGWindow G mult B`: a gate list of edges of `G` in which every edge of `G` occurs between `1` and `mult` times.

## Main statements

* `Theorem3a`: `alpha(S, V) ≤ q^{n−1−|V|} η^R` with `η = 2q/(q²+1)`, for `R` windows of any architecture;
  `Corollary3a` (logarithmic form) and `Corollary3aNumeric` (`R ≥ 3.11 (n−2) + 4.49 log(1/tol)`).
* `Theorem3b`: `R ≥ 54 Σ_f + 14 b + 2 H(b) + 3 ⇒ alpha ≤ 191 n e^{−0.15 b}`; `Corollary3b`:
  `R ≥ 54 Σ_f + 97 log(n/tol) + 510 ⇒ alpha ≤ tol`; `Theorem3b'`: `R ≥ 112 Σ_f + 28 b + 2 H(b) + 3 ⇒
  alpha ≤ 49 (n+b) q^{−b}`.
* `Theorem4`: for a connected graph of maximum degree `≤ Δ` with `Δ − 1 < q²` there is `c ∈ (0, 1)` depending only on
  `(q, Δ, mult)` with `alpha ≤ 2 λ^{diam} (1 − c)^R`, `λ = (Δ − 1 + q²)/2`, for `R` concatenated `G`-windows.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- `V` is absorbed if it is empty or the whole register. -/
def Absorbed (V : Finset (Fin n)) : Prop := V = ∅ ∨ V = Finset.univ

instance (V : Finset (Fin n)) : Decidable (Absorbed V) := by unfold Absorbed; infer_instance

/-- `alpha(S, V)`: probability that the voter started at `V` is not absorbed at the end. -/
def alphaFrom {L : ℕ} (q : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) : ℝ :=
  ∑ D ∈ Finset.univ.filter (fun D => ¬ Absorbed D), voterKernel q S V D

/-- `e` is a conflict at `V`: exactly one endpoint is in `V`. -/
def IsConflict (V : Finset (Fin n)) (e : Edge n) : Prop :=
  (e.1.1 ∈ V ∧ e.1.2 ∉ V) ∨ (e.1.1 ∉ V ∧ e.1.2 ∈ V)

/-- The unordered pair of sites of an edge. -/
def edgeSym (e : Edge n) : Sym2 (Fin n) := s(e.1.1, e.1.2)

/-- The graph of a gate list. -/
def gateGraph (B : List (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {z | ∃ e ∈ B, z = edgeSym e}

/-- A window: a gate list whose graph is connected. -/
def IsWindow (B : List (Edge n)) : Prop := (gateGraph B).Connected

/-- `S = W₀ B₁ W₁ B₂ ⋯ B_R W_R` with every `B_k` satisfying `P`. -/
def HasWindows {L : ℕ} (S : Fin L → Edge n) (R : ℕ) (P : List (Edge n) → Prop) : Prop :=
  ∃ (W : Fin (R + 1) → List (Edge n)) (Bw : Fin R → List (Edge n)), (∀ k, P (Bw k)) ∧
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten

/-- `η = 2q/(q² + 1)`. -/
def coefEta (q : ℕ) : ℝ := 2 * q / ((q : ℝ) ^ 2 + 1)

/-! ## Theorem 3a -/

/-- Theorem 3a: for `R` windows and non-absorbed `V`, `alpha(S, V) ≤ q^{n−1−|V|} η^R`. -/
def Theorem3a : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)), 2 ≤ q → HasWindows S R IsWindow →
    ¬ Absorbed V → alphaFrom q S V ≤ (q : ℝ) ^ (n - 1 - V.card) * coefEta q ^ R

/-- Corollary 3a: `alpha_y ≤ tol` once `R ≥ ((n−2) log q + log(1/tol))/log(1/η)`. -/
def Corollary3a : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (y : Fin n) (tol : ℝ), 2 ≤ q → 2 ≤ n → 0 < tol → tol ≤ 1 →
    HasWindows S R IsWindow →
    ((n - 2 : ℝ) * Real.log q + Real.log (1 / tol)) / Real.log (1 / coefEta q) ≤ R →
    alphaAt q S y ≤ tol

/-- Corollary 3a, numeric form: `R ≥ 3.11 (n−2) + 4.49 log(1/tol)` suffices. -/
def Corollary3aNumeric : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (y : Fin n) (tol : ℝ), 2 ≤ q → 2 ≤ n → 0 < tol → tol ≤ 1 →
    HasWindows S R IsWindow → 3.11 * (n - 2 : ℝ) + 4.49 * Real.log (1 / tol) ≤ R →
    alphaAt q S y ≤ tol

/-! ## Theorem 3b -/

/-- Every non-absorbed `A` has `f(min(|A|, n−|A|))` pairwise disjoint conflicts at `A` among the gates of `B`. -/
def MatchingBound (n : ℕ) (f : ℕ → ℝ) (B : List (Edge n)) : Prop :=
  ∀ A : Finset (Fin n), ¬ Absorbed A → ∃ Mt : Finset (Edge n),
    (∀ e ∈ Mt, e ∈ B) ∧ (∀ e ∈ Mt, IsConflict A e) ∧
    (∀ e ∈ Mt, ∀ e' ∈ Mt, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) ∧
    f (min A.card (n - A.card)) ≤ Mt.card

/-- `f ≥ 1` and nondecreasing on `{1, …, ⌊n/2⌋}`. -/
def AdmissibleF (n : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ s, 1 ≤ s → s ≤ n / 2 → 1 ≤ f s) ∧ (∀ s t, 1 ≤ s → s ≤ t → t ≤ n / 2 → f s ≤ f t)

/-- `Σ_f = ∑_{s=1}^{⌊n/2⌋} 1/f(s)`. -/
def sigmaF (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ s ∈ Finset.Icc 1 (n / 2), 1 / f s

/-- `H(b) = #{h ≥ 1 : 2^{h−1} b ≤ ⌊n/2⌋}`. -/
def bandCount (n b : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun h => 2 ^ (h - 1) * b ≤ n / 2).card

/-- Theorem 3b: `R ≥ 54 Σ_f + 14 b + 2 H(b) + 3` implies `alpha(S, V) ≤ 191 n e^{−0.15 b}`. -/
def Theorem3b : Prop :=
  ∀ (n q L R b : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (f : ℕ → ℝ), 2 ≤ q → 2 ≤ n →
    AdmissibleF n f → HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B) → 1 ≤ b →
    54 * sigmaF n f + 14 * b + 2 * bandCount n b + 3 ≤ R →
    alphaFrom q S V ≤ 191 * n * Real.exp (-0.15 * b)

/-- Corollary 3b: `R ≥ 54 Σ_f + 97 log(n/tol) + 510` implies `alpha(S, V) ≤ tol`. -/
def Corollary3b : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (f : ℕ → ℝ) (tol : ℝ), 2 ≤ q → 2 ≤ n →
    AdmissibleF n f → HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B) → 0 < tol → tol ≤ 1 →
    54 * sigmaF n f + 97 * Real.log (n / tol) + 510 ≤ R →
    alphaFrom q S V ≤ tol

/-- Theorem 3b' (elementary constants): `R ≥ 112 Σ_f + 28 b + 2 H(b) + 3` implies
`alpha(S, V) ≤ 49 (n + b) q^{−b}`. -/
def Theorem3b' : Prop :=
  ∀ (n q L R b : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (f : ℕ → ℝ), 2 ≤ q → 2 ≤ n →
    AdmissibleF n f → HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B) → 1 ≤ b →
    112 * sigmaF n f + 28 * b + 2 * bandCount n b + 3 ≤ R →
    alphaFrom q S V ≤ 49 * (n + b) / (q : ℝ) ^ b

/-! ## Theorem 4 -/

/-- A `G`-window: every gate is an edge of `G`, and every edge of `G` occurs at least once and at most `mult` times. -/
def IsGWindow (G : SimpleGraph (Fin n)) (mult : ℕ) (B : List (Edge n)) : Prop :=
  (∀ e ∈ B, G.Adj e.1.1 e.1.2) ∧
    ∀ x y, G.Adj x y →
      1 ≤ (B.filter fun e => edgeSym e = s(x, y)).length ∧ (B.filter fun e => edgeSym e = s(x, y)).length ≤ mult

/-- `λ = (Δ − 1 + q²)/2`. -/
def lam4 (q Δ : ℕ) : ℝ := ((Δ : ℝ) - 1 + (q : ℝ) ^ 2) / 2

/-- Theorem 4: for `R` concatenated `G`-windows, `alpha(S, V) ≤ 2 λ^{diam G} (1 − c)^R`, with `c ∈ (0, 1)` depending
only on `(q, Δ, mult)`. -/
def Theorem4 : Prop :=
  ∀ (q Δ mult : ℕ), 2 ≤ q → 2 ≤ Δ → (Δ : ℝ) - 1 < (q : ℝ) ^ 2 → 1 ≤ mult →
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → (∀ v, G.degree v ≤ Δ) →
        ∀ (L R : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)),
          (∃ Bw : Fin R → List (Edge n), (∀ k, IsGWindow G mult (Bw k)) ∧ List.ofFn S = (List.ofFn Bw).flatten) →
          alphaFrom q S V ≤ 2 * lam4 q Δ ^ G.diam * (1 - c) ^ R

end StrongDesign
