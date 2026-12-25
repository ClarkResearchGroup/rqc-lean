import Designs.Model.TwoQueries.Statement

/-!
# Windows and matching bounds: definitions

Note: `Designs/TwoCopies/note/depth_proofs.md` (2026-11-22). This file imports only Mathlib (through
`Designs.Model.TwoQueries.Statement`) and is an audit surface: it holds the notions of window that the other Statement
files use.

The voter model is `voterKernel q S` of `Statement.lean` (firing order; a conflict, i.e. a gate with exactly one
endpoint in the current set, makes both endpoints join w.p. `p = q²/(q²+1)` and leave otherwise).
`alphaFrom q S V` is the probability that the voter started at `V` is neither empty nor full at the end;
`alphaFrom q S {y} = alphaAt q S y`.

## Main definitions

* `IsWindow B`: the graph of the gate list `B` is connected; `HasWindows S R P`: `S = W₀ B₁ W₁ ⋯ B_R W_R` with every
  `B_k` satisfying `P` and the `W_k` arbitrary.
* `MatchingBound n f B`: for every non-absorbed `A`, `B` contains `f(min(|A|, n − |A|))` pairwise disjoint conflicts
  at `A` (the boundary matching number of note §4); `sigmaF` is `Σ_f`.

The depth bounds that used to be stated here (`Theorem3a`, `Theorem3b`, `Theorem3b'`, their corollaries, and `Theorem4`)
are superseded and are stated in `Misc/Designs/StrongDesign/DepthStatement.lean`.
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

/-! ## Matching bounds -/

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

end StrongDesign
