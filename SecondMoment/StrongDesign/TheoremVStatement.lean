import StrongDesign.WallStatement

/-!
# Theorem V: blocks in general: statements

Note: `StrongDesign/note/theorem_v.md` (2026-11-24), Section 4c. This file imports only Mathlib (through the other
Statement files of `StrongDesign`) and is an audit surface.

Notation of `UnifiedStatement.lean`: `k_o(z) = λ^{−dist(o, z)}` (`kWt`), mass `M_o(A)` (`massW`), deficit
`D_o(A)` (`defW`), volume `Ω_o` (`volW`), `m₀ = m0U q λ`, `c = cU q λ`. A block is any list of gates. A run of a block
from `A` follows the voter model and chooses at each conflict whether both endpoints join or both leave; at a
conflict the outer endpoint (`outer`) is the endpoint not in the current set. `minOuterWt G λ o B A` is the least, over
all runs of `B` from `A`, of the total weight `k_o` of the outer endpoints of the conflicts; `wallWt` takes the smaller
of the two orientations of the block (so every statement below holds for `S` and for its reverse alike). At `λ = 1`
every weight is `1` and `wallWt` is the wall cost `wallCost` of `WallStatement.lean`.

## Main statements

* `TheoremV`: `S = W₀ B₁ W₁ ⋯ B_R W_R`, and `ρ_k` a lower bound for
  `(c/4) min(wallWt(B_k, A), m₀ + M_o(A)) (m₀ + Ω_o)/((m₀ + M_o(A)) D_o(A))` over centres `o` and non-absorbed `A`
  with `M_o(A) ≥ 1`. Then `alpha(S, V) ≤ Ω² λ^{diam G} ∏_k (1 − ρ_k)`. If `λ > 1` every gate must be an edge of `G`; at
  `λ = 1` the gates are arbitrary.
* `TheoremVAvg`: the same with i.i.d. random blocks drawn from a finite family, for the expectation of `alpha`, with
  the expectation of `min(wallWt, m₀ + M_o(A))` in the bound.
* `CorollaryE` (`λ = 1`): blocks of wall expansion `h` (every orientation and every run of each block from `A` meets
  at least `h min(|A|, n − |A|)` conflicts) give `alpha(S, V) ≤ n² (1 − c h/(4(1 + m₀)))^R`.
* `HypercubeWall` (Lemma C(d)): on `2^d` sites, one layer per dimension in any order has wall cost
  `≥ min(|A|, 2^d − |A|)`.
* `MatchingLayerMean` (Lemma C(c)): a uniformly random perfect-matching layer has mean wall cost
  `≥ |A|(n − |A|)/(n − 1)`.
* `RandomMatchings`: `L` independent uniformly random perfect-matching layers give
  `E alpha ≤ n² (1 − c/(4(1 + m₀)))^L`.
* `StrongDesignExpansion`, `StrongDesignHypercube`: `R ≥ 4(1 + m₀)/(c h) (2 log n + log(n/ε))` blocks of wall
  expansion `h > 0` (and `R ≥ sameTypeCount`) give advantage `≤ ε` for every two-query experiment; hypercube blocks
  have `h = 1`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The least total weight `k_o` of the outer endpoints of the conflicts along any run of the gate list from `V`
(at a conflict the run may go either way: both endpoints join, or both leave). -/
def minOuterWt (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) : List (Edge n) → Finset (Fin n) → ℝ
  | [], _ => 0
  | e :: B, V =>
    if IsConflict V e then
      kWt G lam o (outer V e) +
        min (minOuterWt G lam o B (insert e.1.1 (insert e.1.2 V))) (minOuterWt G lam o B ((V.erase e.1.1).erase e.1.2))
    else minOuterWt G lam o B V

/-- Weighted wall cost of a block at `A`, in either orientation of the block. -/
def wallWt (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (B : List (Edge n)) (A : Finset (Fin n)) : ℝ :=
  min (minOuterWt G lam o B A) (minOuterWt G lam o B.reverse A)

/-- The per-block ratio of Theorem V at a centre `o` and a set `A`, with `g` in place of `g_o(W, A)`:
`(c/4) g (m₀ + Ω_o)/((m₀ + M_o(A)) D_o(A))`. -/
def ratioV (q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (A : Finset (Fin n)) (g : ℝ) : ℝ :=
  cU q lam / 4 * (g * (m0U q lam + volW G lam o) / ((m0U q lam + massW G lam o A) * defW G lam o A))

/-- A gate list as a schedule. -/
def listSched (l : List (Edge n)) : Fin l.length → Edge n := l.get

/-- Theorem V: `S = W₀ B₁ W₁ ⋯ B_R W_R` with `ρ_k ≤ ratioV(o, A, min(wallWt(B_k, A), m₀ + M_o(A)))` for every
centre `o` and every non-absorbed `A` with `M_o(A) ≥ 1`; then `alpha(S, V) ≤ Ω² λ^{diam} ∏_k (1 − ρ_k)`. -/
def TheoremV : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (lam Ω : ℝ) (L R : ℕ) (S : Fin L → Edge n)
    (W : Fin (R + 1) → List (Edge n)) (Bw : Fin R → List (Edge n)) (ρ : Fin R → ℝ) (V : Finset (Fin n)),
    2 ≤ q → 2 ≤ n → G.Connected → 1 ≤ lam → lam < (q : ℝ) ^ 2 → (1 < lam → ∀ i, G.Adj (S i).1.1 (S i).1.2) →
    (∀ o, volW G lam o ≤ Ω) →
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten →
    (∀ (k : Fin R) (o : Fin n) (A : Finset (Fin n)), ¬ Absorbed A → 1 ≤ massW G lam o A →
      ρ k ≤ ratioV q G lam o A (min (wallWt G lam o (Bw k) A) (m0U q lam + massW G lam o A))) →
    alphaFrom q S V ≤ Ω ^ 2 * lam ^ G.diam * ∏ k, (1 - ρ k)

/-- Theorem V, averaged form: `R` i.i.d. blocks `B i` with `i ∼ p`, and `ρ ≤ ratioV(o, A, E min(wallWt, m₀ + M_o(A)))`;
then `E alpha(S, V) ≤ Ω² λ^{diam} (1 − ρ)^R`. -/
def TheoremVAvg : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (lam Ω ρ : ℝ) (ι : Type) [Fintype ι] (p : ι → ℝ) (B : ι → List (Edge n))
    (R : ℕ) (V : Finset (Fin n)),
    2 ≤ q → 2 ≤ n → G.Connected → 1 ≤ lam → lam < (q : ℝ) ^ 2 → (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    (1 < lam → ∀ i, ∀ e ∈ B i, G.Adj e.1.1 e.1.2) → (∀ o, volW G lam o ≤ Ω) →
    (∀ (o : Fin n) (A : Finset (Fin n)), ¬ Absorbed A → 1 ≤ massW G lam o A →
      ρ ≤ ratioV q G lam o A (∑ i, p i * min (wallWt G lam o (B i) A) (m0U q lam + massW G lam o A))) →
    ∑ f : Fin R → ι, (∏ k, p (f k)) * alphaFrom q (listSched (List.ofFn fun k => B (f k)).flatten) V ≤
      Ω ^ 2 * lam ^ G.diam * (1 - ρ) ^ R

/-- Corollary E (`λ = 1`): blocks of wall expansion `h` give `alpha(S, V) ≤ n² (1 − c h/(4(1 + m₀)))^R`. -/
def CorollaryE : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (W : Fin (R + 1) → List (Edge n)) (Bw : Fin R → List (Edge n)) (h : ℝ)
    (V : Finset (Fin n)),
    2 ≤ q → 2 ≤ n → 0 ≤ h → h ≤ 1 →
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten →
    (∀ (k : Fin R) (A : Finset (Fin n)), ¬ Absorbed A →
      h * (min A.card (n - A.card) : ℕ) ≤ (wallCost (Bw k) A : ℝ)) →
    alphaFrom q S V ≤ (n : ℝ) ^ 2 * (1 - cU q 1 * h / (4 * (1 + m0U q 1))) ^ R

/-- Layer `i` of the hypercube on `2^d` sites: the gates `(x, x + 2^i)` for the `x` with bit `i` equal to `0`. -/
def hcLayer (d i : ℕ) : List (Edge (2 ^ d)) :=
  (List.finRange (2 ^ d)).filterMap fun x =>
    if h : ¬ x.val.testBit i ∧ x.val + 2 ^ i < 2 ^ d then
      some ⟨(x, ⟨x.val + 2 ^ i, h.2⟩), Fin.ne_of_val_ne (by simp)⟩
    else none

/-- A hypercube block: one layer per dimension, in the order `σ`. -/
def hcBlock (d : ℕ) (σ : Equiv.Perm (Fin d)) : List (Edge (2 ^ d)) :=
  (List.ofFn fun j : Fin d => hcLayer d (σ j)).flatten

/-- Lemma C(d): a hypercube block has wall cost `≥ min(|A|, 2^d − |A|)`. -/
def HypercubeWall : Prop :=
  ∀ (d : ℕ) (σ : Equiv.Perm (Fin d)) (A : Finset (Fin (2 ^ d))), min A.card (2 ^ d - A.card) ≤ wallCost (hcBlock d σ) A

/-- The perfect-matching layer of a permutation `π`: the gates `(π(2i), π(2i + 1))`, `i < n/2`. -/
def matchLayer (perm : Equiv.Perm (Fin n)) : List (Edge n) :=
  (List.finRange (n / 2)).map fun i =>
    ⟨(perm ⟨2 * i.val, by omega⟩, perm ⟨2 * i.val + 1, by omega⟩), fun h => by
      have := congrArg Fin.val (perm.injective h)
      simp at this⟩

/-- Lemma C(c): for even `n`, the mean wall cost of a uniformly random perfect-matching layer is
`≥ |A|(n − |A|)/(n − 1)`. -/
def MatchingLayerMean : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)), 2 ≤ n → Even n →
    ((A.card * (n - A.card) : ℕ) : ℝ) / ((n : ℝ) - 1) ≤
      (∑ perm : Equiv.Perm (Fin n), (wallCost (matchLayer perm) A : ℝ)) / (n.factorial : ℝ)

/-- Independent uniformly random perfect-matching layers: `E alpha(S, V) ≤ n² (1 − c/(4(1 + m₀)))^L`. -/
def RandomMatchings : Prop :=
  ∀ (n q L : ℕ) (V : Finset (Fin n)), 2 ≤ q → 2 ≤ n → Even n →
    (∑ perm : Fin L → Equiv.Perm (Fin n), alphaFrom q (listSched (List.ofFn fun k => matchLayer (perm k)).flatten) V) /
        (n.factorial : ℝ) ^ L ≤
      (n : ℝ) ^ 2 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L

/-- Strong 2-design from blocks of wall expansion `h > 0`: `R ≥ 4(1 + m₀)/(c h) (2 log n + log(n/ε))` and
`R ≥ sameTypeCount n q ε` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignExpansion : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (h ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < h → h ≤ 1 →
    0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)) →
    4 * (1 + m0U q 1) / (cU q 1 * h) * (2 * Real.log n + Real.log (n / ε)) ≤ R → sameTypeCount n q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- Strong 2-design on the hypercube: `R` hypercube blocks (any order of the dimensions in each),
`R ≥ 4(1 + m₀)/c (2 log n + log(n/ε))` and `R ≥ sameTypeCount n q ε`, `n = 2^d`. -/
def StrongDesignHypercube : Prop :=
  ∀ (d q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge (2 ^ d)) (ε : ℝ), 1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∃ σ : Equiv.Perm (Fin d), B = hcBlock d σ) →
    4 * (1 + m0U q 1) / cU q 1 * (2 * Real.log ((2 : ℝ) ^ d) + Real.log ((2 : ℝ) ^ d / ε)) ≤ R →
    sameTypeCount (2 ^ d) q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (2 ^ d) q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign
