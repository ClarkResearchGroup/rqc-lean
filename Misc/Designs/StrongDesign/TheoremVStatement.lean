import Designs.TwoCopies.WeightFunction.WeightRandomBlocksStatement
import Designs.TwoCopies.ConflictCounts.WallCostStatement

/-!
# Theorem V: blocks in general: statements (part not on the main line)

Split off from `Designs/TwoCopies/WeightFunction/WeightRandomBlocksStatement.lean`, which keeps what the main line uses.

## Main results

* `TheoremV`: `S = W₀ B₁ W₁ ⋯ B_R W_R`, and `ρ_k` a lower bound for
  `(c/4) min(wallWt(B_k, A), m₀ + M_o(A)) (m₀ + Ω_o)/((m₀ + M_o(A)) D_o(A))` over centres `o` and non-absorbed `A`
  with `M_o(A) ≥ 1`. Then `alpha(S, V) ≤ Ω² λ^{diam G} ∏_k (1 − ρ_k)`. If `λ > 1` every gate must be an edge of `G`; at
  `λ = 1` the gates are arbitrary.
* `MatchingLayerMean` (Lemma C(c)): a uniformly random perfect-matching layer has mean wall cost
  `≥ |A|(n − |A|)/(n − 1)`.
* `RandomMatchings`: `L` independent uniformly random perfect-matching layers give
  `E alpha ≤ n² (1 − c/(4(1 + m₀)))^L`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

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

end StrongDesign
