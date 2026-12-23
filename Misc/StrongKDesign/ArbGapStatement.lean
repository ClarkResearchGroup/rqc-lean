import StrongKDesign.Rows.Statement
import Misc.StrongKDesign.Rows.Statement
import StrongKDesign.MiddleArbConstStatement
import StrongKDesign.Middle.PathGap

/-!
# Strong `k`-designs on arbitrary architectures in terms of the path gap: statements

This file imports only Mathlib (through the Statement files `StrongKDesign/Rows/Statement.lean`,
`Misc/StrongKDesign/Rows/Statement.lean`, `StrongKDesign/ArbStatement.lean`,
`StrongKDesign/MiddleArbConstStatement.lean`, `StrongKDesign/Middle/PathGap.lean` and those of `StrongDesign`).
The proofs are in `StrongKDesign/ArbGapFree.lean`.

The statements of `StrongKDesign/ArbStatement.lean` and `Misc/StrongKDesign/Rows/Statement.lean` take the middle theorem
(`MiddleGSweep n q k g N η`, TEX Theorem 7) as a hypothesis. Here it is supplied by its proof for arbitrary `g`-sweeps
(`middleGSweep_pathGap`, `StrongKDesign/MiddleArbFree.lean`) with the explicit constants
`N θ = Narb n q k g (pathGap q k) θ` and `η = etaArb n q k`, `etaArb n q k θ = θ⁴/(64 · 4^k k³ n log q)`
(`StrongKDesign/MiddleArbConstStatement.lean`). The ladder constant is fixed at `κ = 136`:
`θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))` and `ε_2 = kEpsTwo 136 ε k = 136 (ε/136)^(2^(k−2))`. At `κ = 136` the
accuracy `min(ε_2, η θ)` of the strong 2-design blocks equals `etaArb n q k θ` (`kEpsL_136_arb`), so the minimum does
not appear. All errors are in the half norm.

The only assumption that is not arithmetic is `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`): the path
Hamiltonian has a gap bounded below uniformly in the path length, for all orders `1 ≤ r ≤ k`. It holds for
`q ≥ 2`, `k ≥ 1` by `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`).

## Scaling

`Narb n q k g Δ θ` grows like `k⁴ g² log² q · log²(kn/θ)/Δ²` for fixed `Δ`: the gap comparisons
`arbKblk ≈ 12 k ℓ log q/Δ` (`ℓ ≈ log_q(k² n/θ)`) and `arbK4 ≈ 16 k log q/Δ` give `k² log(kn/θ) log q/Δ²`, the
entropy produced per sweep gives `4 (5 + (104/5) k log q) g²`, the rounds give one more `log(kn/θ)`, and the `k/2`
pair-removal levels give one more `k`. The `L` blocks cost `k − 1` times the `k = 2` window count at accuracy `etaArb n q k θ`:
since `log(n/etaArb θ) = O(k + log(n/θ) + log log q)`, this is `3.11 n + O(k + log(n/θ) + log log q)` windows on a
path (plus the `sameTypeCount` term) and `O((k + log(n/θ) + log log q)/h)` windows on an expander of expansion `h`.

## Main statements

* `ArbBlocksKGap`: a circuit `X ++ B₀ ++ ⋯ ++ B_{2k−4} ++ Y` whose `k − 1` blocks `L = B_{2i}` are strong 2-designs
  with `s_2 ≤ ε_2` and `m ≤ etaArb n q k θ`, and whose `k − 2` blocks `M = B_{2i+1}` each contain
  `Narb n q k g (pathGap q k) θ` disjoint consecutive `g`-sweeps, has strong `k`-error `≤ ε`.
* `ArbWindowsKGap`: if every window of type `P` is a `g`-sweep and `R₂ ε'` windows of type `P` give a strong
  2-design with `m ≤ ε'` (`K2Windows`), a schedule with `R ≥ (k − 1)(R₂(etaArb θ) + 1) + (k − 2) Narb θ` disjoint
  consecutive windows of type `P` has strong `k`-error `≤ ε`.
* `PathRowKGap`: a schedule with `R ≥ (k − 1)(pathR₂ n q (etaArb θ) + 1) + (k − 2) Narb θ` disjoint consecutive
  `g`-sweeps (any architecture; on a path a brickwork sweep is a `2`-sweep) has strong `k`-error `≤ ε`.
* `ExpanderRowKGap`: the same for `g`-sweeps with wall-cost expansion `h` and the expander count `expanderR₂`.
* `PathStairKGap`: `R ≥ (k − 1)(pathR₂ n q (etaArb θ) + 1) + (k − 2) Narb n q k 1 θ` staircases
  `(0,1), (1,2), …, (n−2, n−1)` on the path give strong `k`-error `≤ ε`.
* `PathBrickKGap`: `s ≥ (k − 1)(pathR₂ L q (etaArb θ) + 1) + (k − 2) Narb L q k 2 θ` brickwork sweeps (pairs of
  layers) on the path of `L` sites give strong `k`-error `≤ ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **TEX Theorem 9, per-block inputs, given the path gap.** If `0 < pathGap q k`, a circuit `X`, `B 0`, …,
`B (2k − 4)`, `Y` (in firing order) whose `L` blocks `B (2i)` (`i < k − 1`) have strong 2-error `≤ kEpsTwo 136 ε k`
and `m ≤ etaArb n q k θ`, and whose `M` blocks `B (2i+1)` (`i < k − 2`) contain `Narb n q k g (pathGap q k) θ`
disjoint consecutive `g`-sweeps, has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ArbBlocksKGap : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (B : ℕ → List (Edge n)) (X Y : List (Edge n)) (M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    (∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo 136 ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (etaArb n q k (kTheta 136 ε k))) →
    (∀ i, i < k - 2 →
      HasWindows (B (2 * i + 1)).get (Narb n q k g (pathGap q k) (kTheta 136 ε k)) (IsGSweep g)) →
    List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Theorem 9, counted in windows, given the path gap.** If `0 < pathGap q k`, every window of type `P` is a
`g`-sweep and `K2Windows n q P R₂` holds, then a schedule with
`R ≥ (k − 1)(R₂(etaArb n q k θ) + 1) + (k − 2) Narb n q k g (pathGap q k) θ` disjoint consecutive windows of type `P`
has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ArbWindowsKGap : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) →
    0 ≤ R₂ (etaArb n q k (kTheta 136 ε k)) →
    HasWindows S R P →
    ((k : ℝ) - 1) * (R₂ (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * Narb n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Corollary 10, row "path / cycle", given the path gap.** If `0 < pathGap q k`, a schedule containing
`R ≥ (k − 1)(pathR₂ n q (etaArb n q k θ) + 1) + (k − 2) Narb n q k g (pathGap q k) θ` disjoint consecutive
`g`-sweeps has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def PathRowKGap : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    HasWindows S R (IsGSweep g) →
    ((k : ℝ) - 1) * (pathR₂ n q (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * Narb n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Corollary 10, row "bounded-degree expander", given the path gap.** If `0 < pathGap q k`, a schedule
containing `R ≥ (k − 1)(expanderR₂ n q h (etaArb n q k θ) + 1) + (k − 2) Narb n q k g (pathGap q k) θ` disjoint
consecutive `g`-sweeps with wall-cost expansion `h` has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ExpanderRowKGap : Prop :=
  ∀ (n q k g : ℕ) (h ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < h → h ≤ 1 → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    HasWindows S R (ExpanderSweep n g h) →
    ((k : ℝ) - 1) * (expanderR₂ n q h (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * Narb n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Staircases on the path, given the path gap.** If `0 < pathGap q k`, `R` staircases
`(0,1), (1,2), …, (n−2, n−1)` with `R ≥ (k − 1)(pathR₂ n q (etaArb n q k θ) + 1) + (k − 2) Narb n q k 1
(pathGap q k) θ` give strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def PathStairKGap : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    List.ofFn S = (List.replicate R (stair n)).flatten →
    ((k : ℝ) - 1) * (pathR₂ n q (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * Narb n q k 1 (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Brickwork on the path, given the path gap.** If `0 < pathGap q k`, brickwork on the path of `L` sites with `2s`
layers alternating between the two bond parities (`IsBrickOrder 1 σ`), with
`s ≥ (k − 1)(pathR₂ L q (etaArb L q k θ) + 1) + (k − 2) Narb L q k 2 (pathGap q k) θ`, has strong `k`-error `≤ ε`;
`θ = kTheta 136 ε k`. -/
def PathBrickKGap : Prop :=
  ∀ (L q k : ℕ) (ε : ℝ) (σ : ℕ → Fin 1 × Fin 2) (s M : ℕ) (S : Fin M → Edge (L ^ 1)),
    2 ≤ L → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 (2 * s) σ →
    ((k : ℝ) - 1) * (pathR₂ L q (etaArb L q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * Narb L q k 2 (pathGap q k) (kTheta 136 ε k) ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
