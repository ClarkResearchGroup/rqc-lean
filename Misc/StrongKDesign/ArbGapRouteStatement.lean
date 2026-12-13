import Misc.StrongKDesign.ArbGapStatement
import StrongKDesign.MiddleArbRouteStatement

/-!
# Strong `k`-designs on arbitrary architectures in terms of the path gap, routed middle count: statements

This file imports only Mathlib (through the Statement files `StrongKDesign/ArbGapStatement.lean`,
`StrongKDesign/MiddleArbRouteStatement.lean` and those they import). The proofs are in
`StrongKDesign/ArbGapRouteFree.lean`.

The statements are those of `StrongKDesign/ArbGapStatement.lean` with the middle count
`NarbR n q k g (pathGap q k) θ` (`StrongKDesign/MiddleArbRouteStatement.lean`) in place of `Narb`: the comparison of
a virtual pair with the gates of its tree path is routed with swap gates instead of using the path gap, so the factor
`arbK4 ≈ 16 k log q/Δ` of `Narb` becomes `33`. `NarbR ≤ Narb` for `k ≥ 3` (`NarbR_pathGap_le_Narb`,
`StrongKDesign/MiddleArbRoute.lean`), so each statement here implies the corresponding one there. All other
conventions (`κ = 136`, `θ = kTheta 136 ε k`, `etaArb`, the half norm) are the same; the only assumption that is not
arithmetic is `0 < pathGap q k`.

## Scaling

`NarbR n q k g Δ θ` grows like `k³ g² log q · log²(kn/θ)/Δ` for fixed `Δ` (one factor `k log q/Δ` less than `Narb`):
`arbKblk ≈ 12 k ℓ log q/Δ` with `ℓ log q ≈ log(k² n/θ)`, the routing constant `33`, the entropy per sweep
`4 (5 + (104/5) k log q) g²`, one more `log(kn/θ)` from the rounds and `k/2` pair-removal levels.

## Main statements

`ArbBlocksKGapR`, `ArbWindowsKGapR`, `PathRowKGapR`, `ExpanderRowKGapR`, `PathStairKGapR`, `PathBrickKGapR`: the
statements `ArbBlocksKGap`, …, `PathBrickKGap` with `NarbR` in place of `Narb`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **TEX Theorem 9, per-block inputs, given the path gap, routed count.** If `0 < pathGap q k`, a circuit `X`, `B 0`, …,
`B (2k − 4)`, `Y` (in firing order) whose `L` blocks `B (2i)` (`i < k − 1`) have strong 2-error `≤ kEpsTwo 136 ε k`
and `m ≤ etaArb n q k θ`, and whose `M` blocks `B (2i+1)` (`i < k − 2`) contain `NarbR n q k g (pathGap q k) θ`
disjoint consecutive `g`-sweeps, has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ArbBlocksKGapR : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (B : ℕ → List (Edge n)) (X Y : List (Edge n)) (M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    (∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo 136 ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (etaArb n q k (kTheta 136 ε k))) →
    (∀ i, i < k - 2 →
      HasWindows (B (2 * i + 1)).get (NarbR n q k g (pathGap q k) (kTheta 136 ε k)) (IsGSweep g)) →
    List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Theorem 9, counted in windows, given the path gap, routed count.** If `0 < pathGap q k`, every window of type `P` is a
`g`-sweep and `K2Windows n q P R₂` holds, then a schedule with
`R ≥ (k − 1)(R₂(etaArb n q k θ) + 1) + (k − 2) NarbR n q k g (pathGap q k) θ` disjoint consecutive windows of type `P`
has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ArbWindowsKGapR : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) →
    0 ≤ R₂ (etaArb n q k (kTheta 136 ε k)) →
    HasWindows S R P →
    ((k : ℝ) - 1) * (R₂ (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * NarbR n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Corollary 10, row "path / cycle", given the path gap, routed count.** If `0 < pathGap q k`, a schedule containing
`R ≥ (k − 1)(pathR₂ n q (etaArb n q k θ) + 1) + (k − 2) NarbR n q k g (pathGap q k) θ` disjoint consecutive
`g`-sweeps has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def PathRowKGapR : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    HasWindows S R (IsGSweep g) →
    ((k : ℝ) - 1) * (pathR₂ n q (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * NarbR n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Corollary 10, row "bounded-degree expander", given the path gap, routed count.** If `0 < pathGap q k`, a schedule
containing `R ≥ (k − 1)(expanderR₂ n q h (etaArb n q k θ) + 1) + (k − 2) NarbR n q k g (pathGap q k) θ` disjoint
consecutive `g`-sweeps with wall-cost expansion `h` has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ExpanderRowKGapR : Prop :=
  ∀ (n q k g : ℕ) (h ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < h → h ≤ 1 → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    HasWindows S R (ExpanderSweep n g h) →
    ((k : ℝ) - 1) * (expanderR₂ n q h (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * NarbR n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Staircases on the path, given the path gap, routed count.** If `0 < pathGap q k`, `R` staircases
`(0,1), (1,2), …, (n−2, n−1)` with `R ≥ (k − 1)(pathR₂ n q (etaArb n q k θ) + 1) + (k − 2) NarbR n q k 1
(pathGap q k) θ` give strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def PathStairKGapR : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    List.ofFn S = (List.replicate R (stair n)).flatten →
    ((k : ℝ) - 1) * (pathR₂ n q (etaArb n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * NarbR n q k 1 (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Brickwork on the path, given the path gap, routed count.** If `0 < pathGap q k`, brickwork on the path of `L` sites with `2s`
layers alternating between the two bond parities (`IsBrickOrder 1 σ`), with
`s ≥ (k − 1)(pathR₂ L q (etaArb L q k θ) + 1) + (k − 2) NarbR L q k 2 (pathGap q k) θ`, has strong `k`-error `≤ ε`;
`θ = kTheta 136 ε k`. -/
def PathBrickKGapR : Prop :=
  ∀ (L q k : ℕ) (ε : ℝ) (σ : ℕ → Fin 1 × Fin 2) (s M : ℕ) (S : Fin M → Edge (L ^ 1)),
    2 ≤ L → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 (2 * s) σ →
    ((k : ℝ) - 1) * (pathR₂ L q (etaArb L q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * NarbR L q k 2 (pathGap q k) (kTheta 136 ε k) ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
