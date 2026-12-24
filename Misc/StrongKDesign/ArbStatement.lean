import StrongKDesign.ArbStatement
import StrongKDesign.Hyp
import StrongKDesign.LadderStatement
import Misc.StrongKDesign.LadderStatement

/-!
# Strong `k`-designs on arbitrary architectures: statements: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/ArbStatement.lean`; what the main line still uses is there.

## Main declarations

* `ArbBlocksK` (TEX Theorem 9, interval form, per-block inputs): if the circuit is `X ++ B₀ ++ B₁ ++ ⋯ ++ B_{2k−4} ++ Y`
  with every `L` block `B_{2i}` a strong 2-design with `s_2 ≤ ε_2` and `m ≤ η θ`, and every `M` block `B_{2i+1}`
  containing `N θ` disjoint consecutive `g`-sweeps (extra gates allowed before, between and after them), then the
  circuit has strong `k`-error `≤ ε`.
* `ArbWindowsK` (TEX Theorem 9, interval form, depth): if every window of type `P` is a `g`-sweep and `K2Windows n q
  P R₂` holds, any schedule with `R ≥ (k − 1)(R₂ ε_L + 1) + (k − 2) N θ` disjoint consecutive windows of type `P`
  has strong `k`-error `≤ ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- TEX Theorem 9 in interval form, with per-block inputs. The circuit is `X`, then the blocks
`B 0, B 1, …, B (2k − 4)`, then `Y`, in firing order. Every `L` block `B (2i)` (`i < k − 1`) has strong 2-error
`≤ ε_2` and `m ≤ η θ`; every `M` block `B (2i+1)` (`i < k − 2`) contains `N θ` disjoint consecutive `g`-sweeps.
Then the circuit has strong `k`-error `≤ ε`. -/
def ArbBlocksK : Prop :=
  ∀ (n q k g : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (B : ℕ → List (Edge n)) (X Y : List (Edge n)) (M : ℕ)
    (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleGSweep n q k g N η →
    (∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo κ ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (η (kTheta κ ε k))) →
    (∀ i, i < k - 2 → HasWindows (B (2 * i + 1)).get (N (kTheta κ ε k)) (IsGSweep g)) →
    List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y →
    SErrLe (lawAvg (q := q) S) k ε

/-- TEX Theorem 9 in interval form, counted in windows. Every window of type `P` is a `g`-sweep, and `R₂ ε'` windows
of type `P` give a strong 2-design with `m ≤ ε'` (`K2Windows`). Then a schedule with
`R ≥ (k − 1)(R₂ ε_L + 1) + (k − 2) N θ` disjoint consecutive windows of type `P` has strong `k`-error `≤ ε`. -/
def ArbWindowsK : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (R M : ℕ)
    (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleGSweep n q k g N η →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) →
    0 < η (kTheta κ ε k) → 0 ≤ R₂ (kEpsL κ ε k η) →
    HasWindows S R P →
    ((k : ℝ) - 1) * (R₂ (kEpsL κ ε k η) + 1) + ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
