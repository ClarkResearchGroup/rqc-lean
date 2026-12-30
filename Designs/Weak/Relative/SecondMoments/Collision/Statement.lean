import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement

/-!
# Collision probability and relative error: statement for the label chain

`CollisionRelative`: if any circuit `S` is followed or preceded by `L₀ + m` words, each of which has gates that connect all
sites, the largest relative deviation of the label chain from Haar is at most `C (2q/(q² + 1))^m` times the deviation of
`S` alone at the labels that are all `+`. The words may all be different. The deviation of `S` at these labels is the
relative deviation of its mean collision probability. `L₀` and `C` depend on `q` only: not on the number of sites, on the
graph or on `S`.
-/

noncomputable section

namespace BlockEquilibration

/-- **Anticoncentration controls the relative error**, any connected words, label chain. -/
def CollisionRelative : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n m : ℕ) (Ws : List (List (Gate n))) (S : List (Gate n)), 2 ≤ n →
    (∀ W ∈ Ws, (gateGraph W).Connected) → Ws.length = L₀ + m → ∀ a b : Config n, parity a = parity b →
      |schedKernel q (S ++ Ws.flatten) a b / sectorWeight q b - 1| ≤
          C * (2 * q / (q ^ 2 + 1)) ^ m *
            (schedKernel q S (fun _ => true) (fun _ => true) / sectorWeight q (fun _ : Fin n => true) - 1) ∧
      |schedKernel q (Ws.flatten ++ S) a b / sectorWeight q b - 1| ≤
          C * (2 * q / (q ^ 2 + 1)) ^ m *
            (schedKernel q S (fun _ => true) (fun _ => true) / sectorWeight q (fun _ : Fin n => true) - 1)

end BlockEquilibration

end
