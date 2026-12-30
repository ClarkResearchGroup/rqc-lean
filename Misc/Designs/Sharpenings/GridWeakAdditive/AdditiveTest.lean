import Designs.CutBounds.ManyCuts
import Designs.LowerBounds.WeakAdditiveBrickwork.Proof
import Designs.LowerBounds.WeakRelative.Characters

/-!
# A test for weak additive error with many independent sets

`additive_test`: let `A i` be `m` disjoint sets of `a` sites, and suppose that the total weight of a union of `j` of them,
over the gates in reversed order, is `t ^ j`. Then the sum of the products of signs over the `A i` in the site swap test
has mean `m t` and variance at most `m` under the circuit, and mean about `m q ^ (-a)` and variance at most `4 m` under
Haar. By Chebyshev's inequality an error `ε < 1` against two parallel queries forces `(1 - ε) m (t - q ^ (-a))² = O(1)`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open StrongKDesign (WeakErrLe lawAvg)
open StrongDesign.WeakRelativeLower (schedAct)

/-- The means in the site swap test are the total weights. -/
theorem pull_eq_schedAct {n : ℕ} (q : ℝ) (l : List (Edge n)) (B : Finset (Fin n)) :
    StrongKDesign.GateCount.pull (q / (q ^ 2 + 1)) l B = schedAct q l (fun _ => 1) B := by
  sorry

theorem additive_test {n q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {l : List (Edge n)} {ε : ℝ} (hε : ε < 1)
    (h : WeakErrLe (lawAvg (q := q) l.get) k ε) {ι : Type} [Fintype ι] (A : ι → Finset (Fin n)) {a : ℕ} {t δ : ℝ}
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (ha : ∀ i, (A i).card = a) (ha1 : 1 ≤ a) (han : 4 * a ≤ n)
    (ht : ∀ I : Finset ι, schedAct (q : ℝ) l.reverse (fun _ => 1) (I.biUnion A) = t ^ I.card)
    (hδ : (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n < δ) (hδt : (q : ℝ)⁻¹ ^ a + δ ≤ t) :
    (1 - ε) * Fintype.card ι * (δ - (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n) ^ 2 ≤ 32 := by
  sorry

end StrongDesign.GridAdditive

end
