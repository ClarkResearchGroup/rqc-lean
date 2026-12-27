import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# Gates in the basis indexed by sets

A gate acts on the coefficients in `setBasis` with nonnegative weights (`act_sum_setBasis`), so it preserves the
coefficientwise order. `transient_sum_le`: the values at `plus` of all basis functions of transient sets are controlled
by the deviation of the collision probability.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-- The kernel of a schedule in terms of `act`. -/
theorem act_pointDensity (hq : 1 < q) (S : List (Gate n)) (a b : Config n) :
    act q S (pointDensity q a) b = schedKernel q S a b / piWeight q b := by sorry

theorem act_append (S T : List (Gate n)) (f : Config n → ℝ) : act q (S ++ T) f = act q T (act q S f) := by sorry

theorem setAct_append (S T : List (Gate n)) (c : Finset (Fin n) → ℝ) :
    setAct q (S ++ T) c = setAct q T (setAct q S c) := by sorry

/-- The Haar density is fixed by every schedule. -/
theorem act_haarDensity (hq : 1 < q) (S : List (Gate n)) (a : Config n) :
    act q S (haarDensity q a) = haarDensity q a := by sorry

theorem act_sum_setBasis (hq : 1 < q) (S : List (Gate n)) (c : Finset (Fin n) → ℝ) :
    act q S (fun x => ∑ A, c A * setBasis q A x) = fun x => ∑ A, setAct q S c A * setBasis q A x := by sorry

theorem setBasis_plus_pos (hq : 1 < q) (A : Finset (Fin n)) : 0 < setBasis q A plus := by sorry

theorem setAct_mono (hq : 1 < q) (S : List (Gate n)) : Monotone (setAct (n := n) q S) := by sorry

/-- Coefficientwise domination implies domination at `plus` after every schedule. -/
theorem act_plus_le_of_coeff_le (hq : 1 < q) (S : List (Gate n)) {c d : Finset (Fin n) → ℝ} (h : ∀ A, c A ≤ d A) :
    act q S (fun x => ∑ A, c A * setBasis q A x) plus ≤ act q S (fun x => ∑ A, d A * setBasis q A x) plus := by sorry

/-- Section 2.3 of `r2_conjI_prove.md`. -/
theorem transient_sum_le (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Gate n)) :
    (1 - q⁻¹ ^ 2)⁻¹ ^ n * ∑ A with Transient A, act q S (setBasis q A) plus ≤
      2 * relDev q S (plus : Config n) plus / ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1))) := by sorry

/-- The coefficients of a product of coloured blocks that partition the sites: nonnegative, at most `κⁿ q^{-(number of
sites where the colouring and the set disagree)}`, and zero if the set disagrees with the colour of some block on the
whole block. -/
theorem exists_coeff_blockProd (hq : 1 < q) (L : List (Bool × Finset (Fin n)))
    (hd : L.Pairwise fun p p' => Disjoint p.2 p'.2) (hne : ∀ p ∈ L, p.2.Nonempty) (hc : ∀ i, ∃ p ∈ L, i ∈ p.2) :
    ∃ c : Finset (Fin n) → ℝ, (∀ x, blockProd q L x = ∑ B, c B * setBasis q B x) ∧ (∀ B, 0 ≤ c B) ∧
      (∀ B, c B ≤ (1 - q⁻¹ ^ 2)⁻¹ ^ n *
        q⁻¹ ^ (L.map fun p => (p.2.filter fun i => ¬(i ∈ B ↔ p.1 = true)).card).sum) ∧
      ∀ B, (∃ p ∈ L, ∀ i ∈ p.2, ¬(i ∈ B ↔ p.1 = true)) → c B = 0 := by sorry

end BlockEquilibration.Collision

end
