import Designs.Strong.Additive.SecondMoments.Matchings.MatchingLayer

/-!
# The mean wall cost of a random near-perfect matching layer, every `n ≥ 2`

For odd `n` the layer `matchLayer perm` has `(n − 1)/2` gates and leaves one site idle. The same count as in the even
case (each ordered pair of sites is the pair `(π(2i), π(2i + 1))` for a `1/(n(n − 1))` fraction of the permutations `π`)
gives the mean wall cost `≥ |A|(n − |A|)/n` for every `n ≥ 2`.

## Main result

* `sum_wallCost_matchLayer_ge`: `|A|(n − |A|) n! ≤ n ∑_π wallCost (matchLayer π) A`, for `n ≥ 2`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem sum_wallCost_matchLayer_ge (A : Finset (Fin n)) (h2 : 2 ≤ n) :
    A.card * (n - A.card) * n.factorial ≤ n * ∑ perm : Equiv.Perm (Fin n), wallCost (matchLayer perm) A := by
  classical
  simp only [wallCost_matchLayer, cnt_matchLayer]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin (n / 2), n * (n - 1) *
      ∑ perm : Equiv.Perm (Fin n), (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0) =
      2 * (A.card * (n - A.card)) * n.factorial := by
    intro i
    rw [← Finset.card_filter]
    exact straddle_card (a := ⟨2 * i.val, by omega⟩) (b := ⟨2 * i.val + 1, by omega⟩)
      (fun h => by have := congrArg Fin.val h; simp at this) A
  set T := ∑ i : Fin (n / 2), ∑ perm : Equiv.Perm (Fin n),
      (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0) with hT
  have h3 : n * (n - 1) * T = (n / 2) * (2 * (A.card * (n - A.card)) * n.factorial) := by
    rw [hT, Finset.mul_sum]
    simp_rw [hi]
    simp
  have hk : n - 1 ≤ 2 * (n / 2) := by omega
  have h4 : (n - 1) * (A.card * (n - A.card) * n.factorial) ≤ (n - 1) * (n * T) := by
    calc (n - 1) * (A.card * (n - A.card) * n.factorial)
        = (n - 1) * (A.card * (n - A.card) * n.factorial) := rfl
      _ ≤ (2 * (n / 2)) * (A.card * (n - A.card) * n.factorial) := Nat.mul_le_mul_right _ hk
      _ = (n / 2) * (2 * (A.card * (n - A.card)) * n.factorial) := by ring
      _ = n * (n - 1) * T := h3.symm
      _ = (n - 1) * (n * T) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

end StrongDesign
