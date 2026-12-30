import Designs.Weak.Relative.HigherMoments.EveryCircuit.WindowLinks
import Designs.Weak.Relative.HigherMoments.OneCopy.LogSubadditive

/-!
# Mean logarithms of the Casimir operators along a walk through the blocks

After one window the averaged blocks agree along links that connect them (`OneWindowBound`). By Jensen's inequality the
mean values of `ln (1 + V)` over all links have a sum of order `z + N` in the normalised state, where `N` is the number
of blocks and `exp (-z)` the loss of the squared norm. Walk through the blocks along the links, so that every link is
used at most twice. By `exists_mean_regionLog_le` the union of the blocks that are visited in a part of the walk has a
mean logarithm of at most the sum of the costs of the steps in this part.

## Main definitions and results

* `meanLog t α Z U`: the mean value of `ln (1 + V_U)` in `Z`, not normalised.
* `AgreesAlongWalk P K Z`: there is a walk through all nonempty blocks of `P` with at most `K` steps, and costs of the
  steps with sum at most `K`, that bound the mean logarithm of every part of the walk. The links do not occur in this
  statement, and it is all that the removal of a copy uses (`RemoveCopy.lean`).
* `walkConst q L a τ C m`: the constant.
* **`agreesAlongWalk_of_oneWindowBound`**: it holds after one window, with `K = walkConst (z + N)`.

**Proof idea.** *Jensen.* The factors of `linkWeight` commute, because the links of a class have no common block, so
there is a joint spectral measure of the normalised state. The product of the `(L + V_l)^τ` has mean at most
`exp (C N + z)`, so the sum of the `τ ln (L + V_l)` has mean at most `C N + z`. Add the at most `m` classes.
*The walk.* Induction on the number of blocks: a connected graph has a vertex `B'` whose removal leaves it connected,
and a walk through the other vertices is extended at a neighbour `A` of `B'` by the two steps from `A` to `B'` and back.
So there are at most `2 (N - 1)` steps, and the links used are different for different `B'`.
*One step.* Let `U` be the union so far, `A ⊆ U`, and let `{x, y}` be a link with `x ∈ A`, `y ∈ B'`. If `B' ⊆ U`,
nothing changes. Otherwise add `y` with part (a) and then `B'` with part (b) of `exists_mean_regionLog_le`. A single
block has `V = 0` on the averaged state.
*The constant.* Let `c_l` be the mean of `ln (1 + V_l)` in the normalised state. The sum over all links is at most
`m (C N + z) / τ`. A step along the link `l` costs `a₀ c_l + C₀ + ln L` with `a₀ = 1024 (q⁴ + 1)`
(`regionLog_insert_le`) and `C₀ = 512 ln 20 + 4096 (9 + 86 q⁶)` (`mean_regionLog_block_le`), and both are at most `4 ·
10⁵ q⁶`. The term `ln L` pays for the first block, because `ln (1 + V) ≤ ln (L + V)`. Every link is used twice, and
there are at most `2 N` steps.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (vecE)

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

variable (t α) in
/-- The mean value of `ln (1 + V_U)` in the operator `Z`, not divided by the squared norm of `Z`. -/
def meanLog (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (U : Finset (Fin n)) : ℝ :=
  (⟪vecE Z, regionLog q t α 1 U (vecE Z)⟫_ℂ).re

/-- **The blocks agree along a walk.** There is a walk `B 0, B 1, …, B m` through the nonempty blocks of `P` that visits
all of them, with costs `c i ≥ 0` of its steps. The number of steps and the sum of the costs are at most `K`. For every
part of the walk the mean value of `ln (1 + V)` for the union of its blocks is at most the sum of the costs of its
steps. -/
def AgreesAlongWalk (P : List (Finset (Fin n))) (K : ℝ) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Prop :=
  ∃ (m : ℕ) (B : ℕ → Finset (Fin n)) (c : ℕ → ℝ), (m : ℝ) ≤ K ∧ (∀ i ≤ m, B i ∈ P ∧ (B i).Nonempty) ∧
    (∀ A ∈ P, A.Nonempty → ∃ i ≤ m, B i = A) ∧ (∀ i, 0 ≤ c i) ∧ ∑ i ∈ Finset.range m, c i ≤ K ∧
      ∀ i j, i ≤ j → j ≤ m →
        meanLog t α Z ((Finset.Icc i j).biUnion B) ≤ (∑ l ∈ Finset.Ico i j, c l) * hsN Z

theorem AgreesAlongWalk.mono {P : List (Finset (Fin n))} {K K' : ℝ} (h : K ≤ K')
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : AgreesAlongWalk P K Z) : AgreesAlongWalk P K' Z := by
  obtain ⟨m, B, c, h1, h2, h3, h4, h5, h6⟩ := hZ
  exact ⟨m, B, c, h1.trans h, h2, h3, h4, h5.trans h, h6⟩

/-- The constant for the costs of the walk after one window. It does not depend on `a`. -/
def walkConst (q : ℕ) (L τ C : ℝ) (m : ℕ) : ℝ := 10 ^ 6 * (q : ℝ) ^ 6 * (1 + Real.log L) * (1 + m * (C + 1) / τ)

theorem one_le_walkConst {q : ℕ} (hq : 2 ≤ q) {L τ C : ℝ} (m : ℕ) (hL : 1 ≤ L) (hτ : 0 < τ) (hC : 0 ≤ C) :
    1 ≤ walkConst q L τ C m := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 6 := one_le_pow₀ h1
  have h3 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h4 : 0 ≤ m * (C + 1) / τ := div_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith only [hC])) hτ.le
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [h2])
    (by linarith only [h3])) (by linarith only [h4])

/-- **After one window all blocks agree along a walk.** Let the squared norm of `Y` after the averages over the blocks
of `P'` be at most `exp (b + a potPhi P')` for all partitions `P'`. If after the window `W` and the averages over the
blocks of `P` the squared norm is still at least `exp (b - z)`, then the blocks of `P` agree along a walk with a number
of steps and costs of order `z` plus the number of blocks. -/
theorem agreesAlongWalk_of_oneWindowBound (hq : 2 ≤ q) {L a τ C : ℝ} {m : ℕ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) (hτ : 0 < τ) (hC : 0 ≤ C) (h : OneWindowBound q L a τ C m)
    {W : List (Edge n)} {P : List (Finset (Fin n))} (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {b z : ℝ}
    (hn : 1 ≤ n) (hW : IsWindow W) (hP : ValidP P) (hY : FineBound potPhi t a b Y) (hz : 0 ≤ z)
    (hlow : Real.exp (b - z) ≤ hsN (partCE t α P (chanList t 0 α W Y))) :
    AgreesAlongWalk P (walkConst q L τ C m * (z + nBlocks P)) (partCE t α P (chanList t 0 α W Y)) := by
  sorry

end StrongKDesign

end
