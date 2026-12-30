import Designs.LowerBounds.AdditiveInK.Statement
import Designs.LowerBounds.RelativeInK.Statement
import Designs.LowerBounds.RelativeMixed.Statement
import Designs.Model.RandomScheduleStatement
import Designs.Model.RelativeErrorStatement

/-!
# Weak relative error: gates across a cut, for fixed and random schedules

This file imports only Mathlib (through the Statement files it imports). The proofs are in `CutProof.lean`.

`cutGates A S` is the number of gates of the list `S` with exactly one end in the set `A` of sites
(`Results/LowerBounds/RelativeError.lean`), `cutAccept k a b = ∏_{j<k} (a+j)(b+j) / ((1+j)(ab+j))`
(`Statement.lean`), and `orderRank q k = binom(k + q⁴ − 1, k)` is the dimension of the space of homogeneous
polynomials of degree `k` in the entries of one gate (`Designs/LowerBounds/AdditiveInK/Statement.lean`). As in
`Statement.lean`, only the upper half of the relative error is assumed, for `k` copies of `U` (`SecRelUpper _ k 0 C`).

## Main statements

* `RelCutBound`: `𝔼 orderRank(q, k)^(−cutGates A) ≤ C · cutAccept k q^|A| q^(n−|A|)` for every random schedule. No
  condition on `k` or `A`.
* `RelCutMean`: for `1 ≤ k ≤ min(q^|A|, q^(n−|A|))`, `k log (k/(4e)) − log C ≤ (q⁴ − 1) log (k + 1) 𝔼 cutGates A`.
* `RelCutGeomMean`: for every nonempty proper `A` and `1 ≤ k ≤ q^n`,
  `(k − 1) log (16/15) − log C ≤ (q⁴ − 1) log (k + 1) 𝔼 cutGates A`. The proof is in `SiteProof.lean`.

A fixed schedule is a random schedule with one value. The statements for designs are `RelCutOrderLower`,
`RelSiteOrderLower`, `RelMatchingOrderLower` (`Results/LowerBounds/RelativeError.lean`) and `RelBrickworkOrderLower`
(`Results/LowerBounds/RelativeErrorBrickwork.lean`). For independent random edges, `RelCutBound` implies
`RelIidCutBound` (`Statement.lean`): keep only the schedules without a gate across the cut in the mean.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Every cut is crossed.** If, for the circuit with random schedule `X`, the channel of `k` copies of `U` is at most
`C` times that of Haar, then `𝔼_X orderRank(q, k)^(−t_A) ≤ C · cutAccept k q^|A| q^(n−|A|)` for every set `A` of sites,
where `t_A` is the number of gates across `A`. -/
def RelCutBound : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (A : Finset (Fin n)) (C : ℝ), 1 ≤ q → SecRelUpper (randLaw q X) k 0 C →
    X.mean (fun S => ((orderRank q k : ℝ) ^ cutGates A S)⁻¹) ≤ C * cutAccept k (q ^ A.card) (q ^ (n - A.card))

/-- **The expected number of gates across a cut grows linearly in `k`.** If moreover `1 ≤ k ≤ q^|A|` and
`k ≤ q^(n−|A|)`, then `k log (k/(4e)) − log C ≤ (q⁴ − 1) log (k + 1) 𝔼_X t_A`. -/
def RelCutMean : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (A : Finset (Fin n)) (C : ℝ), 1 ≤ q → 1 ≤ k → k ≤ q ^ A.card →
    k ≤ q ^ (n - A.card) → SecRelUpper (randLaw q X) k 0 C →
      k * Real.log (k / (4 * Real.exp 1)) - Real.log C ≤
        ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * X.mean fun S => (cutGates A S : ℝ)

/-- **Small sides of the cut.** For every nonempty proper set `A` of sites and `1 ≤ k ≤ q^n`,
`(k − 1) log (16/15) − log C ≤ (q⁴ − 1) log (k + 1) 𝔼_X t_A`. -/
def RelCutGeomMean : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (A : Finset (Fin n)) (C : ℝ), 2 ≤ q → 1 ≤ k → k ≤ q ^ n →
    A.Nonempty → A ≠ Finset.univ → SecRelUpper (randLaw q X) k 0 C →
      ((k : ℝ) - 1) * Real.log (16 / 15) - Real.log C ≤
        ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * X.mean fun S => (cutGates A S : ℝ)

end StrongKDesign

end
