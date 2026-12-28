import Results.Weak.Relative.HigherMoments

/-!
# Moments of matrix entries in weak `k`-designs with relative error

A moment is the average of a product of `k` entries of `U` and `k` conjugate entries. In a weak `k`-design with relative error
each of them is close to its Haar value, on the scale of the Haar moments, which are at most `k!/Nᵏ` in dimension `N`.

* `EntryMomentsOfRelative`: for every ensemble with relative error `δ`, within `2 δ min(1, k!/Nᵏ)`.
* `EntryMomentsCircuit`: for every fixed schedule with the number of windows of `RelKDesign`, within `ε q^(-nk)`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Entry moments of a weak relative-error design.** On a register of dimension `N`, every moment of `k` entries of
`U` and `k` conjugate entries is within `2 δ min(1, k!/Nᵏ)` of its Haar value. -/
def EntryMomentsOfRelative : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (UG ι)) (k : ℕ) (δ : ℝ), 0 ≤ δ →
    IsRelativeDesign ν k δ → ∀ r c r' c' : Fin k → ι,
      ‖(∫ U : UG ι, (∏ j, (U : Matrix ι ι ℂ) (r j) (c j)) * ∏ j, star ((U : Matrix ι ι ℂ) (r' j) (c' j)) ∂ν) -
          ∫ U : UG ι, (∏ j, (U : Matrix ι ι ℂ) (r j) (c j)) * ∏ j, star ((U : Matrix ι ι ℂ) (r' j) (c' j)) ∂haar ι‖ ≤
        2 * δ * min 1 ((k.factorial : ℝ) / (Fintype.card ι : ℝ) ^ k)

/-- The relative error at which `relKDesign` is applied in `EntryMomentsCircuit`. -/
def entryErr (q k n : ℕ) (ε : ℝ) : ℝ := ε * max (1 / (k.factorial : ℝ)) (((q : ℝ) ^ (n * k))⁻¹) / 2

/-- **Entry moments of every fixed circuit.** Under the hypotheses of `RelKDesign` at the relative error
`entryErr q k n ε = ε max(1/k!, q^(-nk)) / 2`, every moment of `k` entries and `k` conjugate entries is within
`ε q^(-nk)` of its Haar value. -/
def EntryMomentsCircuit : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    HasWindows S K IsWindow → 4 * 10 ^ 11 * Real.log q * relCount k n (entryErr q k n ε) ≤ K →
    ∀ r c r' c' : Fin k → Reg n q,
      ‖(∫ U : UG (Reg n q), (∏ j, (U : Matrix (Reg n q) (Reg n q) ℂ) (r j) (c j)) *
            ∏ j, star ((U : Matrix (Reg n q) (Reg n q) ℂ) (r' j) (c' j)) ∂circuitLaw q S) -
          ∫ U : UG (Reg n q), (∏ j, (U : Matrix (Reg n q) (Reg n q) ℂ) (r j) (c j)) *
            ∏ j, star ((U : Matrix (Reg n q) (Reg n q) ℂ) (r' j) (c' j)) ∂haar (Reg n q)‖ ≤
        ε * ((q : ℝ) ^ (n * k))⁻¹

end StrongKDesign

end
