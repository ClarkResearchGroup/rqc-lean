import Results.Strong.Relative

/-!
# Strong relative error without a burn-in: statements

The counts of layers for strong relative-error `k`-designs that contain the moment `gateTraceMoment` of a two-site gate.
`BrickworkRelDesign` and `MatchingRelDesign` (`Results/Strong/Relative.lean`) have a smaller main term for `k ≥ 3`, but they
begin with a burn-in, whose cost has a large explicit constant. The counts here have no such term. So they are the smaller
ones for `k = 2`, where the main terms are equal, and for every `k` as long as the number of sites is not large.

* `BrickworkRelDesignMoment`: one-dimensional brickwork;
* `MatchingRelDesignMoment`: independent random matchings, for many sites.
-/

open MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw circuitLaw)

/-- `m_k = ∫ |tr u|^k du` over the Haar two-site gates `u ∈ U(q²)`.

`m_2 = 1` (`gateTraceMoment_two`); `m_k ≤ q^(2 (k − 2))` for `k ≥ 2` (`gateTraceMoment_le_pow`); and
`m_k ≤ √(⌊k/2⌋! ⌈k/2⌉!)` for every `q` (`gateTraceMoment_le_factorial`). -/
def gateTraceMoment (q k : ℕ) : ℝ :=
  ∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ k ∂haar (Fin q × Fin q)

/-- **Strong relative-error `k`-designs from independent random matchings** in depth
`(n (k log q + (1/2) log m_k) + log (1/ε)) / log (1/r)`, for every `r > 2 / (q² + 1)` and all large `n`. How large `n`
must be depends on `q` and `r` only, not on `k` or `ε`.

The first term of the count is `2 n log q` for `k = 2`, at most `2 n (k − 1) log q` for every `k ≥ 2`
(`moment_count_le`), and at most `n (k log q + (1/4) log (⌊k/2⌋! ⌈k/2⌉!))`, which is `n k log q (1 + o(1))` for fixed `k` and
large `q`. -/
def MatchingRelDesignMoment : Prop :=
  ∀ (q : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 →
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 2 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (n * (k * Real.log q + 1 / 2 * Real.log (gateTraceMoment q k)) + Real.log (1 / ε)) /
          Real.log (1 / r) ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Strong relative-error `k`-designs from one-dimensional brickwork** in depth
`1 + ((n + 2) k log q + ((n − 2) / 2) log m_k + log (1/ε)) / log ((q² + 1) / (2 q))`, for `k ≥ 2` and `ε ≤ 1`, where
`m_k = gateTraceMoment q k`.

The first two terms of the count are `(2 n + 4) log q` for `k = 2` and at most `(2 n (k − 1) + 4) log q` for every `k ≥ 2`
(`brickwork_count_le`). -/
def BrickworkRelDesignMoment : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    ∀ T : ℕ, 1 + ((n + 2) * k * Real.log q + (n - 2) / 2 * Real.log (gateTraceMoment q k) + Real.log (1 / ε)) /
        Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
      IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

end StrongKDesign

end
