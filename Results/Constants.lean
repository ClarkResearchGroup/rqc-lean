import Results.ConstantsInternal

/-!
# The constants and counts that occur in the bounds

* `middleC q k` occurs in every theorem on strong `k`-designs from random edges with an explicit constant.
* `mcS q` is the constant of the 2-design theorem for random edges of a graph of maximum degree at most `q²`.
* `NarbP`, `etaArbP` are the number of windows and the accuracy of the 2-design in the general theorem on fixed
  circuits (`WindowsKDesign`, `Results/Strong/Additive/HigherMoments/Criteria.lean`).
* `rowA k n ε = k log(2k) log(2nk/ε)` is the part of the count of sweeps that does not depend on the geometry.
* `diamCount`, `diamAlpha`, `pathAlpha`: counts of sweeps in terms of the diameter of the graph.
* `edgeProfile`, `boundarySum`, `boundaryR₂`: counts of sweeps in terms of the edge boundaries of the graph.

`middleC`, `mcS`, `NarbP` and `etaArbP` are explicit but long. The definitions behind them are in
`Results/ConstantsInternal.lean`; none of those occurs in a statement.
-/

noncomputable section

/-! ## Constants that depend on `q` and `k` only -/

namespace StrongKDesign

open StrongDesign

/-- `C(q, k)`: the constant of the strong `k`-design theorems for random edges. The middle part of the circuit takes
at most `middleC q k · (T₂ + (E/c) (log n + log (1/ε)))` gates, where `T₂` is the number of gates of a 2-design, `E`
the number of edges and `c` the edge connectivity. The number `(q − 1)² / (q² + 1)` is the infimum over `n` of the
spectral gap of the path of `n` sites. The definitions behind it are in `Results/ConstantsInternal.lean`. -/
def middleC (q k : ℕ) : ℝ := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1

/-- The bounded-degree seed takes at most `mcS · E · (diam G + log (n/η))` gates. -/
def mcS (q : ℕ) : ℝ :=
  (Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) + 1) /
      (cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2))) +
    8 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 + 1

end StrongKDesign

/-! ## Fixed circuits with disjoint windows -/

namespace StrongKDesign

/-- The number of windows `N(θ)`: `arbNordR + ⌊k/2⌋ arbNlvlP`. -/
def NarbP (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNordR n q k g Δ θ + midJ k * arbNlvlP n q k g Δ θ

/-- Seed accuracy of the middle theorem with pinched levels. -/
def etaArbP (n q k : ℕ) (θ : ℝ) : ℝ := min (etaArb n q k θ) (etaLvl k θ)

end StrongKDesign

/-! ## Counts of sweeps -/

namespace StrongKDesign

variable {n : ℕ}

/-- `A = k log(2k) log(2nk/ε)`. -/
def rowA (k n : ℕ) (ε : ℝ) : ℝ := k * Real.log (2 * k) * Real.log (2 * n * k / ε)

/-- The exponent `α = log (q²) / log (Δ − 1)`. -/
def pathAlpha (q Δ : ℕ) : ℝ := Real.log ((q : ℝ) ^ 2) / Real.log ((Δ : ℝ) - 1)

/-- The exponent of the diameter: `1` for `Δ ≤ q² + 1`, and `log (q²) / log (Δ − 1)` above. -/
def diamAlpha (q Δ : ℕ) : ℝ := if Δ ≤ q ^ 2 + 1 then 1 else pathAlpha q Δ

/-- `D^α n^{1−α} + log (n / ε)`. -/
def diamCount (q Δ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) : ℝ :=
  (G.diam : ℝ) ^ diamAlpha q Δ * (n : ℝ) ^ (1 - diamAlpha q Δ) + Real.log ((n : ℝ) / ε)

open Classical in
/-- The least number of edges between `A` and its complement over `A` whose two sides both have at least `s` sites. -/
def edgeProfile (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card = m}

/-- `∑_{1 ≤ s ≤ n/2} 1 / edgeProfile G s`. -/
def boundarySum (G : SimpleGraph (Fin n)) : ℝ := ∑ s ∈ Finset.Icc 1 (n / 2), 1 / (edgeProfile G s : ℝ)

/-- The number of windows for `k = 2`. -/
def boundaryR₂ (Δ : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ) : ℝ :=
  24 * Δ * boundarySum G + 26 * Real.log (2 * n / ε)

end StrongKDesign

end
