import Results.ConstantsInternal

/-!
# The constants and counts that occur in the bounds

* `middleC q k` occurs in every theorem on strong `k`-designs from random edges with an explicit constant.
* `mcS q` is a factor of the constant in the theorems for random edges of a graph of maximum degree at most `q²`.
* `NarbP`, `etaArbP` occur in the general theorem on fixed circuits (`WindowsKDesign`,
  `Results/Strong/Additive/HigherMoments/Criteria.lean`): the circuit needs `2 NarbP` windows in addition to those of
  two 2-designs with error `etaArbP`.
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

/-- The constant `C(q, k)` of the strong `k`-design theorems for random edges. In the proofs the circuit is cut into
halves. If `T₂` gates form a strong 2-design with error `ε ≤ 1/4`, then
`middleC q k · (T₂ + (E/c)(log n + log (1/ε)))` gates are enough for one half; `E` is the number of edges and `c` the
edge connectivity. The number `(q − 1)² / (q² + 1)` is the infimum, over all lengths, of the spectral gap of the path
Hamiltonian `∑ᵢ (1 − Pᵢ)`, where `Pᵢ` averages `k` copies over a Haar gate on the sites `i, i + 1`. The constant is
explicit but very large, and it grows very fast with `k`: for `q = 2` it is about `5.5 · 10²¹` at `k = 2` and
`6.5 · 10¹⁰¹` at `k = 5`. -/
def middleC (q k : ℕ) : ℝ := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1

/-- For a connected graph with `E` edges and maximum degree at most `q²`, `mcS q · E · (diam G + log (n/η))` uniformly
random edges form a strong 2-design with error `η`. For `q = 2` the value is about `7.6 · 10³`. -/
def mcS (q : ℕ) : ℝ :=
  (Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) + 1) /
      (cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2))) +
    8 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 + 1

end StrongKDesign

/-! ## Fixed circuits with disjoint windows -/

namespace StrongKDesign

/-- The number of windows that one half of the circuit in `WindowsKDesign` needs in addition to its 2-design, if
experiments with all queries in parallel are to have error at most `θ`. Here `Δ` is a lower bound on the spectral gap
of the path (the theorem uses `(q − 1)²/(q² + 1)`), not a degree, and each gate of a window shares a site with at most
`g` earlier and at most `g` later gates of the window. For fixed `q`, `k`, `g`, `θ` it grows like `(log n)²`. -/
def NarbP (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNordR n q k g Δ θ + midJ k * arbNlvlP n q k g Δ θ

/-- The error that the 2-design in each half of the circuit in `WindowsKDesign` must have, for the error `θ` of that
half. It is the smaller of two numbers: `etaArb`, of order `θ⁴/n` for fixed `q` and `k`, and `etaLvl`, which does not
depend on `n`. -/
def etaArbP (n q k : ℕ) (θ : ℝ) : ℝ := min (etaArb n q k θ) (etaLvl k θ)

end StrongKDesign

/-! ## Counts of sweeps -/

namespace StrongKDesign

variable {n : ℕ}

/-- `A = k log(2k) log(2nk/ε)`, the part of the count of sweeps that depends on `k` and `ε`. -/
def rowA (k n : ℕ) (ε : ℝ) : ℝ := k * Real.log (2 * k) * Real.log (2 * n * k / ε)

/-- The exponent `α = log (q²) / log (Δ − 1)`, for a bound `Δ` on the degree of a graph. -/
def pathAlpha (q Δ : ℕ) : ℝ := Real.log ((q : ℝ) ^ 2) / Real.log ((Δ : ℝ) - 1)

/-- The exponent of the diameter in `diamCount`: `1` for maximum degree `Δ ≤ q² + 1`, and `log (q²) / log (Δ − 1) < 1`
above. -/
def diamAlpha (q Δ : ℕ) : ℝ := if Δ ≤ q ^ 2 + 1 then 1 else pathAlpha q Δ

/-- The count of sweeps from the diameter: `D^α n^(1−α) + log (n/ε)` with `D = diam G` and `α = diamAlpha q Δ`, for
maximum degree at most `Δ`. For `Δ ≤ q² + 1` it is `diam G + log (n/ε)`. -/
def diamCount (q Δ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) : ℝ :=
  (G.diam : ℝ) ^ diamAlpha q Δ * (n : ℝ) ^ (1 - diamAlpha q Δ) + Real.log ((n : ℝ) / ε)

open Classical in
/-- The least number of edges between a set of sites and its complement when both have at least `s` sites. -/
def edgeProfile (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card = m}

/-- `∑_{1 ≤ s ≤ n/2} 1 / edgeProfile G s`. -/
def boundarySum (G : SimpleGraph (Fin n)) : ℝ := ∑ s ∈ Finset.Icc 1 (n / 2), 1 / (edgeProfile G s : ℝ)

/-- The number of sweeps that give a strong 2-design with error `ε` (`ProfileK2`), for maximum degree at most `Δ`:
`24 Δ boundarySum G + 26 log (2n/ε)`. -/
def boundaryR₂ (Δ : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ) : ℝ :=
  24 * Δ * boundarySum G + 26 * Real.log (2 * n / ε)

end StrongKDesign

end
