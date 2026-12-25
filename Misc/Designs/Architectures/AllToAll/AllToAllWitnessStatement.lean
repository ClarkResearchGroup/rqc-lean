import Misc.Designs.StrongKDesign.RandomEdge.AllToAllWitnessStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Strong `k`-designs from all-to-all random circuits, single logarithm in `n`: statements

The constants `witLarge`, `Nwit`, `etaWit` and the others whose names start with `wit` are defined in
`Misc/Designs/StrongKDesign/RandomEdge/AllToAllWitnessStatement.lean` (`witM1` in
`Designs/Strong/Additive/HigherMoments/Criteria/WitnessLength.lean`), `annT2` and `annNq` in
`Misc/Designs/StrongKDesign/RandomEdge/AllToAllAnnealedStatement.lean`, `iidLaw` in
`Designs/Model/AllToAllStatement.lean`, `arbEll`, `arbLam`, `etaArb`, `midJ` and `midTmin` in
`Results/ConstantsInternal.lean`, `kTheta` in `Misc/Designs/StrongKDesign/LadderStatement.lean` and `pathGap` in
`Misc/Designs/StrongKDesign/Middle/PathGap.lean`. The proofs are in
`Misc/Designs/Architectures/AllToAll/Witness/Assembly.lean`.

## The theorem in words

Take `n ≥ 2` qudits of local dimension `q ≥ 2` and a circuit of `T` two-qudit gates. Gate `t` acts on a pair of
distinct qudits chosen uniformly at random (an ordered pair, each with probability `1/(n(n − 1))`) and is a
Haar-random unitary on `U(q²)`; all pair choices and all gates are independent. Let `k ≥ 3`, `0 < ε ≤ 1`, let
`Δ = pathGap q k` be the path gap (`Misc/Designs/StrongKDesign/Middle/PathGap.lean`), and assume that the system
is large in the sense of `witLarge` (below). If `T ≥ witDepth n q k Δ ε`, the circuit unitary is an
`ε`-approximate strong `k`-design (`SErrLe`, `Designs/Model/ErrorStatement.lean`).

This is the setting and the conclusion of `AllToAllKDesignAnnealed` (`Misc/Designs/Architectures/AllToAll/AllToAllAnnealedStatement.lean`)
with a different gate count: for fixed `q`, `k`, `ε` the count `witDepth` is `O(n log n)`, where `annDepth` is
`O(n log² n)`.

## Hypotheses, and the range of `n`

* There is no hypothesis on the path gap, which is positive for `q ≥ 2`, `k ≥ 1` (`pathGap_pos`,
  `Misc/Designs/StrongKDesign/Middle/PathGapPos.lean`).
* The large-system hypothesis `witLarge n q k θ`, at `θ = kTheta 136 ε k`, is the conjunction of two inequalities
  between natural numbers: `2 ℓ ≤ n` with `ℓ = arbEll n q k θ` (room for the region of `2ℓ` sites of a pair-removal
  level), and `2 M m₁ + w₀ ≤ n` with `M = witM n q k θ`, `m₁ = witM1 q k`, `w₀ = witW q k` (room for two disjoint
  families of `M` blocks of `m₁` sites and `w₀` further sites between them). Both left-hand sides grow like
  `log n`, so the hypothesis holds for all large `n`: at `q = 2`, `ε = 0.01` it holds from `n = 433` for `k = 3`
  and from `n = 1890` for `k = 4`. For smaller systems the statement says nothing; `AllToAllKDesignAnnealed` has no
  such hypothesis.
* The count `witDepth` is smaller than `annDepth` only for astronomically large `n`: at `q = 2`, `ε = 0.01` only
  from about `n = 10^984` for `k = 3` and from about `n = 10^2378` for `k = 4` (the exponent changes by at most 2
  when `Δ` goes from `0.1` to `1`). At `n = 10⁶`, `q = 2`, `k = 3`, `ε = 0.01`, `Δ = 0.1` it is about 70 times
  larger than `annDepth`. The statement is an asymptotic one, for fixed `q`, `k`, `ε` and `n → ∞`.

## Depth

With `θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))`, `tmin = midTmin k θ = 2θ²/4^⌊k/2⌋`, `Λ = arbLam n q k θ =
log(4 k n log q / tmin)` and `P = ⌊k²/4⌋`:

* `w₀ = witW q k = max 5 ⌈log_q (896 k²)⌉` and `m₁ = witM1 q k`, the least `m ≥ 2` with `(32 P)^P ≤ q^(2m)`,
  depend on `q` and `k` only (`w₀ = 13`, `m₁ = 6` at `q = 2`, `k = 3`);
* `M = witM n q k θ = ⌈log₂ (256 k n log q / tmin)⌉₊`;
* `Kw = witKleaf q k Δ = (12 k (11 w₀ + m₁) log q + 3)/Δ + 4`, independent of `n` and `θ`;
* `witA = (9/4) Kw (2 e^(33/32) (m₁ + 1) n + M m₁)`;
* `η = etaWit n q k θ = min(etaArb n q k θ, tmin / (256 k n log q · k^(2M)))`.

The circuit is cut into `k − 1` blocks of `T₂ = annT2 n q η` gates (each a strong 2-design with error `η`) and
`k − 2` middle blocks of `N = Nwit n q k Δ θ = ⌈(1 + witA) Λ⌉₊ + ⌊k/2⌋ annNq n q k Δ θ` gates. Surplus gates go
into the last 2-design block. The first summand of `N` is `O(n log(n/θ)/Δ)` with a constant that depends on `q`
and `k` only; in `Nann` the corresponding summand `⌈(1 + annA) Λ⌉₊` is `O(k n log²(n/θ)/Δ)`. The second summand
is the one of `Nann` and has no factor `n`.

## Main definitions

* `witDepth`: `(k − 1) annT2 + (k − 2) Nwit` (the constants `witW`, `witM1`, `witM`, `witKleaf`, `witGamma`,
  `witA`, `witNord`, `Nwit`, `etaWit` and the hypothesis `witLarge` are defined in
  the first two files named above).

## Main statement

* `AllToAllKDesignWitness`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The number of gates `(k − 1) T₂ + (k − 2) N`, with `θ = kTheta 136 ε k`, `T₂ = annT2 n q (etaWit n q k θ)`,
`N = Nwit n q k Δ θ`. -/
def witDepth (n q k : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * annT2 n q (etaWit n q k (kTheta 136 ε k)) + (k - 2) * Nwit n q k Δ (kTheta 136 ε k)

/-- **Strong `k`-designs from all-to-all random circuits, single logarithm in `n`.** If the
system is large (`witLarge`), a circuit of `T ≥ witDepth n q k (pathGap q k) ε` gates, each Haar-random on `U(q²)`
on a uniformly random pair of distinct qudits, all independent, has strong `k`-error at most `ε`. -/
def AllToAllKDesignWitness : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    witLarge n q k (kTheta 136 ε k) → witDepth n q k (pathGap q k) ε ≤ T → SErrLe (iidLaw n q T) k ε

end StrongKDesign
