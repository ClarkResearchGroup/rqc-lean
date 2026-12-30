import Designs.Graphs.GridDStatement
import Designs.Model.MatchingStatement
import Designs.Model.PathGapStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.LowerBounds.RelativeError
import Results.Weak.Relative.HigherMoments

/-!
# Strong `k`-designs with relative error

Bob queries any of `U`, `Uᵀ`, `U†`, `Ū`, and every outcome of every experiment has the right probability up to a
factor `1 ± ε` (`ApproxDesign.IsStrongRelativeDesign`). For fixed `q`, `k ≥ 2` and `ε`, random matchings and
one-dimensional brickwork need depth of order `n`, and random pairs of order `n` gates per site; these orders hold as
upper and lower bounds. On a general architecture, order `n k + log (1/ε)` disjoint windows suffice for fixed `q`; the
depth can be larger, for example of order `n²` on a star.

* `BrickworkRelDesign`, `MatchingRelDesign`: one-dimensional brickwork and independent random matchings, with the main
  term `(n k log q + log (1/ε)) / rate` layers. `RandomPairsRelDesign`: gates on uniformly random pairs of sites, with
  the main term `n (n k log q + log (1/ε)) / (2 γ)` gates. The first part of the circuit is used as a burn-in: it
  forms a weak `k`-design with relative error `1`, which costs a multiple of `relCount k n 1 = k min(L, n) + L log n`
  layers, `L = log(2k)`. This is `o(n k)` if `log k = o(n)`; its explicit constant is far from optimal. The last two
  hold for many sites. Versions without a burn-in, with a larger main term for `k ≥ 3` and smaller counts for few
  sites, are in `Misc/Designs/Sharpenings/LayerMoment/`.
* `StrongRelBrickworkOrder`: for one-dimensional brickwork, depth of order `n k / log (1 + k) + log (1/ε)`. The
  constant is not explicit and is very large. `StrongRelDepthOrder` (`Results/LowerBounds/StrongRelativeOrder.lean`) is
  the lower bound of the same order in `n` and `k`, for `k` up to `q^(n−1) / 4` in each of the two sectors.
* `StrongRelMatchingOrder`: the same for random matchings, with depth of order
  `n k / log (1 + min n k) + log (1/ε)`; for `k ≤ n` this is the order for brickwork.
* `StrongRelGridOrder`: the same for brickwork on a grid in `D` dimensions, with depth of order
  `n k / log (1 + k) + log (1/ε)`, if the side is at least a multiple of `1 + log k`.
* `WeakToStrongRelative`: for every ensemble, weak relative error `δ` gives strong relative error `q^(2nk) δ`.
* `StrongRelKDesign`, `StrongRelRandomEdge`: every architecture, with counts of order `n k + log (1/ε)` for fixed `q`:
  disjoint windows of a fixed schedule, respectively random gates in units of `1/c`, where `c` is the least weight of a
  cut. The constant of the main term `n k log q + log (1/ε)` is small: `2 / log (5/4) < 9` windows and `10/c` gates for
  qubits. The burn-in costs a multiple of `relCount k n 1`, as above. Special cases are brickwork in `D` dimensions
  (`GridBrickworkRelDesign`), random edges of a connected graph (`StrongRelRandomEdgeGraph`) and random pairs for all
  `n ≥ 2` (`StrongRelRandomPairs`).
* `MatchingRelOrder`, `BrickworkRelOrder`: larger counts without a burn-in, for all `n ≥ 2` and `ε > 0`, together with
  the lower bound `mixedGateBound n q (1 + ε)`, which is of order `n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign scheduleLaw circuitLaw randomEdgeLaw)

/-- **Strong relative-error `k`-designs from independent random matchings** in depth
`(n k log q + log (1/ε)) / log (1/r) + 10⁷ log(q) (k min(L, n) + L log n)`, where `L = log(2k)`, for every
`r > 2 / (q² + 1)` and all large `n`. How large `n` must be depends on `q` and `r` only, not on `k` or `ε`. -/
def MatchingRelDesign : Prop :=
  ∀ (q : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 →
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (n * k * Real.log q + Real.log (1 / ε)) / Real.log (1 / r) +
          10 ^ 7 * Real.log q * relCount k n 1 ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Strong relative-error `k`-designs from uniformly random pairs of sites**: `T` gates with
`T ≥ n ((n k log q + log (1/ε)) / (2 γ) + 2 · 10⁶ log(q) (k min(L, n) + L log n))`, where `L = log(2k)`, for every
`γ < (q² − 1) / (q² + 1)` and all large `n`. How large `n` must be depends on `q` and `γ` only, not on `k` or `ε`. -/
def RandomPairsRelDesign : Prop :=
  ∀ (q : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → γ < ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) →
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, n * ((n * k * Real.log q + Real.log (1 / ε)) / (2 * γ) +
          2 * 10 ^ 6 * Real.log q * relCount k n 1) ≤ T →
        IsStrongRelativeDesign (randomEdgeLaw q (unifW n) T) k ε

/-- The edges `(i, i + 1)` of the open chain of `n` sites with `i % 2 = r`. -/
def chainLayer (n r : ℕ) : List (Edge n) :=
  ((List.finRange (n - 1)).filter fun i => i.1 % 2 = r).map (pathEdge n)

/-- Brickwork on the open chain: `T` layers in firing order; layer `t` consists of the edges `(i, i + 1)` with
`i % 2 = (s + t) % 2`. `s` decides whether the first layer has the even or the odd edges. -/
def chainBrickwork (n s T : ℕ) : List (Edge n) :=
  (List.range T).flatMap fun t => chainLayer n ((s + t) % 2)

/-- **Strong relative-error `k`-designs from one-dimensional brickwork** in depth
`(n k log q + log (1/ε)) / log ((q² + 1) / (2 q)) + 5 · 10⁶ log(q) (k min(L, n) + L log n)`, where `L = log(2k)`, for
`k ≥ 1`, `n ≥ 2` and `ε ≤ 1`. -/
def BrickworkRelDesign : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    ∀ T : ℕ, (n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) +
        5 * 10 ^ 6 * Real.log q * relCount k n 1 ≤ T →
      IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

/-- **Strong relative-error `k`-designs from brickwork in depth of order `n k / log (1 + k) + log (1/ε)`.** For every
`q ≥ 2` there is a constant `C > 0` such that for all `n ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1` and either parity `s` of the first
layer, `T ≥ C (n k / log (1 + k) + log (1/ε))` layers form a strong `k`-design with relative error `ε`. -/
def StrongRelBrickworkOrder : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k s T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    C * (n * k / Real.log (1 + k) + Real.log (1 / ε)) ≤ T →
    IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

/-- **Strong relative-error `k`-designs from random matchings in depth of order `n k / log (1 + min n k) + log (1/ε)`.**
For every `q ≥ 2` there is a constant `C > 0` such that for all `n ≥ 2`, `k ≥ 1` and `0 < ε ≤ 1`,
`T ≥ C (n k / log (1 + min n k) + log (1/ε))` independent uniformly random maximum matchings, with Haar gates on their
edges, form a strong `k`-design with relative error `ε`. There is no restriction of `k` in terms of `n`. -/
def StrongRelMatchingOrder : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    C * (n * k / Real.log (1 + ((min n k : ℕ) : ℝ)) + Real.log (1 / ε)) ≤ T →
    IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Strong relative-error `k`-designs from brickwork in `D` dimensions in depth of order
`n k / log (1 + k) + log (1/ε)`.** For all `q ≥ 2` and `D ≥ 1` there is a constant `C > 0` such that, on the grid with
`n = L^D` sites and side `L ≥ C (1 + log k)`, `2 D s` layers with `s ≥ C (n k / log (1 + k) + log (1/ε))` form a strong
`k`-design with relative error `ε ≤ 1`. The order `σ` of the `2 D` layers can treat the directions in any order, but the
two layers of a direction must follow each other. -/
def StrongRelGridOrder : Prop :=
  ∀ q D : ℕ, 2 ≤ q → 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ (L k s : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2),
    2 ≤ L → 1 ≤ k → C * (1 + Real.log k) ≤ L → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → (∀ t, (σ (2 * t)).1 = (σ (2 * t + 1)).1) →
    C * (((L ^ D : ℕ) : ℝ) * k / Real.log (1 + k) + Real.log (1 / ε)) ≤ s →
    IsStrongRelativeDesign (circuitLaw q (brickwork L D (2 * D * s) σ).get) k ε

/-- **Weak relative error implies strong relative error**, for every ensemble of unitaries on `n` sites: a weak
`k`-design with relative error `δ` is a strong `k`-design with relative error `q^(2nk) δ`. -/
def WeakToStrongRelative : Prop :=
  ∀ (n q k : ℕ) (ν : MeasureTheory.Measure (UG (Reg n q))) (δ : ℝ), 1 ≤ q → 0 ≤ δ →
    IsRelativeDesign ν k δ → IsStrongRelativeDesign ν k ((q : ℝ) ^ (2 * n * k) * δ)

/-- **Strong relative-error `k`-designs on every architecture.** For `q ≥ 2` and `k ≥ 1`, every fixed schedule on
`n ≥ 2` sites that contains
`K ≥ 2 (n k log q + log (1/ε)) / log ((q² + 1) / (2 q)) + 3 · 10⁶ log(q) (k min(L, n) + L log n)`
disjoint windows, where `L = log(2k)`, is a strong `k`-design with relative error `ε ≤ 1`. A window is a block of
consecutive gates that connects all `n` sites; the gates between the windows are arbitrary. For qubits the first term is
less than `6.3 n k + 9 log (1/ε)`. The second term, from a burn-in, is smaller for many sites. One-dimensional brickwork
has half of the first term in layers, that is a quarter in windows of two layers (`BrickworkRelDesign`). -/
def StrongRelKDesign : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    HasWindows S K IsWindow →
    2 * (n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) +
        3 * 10 ^ 6 * Real.log q * relCount k n 1 ≤ K →
    IsStrongRelativeDesign (circuitLaw q S) k ε

/-- **Strong relative-error `k`-designs from random edges.** Each gate acts on a pair of sites drawn independently
from a probability distribution `w`. Let `q ≥ 2` and `k ≥ 1`. If for every nonempty proper set of sites a gate has
exactly one end in the set with probability at least `c > 0`, then
`T ≥ (1/c) (2 (q² + 1)/(q − 1)² (n k log q + log (1/ε)) + 3 · 10⁶ log(q) (k min(L, n) + L log n))`
gates, where `L = log(2k)`, form a strong `k`-design with relative error `ε ≤ 1`. For qubits
`2 (q² + 1)/(q − 1)² = 10`. -/
def StrongRelRandomEdge : Prop :=
  ∀ (q k n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c →
    IsCutBoundE w c →
    (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 2 * (n * k * Real.log q + Real.log (1 / ε)) +
        3 * 10 ^ 6 * Real.log q * relCount k n 1) / c ≤ T →
    IsStrongRelativeDesign (randomEdgeLaw q w T) k ε

/-- **Strong relative-error `k`-designs from brickwork in `D` dimensions**, side `L`, `n = L^D` sites: `2 D s` layers
with `s ≥ 2 (n k log q + log (1/ε)) / log ((q² + 1) / (2 q)) + 3 · 10⁶ log(q) (k min(ℓ, n) + ℓ log n)`, where
`ℓ = log(2k)`, for every order `σ` of the `2 D` layers. This is a special case of `StrongRelKDesign`: `2 D` consecutive
layers are a window. -/
def GridBrickworkRelDesign : Prop :=
  ∀ (q D k L s M : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)),
    2 ≤ q → 1 ≤ D → 1 ≤ k → 2 ≤ L → 0 < ε → ε ≤ 1 → IsBrickOrder D σ →
    List.ofFn S = brickwork L D (2 * D * s) σ →
    2 * (((L ^ D : ℕ) : ℝ) * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) +
        3 * 10 ^ 6 * Real.log q * relCount k (L ^ D) 1 ≤ s →
    IsStrongRelativeDesign (circuitLaw q S) k ε

/-- **Strong relative-error `k`-designs from uniformly random edges of a connected graph** with `E` edges and edge
connectivity at least `m ≥ 1`:
`T ≥ (E/m) (2 (q² + 1)/(q − 1)² (n k log q + log (1/ε)) + 3 · 10⁶ log(q) (k min(L, n) + L log n))` gates, where
`L = log(2k)`. For every connected graph one can take `m = 1`. This is a special case of `StrongRelRandomEdge`. -/
def StrongRelRandomEdgeGraph : Prop :=
  ∀ (q k n m T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 1 ≤ m →
    G.Connected → G.IsEdgeConnected m → 0 < ε → ε ≤ 1 →
    (reE G : ℝ) / m * (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 2 * (n * k * Real.log q + Real.log (1 / ε)) +
        3 * 10 ^ 6 * Real.log q * relCount k n 1) ≤ T →
    IsStrongRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Strong relative-error `k`-designs from uniformly random pairs of sites, for all `n ≥ 2`**:
`T ≥ (n/2) (2 (q² + 1)/(q − 1)² (n k log q + log (1/ε)) + 3 · 10⁶ log(q) (k min(L, n) + L log n))` gates, where
`L = log(2k)`. `RandomPairsRelDesign` has a smaller first term, for many sites. -/
def StrongRelRandomPairs : Prop :=
  ∀ (q k n T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    (n : ℝ) / 2 * (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 2 * (n * k * Real.log q + Real.log (1 / ε)) +
        3 * 10 ^ 6 * Real.log q * relCount k n 1) ≤ T →
    IsStrongRelativeDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Linear depth from both sides, random matchings.** For `k ≥ 2` and `ε > 0`, `T` independent random matching layers
form a strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always
if `T ≥ (2 n k log q + log (1/ε)) / log (2 (q² + 1) / (q + 1)²)`. -/
def MatchingRelOrder : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε →
    (∀ T : ℕ, IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε → mixedGateBound n q (1 + ε) ≤ T) ∧
      ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) /
          Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2) ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Linear depth from both sides, one-dimensional brickwork.** For `k ≥ 2` and `ε > 0`, `T` layers of brickwork form a
strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always if
`T ≥ 1 + (2 n k log q + log (1/ε)) / log ((q² + 1) / (2 q))`. -/
def BrickworkRelOrder : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε →
    (∀ T : ℕ, IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε → mixedGateBound n q (1 + ε) ≤ T) ∧
      ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
        IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

end StrongKDesign

end
