import Designs.CutBounds.CutFacts
import Designs.LowerBounds.ErrorDependence.Proof
import Designs.LowerBounds.RelativeInK.BoundaryProof
import Designs.LowerBounds.RelativeInK.CutProof
import Designs.LowerBounds.StrongRelativeOrder.CutProof
import Designs.Operational.Coherent.Doubling
import Designs.Strong.Relative.EveryArchitecture
import Designs.TwoCopies.VoterReduction.ConnectedBlocksWindows
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Theorem
import Designs.Weak.Relative.HigherMoments.RandomEdges.MatchedCut
import Designs.Weak.Relative.HigherMoments.Steps.Laws
import Designs.Weak.Relative.SecondMoments.Brickwork.Proof

/-!
# The size for order `k` compared with the size for order `2`

Statements that follow from the general theorems on `k`-designs together with the lower bounds on `2`-designs. A block
is a run of consecutive gates that connects all sites (`IsWindow`). `T₂` is a size at which the same architecture is a
`2`-design.

## Weak designs with relative error

* `RelFixedCircuitMatched`, **`relFixedCircuitMatched`**: a circuit made of blocks of at most `c n` gates.
  `C(q, c) (T₂ + k)` blocks form a `k`-design with the same error as the `2`-design.
* `RelBrickworkMatchedLower`, **`relBrickworkMatchedLower`**: for one-dimensional brickwork and `k ≤ q^⌊n/2⌋` this order
  is necessary: `T₂ + k ≤ C(q) (T + 1)` for every depth `T` at which brickwork is a `k`-design.
* `RelRandomEdgeMatchedSum`, **`relRandomEdgeMatchedSum`**: random edges of a connected graph with `E` edges and smallest
  cut `c`: `8 · 10⁶ log(q) (T₂ + (E/c) (k + log n) log(2k))` gates.
* `RelPathRandomEdgeOrder`, **`relPathRandomEdgeOrder`**: random edges of a path. For `log n ≤ k ≤ q^(n/8)` the number of
  gates is of order `n (k log(2k) + log(1/ε))`, from both sides, if `ε ≤ 1/2`.
* `RelGridBrickworkLinear`, **`relGridBrickworkLinear`**: brickwork in `D` dimensions in depth of order
  `D (k + log n + log(1/ε))`.

## Strong designs

* `StrongRelRandomEdgeFactor`, **`strongRelRandomEdgeFactor`**: random edges of a connected graph, relative error. A
  `k`-design needs at least a multiple of `k T₂` gates, for `4 k² ≤ q^(n-1)` and an error that is not exponentially small.
* `StrongAddKDesign`, **`strongAddKDesign`**: additive error, every fixed circuit: `10⁷ log(q) (n k + log(1/ε))` blocks.
* `CoherentKDesign`, **`coherentKDesign`**: the same with `2 · 10⁸ log(q)`, if the type of every query is chosen in
  superposition.
-/

open MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign IsRelativeDesign IsStrongDesign IsStrongRelativeDesign IsWeakDesign circuitLaw
  randomEdgeLaw scheduleLaw)

/-! ## Statements: weak designs with relative error -/

/-- The first `T` blocks of the sequence `B` of gate lists, one after the other. -/
def blockCircuit {n : ℕ} (B : ℕ → List (Edge n)) (T : ℕ) : List (Edge n) := (List.range T).flatMap B

/-- **Fixed circuits: from order `2` to order `k` with an additional term `k`.** Let `B 0, B 1, …` be blocks of gates on
`n ≥ 3` sites, each of which connects all sites and has at most `c n` gates. If the first `T₂` blocks form a weak
`2`-design with relative error `ε ≤ 1/2`, then the first `T` blocks form a weak `k`-design with the same relative error,
for every `T ≥ exp(3000 q⁶) (12 + 8 c log(q² + 1)) (T₂ + k)`. -/
def RelFixedCircuitMatched : Prop :=
  ∀ (q k n : ℕ) (c : ℝ) (B : ℕ → List (Edge n)) (T₂ T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 3 ≤ n → 0 < ε → ε ≤ 1 / 2 →
    (∀ i, IsWindow (B i)) → (∀ i, ((B i).length : ℝ) ≤ c * n) →
    IsRelativeDesign (circuitLaw q (blockCircuit B T₂).get) 2 ε →
    Real.exp (3000 * (q : ℝ) ^ 6) * (12 + 8 * c * Real.log ((q : ℝ) ^ 2 + 1)) * (T₂ + k) ≤ T →
    IsRelativeDesign (circuitLaw q (blockCircuit B T).get) k ε

/-- **One-dimensional brickwork needs `T₂ + k` layers, up to a factor.** For `n ≥ 3`, `2 ≤ k ≤ q^⌊n/2⌋` and `ε ≤ 1/2`
there is a depth `T₂` at which brickwork is a weak `2`-design with relative error `ε`, such that every depth `T` at which
it is a weak `k`-design with relative error `ε` satisfies
`T₂ + k ≤ (6 (q⁴ + 129 + 4 log(q² + 1)) + 31) (T + 1)`. The same holds for the least such `T₂`. -/
def RelBrickworkMatchedLower : Prop :=
  ∀ (n q k s : ℕ) (ε : ℝ), 2 ≤ q → 3 ≤ n → 2 ≤ k → k ≤ q ^ (n / 2) → 0 < ε → ε ≤ 1 / 2 →
    ∃ T₂ : ℕ, IsRelativeDesign (circuitLaw q (chainBrickwork n s T₂).get) 2 ε ∧
      ∀ T : ℕ, IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
        (T₂ : ℝ) + k ≤ (6 * ((q : ℝ) ^ 4 + 129 + 4 * Real.log ((q : ℝ) ^ 2 + 1)) + 31) * ((T : ℝ) + 1)

/-- **Random edges of a connected graph: from order `2` to order `k`.** Let `G` have `E = reE G` edges, `c` of them in a
smallest cut, and `n ≥ 3` sites. If `T₂` uniformly random edges form a weak `2`-design with relative error `ε ≤ 1/2`, then
`T ≥ 8 · 10⁶ log(q) (T₂ + (E/c) (k + log n) log(2k))` of them form a weak `k`-design with the same relative error, for
every `k ≥ 1`. -/
def RelRandomEdgeMatchedSum : Prop :=
  ∀ (q k n c T₂ T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ), 2 ≤ q → 1 ≤ k → 3 ≤ n → 0 < ε →
    ε ≤ 1 / 2 → G.Connected → IsMinCut G c → IsRelativeDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
    8 * 10 ^ 6 * Real.log q * (T₂ + (reE G : ℝ) / c * ((k + Real.log n) * Real.log (2 * k))) ≤ T →
    IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Random edges of a path: order `n (k log(2k) + log(1/ε))` gates, from both sides.** Let `n ≥ 3`, `ε ≤ 1` and
`log n ≤ k`. Then `T ≥ 4 · 10⁶ log(q) n (k log(2k) + log(1/ε))` uniformly random edges of the path form a weak `k`-design
with relative error `ε`. If moreover `k⁸ ≤ qⁿ` and `ε ≤ 1/2`, then every such design with `k ≥ 2` has
`T ≥ n (k log(2k) + log(1/ε)) / (3 · 10⁵ (1 + log q))`. For `k ≥ 2^12` the constant is `1920 (1 + log q)`, and `ε ≤ 1` is
enough. -/
def RelPathRandomEdgeOrder : Prop :=
  ∀ (n q k : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] (ε : ℝ), 2 ≤ q → 3 ≤ n → Real.log n ≤ k → 0 < ε → ε ≤ 1 →
    (∀ T : ℕ, 4 * 10 ^ 6 * Real.log q * (n * (k * Real.log (2 * k) + Real.log (1 / ε))) ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε) ∧
    (2 ≤ k → k ^ 8 ≤ q ^ n → ε ≤ 1 / 2 → ∀ T : ℕ,
      IsRelativeDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε →
        n * (k * Real.log (2 * k) + Real.log (1 / ε)) / (3 * 10 ^ 5 * (1 + Real.log q)) ≤ T) ∧
    (2 ^ 12 ≤ k → k ^ 8 ≤ q ^ n → ∀ T : ℕ,
      IsRelativeDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε →
        n * (k * Real.log (2 * k) + Real.log (1 / ε)) / (1920 * (1 + Real.log q)) ≤ T)

/-- **Brickwork in `D` dimensions**, side `L`, `n = L^D` sites: `2 D s` layers with
`s ≥ exp(3000 q⁶) (k + log n + log(1/ε))` form a weak `k`-design with relative error `ε ≤ 1`, for every `k ≥ 1` and every
order `σ` of the `2 D` layers. -/
def RelGridBrickworkLinear : Prop :=
  ∀ (q D k L s M : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)),
    2 ≤ q → 1 ≤ D → 1 ≤ k → 2 ≤ L → 0 < ε → ε ≤ 1 → IsBrickOrder D σ →
    List.ofFn S = brickwork L D (2 * D * s) σ →
    Real.exp (3000 * (q : ℝ) ^ 6) * (k + Real.log ((L ^ D : ℕ) : ℝ) + Real.log (1 / ε)) ≤ s →
    IsRelativeDesign (circuitLaw q S) k ε

/-! ## Statements: strong designs -/

/-- **Random edges of a connected graph, strong relative error: the factor `k` is necessary.** Let `G` be connected on
`n ≥ 3` sites with a smallest cut of `c` edges, and `ε ≤ 1`. There is a number `T₂` of uniformly random edges that form a
strong `2`-design with relative error `ε`, such that for all `k ≥ 2` with `4 k² ≤ q^(n-1)` every number `T` of them that
form a strong `k`-design with relative error `ε` satisfies `k T₂ ≤ 10⁹ (1 + log(1/ε) / n) T`. The same holds for the least
such `T₂`. -/
def StrongRelRandomEdgeFactor : Prop :=
  ∀ (q n c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ), 2 ≤ q → 3 ≤ n → G.Connected → IsMinCut G c →
    0 < ε → ε ≤ 1 →
    ∃ T₂ : ℕ, IsStrongRelativeDesign (randomEdgeLaw q (reW G) T₂) 2 ε ∧
      ∀ k T : ℕ, 2 ≤ k → 4 * k ^ 2 ≤ q ^ (n - 1) → IsStrongRelativeDesign (randomEdgeLaw q (reW G) T) k ε →
        (k : ℝ) * T₂ ≤ 10 ^ 9 * (1 + Real.log (1 / ε) / n) * T

/-- **Strong `k`-designs with additive error from every fixed circuit.** A fixed schedule on `n ≥ 2` sites that contains
`K ≥ 10⁷ log(q) (n k + log(1/ε))` disjoint blocks, each of which connects all sites, is a strong `k`-design with additive
error `ε ≤ 1`, for every `k ≥ 1`. The gates between the blocks are arbitrary. -/
def StrongAddKDesign : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow →
    10 ^ 7 * Real.log q * (n * k + Real.log (1 / ε)) ≤ K → IsStrongDesign (circuitLaw q S) k ε

/-- **Coherent `k`-designs from every fixed circuit.** The same as `StrongAddKDesign` with `2 · 10⁸ log(q)` instead of
`10⁷ log(q)`, for experiments in which the type of every query is chosen in superposition. -/
def CoherentKDesign : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow →
    2 * 10 ^ 8 * Real.log q * (n * k + Real.log (1 / ε)) ≤ K → IsCoherentDesign (circuitLaw q S) k ε

/-! ## Circuits made of blocks -/

section Blocks

variable {n q k : ℕ} {B : ℕ → List (Edge n)}

private theorem hasWindowsL_flatMap_range' (hB : ∀ i, IsWindow (B i)) :
    ∀ T s : ℕ, HasWindowsL ((List.range' s T).flatMap B) T IsWindow
  | 0, _ => hasWindowsL_zero _ _
  | T + 1, s => hasWindowsL_succ.2 ⟨[], B s, (List.range' (s + 1) T).flatMap B, hB s,
      hasWindowsL_flatMap_range' hB T (s + 1), by rw [List.range'_succ, List.flatMap_cons, List.nil_append]⟩

/-- `T` blocks contain `T` disjoint windows. -/
theorem hasWindowsL_blockCircuit (hB : ∀ i, IsWindow (B i)) (T : ℕ) : HasWindowsL (blockCircuit B T) T IsWindow := by
  have h := hasWindowsL_flatMap_range' hB T 0
  rw [← List.range_eq_range'] at h
  exact h

/-- `T` blocks of at most `a` gates have at most `T a` gates. -/
theorem length_blockCircuit_le {a : ℝ} (h : ∀ i, ((B i).length : ℝ) ≤ a) (T : ℕ) :
    ((blockCircuit B T).length : ℝ) ≤ T * a := by
  induction T with
  | zero => simp [blockCircuit]
  | succ T ih =>
    have e : blockCircuit B (T + 1) = blockCircuit B T ++ B T := by
      unfold blockCircuit
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [e, List.length_append]
    push_cast
    linarith only [ih, h T]

/-- **The number of gates of a weak design with relative error `ε ≤ 1/2`** is at least of order `n log(n/ε)`, in the form
in which it is used here. -/
theorem log_add_log_le_of_isRelativeDesign {l : List (Edge n)} {ε : ℝ} (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (h : IsRelativeDesign (circuitLaw q l.get) k ε) :
    n * (Real.log n + Real.log (1 / ε) - 11) ≤ 8 * Real.log ((q : ℝ) ^ 2 + 1) * l.length := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hΛ : 0 < Real.log ((q : ℝ) ^ 2 + 1) := Real.log_pos (by nlinarith only [hq'])
  have hw : IsWeakDesign (scheduleLaw q (RandomSchedule.fixed l)) k (ε / 2) := by
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact h.isWeakDesign
  have h1 := gateCountErrorLower n q k l.length (RandomSchedule.fixed l) (ε / 2) hq hn hk (by linarith only [hε2])
    (fun _ _ => le_rfl) hw
  rw [div_le_iff₀ (by linarith only [hΛ])] at h1
  have hlog : Real.log n + Real.log (1 / ε) ≤ Real.log (n / (ε / 2)) := by
    rw [← Real.log_mul hn0.ne' (one_div_pos.2 hε).ne', mul_one_div]
    refine Real.log_le_log (div_pos hn0 hε) ?_
    exact div_le_div_of_nonneg_left hn0.le (by linarith only [hε]) (by linarith only [hε])
  have h2 := mul_le_mul_of_nonneg_left hlog hn0.le
  linarith only [h1, h2]

/-- **Fixed circuits: from order `2` to order `k`.** -/
theorem relFixedCircuitMatched : RelFixedCircuitMatched := by
  intro q k n c B T₂ T ε hq hk hn hε hε2 hB hlen h₂ hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT₂ : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg T₂
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) (hlen 0)) hn0
  have hΛ : 0 ≤ Real.log ((q : ℝ) ^ 2 + 1) := Real.log_nonneg (by linarith only [sq_nonneg (q : ℝ)])
  have h1 := log_add_log_le_of_isRelativeDesign hq hn le_rfl hε hε2 h₂
  have h2 := mul_le_mul_of_nonneg_left (length_blockCircuit_le hlen T₂)
    (by linarith only [hΛ] : 0 ≤ 8 * Real.log ((q : ℝ) ^ 2 + 1))
  have h3 : Real.log n + Real.log (1 / ε) - 11 ≤ 8 * c * Real.log ((q : ℝ) ^ 2 + 1) * T₂ := by
    refine le_of_mul_le_mul_left ?_ hn0
    linarith only [h1, h2]
  have h4 : (k : ℝ) + Real.log n + Real.log (1 / ε) ≤ (12 + 8 * c * Real.log ((q : ℝ) ^ 2 + 1)) * (T₂ + k) := by
    have h5 : 0 ≤ c * Real.log ((q : ℝ) ^ 2 + 1) * k := mul_nonneg (mul_nonneg hc hΛ) (Nat.cast_nonneg k)
    linarith only [h3, h5, hT₂, hk']
  refine relKDesignLinear q k n _ T _ ε hq hk (by omega) hε (by linarith only [hε2])
    ((hasWindows_get_iff _ _ _).2 (hasWindowsL_blockCircuit hB T)) (le_trans ?_ hT)
  calc Real.exp (3000 * (q : ℝ) ^ 6) * (k + Real.log n + Real.log (1 / ε))
      ≤ Real.exp (3000 * (q : ℝ) ^ 6) * ((12 + 8 * c * Real.log ((q : ℝ) ^ 2 + 1)) * (T₂ + k)) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = _ := (mul_assoc _ _ _).symm

end Blocks

/-! ## Brickwork -/

/-- **One-dimensional brickwork needs `T₂ + k` layers, up to a factor.** -/
theorem relBrickworkMatchedLower : RelBrickworkMatchedLower := by
  intro n q k s ε hq hn hk hkn hε hε2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hρ := brickRate_pos hq
  have h5 := one_le_five_mul_brickRate hq
  unfold brickRate at hρ h5
  have hX : 0 ≤ Real.log n + Real.log (1 / ε) := add_nonneg (Real.log_natCast_nonneg n)
    (Real.log_nonneg ((one_le_div hε).2 (by linarith only [hε2])))
  have hdiv : (Real.log n + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤
      5 * (Real.log n + Real.log (1 / ε)) := by
    rw [div_le_iff₀ hρ]
    have := mul_le_mul_of_nonneg_left h5 hX
    linarith only [this]
  have hdiv0 : 0 ≤ (Real.log n + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := div_nonneg hX hρ.le
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (Real.log n + Real.log (1 / ε)) /
    Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 30 by linarith only [hdiv0])
  refine ⟨⌈(Real.log n + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 30⌉₊,
    relativeDesignBrickwork1D n q s _ ε hq (by omega) hε (by linarith only [hε2]) (Nat.le_ceil _), fun T hD => ?_⟩
  have h := (RelativeOrder.relBrickworkOrderLower n q k s T ε hq (by omega) hkn hD).2.2 hn hk hε hε2
  have e : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
    rw [← Real.log_mul hn0.ne' (one_div_pos.2 hε).ne', mul_one_div]
  rw [e] at h
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith only [h, hceil, hdiv, hT0, hk0, hX]

/-- **Brickwork in `D` dimensions**: `2 D` consecutive layers connect all sites. -/
theorem relGridBrickworkLinear : RelGridBrickworkLinear := by
  intro q D k L s M ε σ S hq hD hk hL hε hε1 hσ hS hs
  have h := GridDBrick.hasWindows_brickwork hσ hS
  rw [Nat.mul_div_cancel_left s (by omega : 0 < 2 * D)] at h
  have h1 : HasWindows S s IsWindow :=
    StrongKDesign.hasWindows_mono h fun _ hB => GridD.isWindow_of_gridD (by omega) hB
  exact relKDesignLinear q k (L ^ D) M s S ε hq hk (GridD.two_le_pow hD hL) hε hε1 h1 hs

/-! ## Random edges, weak designs -/

/-- `log(1/ε) ≤ log(1/(ε/2))`. -/
private theorem log_one_div_le_half {ε : ℝ} (hε : 0 < ε) : Real.log (1 / ε) ≤ Real.log (1 / (ε / 2)) :=
  Real.log_le_log (one_div_pos.2 hε)
    (one_div_le_one_div_of_le (by linarith only [hε]) (by linarith only [hε]))

/-- **Random edges of a connected graph: from order `2` to order `k`.** -/
theorem relRandomEdgeMatchedSum : RelRandomEdgeMatchedSum := by
  intro q k n c T₂ T G _ ε hq hk hn hε hε2 hconn hc h₂ hT
  have hn2 : 2 ≤ n := by omega
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn2 hconn
  have hc1 := (cut_facts hn2 hconn hc).1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hr0 : 0 ≤ (reE G : ℝ) / c := (div_pos hE0 hc0).le
  have hQ : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hL : 0 ≤ Real.log (2 * (k : ℝ)) := (log_two_mul_pos hk).le
  have hX : 0 ≤ ((k : ℝ) + Real.log n) * Real.log (2 * k) :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg n)) hL
  obtain ⟨A, hA, hA', hcard⟩ := hc.2
  have hcut : cutW (reW G) A = (c : ℝ) / (reE G : ℝ) := by
    rw [RelativeOrder.cutW_reW, show cutEdges G A = c from hcard]
  -- the term `log (1/ε)` is paid for by the `2`-design
  have h1 := log_le_of_isWeakDesign hq hn (reW_nonneg G) (sum_reW (reE_pos hn2 hconn))
    (by linarith only [hε2] : ε / 2 ≤ 1 / 4) h₂.isWeakDesign hA hA'
  rw [hcut] at h1
  have h2 : (reE G : ℝ) / c * Real.log (1 / ε) ≤ 4 * T₂ := by
    calc (reE G : ℝ) / c * Real.log (1 / ε)
        ≤ (reE G : ℝ) / c * (4 * T₂ * ((c : ℝ) / (reE G : ℝ))) :=
          mul_le_mul_of_nonneg_left ((log_one_div_le_half hε).trans h1) hr0
      _ = 4 * T₂ * ((c : ℝ) * (c : ℝ)⁻¹) * ((reE G : ℝ) * (reE G : ℝ)⁻¹) := by ring
      _ = 4 * T₂ := by rw [mul_inv_cancel₀ hc0.ne', mul_inv_cancel₀ hE0.ne', mul_one, mul_one]
  have h3 : relCount k n ε ≤ (k + Real.log n) * Real.log (2 * k) + Real.log (1 / ε) := by
    have h4 : (k : ℝ) * min (Real.log (2 * k)) n ≤ k * Real.log (2 * k) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg k)
    unfold relCount
    linarith only [h4]
  refine relRandomEdge q k n (reW G) ((c : ℝ) / reE G) T ε hq hk hn2 hε (by linarith only [hε2]) (div_pos hc0 hE0)
    (isCutBoundE_reW hn2 hconn hc.1) (le_trans ?_ hT)
  rw [div_div_eq_mul_div, mul_div_assoc]
  generalize (reE G : ℝ) / c = r at hr0 h2 ⊢
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 6) hQ) hr0)
  have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 6) hQ)
  have h7 := mul_nonneg hQ (mul_nonneg hr0 hX)
  linarith only [h5, h6, h7]

/-! ## Random edges of a path -/

section Path

variable {n : ℕ} [DecidableRel (SimpleGraph.pathGraph n).Adj]

omit [DecidableRel (SimpleGraph.pathGraph n).Adj] in
private theorem connected_pathGraph (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.pathGraph_connected m

/-- The path on `n` sites has `n - 1` edges. -/
theorem reE_pathGraph (hn : 1 ≤ n) : (reE (SimpleGraph.pathGraph n) : ℝ) = (n : ℝ) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have he : (SimpleGraph.pathGraph (m + 1)).edgeFinset =
      Finset.univ.image fun i : Fin m => s(i.castSucc, i.succ) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj, Finset.mem_image]
      constructor
      · rintro (hab | hab)
        · refine ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
          exact Sym2.eq_iff.2 (Or.inl ⟨Fin.ext rfl, Fin.ext hab⟩)
        · refine ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
          exact Sym2.eq_iff.2 (Or.inr ⟨Fin.ext rfl, Fin.ext hab⟩)
      · rintro ⟨i, -, hi⟩
        rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
  have hinj : Function.Injective fun i : Fin m => s(i.castSucc, i.succ) := by
    intro i j hij
    rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective _ h1
    · have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
      omega
  rw [reE_eq_card_edgeFinset, he, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

omit [DecidableRel (SimpleGraph.pathGraph n).Adj] in
private theorem mem_relFirstSites {m : ℕ} {j : Fin n} : j ∈ RelativeOrder.firstSites n m ↔ j.1 < m := by
  simp [RelativeOrder.firstSites]

/-- At most one edge of the path joins the first `m` sites to the others. -/
theorem cutEdges_pathGraph_le_one (m : ℕ) : cutEdges (SimpleGraph.pathGraph n) (RelativeOrder.firstSites n m) ≤ 1 := by
  unfold cutEdges
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  have ha1 := (Finset.mem_filter.1 ha).1
  have hb1 := (Finset.mem_filter.1 hb).1
  have ha2 : (SimpleGraph.pathGraph n).Adj a.1 a.2 := (Finset.mem_filter.1 ha).2
  have hb2 : (SimpleGraph.pathGraph n).Adj b.1 b.2 := (Finset.mem_filter.1 hb).2
  rw [Finset.mem_product, Finset.mem_compl, mem_relFirstSites, mem_relFirstSites] at ha1 hb1
  rw [SimpleGraph.pathGraph_adj] at ha2 hb2
  obtain ⟨ha3, ha4⟩ := ha1
  obtain ⟨hb3, hb4⟩ := hb1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · omega
  · omega

end Path

/-- For `k⁸ ≤ qⁿ` the two halves of `n ≥ 3` sites have at least `log(2k) / (1 + log q)` sites. -/
private theorem log_div_le_cutCap_half {n q k : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ^ 8 ≤ q ^ n) :
    Real.log (2 * k) / (1 + Real.log q) ≤ cutCap k (RelativeOrder.firstSites n (n / 2)) := by
  have hQ : 1 / 2 ≤ Real.log (q : ℝ) := half_le_log_q hq
  have hQ1 : 0 < 1 + Real.log (q : ℝ) := by linarith only [hQ]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith only [hk']
  have hL : 0 ≤ Real.log (2 * (k : ℝ)) := (log_two_mul_pos (by omega : 1 ≤ k)).le
  have hcard : (RelativeOrder.firstSites n (n / 2)).card = n / 2 := RelativeOrder.card_firstSites (Nat.div_le_self n 2)
  have hcompl : (RelativeOrder.firstSites n (n / 2))ᶜ.card = n - n / 2 := by rw [Finset.card_compl, Fintype.card_fin, hcard]
  -- `log(2k) ≤ n log(q) / 4`
  have h1 : 8 * Real.log (k : ℝ) ≤ n * Real.log q := by
    have h2 : (k : ℝ) ^ 8 ≤ (q : ℝ) ^ n := by exact_mod_cast hkn
    have h3 := Real.log_le_log (pow_pos hk0 8) h2
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h3
  have h2 : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log k := Real.log_mul two_ne_zero hk0.ne'
  have h3 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log two_pos hk'
  have hm : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
  have hm0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hm (by linarith only [hQ] : 0 ≤ Real.log (q : ℝ))
  have h5 : 0 ≤ ((n / 2 : ℕ) : ℝ) * Real.log q := mul_nonneg hm0 (by linarith only [hQ])
  have hhalf : Real.log (2 * (k : ℝ)) / (1 + Real.log q) ≤ ((n / 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hQ1]
    linarith only [h1, h2, h3, h4, h5, hm0]
  unfold cutCap
  rw [hcard, hcompl]
  refine le_min (le_min hhalf (hhalf.trans ?_)) (div_le_self hL (by linarith only [hQ]))
  exact Nat.cast_le.2 (by omega : n / 2 ≤ n - n / 2)

/-- One edge in `n - 1` joins the two halves of the path. -/
private theorem cutW_pathGraph_le {n : ℕ} [DecidableRel (SimpleGraph.pathGraph n).Adj] (hn : 3 ≤ n) :
    cutW (reW (SimpleGraph.pathGraph n)) (RelativeOrder.firstSites n (n / 2)) ≤ 1 / ((n : ℝ) - 1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [RelativeOrder.cutW_reW, reE_pathGraph (n := n) (by omega)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast cutEdges_pathGraph_le_one (n := n) (n / 2))
    (by linarith only [hn'])

/-- **Random edges of a path: growth with `n` and `1/ε`**, from the number of gates between the two halves. -/
private theorem relPath_log_le {n q k T : ℕ} [DecidableRel (SimpleGraph.pathGraph n).Adj] {ε : ℝ} (hq : 2 ≤ q)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hD : IsRelativeDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε) :
    n * Real.log (1 / (ε / 2)) ≤ 6 * T := by
  have hconn := connected_pathGraph (n := n) (by omega)
  have hE := reE_pos (by omega) hconn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hcard : (RelativeOrder.firstSites n (n / 2)).card = n / 2 := RelativeOrder.card_firstSites (Nat.div_le_self n 2)
  have hcut := cutW_pathGraph_le hn
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (n : ℝ) - 1 := ⟨_, rfl⟩
  rw [← he] at hcut
  have he0 : 0 < e := by linarith only [he, hn']
  have hweak : IsWeakDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) 2 (ε / 2) :=
    ApproxDesign.IsWeakDesign.of_le hk hD.isWeakDesign
  have hne : (RelativeOrder.firstSites n (n / 2)).Nonempty := Finset.card_pos.1 (by rw [hcard]; omega)
  have hne' : RelativeOrder.firstSites n (n / 2) ≠ Finset.univ := fun h => by
    have h3 := congrArg Finset.card h
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h3
    omega
  have h2 := log_le_of_isWeakDesign hq hn (reW_nonneg (SimpleGraph.pathGraph n)) (sum_reW hE)
    (by linarith only [hε2] : ε / 2 ≤ 1 / 4) hweak hne hne'
  have h3 := mul_le_mul_of_nonneg_left hcut (by linarith only [hT0] : (0 : ℝ) ≤ 4 * T)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) he0.le
  have e1 : e * (4 * T * (1 / e)) = 4 * T := by
    rw [show e * (4 * (T : ℝ) * (1 / e)) = 4 * T * (e * e⁻¹) by ring, mul_inv_cancel₀ he0.ne', mul_one]
  rw [e1] at h4
  have hl : 0 ≤ Real.log (1 / (ε / 2)) :=
    Real.log_nonneg ((one_le_div (by linarith only [hε])).2 (by linarith only [hε2]))
  have h5 := mul_le_mul_of_nonneg_right (by linarith only [he, hn'] : (n : ℝ) ≤ 3 / 2 * e) hl
  linarith only [h4, h5]

/-- **Random edges of a path: the lower bound for `2 ≤ k < 2^12`.** For these `k` the term `k log (2k)` is bounded, and the
number of gates is at least `n / 6`. -/
private theorem relPathLower_small {n q k T : ℕ} [DecidableRel (SimpleGraph.pathGraph n).Adj] {ε : ℝ} (hq : 2 ≤ q)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hk4 : k < 2 ^ 12) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hD : IsRelativeDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε) :
    n * (k * Real.log (2 * k) + Real.log (1 / ε)) / (3 * 10 ^ 5 * (1 + Real.log q)) ≤ T := by
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hQ : 1 / 2 ≤ Real.log (q : ℝ) := half_le_log_q hq
  have hQT : 0 ≤ Real.log (q : ℝ) * T := mul_nonneg (by linarith only [hQ]) hT0
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk4' : (k : ℝ) ≤ 4096 := by exact_mod_cast (by omega : k ≤ 4096)
  have hL0 : 0 ≤ Real.log (2 * (k : ℝ)) := (log_two_mul_pos (by omega : 1 ≤ k)).le
  have hL : Real.log (2 * (k : ℝ)) ≤ 10 := by
    have h := Real.log_le_log (by linarith only [hk'] : (0 : ℝ) < 2 * k) (by linarith only [hk4'] : 2 * (k : ℝ) ≤ 2 ^ 13)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_lt_d9]
  have hl1 : 1 ≤ Real.log (1 / (ε / 2)) := by
    have h : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (1 / (ε / 2)) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ (by linarith only [hε])]
      linarith only [hε2]
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  have h1 := relPath_log_le hq hn hk hε hε2 hD
  have h2 := mul_le_mul_of_nonneg_left (log_one_div_le_half hε) hn0
  have h3 := mul_le_mul_of_nonneg_left hl1 hn0
  have h4 : (k : ℝ) * Real.log (2 * k) ≤ 4096 * 10 := mul_le_mul hk4' hL hL0 (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left h4 hn0
  rw [div_le_iff₀ (by linarith only [hQ])]
  linarith only [h1, h2, h3, h5, hQT, hT0]

/-- **Random edges of a path: the lower bound for `k ≥ 2^12`.** -/
private theorem relPathLower_aux {n q k T : ℕ} [DecidableRel (SimpleGraph.pathGraph n).Adj] {ε : ℝ} (hq : 2 ≤ q) (hn : 3 ≤ n)
    (hk : 2 ^ 12 ≤ k) (hkn : k ^ 8 ≤ q ^ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hD : IsRelativeDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε) :
    n * (k * Real.log (2 * k) + Real.log (1 / ε)) / (1920 * (1 + Real.log q)) ≤ T := by
  have hconn := connected_pathGraph (n := n) (by omega)
  have hE := reE_pos (by omega) hconn
  have hw0 := reW_nonneg (SimpleGraph.pathGraph n)
  have hw1 := sum_reW hE
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hQ : 1 / 2 ≤ Real.log (q : ℝ) := half_le_log_q hq
  have hQ1 : 0 < 1 + Real.log (q : ℝ) := by linarith only [hQ]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hL := log_two_mul_pos (by omega : 1 ≤ k)
  have hkL : 0 ≤ (k : ℝ) * Real.log (2 * k) := mul_nonneg (Nat.cast_nonneg k) hL.le
  have hcard : (RelativeOrder.firstSites n (n / 2)).card = n / 2 := RelativeOrder.card_firstSites (Nat.div_le_self n 2)
  have hcompl : (RelativeOrder.firstSites n (n / 2))ᶜ.card = n - n / 2 := by rw [Finset.card_compl, Fintype.card_fin, hcard]
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (n : ℝ) - 1 := ⟨_, rfl⟩
  have he2 : 2 ≤ e := by linarith only [he, hn']
  have he0 : 0 < e := by linarith only [he2]
  -- one edge in `n - 1` joins the two halves
  have hcut : cutW (reW (SimpleGraph.pathGraph n)) (RelativeOrder.firstSites n (n / 2)) ≤ 1 / e := by
    rw [he]
    exact cutW_pathGraph_le hn
  have hcut3 : cutW (reW (SimpleGraph.pathGraph n)) (RelativeOrder.firstSites n (n / 2)) ≤ 2 / 3 := by
    have h := one_div_le_one_div_of_le two_pos he2
    linarith only [h, hcut]
  have hU := ((isRelativeDesign_randomEdgeLaw_iff (by omega) hw0 hw1 T k ε).1 hD k le_rfl).2
  have hkn2 : k ^ 2 ≤ q ^ n := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hkn
  have h0 := RelativeOrder.mul_cutCap_le_of_card_le hq hk hkn2 hw0 hw1 hcut3 (by linarith only [hε1] : 1 + ε ≤ 2) hU
    (by rw [hcard, hcompl]; omega)
  -- the term that grows with `k`
  have hcancel : e * e⁻¹ = 1 := mul_inv_cancel₀ he0.ne'
  have h1 : 1 / 640 * (k * (Real.log (2 * k) / (1 + Real.log q))) ≤ 1 / e * T := by
    have h2 := mul_le_mul_of_nonneg_left (log_div_le_cutCap_half hq hn (by omega : 2 ≤ k) hkn)
      (Nat.cast_nonneg (α := ℝ) k)
    have h3 := mul_le_mul_of_nonneg_right hcut hT0
    have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 640)
    exact h4.trans (h0.trans h3)
  have hkey1 : (n : ℝ) * (k * Real.log (2 * k)) ≤ 960 * ((1 + Real.log q) * T) := by
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 640) hQ1.le) he0.le)
    have e1 : 640 * (1 + Real.log q) * e * (1 / 640 * (k * (Real.log (2 * k) / (1 + Real.log q)))) =
        k * Real.log (2 * k) * e := by
      rw [show 640 * (1 + Real.log q) * e * (1 / 640 * (k * (Real.log (2 * k) / (1 + Real.log q)))) =
        k * e * ((1 + Real.log q) * (Real.log (2 * k) / (1 + Real.log q))) by ring, mul_div_cancel₀ _ hQ1.ne']
      ring
    have e2 : 640 * (1 + Real.log q) * e * (1 / e * T) = 640 * ((1 + Real.log q) * T) := by
      rw [show 640 * (1 + Real.log q) * e * (1 / e * T) = 640 * ((1 + Real.log q) * T) * (e * e⁻¹) by ring, hcancel,
        mul_one]
    rw [e1, e2] at h2
    have h3 := mul_le_mul_of_nonneg_right (by linarith only [he, hn'] : (n : ℝ) ≤ 3 / 2 * e) hkL
    linarith only [h2, h3]
  -- the term that grows with `1/ε`
  have hkey2 : (n : ℝ) * Real.log (1 / ε) ≤ 960 * ((1 + Real.log q) * T) := by
    rcases le_or_gt ε (1 / 2) with hε2 | hε2
    · have h2 := relPath_log_le hq hn (by omega) hε hε2 hD
      have h3 := mul_le_mul_of_nonneg_left (log_one_div_le_half hε) (Nat.cast_nonneg (α := ℝ) n)
      have h6 : 0 ≤ Real.log (q : ℝ) * T := mul_nonneg (by linarith only [hQ]) hT0
      linarith only [h2, h3, h6, hT0]
    · have h2 : Real.log (1 / ε) ≤ Real.log 2 := by
        refine Real.log_le_log (one_div_pos.2 hε) ?_
        rw [div_le_iff₀ hε]
        linarith only [hε2]
      have h3 : Real.log (2 * (k : ℝ)) ≤ k * Real.log (2 * k) := le_mul_of_one_le_left hL.le hk1
      have h4 := (h2.trans (log_two_le_log_two_mul (by omega : 1 ≤ k))).trans h3
      exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans hkey1
  rw [div_le_iff₀ (by linarith only [hQ1])]
  linarith only [hkey1, hkey2]

/-- **Random edges of a path: the exact order.** -/
theorem relPathRandomEdgeOrder : RelPathRandomEdgeOrder := by
  intro n q k _ ε hq hn hnk hε hε1
  refine ⟨fun T hT => ?_, fun hk hkn hε2 T hD => ?_, fun hk hkn T hD => relPathLower_aux hq hn hk hkn hε hε1 hD⟩
  swap
  · rcases lt_or_ge k (2 ^ 12) with hk4 | hk4
    · exact relPathLower_small hq hn hk hk4 hε hε2 hD
    · have hQ : 1 / 2 ≤ Real.log (q : ℝ) := half_le_log_q hq
      have hL := (log_two_mul_pos (by omega : 1 ≤ k)).le
      have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
      have hX : 0 ≤ (n : ℝ) * (k * Real.log (2 * k) + Real.log (1 / ε)) :=
        mul_nonneg (Nat.cast_nonneg n) (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hL) hl)
      exact (div_le_div_of_nonneg_left hX (by linarith only [hQ]) (by linarith only [hQ])).trans
        (relPathLower_aux hq hn hk4 hkn hε hε1 hD)
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 1 ≤ k := by
    have h1 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hn'])
    have h2 : (0 : ℝ) < k := h1.trans_le hnk
    have h3 : 0 < k := Nat.cast_pos.1 h2
    exact h3
  have hconn := connected_pathGraph (n := n) (by omega)
  have hE0 : (0 : ℝ) < reE (SimpleGraph.pathGraph n) := by exact_mod_cast reE_pos hn2 hconn
  have hcutb := isCutBoundE_reW hn2 hconn (SimpleGraph.isEdgeConnected_one.2 hconn.preconnected)
  rw [Nat.cast_one] at hcutb
  have hQ : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hL := (log_two_mul_pos hk).le
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hkL : 0 ≤ (k : ℝ) * Real.log (2 * k) := mul_nonneg (Nat.cast_nonneg k) hL
  refine relRandomEdge q k n _ (1 / (reE (SimpleGraph.pathGraph n) : ℝ)) T ε hq hk hn2 hε hε1 (one_div_pos.2 hE0) hcutb
    (le_trans ?_ hT)
  rw [div_div_eq_mul_div, div_one, reE_pathGraph (n := n) (by omega)]
  have h1 : relCount k n ε ≤ 2 * (k * Real.log (2 * k) + Real.log (1 / ε)) := by
    have h2 : (k : ℝ) * min (Real.log (2 * k)) n ≤ k * Real.log (2 * k) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg k)
    have h3 := mul_le_mul_of_nonneg_left hnk hL
    unfold relCount
    linarith only [h2, h3, hl]
  have hC : 0 ≤ 2 * 10 ^ 6 * Real.log (q : ℝ) := mul_nonneg (by norm_num) hQ
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC (by linarith only [hn'] : 0 ≤ (n : ℝ) - 1))
  have h3 := mul_nonneg hC (add_nonneg hkL hl)
  linarith only [h2, h3]

/-! ## Strong relative error -/

/-- `relCount k n 1 ≤ 2 n k`. -/
theorem relCount_one_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : relCount k n 1 ≤ 2 * (n * k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (k : ℝ) * min (Real.log (2 * k)) n ≤ k * n :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k)
  have h2 : Real.log (n : ℝ) ≤ n := by linarith only [Real.log_le_sub_one_of_pos hn0]
  have h3 : Real.log (2 * (k : ℝ)) * Real.log n ≤ k * n :=
    mul_le_mul (log_two_mul_le_natCast hk) h2 (Real.log_natCast_nonneg n) (Nat.cast_nonneg k)
  rw [relCount_one]
  linarith only [h1, h3]

/-- The arithmetic of `strongRelRandomEdgeFactor`: `r = E/c`, `Q = log q`, `l = log (1/ε)`. -/
private theorem factor_arith {r n Q l C R T₂ T k : ℝ} (hr : 1 ≤ r) (hn : 3 ≤ n) (hQ : 1 / 2 ≤ Q) (hl : 0 ≤ l)
    (hC : C ≤ 10) (hR : R ≤ 2 * (n * 2)) (hT₂ : T₂ ≤ r * (C * (n * 2 * Q + l) + 3 * 10 ^ 6 * Q * R) + 1) (hk : 0 ≤ k)
    (hT : 0 ≤ T) (hlow : Q / 54 * r * (n * k) ≤ T) : k * T₂ ≤ 10 ^ 9 * (1 + l / n) * T := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hn0 : 0 < n := by linarith only [hn]
  have s1 : 1 ≤ n * Q := by
    have h := mul_le_mul hn hQ (by norm_num) hn0.le
    linarith only [h]
  have s2 : n * Q ≤ r * (n * Q) := le_mul_of_one_le_left (by linarith only [s1]) hr
  have s3 : C * (n * 2 * Q + l) ≤ 10 * (n * 2 * Q + l) := mul_le_mul_of_nonneg_right hC (by linarith only [s1, hl])
  have s4 : 3 * 10 ^ 6 * Q * R ≤ 3 * 10 ^ 6 * Q * (2 * (n * 2)) :=
    mul_le_mul_of_nonneg_left hR (by linarith only [hQ])
  have s5 := mul_le_mul_of_nonneg_left (add_le_add s3 s4) hr0
  have s6 := mul_le_mul_of_nonneg_left hQ (mul_nonneg hr0 hl)
  have s7 : T₂ ≤ 12000022 * (r * (n * Q)) + 20 * (r * Q * l) := by linarith only [hT₂, s1, s2, s5, s6]
  have s8 := mul_le_mul_of_nonneg_left s7 hk
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = l / n := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg hl hn0.le
  have e : l = n * x := by rw [hx, mul_div_cancel₀ _ hn0.ne']
  have s9 : k * (20 * (r * Q * l)) = 20 * (r * Q * (n * k) * x) := by
    rw [e]
    ring
  have s10 : r * Q * (n * k) ≤ 54 * T := by linarith only [hlow]
  have s11 := mul_le_mul_of_nonneg_right s10 hx0
  have s12 : 0 ≤ T * x := mul_nonneg hT hx0
  rw [← hx]
  linarith only [s8, s9, s10, s11, s12, hT]

/-- **Random edges, strong relative error: the factor `k` is necessary.** -/
theorem strongRelRandomEdgeFactor : StrongRelRandomEdgeFactor := by
  intro q n c G _ ε hq hn hconn hc hε hε1
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 1 / 2 ≤ Real.log (q : ℝ) := half_le_log_q hq
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hc1 := (cut_facts hn2 hconn hc).1
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn2 hconn
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hr1 : 1 ≤ (reE G : ℝ) / c := by
    have h := IsCutBoundE.le_one hn2 (isCutBoundE_reW hn2 hconn hc.1)
    rw [div_le_one hE0] at h
    exact (one_le_div hc0).2 h
  have hC0 : 0 ≤ 2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 2 := by positivity
  have hC : 2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 2 ≤ 10 := by
    rw [div_le_iff₀ (pow_pos (by linarith only [hq']) 2)]
    have h := mul_nonneg (by linarith only [hq'] : 0 ≤ 2 * (q : ℝ) - 1) (by linarith only [hq'] : 0 ≤ (q : ℝ) - 2)
    linarith only [h]
  have hR : relCount 2 n 1 ≤ 2 * ((n : ℝ) * 2) := by
    have h := relCount_one_le (k := 2) (n := n) one_le_two (by omega)
    rwa [Nat.cast_ofNat] at h
  have hR0 : 0 ≤ 3 * 10 ^ 6 * Real.log (q : ℝ) * relCount 2 n 1 := by
    have h := one_le_log_mul_relCount hq (k := 2) (n := n) one_le_two (by omega)
    linarith only [h]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (reE G : ℝ) / c * (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 2 *
      (n * 2 * Real.log q + Real.log (1 / ε)) + 3 * 10 ^ 6 * Real.log q * relCount 2 n 1) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    refine mul_nonneg (by linarith only [hr1]) (add_nonneg (mul_nonneg hC0 (add_nonneg ?_ hl)) hR0)
    exact mul_nonneg (by linarith only [hn']) (by linarith only [hQ])
  have hceil := (Nat.ceil_lt_add_one ha0).le
  have hle := Nat.le_ceil a
  generalize ⌈a⌉₊ = T₂ at hceil hle
  rw [ha] at hceil hle
  refine ⟨T₂, strongRelRandomEdgeGraph q 2 n c T₂ G ε hq one_le_two hn2 hc1 hconn hc.1 hε hε1 ?_,
    fun k T hk hkn hD => ?_⟩
  · rw [Nat.cast_ofNat]
    exact hle
  · have hlow := (strongRelMinCutOrder n q k T c G ε hq hn2 hconn hc hD).2 hn hk hkn hε1
    exact factor_arith hr1 hn' hQ hl hC hR hceil (Nat.cast_nonneg k) (Nat.cast_nonneg T) hlow

/-! ## Every fixed circuit, strong additive error -/

section Additive

variable {n q k : ℕ}

/-- The count of blocks in `StrongRelKDesign` is at most `10⁷ log(q) (n k + l)`, where `l = log (1/ε)`. -/
private theorem strongRelCount_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    2 * (n * k * Real.log q + l) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) +
      3 * 10 ^ 6 * Real.log q * relCount k n 1 ≤ 10 ^ 7 * Real.log q * (n * k + l) := by
  have hρ := brickRate_pos hq
  have h5 := one_le_five_mul_brickRate hq
  unfold brickRate at hρ h5
  have hQ : 1 / 2 ≤ Real.log (q : ℝ) := half_le_log_q hq
  have hnk : (0 : ℝ) ≤ n * k := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k)
  have hnkQ : (0 : ℝ) ≤ n * k * Real.log q := mul_nonneg hnk (by linarith only [hQ])
  have h1 : 2 * (n * k * Real.log q + l) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤
      10 * (n * k * Real.log q + l) := by
    rw [div_le_iff₀ hρ]
    have := mul_le_mul_of_nonneg_left h5 (by linarith only [hnkQ, hl] : 0 ≤ 2 * (n * k * Real.log q + l))
    linarith only [this]
  have h2 := mul_le_mul_of_nonneg_left (relCount_one_le hk hn)
    (by linarith only [hQ] : 0 ≤ 3 * 10 ^ 6 * Real.log (q : ℝ))
  have h3 := mul_le_mul_of_nonneg_right hQ hl
  linarith only [h1, h2, h3, hnkQ, hl]

/-- **Every fixed circuit is a strong `k`-design with additive error after order `n k` blocks.** -/
theorem strongAddKDesign : StrongAddKDesign := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have h := (strongRelKDesign q k n L K S ε hq hk hn hε hε1 hS
    ((strongRelCount_le hq hk (by omega) hl).trans hK)).isStrongDesign
  exact h.mono (by linarith only [hε])

/-- A gate list with a window on `n ≥ 2` sites is not empty. -/
private theorem ne_nil_of_hasWindowsL (hn : 2 ≤ n) {l : List (Edge n)} {a : ℕ} (ha : 1 ≤ a)
    (h : HasWindowsL l a IsWindow) : l ≠ [] := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨x, B, y, hB, -, rfl⟩ := hasWindowsL_succ.1 h
  intro h0
  exact ne_nil_of_isWindow hn hB (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h0).2).1

/-- Two fixed schedules in a row are the fixed schedule of the joined list. -/
private theorem scheduleLaw_append_fixed (l₁ l₂ : List (Edge n)) :
    scheduleLaw q ((RandomSchedule.fixed l₁).append (RandomSchedule.fixed l₂)) = circuitLaw q (l₁ ++ l₂).get := by
  rw [← ApproxDesign.scheduleLaw_fixed_list (l₁ ++ l₂)]
  refine scheduleLaw_congr fun f => ?_
  simp only [RandomSchedule.mean_append, RandomSchedule.mean_fixed]

/-- `log (1/η²) ≤ 10 k + 2 log (1/ε)` for `η = ε / (2 d)`, `d = 2k + 1`. -/
private theorem log_one_div_sq_le (hk : 1 ≤ k) {ε d : ℝ} (hε : 0 < ε) (hd : d = 2 * k + 1) :
    Real.log (1 / (ε / (2 * d)) ^ 2) ≤ 10 * k + 2 * Real.log (1 / ε) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd0 : 0 < 2 * d := by linarith only [hd, hk']
  have e1 : 1 / (ε / (2 * d)) ^ 2 = (2 * d * (1 / ε)) ^ 2 := by
    rw [one_div, ← inv_pow, inv_div, div_eq_mul_inv, one_div]
  have h1 := Real.log_le_sub_one_of_pos hd0
  rw [e1, Real.log_pow, Nat.cast_ofNat, Real.log_mul hd0.ne' (one_div_pos.2 hε).ne']
  linarith only [h1, hd, hk']

/-- **Every fixed circuit is a coherent `k`-design after order `n k` blocks**: each half of the circuit is a strong
design with error `ε²/(8 (2k + 1)²)`. -/
theorem coherentKDesign : CoherentKDesign := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : 1 / 2 ≤ Real.log (q : ℝ) := half_le_log_q hq
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * k + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith only [hd, hk']
  have hlog := log_one_div_sq_le hk hε hd
  have hη : 0 < ε / (2 * d) := div_pos hε (by linarith only [hd0])
  have hη1 : ε / (2 * d) ≤ 1 := by
    rw [div_le_one (by linarith only [hd0])]
    linarith only [hd, hk', hε1]
  have herr : d * (ε / (2 * d) + ε / (2 * d)) = ε := by
    rw [show d * (ε / (2 * d) + ε / (2 * d)) = ε * (d * d⁻¹) by ring, mul_inv_cancel₀ hd0.ne', mul_one]
  generalize ε / (2 * d) = η at hlog hη hη1 herr
  have hδ0 : 0 < η ^ 2 := pow_pos hη 2
  have hδ1 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
  have hlδ : 0 ≤ Real.log (1 / η ^ 2) := Real.log_nonneg ((one_le_div hδ0).2 hδ1)
  -- the number of blocks in each half
  have hnk : 2 * (k : ℝ) ≤ n * k := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg k)
  have hY : 2 ≤ (n : ℝ) * k + Real.log (1 / ε) := by linarith only [hnk, hk', hl]
  have hcount : 10 ^ 7 * Real.log q * (n * k + Real.log (1 / η ^ 2)) ≤
      6 * 10 ^ 7 * (Real.log q * (n * k + Real.log (1 / ε))) := by
    have h1 : (n : ℝ) * k + Real.log (1 / η ^ 2) ≤ 6 * (n * k + Real.log (1 / ε)) := by
      linarith only [hlog, hnk, hl]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hQ] : 0 ≤ 10 ^ 7 * Real.log (q : ℝ))
    linarith only [h2]
  have hQY : 1 ≤ Real.log q * (n * k + Real.log (1 / ε)) := by
    have h := mul_le_mul hQ hY (by norm_num) (by linarith only [hQ])
    linarith only [h]
  have hhalf : ∀ a : ℕ, K ≤ 2 * a + 1 → 10 ^ 7 * Real.log q * (n * k + Real.log (1 / η ^ 2)) ≤ a := by
    intro a ha
    have h1 : (K : ℝ) ≤ 2 * a + 1 := by exact_mod_cast ha
    linarith only [h1, hK, hcount, hQY]
  have hdesign : ∀ (l : List (Edge n)) (a : ℕ), HasWindowsL l a IsWindow → K ≤ 2 * a + 1 →
      IsStrongDesign (scheduleLaw q (RandomSchedule.fixed l)) k (η ^ 2 / 2) := by
    intro l a hw ha
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact (strongRelKDesign q k n _ a l.get (η ^ 2) hq hk hn hδ0 hδ1 ((hasWindows_get_iff _ _ _).2 hw)
      ((strongRelCount_le hq hk (by omega) hlδ).trans (hhalf a ha))).isStrongDesign
  have hK3 : 3 ≤ K := by
    have h1 : (3 : ℝ) ≤ K := by linarith only [hK, hQY]
    exact_mod_cast h1
  obtain ⟨a, b, hab, ha, hb, ha1⟩ : ∃ a b : ℕ, K = a + b ∧ K ≤ 2 * a + 1 ∧ K ≤ 2 * b + 1 ∧ 1 ≤ a :=
    ⟨K / 2, K - K / 2, by omega, by omega, by omega, by omega⟩
  have hSL : HasWindowsL (List.ofFn S) (a + b) IsWindow := by
    rw [← hab]
    exact (hasWindows_iff _ _ _).1 hS
  obtain ⟨l₁, l₂, hl₁₂, h₁, h₂⟩ := hasWindowsL_split a b _ hSL
  have hc := ApproxDesign.isCoherentDesign_append (RandomSchedule.fixed l₁) (RandomSchedule.fixed l₂)
    (fun _ _ => ne_nil_of_hasWindowsL hn ha1 h₁) (hdesign l₁ a h₁ ha) (hdesign l₂ b h₂ hb)
  have hs : √(2 * (η ^ 2 / 2)) = η := by
    rw [show 2 * (η ^ 2 / 2) = η ^ 2 by ring]
    exact Real.sqrt_sq hη.le
  rw [scheduleLaw_append_fixed, ← hl₁₂, ApproxDesign.circuitLaw_get_ofFn, hs, ← hd, herr] at hc
  exact hc

end Additive

end StrongKDesign

end
