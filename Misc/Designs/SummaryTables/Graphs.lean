import Designs.Graphs.GraphPacking
import Designs.Graphs.GridDBrick
import Designs.Graphs.TiledSweeps
import Designs.LowerBounds.AdditiveInK.Proof
import Designs.LowerBounds.GateCount.Proof
import Designs.LowerBounds.NestedCuts.Proof
import Designs.Model.LayeredSweepStatement
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Weak.Relative.SecondMoments.Architectures
import Misc.Designs.Architectures.TwoDesign
import Results.Definitions.DesignVariants

/-!
# 2-designs on general graphs, stars, complete graphs, expanders and grids: both bounds

Entries of Table 1 of `docs/27_12_design_summary.tex` as single statements. They follow from the general theorems by
inserting the number of edges, the degree or the expansion of the graph. A sweep is a list of gates with every edge of the
graph exactly once, in any order (`FiresOnce`), and different sweeps may have different orders. `E` is the number of
edges, `Δ` a bound on the degrees, `h` a lower bound on the edge expansion and `λ = log ((q² + 1)/2)`.

## Sweeps

* `GraphSweepsNecessary`: a sweep has `E ≤ Δ n / 2` gates, so every weak `k`-design, `k ≥ 2`, that consists of `R` sweeps has
  `R E ≥ n (log n − 9)/(4 λ)` and `R ≥ (log n − 9)/(2 Δ λ)`.
* `GraphSweepsRelative`: weak relative error, any connected graph: `log (2n/ε) / log ((q+1)²/(4q))` sweeps are enough and
  `(log n − 9)/(2 Δ λ)` are necessary. `StarSweepsRelative` has `(log n − 9)/(4 λ)` for the star, and
  `GridBrickworkRelative` counts the layers of brickwork on the `D`-dimensional grid.
* `ExpansionSweepsStrong`: strong additive error, `50 (Δ/h) log (2n/ε)` sweeps. `CompleteSweepsStrong`: `100 log (2n/ε)`
  sweeps of the complete graph. `ExpanderSweepsStrong`: the first count together with the lower bound.

## Random edges, strong additive error

* `MinCutRandomEdges`: `8 (E/c) n + 18 (E/c) log (2n/ε)` gates if every cut has at least `c` edges. The count
  `34 (E/h) log (2n/ε)` from the expansion is `TwoDesign.expansion_le`
  (`Designs/Strong/Additive/SecondMoments/Architectures.lean`).
* `ExpanderRandomEdges`: `17 (Δ/h) n log (2n/ε)` gates are enough and `n (log n − 9)/(4 λ)` are necessary.
* `BoundedDegreeRandomEdges`: `4 Δ n² + 9 Δ n log (2n/ε)` gates are enough on every connected graph.
* `BroomRandomEdges`, `BoundedDegreeRandomEdgesSharp`: for every `Δ ≥ 2` the order `n²` is necessary on a path with extra
  leaves at one end, whose largest degree is exactly `Δ` (`broomGraph`).
-/

open MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign IsWeakDesign IsRelativeDesign circuitLaw randomEdgeLaw)

/-! ## Statements: sweeps -/

/-- **Sweeps of a graph, lower bound.** Let a circuit of `R` sweeps, each with every edge of `G` exactly once in any order,
be a weak `k`-design, `k ≥ 2`, with additive error `ε ≤ 1/4`. Then `R E ≥ n (log n − 9)/(4 log ((q² + 1)/2))`, where `E` is the
number of edges. If all degrees are at most `Δ`, then `R ≥ (log n − 9)/(2 Δ log ((q² + 1)/2))`. Strong designs, and designs
with relative error `2ε`, are weak designs with additive error `ε`. -/
def GraphSweepsNecessary : Prop :=
  ∀ (n q k R M : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ q → 2 ≤ k → ε ≤ 1 / 4 → Tiled R (FiresOnce G) (List.ofFn S) → IsWeakDesign (circuitLaw q S) k ε →
      (n : ℝ) * (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R * reE G ∧
      ∀ Δ : ℕ, MaxDegLe G Δ → (Real.log n - 9) / (2 * Δ * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R

/-- **Sweeps of a graph, weak relative error.** On every connected graph with degrees at most `Δ`,
`R ≥ log (2n/ε) / log ((q+1)²/(4q))` sweeps form a weak 2-design with relative error `ε`, and every such design with
`ε ≤ 1/2` has `R ≥ (log n − 9)/(2 Δ log ((q² + 1)/2))` sweeps. So order `log n` sweeps are necessary and sufficient at bounded
degree, for example for expanders and for degree bounds above `q²`. -/
def GraphSweepsRelative : Prop :=
  ∀ (n q Δ R M : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → MaxDegLe G Δ → 0 < ε → ε ≤ 1 / 2 → Tiled R (FiresOnce G) (List.ofFn S) →
      (Real.log (2 * n / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ R → IsRelativeDesign (circuitLaw q S) 2 ε) ∧
      (IsRelativeDesign (circuitLaw q S) 2 ε →
        (Real.log n - 9) / (2 * Δ * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R)

/-- **Sweeps of the star, weak relative error.** `R ≥ log (2n/ε) / log ((q+1)²/(4q))` sweeps form a weak 2-design with
relative error `ε`, and every such design with `ε ≤ 1/2` has `R ≥ (log n − 9)/(4 log ((q² + 1)/2))` sweeps. -/
def StarSweepsRelative : Prop :=
  ∀ (n q R M : ℕ) (c : Fin n) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 / 2 → Tiled R (FiresOnce (starGraph c)) (List.ofFn S) →
      (Real.log (2 * n / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ R → IsRelativeDesign (circuitLaw q S) 2 ε) ∧
      (IsRelativeDesign (circuitLaw q S) 2 ε → (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R)

/-- **Brickwork on the `D`-dimensional grid, weak relative error.** The grid has `n = L^D` sites, and one sweep is `2D`
layers. `T ≥ 2D (log (2n/ε) / log ((q+1)²/(4q)) + 1)` layers form a weak 2-design with relative error `ε`, and every such
design with `ε ≤ 1/2` has `T ≥ (log n − 9)/(2 log ((q² + 1)/2))` layers. In sweeps the lower bound is
`(log n − 9)/(4 D log ((q² + 1)/2))`, of the same order in `n` for fixed `D`. -/
def GridBrickworkRelative : Prop :=
  ∀ (L D q T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 / 2 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
      (2 * D * (Real.log (2 * (L : ℝ) ^ D / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) + 1) ≤ T →
        IsRelativeDesign (circuitLaw q S) 2 ε) ∧
      (IsRelativeDesign (circuitLaw q S) 2 ε →
        (Real.log ((L : ℝ) ^ D) - 9) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T)

/-- **Sweeps, strong additive error, count from the expansion.** Let every site have at most `Δ` neighbours and let every
set of at most `n/2` sites `A` have at least `h |A|` edges leaving it. A schedule with `R ≥ 50 (Δ/h) log (2n/ε)` disjoint
windows of consecutive gates, each with every edge of the graph at least once, is a strong 2-design with additive error
`ε`. -/
def ExpansionSweepsStrong : Prop :=
  ∀ (n q Δ R M : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin M → Edge n) (h ε : ℝ),
    2 ≤ q → 2 ≤ n → MaxDegLe G Δ → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 → HasWindows S R (CoversG G) →
      50 * ((Δ : ℝ) / h) * Real.log (2 * n / ε) ≤ R → IsStrongDesign (circuitLaw q S) 2 ε

/-- **Sweeps of the complete graph, strong additive error.** A schedule with `R ≥ 100 log (2n/ε)` disjoint windows of
consecutive gates, each with every pair of sites at least once in any order, is a strong 2-design with additive error
`ε`. -/
def CompleteSweepsStrong : Prop :=
  ∀ (n q R M : ℕ) (S : Fin M → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    HasWindows S R (CoversG (⊤ : SimpleGraph (Fin n))) → 100 * Real.log (2 * n / ε) ≤ R →
      IsStrongDesign (circuitLaw q S) 2 ε

/-- **Sweeps of an expander, strong additive error.** Under the hypotheses of `ExpansionSweepsStrong`,
`R ≥ 50 (Δ/h) log (2n/ε)` sweeps form a strong 2-design with additive error `ε`, and every such design with `ε ≤ 1/4` has
`R ≥ (log n − 9)/(2 Δ log ((q² + 1)/2))` sweeps. For fixed `Δ` and `h` both are of order `log n`. -/
def ExpanderSweepsStrong : Prop :=
  ∀ (n q Δ R M : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin M → Edge n) (h ε : ℝ),
    2 ≤ q → 2 ≤ n → MaxDegLe G Δ → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 / 4 →
    Tiled R (FiresOnce G) (List.ofFn S) →
      (50 * ((Δ : ℝ) / h) * Real.log (2 * n / ε) ≤ R → IsStrongDesign (circuitLaw q S) 2 ε) ∧
      (IsStrongDesign (circuitLaw q S) 2 ε →
        (Real.log n - 9) / (2 * Δ * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R)

/-! ## Statements: random edges -/

/-- **Random edges, strong additive error, count from the smallest cut.** If every cut of the graph has at least `c ≥ 1`
edges, then `8 (E/c) n + 18 (E/c) log (2n/ε)` uniformly random edges form a strong 2-design with additive error `ε`. -/
def MinCutRandomEdges : Prop :=
  ∀ (n q c T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ),
    2 ≤ q → 2 ≤ n → 1 ≤ c → G.IsEdgeConnected c → 0 < ε → ε ≤ 1 →
    8 * ((reE G : ℝ) / c) * n + 18 * ((reE G : ℝ) / c) * Real.log (2 * n / ε) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- **Random edges of an expander, strong additive error.** Let every site have at most `Δ` neighbours and let every set
of at most `n/2` sites `A` have at least `h |A|` edges leaving it. Then `17 (Δ/h) n log (2n/ε)` uniformly random edges form
a strong 2-design with additive error `ε`, and every such design with `ε ≤ 1/4` has at least
`n (log n − 9)/(4 log ((q² + 1)/2))` gates. For fixed `Δ` and `h` both are of order `n log n`. -/
def ExpanderRandomEdges : Prop :=
  ∀ (n q Δ T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h ε : ℝ),
    2 ≤ q → 2 ≤ n → MaxDegLe G Δ → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 / 4 →
      (17 * ((Δ : ℝ) / h) * n * Real.log (2 * n / ε) ≤ T → IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε) ∧
      (IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε →
        (n : ℝ) * (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T)

/-- **Random edges at bounded degree, strong additive error.** On every connected graph with degrees at most `Δ`,
`4 Δ n² + 9 Δ n log (2n/ε)` uniformly random edges form a strong 2-design with additive error `ε`. -/
def BoundedDegreeRandomEdges : Prop :=
  ∀ (n q Δ T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → MaxDegLe G Δ → 0 < ε → ε ≤ 1 →
    4 * (Δ : ℝ) * (n : ℝ) ^ 2 + 9 * (Δ : ℝ) * n * Real.log (2 * n / ε) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- The neighbour of the site `i` on the way to the site `0` in `broomGraph`, for the path `0, 1, …, m`: it is `i − 1` on the
path, and `0` for the other sites. -/
def broomParent (m i : ℕ) : ℕ := if i ≤ m then i - 1 else 0

/-- **A path with extra leaves at one end.** The sites `0, 1, …, n − Δ` form a path, and the other `Δ − 1` sites are joined to
the site `0` only. For `2 ≤ Δ < n` the largest degree is `Δ`, at the site `0`. -/
def broomGraph (n Δ : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i.val = broomParent (n - Δ) j.val

instance broomGraph_decAdj (n Δ : ℕ) : DecidableRel (broomGraph n Δ).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val = broomParent (n - Δ) j.val ∨ j.val = broomParent (n - Δ) i.val)))

/-- **Random edges of a path with extra leaves at one end.** If `T` uniformly random edges of `broomGraph n Δ` form a strong
`k`-design, `k ≥ 2`, with additive error `ε ≤ 1/4`, then `T ≥ (log 2 / 3) (n − 1) (n − Δ)`. -/
def BroomRandomEdges : Prop :=
  ∀ (n q k Δ T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ Δ → Δ < n → ε ≤ 1 / 4 →
    IsStrongDesign (randomEdgeLaw q (reW (broomGraph n Δ)) T) k ε →
      Real.log 2 / 3 * ((n : ℝ) - 1) * ((n : ℝ) - Δ) ≤ T

/-- **The order `n²` is necessary at every bounded degree**, in the worst case. For every `Δ ≥ 2`, for example
`Δ = q² + 1`, and every `n ≥ 2Δ`, the graph `broomGraph n Δ` on `n` sites is connected, has largest degree exactly `Δ`, and
needs `(log 2 / 12) n²` uniformly random edges for a strong `k`-design, `k ≥ 2`, with additive error `ε ≤ 1/4`. The matching
count is `BoundedDegreeRandomEdges`. -/
def BoundedDegreeRandomEdgesSharp : Prop :=
  ∀ n Δ : ℕ, 2 ≤ Δ → 2 * Δ ≤ n →
    (broomGraph n Δ).Connected ∧ MaxDegLe (broomGraph n Δ) Δ ∧
    (∃ v : Fin n, (Finset.univ.filter fun w => (broomGraph n Δ).Adj v w).card = Δ) ∧
    ∀ (q k T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → ε ≤ 1 / 4 →
      IsStrongDesign (randomEdgeLaw q (reW (broomGraph n Δ)) T) k ε → Real.log 2 / 12 * (n : ℝ) ^ 2 ≤ T

/-! ## Tools -/

namespace GraphTable

variable {n q k : ℕ}

/-- A weak design with error `ε` is one with any larger error. -/
theorem weak_mono {ν : Measure (UG (Reg n q))} {ε ε' : ℝ} (h : IsWeakDesign ν k ε) (hε : ε ≤ ε') :
    IsWeakDesign ν k ε' :=
  ⟨h.1, fun x hx guess => (h.2 x hx guess).trans (by linarith only [hε])⟩

theorem lam_pos (hq : 2 ≤ q) : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact Real.log_pos (by nlinarith only [hqr])

/-- `GateCountLower` for a fixed schedule. -/
theorem gates_lower {M : ℕ} {S : Fin M → Edge n} {ε : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : ε ≤ 1 / 4)
    (h : IsWeakDesign (circuitLaw q S) k ε) :
    (n : ℝ) * (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ M := by
  refine gateCountLower n q k M hq hk (RandomSchedule.fixed (List.ofFn S)) (fun _ _ => ?_) ?_
  · change (List.ofFn S).length ≤ M
    exact le_of_eq List.length_ofFn
  · rw [ApproxDesign.scheduleLaw_fixed]
    exact weak_mono h hε

/-- `GateCountLower` for independent edges. -/
theorem random_gates_lower {T : ℕ} {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {ε : ℝ} (hq : 2 ≤ q)
    (hk : 2 ≤ k) (hε : ε ≤ 1 / 4) (h : IsWeakDesign (randomEdgeLaw q w T) k ε) :
    (n : ℝ) * (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T := by
  refine gateCountLower n q k T hq hk (iidSchedule w h0 h1 T) ?_ ?_
  · intro (S : Fin T → Edge n) _
    change (List.ofFn S).length ≤ T
    exact le_of_eq List.length_ofFn
  · rw [ApproxDesign.scheduleLaw_iidSchedule]
    exact weak_mono h hε

/-- A lower bound on the number `M ≤ n c` of gates, divided by `n`. -/
theorem rate_lower {M : ℕ} {x l c : ℝ} (hn : 0 < n) (h : (n : ℝ) * x / l ≤ M) (hM : (M : ℝ) ≤ n * c) : x / l ≤ c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_mul_le_mul_left ?_ hn0
  rw [← mul_div_assoc]
  exact h.trans hM

/-! ### The number of gates of a sweep -/

/-- A sweep has `E` gates. -/
theorem length_of_firesOnce {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (h : FiresOnce G B) :
    B.length = reE G := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : (B.map edgeSym).length = B.length := by rw [List.length_map]
  rw [reE_eq_card_edgeFinset, ← e, ← List.toFinset_card_of_nodup h3]
  refine congrArg Finset.card (Finset.ext fun z => ?_)
  rw [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
  induction z using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · intro hz
      obtain ⟨b, hb, hs⟩ := List.mem_map.1 hz
      have hadj := h1 b hb
      rcases Sym2.eq_iff.1 hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [← a1, ← a2]
        exact hadj
      · rw [← a1, ← a2]
        exact hadj.symm
    · exact h2 u v

theorem length_flatten_const {α : Type} {c : ℕ} : ∀ L : List (List α), (∀ b ∈ L, b.length = c) →
    L.flatten.length = L.length * c
  | [], _ => by simp
  | b :: L, h => by
    have h1 := h b List.mem_cons_self
    have h2 := length_flatten_const L fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    rw [List.flatten_cons, List.length_append, h1, h2, List.length_cons, add_mul, one_mul, add_comm]

/-- `R` sweeps have `R E` gates. -/
theorem card_of_tiled {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {R M : ℕ} {S : Fin M → Edge n}
    (h : Tiled R (FiresOnce G) (List.ofFn S)) : M = R * reE G := by
  obtain ⟨L, hL, hB, hS⟩ := tiled_iff.1 h
  have h1 : (List.ofFn S).length = L.length * reE G := by
    rw [hS]
    exact length_flatten_const L fun b hb => length_of_firesOnce (hB b hb)
  rwa [List.length_ofFn, hL] at h1

/-- Sweeps are windows that contain every edge. -/
theorem windows_of_tiled {G : SimpleGraph (Fin n)} {R M : ℕ} {S : Fin M → Edge n}
    (h : Tiled R (FiresOnce G) (List.ofFn S)) : HasWindows S R (CoversG G) := by
  refine StrongKDesign.hasWindows_mono ((hasWindows_iff S R (FiresOnce G)).2 (hasWindowsL_of_tiled h)) ?_
  intro B hB x y hxy
  obtain ⟨e, he, hs⟩ := List.mem_map.1 (hB.2.1 x y hxy)
  exact ⟨e, he, hs⟩

/-- The number of sweeps at degree at most `Δ`. -/
theorem sweeps_lower {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ R M : ℕ} {S : Fin M → Edge n} {ε : ℝ}
    (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : ε ≤ 1 / 4) (hdeg : MaxDegLe G Δ) (hS : Tiled R (FiresOnce G) (List.ofFn S))
    (h : IsWeakDesign (circuitLaw q S) k ε) :
    (Real.log n - 9) / (2 * Δ * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R := by
  have hl := lam_pos hq
  rcases Nat.eq_zero_or_pos Δ with h0 | hΔ
  · rw [h0, Nat.cast_zero, mul_zero, zero_mul, div_zero]
    exact Nat.cast_nonneg R
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hden : 0 < 2 * (Δ : ℝ) * Real.log (((q : ℝ) ^ 2 + 1) / 2) := mul_pos (mul_pos two_pos hΔ') hl
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · refine le_trans ?_ (Nat.cast_nonneg R)
    rw [h0, Nat.cast_zero, Real.log_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  have h3 : (M : ℝ) ≤ n * ((R : ℝ) * Δ / 2) := by
    have h4 : 2 * M ≤ n * (R * Δ) := by
      rw [card_of_tiled hS]
      calc 2 * (R * reE G) = R * (2 * reE G) := by ring
        _ ≤ R * (n * Δ) := Nat.mul_le_mul_left _ (two_mul_reE_le hdeg)
        _ = n * (R * Δ) := by ring
    have h5 : (2 : ℝ) * M ≤ n * (R * Δ) := by exact_mod_cast h4
    linarith only [h5]
  have h6 := rate_lower hn (gates_lower hq hk hε h) h3
  rw [div_le_iff₀ (mul_pos four_pos hl)] at h6
  rw [div_le_iff₀ hden]
  linarith only [h6]

/-- Connected windows from sweeps of a connected graph. -/
theorem relative_of_tiled {G : SimpleGraph (Fin n)} {R M : ℕ} {S : Fin M → Edge n} {ε : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hG : G.Connected) (hε : 0 < ε) (hε1 : ε ≤ 1) (hS : Tiled R (FiresOnce G) (List.ofFn S))
    (hR : Real.log (2 * n / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ R) :
    IsRelativeDesign (circuitLaw q S) 2 ε :=
  relativeDesignFixedSchedule n q M R S ε hq hn hε hε1
    (StrongKDesign.hasWindows_mono (windows_of_tiled hS) fun _ hB => isWindow_of_coversG hG hB) hR

/-! ### The path with extra leaves -/

variable {Δ : ℕ}

theorem broomGraph_adj {u v : Fin n} : (broomGraph n Δ).Adj u v ↔
    u ≠ v ∧ (u.val = broomParent (n - Δ) v.val ∨ v.val = broomParent (n - Δ) u.val) :=
  SimpleGraph.fromRel_adj _ _ _

theorem broomParent_cases (m i : ℕ) : (i ≤ m ∧ broomParent m i = i - 1) ∨ (m < i ∧ broomParent m i = 0) := by
  unfold broomParent
  by_cases h : i ≤ m
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · exact Or.inr ⟨by omega, ite_eq_right h⟩

theorem broomParent_lt {m i : ℕ} (h : i ≠ 0) : broomParent m i < i := by
  have := broomParent_cases m i
  omega

/-- The position on the path, `0` for the extra leaves. -/
def broomLevel (n Δ : ℕ) (v : Fin n) : ℕ := if v.val ≤ n - Δ then v.val else 0

theorem broomLevel_cases (v : Fin n) :
    (v.val ≤ n - Δ ∧ broomLevel n Δ v = v.val) ∨ (n - Δ < v.val ∧ broomLevel n Δ v = 0) := by
  unfold broomLevel
  by_cases h : v.val ≤ n - Δ
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · exact Or.inr ⟨by omega, ite_eq_right h⟩

/-- The level changes by at most `1` along an edge. -/
theorem broomLevel_step (u v : Fin n) (h : (broomGraph n Δ).Adj u v) :
    broomLevel n Δ u ≤ broomLevel n Δ v + 1 := by
  obtain ⟨-, h⟩ := broomGraph_adj.1 h
  have a := broomParent_cases (n - Δ) u.val
  have b := broomParent_cases (n - Δ) v.val
  have c := broomLevel_cases (Δ := Δ) u
  have d := broomLevel_cases (Δ := Δ) v
  rcases h with h | h <;> omega

/-- At most one edge joins two consecutive levels. -/
theorem broom_levelE_le (i : ℕ) : levelE (broomGraph n Δ) (broomLevel n Δ) i ≤ 1 := by
  have key : ∀ e ∈ (reEdges (broomGraph n Δ)).filter fun e => JoinsLevels (broomLevel n Δ) i e,
      e.1.1.val = i ∧ e.1.2.val = i + 1 := by
    intro e he
    obtain ⟨he, hj⟩ := Finset.mem_filter.1 he
    unfold reEdges at he
    obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨-, h⟩ := broomGraph_adj.1 hadj
    have hlt' : e.1.1.val < e.1.2.val := hlt
    have a := broomParent_cases (n - Δ) e.1.1.val
    have b := broomParent_cases (n - Δ) e.1.2.val
    have c := broomLevel_cases (Δ := Δ) e.1.1
    have d := broomLevel_cases (Δ := Δ) e.1.2
    unfold JoinsLevels at hj
    rcases h with h | h <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega
  unfold levelE
  refine Finset.card_le_one.2 fun e he e' he' => ?_
  obtain ⟨h1, h2⟩ := key e he
  obtain ⟨h3, h4⟩ := key e' he'
  exact Subtype.ext (Prod.ext (Fin.ext (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm)))

/-- Every site except `0` has its own edge. -/
theorem broom_edges (hn : 0 < n) : n - 1 ≤ reE (broomGraph n Δ) := by
  have h0 : ((Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsub : (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩ ⊆ (reEdges (broomGraph n Δ)).image fun e => e.1.2 := by
    intro w hw
    have hw0 : w.val ≠ 0 := fun h => (Finset.mem_erase.1 hw).1 (Fin.ext h)
    have hp : broomParent (n - Δ) w.val < w.val := broomParent_lt hw0
    have hne : (⟨broomParent (n - Δ) w.val, hp.trans w.2⟩ : Fin n) ≠ w := fun h => hp.ne (congrArg Fin.val h)
    refine Finset.mem_image.2 ⟨⟨(⟨broomParent (n - Δ) w.val, hp.trans w.2⟩, w), hne⟩, ?_, rfl⟩
    unfold reEdges
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, broomGraph_adj.2 ⟨hne, Or.inl rfl⟩⟩
  have h1 : ((Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩).card ≤ (reEdges (broomGraph n Δ)).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [h0] at h1
  exact h1

theorem broomGraph_connected (hn : 0 < n) : (broomGraph n Δ).Connected := by
  have h : ∀ (i : ℕ) (hi : i < n), (broomGraph n Δ).Reachable ⟨i, hi⟩ ⟨0, hn⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases h0 : i = 0
      · subst h0
        exact SimpleGraph.Reachable.refl _
      · have hp : broomParent (n - Δ) i < i := broomParent_lt h0
        have hadj : (broomGraph n Δ).Adj ⟨i, hi⟩ ⟨broomParent (n - Δ) i, hp.trans hi⟩ :=
          broomGraph_adj.2 ⟨fun h => hp.ne (congrArg Fin.val h).symm, Or.inr rfl⟩
        exact (SimpleGraph.Adj.reachable hadj).trans (ih _ hp (hp.trans hi))
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (h u.val u.2).trans (h v.val v.2).symm, ⟨⟨0, hn⟩⟩⟩

theorem broom_maxDegLe (hΔ : 2 ≤ Δ) (hΔn : Δ < n) : MaxDegLe (broomGraph n Δ) Δ := by
  intro v
  by_cases hv : v.val = 0
  · refine le_trans (Finset.card_le_card_of_injOn (t := (insert 1 (Finset.Ico (n - Δ + 1) n) : Finset ℕ))
      (fun w : Fin n => w.val) (fun w hw => ?_) fun x _ y _ h => Fin.ext h) ?_
    · obtain ⟨hne, h⟩ := broomGraph_adj.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
      have hne' : v.val ≠ w.val := fun h => hne (Fin.ext h)
      have a := broomParent_cases (n - Δ) v.val
      have b := broomParent_cases (n - Δ) w.val
      have hwn := w.2
      refine Finset.mem_coe.2 ?_
      show w.val ∈ (insert 1 (Finset.Ico (n - Δ + 1) n) : Finset ℕ)
      rw [Finset.mem_insert, Finset.mem_Ico]
      omega
    · refine (Finset.card_insert_le _ _).trans ?_
      rw [Nat.card_Ico]
      omega
  · refine le_trans (Finset.card_le_card_of_injOn (t := ({broomParent (n - Δ) v.val, v.val + 1} : Finset ℕ))
      (fun w : Fin n => w.val) (fun w hw => ?_) fun x _ y _ h => Fin.ext h) (Finset.card_le_two.trans hΔ)
    obtain ⟨-, h⟩ := broomGraph_adj.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    have b := broomParent_cases (n - Δ) w.val
    refine Finset.mem_coe.2 ?_
    show w.val ∈ ({broomParent (n - Δ) v.val, v.val + 1} : Finset ℕ)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases h with h | h
    · exact Or.inr (by omega)
    · exact Or.inl h

/-- The site `0` has `Δ` neighbours. -/
theorem broom_degree (hΔ : 2 ≤ Δ) (hΔn : Δ < n) (hn : 0 < n) :
    (Finset.univ.filter fun w => (broomGraph n Δ).Adj ⟨0, hn⟩ w).card = Δ := by
  refine le_antisymm (broom_maxDegLe hΔ hΔn _) ?_
  have hsub : (insert 1 (Finset.Ico (n - Δ + 1) n) : Finset ℕ) ⊆
      (Finset.univ.filter fun w => (broomGraph n Δ).Adj ⟨0, hn⟩ w).image fun w : Fin n => w.val := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_Ico] at hi
    have hin : i < n := by omega
    have h0 : broomParent (n - Δ) i = 0 := by
      have := broomParent_cases (n - Δ) i
      omega
    have hadj : (broomGraph n Δ).Adj ⟨0, hn⟩ ⟨i, hin⟩ := by
      refine broomGraph_adj.2 ⟨fun h => ?_, Or.inl h0.symm⟩
      have h' : 0 = i := congrArg Fin.val h
      omega
    exact Finset.mem_image.2 ⟨⟨i, hin⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hnot : 1 ∉ Finset.Ico (n - Δ + 1) n := by
    rw [Finset.mem_Ico]
    omega
  rw [Finset.card_insert_of_notMem hnot, Nat.card_Ico] at h1
  have h2 : n - (n - Δ + 1) + 1 = Δ := by omega
  rw [h2] at h1
  exact h1

end GraphTable

open GraphTable

/-! ## Proofs: sweeps -/

/-- **`GraphSweepsNecessary` holds.** -/
theorem graphSweepsNecessary : GraphSweepsNecessary := by
  intro n q k R M G _ S ε hq hk hε hS h
  refine ⟨?_, fun Δ hdeg => sweeps_lower hq hk hε hdeg hS h⟩
  have h1 := gates_lower hq hk hε h
  have h2 : (M : ℝ) = R * reE G := by exact_mod_cast card_of_tiled hS
  exact h1.trans h2.le

/-- **`GraphSweepsRelative` holds.** -/
theorem graphSweepsRelative : GraphSweepsRelative := by
  intro n q Δ R M G _ S ε hq hn hG hdeg hε hε1 hS
  refine ⟨fun hR => relative_of_tiled hq hn hG hε (by linarith only [hε1]) hS hR, fun h => ?_⟩
  exact sweeps_lower hq le_rfl (by linarith only [hε1]) hdeg hS (ApproxDesign.IsRelativeDesign.isWeakDesign h)

/-- **`StarSweepsRelative` holds.** -/
theorem starSweepsRelative : StarSweepsRelative := by
  intro n q R M c S ε hq hn hε hε1 hS
  refine ⟨fun hR => relative_of_tiled hq hn (starGraph_connected c) hε (by linarith only [hε1]) hS hR, fun h => ?_⟩
  have h1 : M ≤ n * R := by
    have h2 := card_of_tiled hS
    rw [reE_starGraph] at h2
    rw [h2, Nat.mul_comm n R]
    exact Nat.mul_le_mul_left R (Nat.sub_le n 1)
  have hε4 : ε / 2 ≤ 1 / 4 := by linarith only [hε1]
  exact rate_lower (by omega) (gates_lower hq le_rfl hε4 (ApproxDesign.IsRelativeDesign.isWeakDesign h))
    (by exact_mod_cast h1)

/-- **`GridBrickworkRelative` holds.** -/
theorem gridBrickworkRelative : GridBrickworkRelative := by
  intro L D q T M σ S ε hD hL hq hε hε1 hσ hS
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  constructor
  · intro hT
    refine relativeDesignFixedSchedule (L ^ D) q M (T / (2 * D)) S ε hq hn hε (by linarith only [hε1])
      (StrongKDesign.hasWindows_mono (GridDBrick.hasWindows_brickwork hσ hS)
        fun B hB => GridD.isWindow_of_gridD (by omega) hB) ?_
    have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
    have h2 : (T : ℝ) < 2 * D * (((T / (2 * D) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    have hD' : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
    have h3 := lt_of_mul_lt_mul_left (hT.trans_lt h2) hD'.le
    rw [Nat.cast_pow]
    linarith only [h3]
  · intro h
    have hl := lam_pos hq
    have hε4 : ε / 2 ≤ 1 / 4 := by linarith only [hε1]
    have h1 := gates_lower hq le_rfl hε4 (ApproxDesign.IsRelativeDesign.isWeakDesign h)
    have h2 : 2 * M ≤ T * L ^ D := OrderLower.two_mul_card_le_of_isLayered (GridDBrick.brickwork_layered hS)
    have h3 : (2 : ℝ) * M ≤ T * ((L ^ D : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 := rate_lower (c := (T : ℝ) / 2) (lt_of_lt_of_le two_pos hn) h1 (by linarith only [h3])
    rw [Nat.cast_pow, div_le_iff₀ (mul_pos four_pos hl)] at h4
    rw [div_le_iff₀ (mul_pos two_pos hl)]
    linarith only [h4]

/-- **`ExpansionSweepsStrong` holds.** -/
theorem expansionSweepsStrong : ExpansionSweepsStrong := by
  intro n q Δ R M G _ S h ε hq hn hdeg hh hexp hε hε1 hW hR
  have : NeZero q := ⟨by omega⟩
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S 2 ε).2 ?_
  refine sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  rw [← TwoDesign.advantage_concat_fixed S _ hflat]
  refine twoDesignExpanderSweeps n q G Δ h ε _ R hq hn hdeg hh hexp hε hε1 ?_ hR Q₁ Q₂ α x
  have hc := TwoDesign.le_countBlocks_windows
    (P := fun B => ∀ ω : B.Ω, B.prob ω ≠ 0 → CoversG G (B.sched ω)) R Bw (fun k => W k.succ)
    fun k _ _ => hP k
  refine hc.trans ?_
  classical
  unfold countBlocks
  rw [List.map_cons, List.countP_cons]
  exact Nat.le_add_right _ _

/-- **`CompleteSweepsStrong` holds.** -/
theorem completeSweepsStrong : CompleteSweepsStrong := by
  intro n q R M S ε hq hn hε hε1 hW hR
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (0 : ℝ) < (n : ℝ) / 2 := by linarith only [hn2]
  have hL : 0 ≤ Real.log (2 * n / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn2])
  have hr : ((n - 1 : ℕ) : ℝ) / ((n : ℝ) / 2) ≤ 2 := by
    rw [div_le_iff₀ hh]
    exact me_top_ratio hn
  refine expansionSweepsStrong n q (n - 1) R M ⊤ S ((n : ℝ) / 2) ε hq hn (me_maxDeg_top n) hh (me_expansion_top n)
    hε hε1 hW (le_trans ?_ hR)
  refine mul_le_mul_of_nonneg_right ?_ hL
  linarith only [hr]

/-- **`ExpanderSweepsStrong` holds.** -/
theorem expanderSweepsStrong : ExpanderSweepsStrong := by
  intro n q Δ R M G _ S h ε hq hn hdeg hh hexp hε hε1 hS
  refine ⟨fun hR => ?_, fun hd => ?_⟩
  · exact expansionSweepsStrong n q Δ R M G S h ε hq hn hdeg hh hexp hε (by linarith only [hε1])
      (windows_of_tiled hS) hR
  · exact sweeps_lower hq le_rfl hε1 hdeg hS (ApproxDesign.IsStrongDesign.isWeakDesign hd)

/-! ## Proofs: random edges -/

/-- **`MinCutRandomEdges` holds.** -/
theorem minCutRandomEdges : MinCutRandomEdges := by
  intro n q c T G _ ε hq hn hc hconn hε hε1 hT
  have : NeZero q := ⟨by omega⟩
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh : (0 : ℝ) < 2 * c / n := div_pos (mul_pos two_pos hcr) hn0
  -- a set of at most `n/2` sites has at least `c ≥ (2c/n) |A|` edges leaving it
  have hexp : EdgeExpansionGe G (2 * c / n) := by
    intro A hA0 hA
    have hne : A ≠ Finset.univ := by
      intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at hA
      omega
    have h1 : c ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card :=
      card_bd_ge_of_isEdgeConnected hconn (Finset.card_pos.1 hA0) hne
    have h2 : (c : ℝ) ≤ (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) := by exact_mod_cast h1
    refine le_trans ?_ h2
    have h3 : (2 : ℝ) * A.card ≤ n := by exact_mod_cast hA
    have h4 := mul_le_mul_of_nonneg_left h3 hcr.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    linarith only [h4]
  refine twoDesignRandomEdges n q G (2 * c / n) c ε T hq hn hh hexp hc hconn hε hε1 (le_of_eq_of_le ?_ hT)
  have e1 : 2 * (c : ℝ) / n * n / (2 * c) = 1 := by
    rw [div_mul_cancel₀ _ hn0.ne', div_self (mul_pos two_pos hcr).ne']
  have e2 : 16 * ((reE G : ℝ) / (2 * c / n)) = 8 * ((reE G : ℝ) / c) * n := by
    rw [div_div_eq_mul_div]
    ring
  rw [e1, max_self, Real.log_one, add_zero, mul_one, e2]

/-- **`ExpanderRandomEdges` holds.** -/
theorem expanderRandomEdges : ExpanderRandomEdges := by
  intro n q Δ T G _ h ε hq hn hdeg hh hexp hε hε1
  have : NeZero q := ⟨by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro hT
    have hL : 0 ≤ Real.log (2 * n / ε) :=
      Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn2])
    have hE : (2 : ℝ) * reE G ≤ n * Δ := by exact_mod_cast two_mul_reE_le hdeg
    refine TwoDesign.expansion_le hq hn hh hexp hε (by linarith only [hε1]) T (le_trans ?_ hT)
    have h1 : 34 * ((reE G : ℝ) / h) * Real.log (2 * n / ε) = 17 * Real.log (2 * n / ε) / h * (2 * reE G) := by ring
    have h2 : 17 * ((Δ : ℝ) / h) * n * Real.log (2 * n / ε) = 17 * Real.log (2 * n / ε) / h * (n * Δ) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hE (div_nonneg (mul_nonneg (by norm_num) hL) hh.le)
  · intro hd
    exact random_gates_lower (reW_nonneg G) (sum_reW (reE_pos hn (me_connected hn hh hexp))) hq le_rfl hε1
      (ApproxDesign.IsStrongDesign.isWeakDesign hd)

/-- **`BoundedDegreeRandomEdges` holds.** -/
theorem boundedDegreeRandomEdges : BoundedDegreeRandomEdges := by
  intro n q Δ T G _ ε hq hn hG hdeg hε hε1 hT
  have : NeZero q := ⟨by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (2 * n / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn2])
  have hE : (2 : ℝ) * reE G ≤ n * Δ := by exact_mod_cast two_mul_reE_le hdeg
  refine TwoDesign.connected_le hq hn hG hε hε1 T (le_trans ?_ hT)
  have h1 := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 4 * ((n : ℝ) - 1) by linarith only [hn2])
  have h2 := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 9 * Real.log (2 * n / ε) by linarith only [hL])
  have h3 : (0 : ℝ) ≤ 4 * ((n : ℝ) * Δ) := by positivity
  have e1 : 8 * ((n : ℝ) - 1) * reE G = 4 * ((n : ℝ) - 1) * (2 * reE G) := by ring
  have e2 : 18 * (reE G : ℝ) * Real.log (2 * n / ε) = 9 * Real.log (2 * n / ε) * (2 * reE G) := by ring
  have e3 : 4 * (Δ : ℝ) * (n : ℝ) ^ 2 = 4 * ((n : ℝ) - 1) * (n * Δ) + 4 * ((n : ℝ) * Δ) := by ring
  have e4 : 9 * (Δ : ℝ) * n * Real.log (2 * n / ε) = 9 * Real.log (2 * n / ε) * (n * Δ) := by ring
  rw [e1, e2, e3, e4]
  linarith only [h1, h2, h3]

/-- **`BroomRandomEdges` holds.** -/
theorem broomRandomEdges : BroomRandomEdges := by
  intro n q k Δ T ε hq hk hΔ hΔn hε h
  have hn : 0 < n := by omega
  have hm : n - Δ < n := by omega
  have hx : broomLevel n Δ ⟨0, hn⟩ = 0 := by
    rcases broomLevel_cases (Δ := Δ) (⟨0, hn⟩ : Fin n) with ⟨-, h0⟩ | ⟨-, h0⟩
    · exact h0
    · exact h0
  have hy : broomLevel n Δ ⟨n - Δ, hm⟩ = n - Δ := by
    rcases broomLevel_cases (Δ := Δ) (⟨n - Δ, hm⟩ : Fin n) with ⟨-, h0⟩ | ⟨h0, -⟩
    · exact h0
    · exact absurd h0 (lt_irrefl (n - Δ))
  have h1 : Real.log 2 / 3 * (reE (broomGraph n Δ) : ℝ) *
      ∑ _i ∈ Finset.Ico (broomLevel n Δ ⟨0, hn⟩) (broomLevel n Δ ⟨n - Δ, hm⟩), 1 / (1 : ℝ) ≤ T :=
    nestedCuts_design n q k T (broomGraph n Δ) (broomLevel n Δ) (fun _ => (1 : ℝ)) ε ⟨0, hn⟩ ⟨n - Δ, hm⟩ hq hk
      broomLevel_step (fun _ _ => zero_lt_one)
      (fun i _ => by
        show (levelE (broomGraph n Δ) (broomLevel n Δ) i : ℝ) ≤ 1
        exact_mod_cast broom_levelE_le i) hε h
  rw [hx, hy, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, div_one, mul_one, Nat.cast_sub hΔn.le] at h1
  have hE : (n : ℝ) - 1 ≤ reE (broomGraph n Δ) := by
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ reE (broomGraph n Δ) := Nat.cast_le.2 (broom_edges (Δ := Δ) hn)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
  have hl : (0 : ℝ) ≤ Real.log 2 / 3 := (div_pos (Real.log_pos one_lt_two) three_pos).le
  have hd : (0 : ℝ) ≤ (n : ℝ) - Δ := sub_nonneg.2 (by exact_mod_cast hΔn.le)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hl) hd).trans h1

/-- **`BoundedDegreeRandomEdgesSharp` holds.** -/
theorem boundedDegreeRandomEdgesSharp : BoundedDegreeRandomEdgesSharp := by
  intro n Δ hΔ hΔn
  have hn : 0 < n := by omega
  have hlt : Δ < n := by omega
  refine ⟨broomGraph_connected hn, broom_maxDegLe hΔ hlt, ⟨⟨0, hn⟩, broom_degree hΔ hlt hn⟩, ?_⟩
  intro q k T ε hq hk hε h
  have h1 := broomRandomEdges n q k Δ T ε hq hk hΔ hlt hε h
  have hΔ2 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔn2 : (2 : ℝ) * Δ ≤ n := by exact_mod_cast hΔn
  have h2 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith only [hΔ2, hΔn2]
  have h3 : (n : ℝ) / 2 ≤ (n : ℝ) - Δ := by linarith only [hΔn2]
  have h4 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have h5 : (n : ℝ) / 2 * ((n : ℝ) / 2) ≤ ((n : ℝ) - 1) * ((n : ℝ) - Δ) := mul_le_mul h2 h3 h4 (h4.trans h2)
  have hl : (0 : ℝ) ≤ Real.log 2 / 3 := (div_pos (Real.log_pos one_lt_two) three_pos).le
  have h6 := mul_le_mul_of_nonneg_left h5 hl
  have e1 : Real.log 2 / 12 * (n : ℝ) ^ 2 = Real.log 2 / 3 * ((n : ℝ) / 2 * ((n : ℝ) / 2)) := by ring
  have e2 : Real.log 2 / 3 * (((n : ℝ) - 1) * ((n : ℝ) - Δ)) = Real.log 2 / 3 * ((n : ℝ) - 1) * ((n : ℝ) - Δ) := by
    ring
  rw [e1]
  rw [e2] at h6
  exact h6.trans h1

end StrongKDesign

end
