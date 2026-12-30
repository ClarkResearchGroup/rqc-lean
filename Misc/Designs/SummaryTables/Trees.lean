import Designs.LowerBounds.ErrorDependence.Proof
import Designs.LowerBounds.RandomEdgeSharp.Additive
import Designs.Operational.Graph
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Designs.Strong.Additive.HigherMoments.Sweeps.Architectures
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamUnified
import Designs.Strong.Additive.SecondMoments.Trees.DesignLower
import Designs.Strong.Additive.SecondMoments.Trees.Hit.Design
import Designs.Strong.Additive.SecondMoments.Trees.SlowSweeps.Proof
import Misc.Designs.StrongKDesign.RandomLayer.Mix
import Misc.Designs.StrongKDesign.RandomLayer.Product
import Misc.Designs.StrongKDesign.RandomLayer.Window
import Misc.Designs.SummaryTables.Graphs

/-!
# 2-designs on complete `b`-ary trees

The rows for complete `b`-ary trees in Table 1 of `docs/27_12_design_summary.tex`, as single statements. A sweep is a list of
gates with every edge of the tree exactly once, in any order (`FiresOnce`), and different sweeps may have different orders.
A tree with `n` sites has `n − 1` edges, so `R` sweeps have fewer than `R n` gates, and lower bounds on the number of gates
become lower bounds on `R`. Write `α = log_b (q²)`, which is less than `1` for `b > q²`.

## Sweeps

* `TreeSweepsRelative`: weak relative error, every `b`: `log (2n/ε) / log ((q+1)²/(4q))` sweeps are enough, and
  `(log n − 9)/(4 log ((q²+1)/2))` and `(log (2n/ε) − 11)/(8 log (q²+1))` are necessary.
* `TreeSweepsStrong`: strong additive error, `2 ≤ b ≤ q²`: `15 diamC q (q²+1) · log (n/ε)` sweeps are enough, for `b < q²` also
  `5 diamSweepsC q · log (n/ε)`, and `(log n − 9)/(4 log ((q²+1)/2))` are necessary.
* `TreeSweepsPower`: strong additive error, `b > q²`: `12 pathC q (b+1) · (n (log n / n)^α + log (n/ε))` sweeps are enough.

## Uniformly random edges, strong additive error

* `TreeRandomEdges`: `2 ≤ b < q²`: `5 (q²+1) mcS q · n log (n/ε)` gates are enough. On every tree
  `(1 − η) (q²+1)/(4(q²−1)) · n log n` gates are necessary, also for weak designs.
* `TreeRandomEdgesPower`, `TreeRandomEdgesPowerLog`: `b > q²`: `C n log n (n (log n / n)^α + log (n/ε))` gates are enough,
  and so are `3 C n^(2−α) log² (n/ε)`, with `C = 336 pathC q (b+1) + 49`. The random gates are cut into blocks of
  `7 n log n` gates. Such a block contains every edge with probability at least `15/16`, and the bound for sweeps in any order
  applies to the blocks that do.
* `TreeRandomEdgesModerate`: `C n log^p (n/ε)` gates are enough for qubits and `b ≤ 22`, and for `(q²+1+b)² < b q⁴`.
* `TreeRandomEdgesSlow`: `b ≥ 8 q⁴`: `n exp (c √log n)` gates are not enough.

`TreeTransition` collects the two regimes for qubits. Nothing is said about the degrees between them.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign IsWeakDesign IsRelativeDesign circuitLaw randomEdgeLaw scheduleLaw)

/-! ## Statements: sweeps -/

/-- **Sweeps of a complete `b`-ary tree, weak relative error**, for every `b`. Let a circuit consist of `R` sweeps, each with
every edge of the tree exactly once in any order. If `R ≥ log (2n/ε) / log ((q+1)²/(4q))`, it is a weak 2-design with
relative error `ε`. Conversely, if it is a weak `k`-design, `k ≥ 2`, with relative error `ε ≤ 1/2`, then
`R ≥ (log n − 9)/(4 log ((q²+1)/2))` and, for `n ≥ 3`, `R ≥ (log (2n/ε) − 11)/(8 log (q²+1))`. -/
def TreeSweepsRelative : Prop :=
  ∀ (n q b H R M : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ q → 2 ≤ n → IsDaryTree b H root par ht → Tiled R (FiresOnce (daryGraph root par)) (List.ofFn S) →
    0 < ε → ε ≤ 1 →
      (Real.log (2 * n / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ R → IsRelativeDesign (circuitLaw q S) 2 ε) ∧
      ∀ k : ℕ, 2 ≤ k → ε ≤ 1 / 2 → IsRelativeDesign (circuitLaw q S) k ε →
        (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R ∧
        (3 ≤ n → (Real.log (2 * n / ε) - 11) / (8 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ R)

/-- **Sweeps of a complete `b`-ary tree, `2 ≤ b ≤ q²`, strong additive error.** `R ≥ 15 diamC q (q²+1) · log (n/ε)` sweeps, each
with every edge exactly once in any order, form a strong `ε`-approximate 2-design. For `b < q²` the much smaller number
`5 diamSweepsC q · log (n/ε)` is enough as well. Both constants are explicit and depend only on `q`. Conversely, `R` sweeps
that form a strong `k`-design, `k ≥ 2`, with error `ε ≤ 1/4` have `R ≥ (log n − 9)/(4 log ((q²+1)/2))`. -/
def TreeSweepsStrong : Prop :=
  ∀ (n q b H R M : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ q → 2 ≤ n → 2 ≤ b → b ≤ q ^ 2 → IsDaryTree b H root par ht →
    Tiled R (FiresOnce (daryGraph root par)) (List.ofFn S) → 0 < ε → ε ≤ 1 →
      (15 * Diam.diamC q (q ^ 2 + 1) * Real.log (n / ε) ≤ R → IsStrongDesign (circuitLaw q S) 2 ε) ∧
      (b < q ^ 2 → 5 * diamSweepsC q * Real.log (n / ε) ≤ R → IsStrongDesign (circuitLaw q S) 2 ε) ∧
      ∀ k : ℕ, 2 ≤ k → ε ≤ 1 / 4 → IsStrongDesign (circuitLaw q S) k ε →
        (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R

/-- `n (log n / n)^α + log (n/ε)` with `α = log_b (q²)`. For `b > q²` it is, up to a constant factor, the number of sweeps in
`TreeSweepsPower`. -/
def treeCount (q b n : ℕ) (ε : ℝ) : ℝ :=
  (n : ℝ) * (Real.log n / n) ^ Real.logb b ((q : ℝ) ^ 2) + Real.log (n / ε)

/-- **Sweeps of a complete `b`-ary tree, `b > q²`, strong additive error.** `R ≥ 12 pathC q (b+1) · (n (log n / n)^α + log (n/ε))`
sweeps, `α = log_b (q²) < 1`, each with every edge exactly once in any order, form a strong `ε`-approximate 2-design. The
constant `pathC q (b+1)` is explicit and depends only on `q` and `b`. -/
def TreeSweepsPower : Prop :=
  ∀ (n q b H R M : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ q → q ^ 2 < b → 2 ≤ n → IsDaryTree b H root par ht →
    Tiled R (FiresOnce (daryGraph root par)) (List.ofFn S) → 0 < ε → ε ≤ 1 →
    12 * Diam.pathC q (b + 1) * treeCount q b n ε ≤ R → IsStrongDesign (circuitLaw q S) 2 ε

/-! ## Statements: random edges -/

/-- **Random edges of a complete `b`-ary tree, `2 ≤ b < q²`, strong additive error.** `T ≥ 5 (q²+1) mcS q · n log (n/ε)`
gates on independent uniformly random edges form a strong `ε`-approximate 2-design. Conversely, for all `η > 0` and `ε < 1` and
all large `n`, on a complete tree of any branching number, `T` gates that form a weak `k`-design, `k ≥ 2`, with error `ε` have
`T ≥ (1 − η) (q²+1)/(4(q²−1)) n log n`. -/
def TreeRandomEdges : Prop :=
  (∀ (n q b H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (ε : ℝ),
    2 ≤ q → 2 ≤ n → 2 ≤ b → b < q ^ 2 → IsDaryTree b H root par ht → 0 < ε → ε ≤ 1 →
    5 * ((q : ℝ) ^ 2 + 1) * mcS q * (n * Real.log (n / ε)) ≤ T →
    IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε) ∧
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → ε < 1 → ∃ n₀ : ℕ,
    ∀ (n k b H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), n₀ ≤ n → 2 ≤ n → 2 ≤ k →
      IsDaryTree b H root par ht → IsWeakDesign (randomEdgeLaw q (treeW root par) T) k ε →
      (1 - η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T

/-- **Random edges of a complete `b`-ary tree, `b > q²`, strong additive error.** `T ≥ C n log n (n (log n / n)^α + log (n/ε))`
gates on independent uniformly random edges, `α = log_b (q²) < 1`, form a strong `ε`-approximate 2-design. The constant
`C = 336 pathC q (b+1) + 49` is explicit and depends only on `q` and `b`. -/
def TreeRandomEdgesPower : Prop :=
  ∀ (n q b H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (ε : ℝ),
    2 ≤ q → q ^ 2 < b → 2 ≤ n → IsDaryTree b H root par ht → 0 < ε → ε ≤ 1 →
    (336 * Diam.pathC q (b + 1) + 49) * (n * Real.log n * treeCount q b n ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

/-- `TreeRandomEdgesPower` as a power of `n` with logarithms: `T ≥ C n^(2−α) log² (n/ε)` gates, `α = log_b (q²) < 1`, are
enough, with `C = 1008 pathC q (b+1) + 147`. -/
def TreeRandomEdgesPowerLog : Prop :=
  ∀ (n q b H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (ε : ℝ),
    2 ≤ q → q ^ 2 < b → 2 ≤ n → IsDaryTree b H root par ht → 0 < ε → ε ≤ 1 →
    (1008 * Diam.pathC q (b + 1) + 147) *
      ((n : ℝ) ^ (2 - Real.logb b ((q : ℝ) ^ 2)) * Real.log (n / ε) ^ 2) ≤ T →
    IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

/-- **Random edges of a complete `b`-ary tree of moderate degree**: for qubits and `2 ≤ b ≤ 22`, and for `(q²+1+b)² < b q⁴`,
`C n log^p (n/ε)` gates on independent uniformly random edges form a strong `ε`-approximate 2-design. The constants `C` and `p`
depend only on `q` and `b`. -/
def TreeRandomEdgesModerate : Prop :=
  ∀ q b : ℕ, 2 ≤ q → 2 ≤ b → (q = 2 ∧ b ≤ 22) ∨ (q ^ 2 + 1 + b) ^ 2 < b * q ^ 4 →
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
      ∀ (n H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (ε : ℝ),
        2 ≤ n → IsDaryTree b H root par ht → 0 < ε → ε ≤ 1 → C * (n * Real.log (n / ε) ^ p) ≤ T →
        IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

/-- **Random edges of a complete `b`-ary tree of large degree, `b ≥ 8 q⁴`, are slow.** There is `c > 0`, which depends only on
`b`, such that for every `ε < 1` and every tree of sufficiently large height, at most `n exp (c √log n)` gates on independent
uniformly random edges are not a strong `ε`-approximate `k`-design for any `k ≥ 2`. -/
def TreeRandomEdgesSlow : Prop :=
  ∀ q b : ℕ, 2 ≤ q → 8 * q ^ 4 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, ε < 1 → ∃ H₀ : ℕ,
    ∀ (n H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht → H₀ ≤ H →
      (T : ℝ) ≤ n * Real.exp (c * Real.sqrt (Real.log n)) →
      ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (randomEdgeLaw q (treeW root par) T) k ε

/-- **Small and large branching numbers behave differently**, for qubits and strong additive error.

* Sweeps with every edge once, in any order: for `2 ≤ b ≤ 4`, `C log (n/ε)` of them form a 2-design. For `b ≥ 17`, one sweep
  repeated `N ≤ exp (c √log n)` times is not a `k`-design for any `k ≥ 2`, if the tree is high enough.
* Uniformly random edges: for `2 ≤ b ≤ 22`, `C n log^p (n/ε)` gates form a 2-design. For `b ≥ 128`, `n exp (c √log n)` gates are
  not a `k`-design for any `k ≥ 2`, if the tree is high enough.

`exp (c √log n)` grows faster than every power of `log n`. -/
def TreeTransition : Prop :=
  (∃ C : ℝ, 0 < C ∧
    ∀ (n b H R M : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (S : Fin M → Edge n) (ε : ℝ),
      2 ≤ n → 2 ≤ b → b ≤ 4 → IsDaryTree b H root par ht →
      Tiled R (FiresOnce (daryGraph root par)) (List.ofFn S) → 0 < ε → ε ≤ 1 →
      C * Real.log (n / ε) ≤ R → IsStrongDesign (circuitLaw 2 S) 2 ε) ∧
  (∀ b : ℕ, 17 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, ε < 1 → ∃ H₀ : ℕ,
    ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht → H₀ ≤ H →
      ∀ B : List (Edge n), FiresOnce (daryGraph root par) B →
      ∀ (N M : ℕ) (S : Fin M → Edge n), List.ofFn S = (List.replicate N B).flatten →
        (N : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log n)) →
      ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (circuitLaw 2 S) k ε) ∧
  (∀ b : ℕ, 2 ≤ b → b ≤ 22 → ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
    ∀ (n H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (ε : ℝ),
      2 ≤ n → IsDaryTree b H root par ht → 0 < ε → ε ≤ 1 → C * (n * Real.log (n / ε) ^ p) ≤ T →
      IsStrongDesign (randomEdgeLaw 2 (treeW root par) T) 2 ε) ∧
  ∀ b : ℕ, 128 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, ε < 1 → ∃ H₀ : ℕ,
    ∀ (n H T : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht → H₀ ≤ H →
      (T : ℝ) ≤ n * Real.exp (c * Real.sqrt (Real.log n)) →
      ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (randomEdgeLaw 2 (treeW root par) T) k ε

namespace TreeTable

/-! ## The tree as a graph -/

section Tree

variable {n b H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

theorem adj_iff (e : Edge n) : (daryGraph root par).Adj e.1.1 e.1.2 ↔
    (e.1.1 ≠ root ∧ par e.1.1 = e.1.2) ∨ (e.1.2 ≠ root ∧ par e.1.2 = e.1.1) := by
  rw [daryGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2, fun h => ⟨e.2, h⟩⟩

/-- A complete tree with `n` sites has `n − 1` edges. -/
theorem reE_daryGraph (D : IsDaryTree b H root par ht) (hn : 2 ≤ n) [DecidableRel (daryGraph root par).Adj] :
    (reE (daryGraph root par) : ℝ) = (n : ℝ) - 1 := by
  have h := reCard_filter_adj (daryGraph root par)
  have h1 := D.sum_treeW hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (1 : ℝ) < n := by exact_mod_cast hn
    linarith only [h2]
  have h2 : ∑ e, treeW root par e =
      ∑ e ∈ univ.filter (fun e : Edge n => (daryGraph root par).Adj e.1.1 e.1.2), 1 / (2 * ((n : ℝ) - 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold treeW
    exact if_congr (adj_iff e).symm rfl rfl
  have h3 : (2 : ℝ) * ((n : ℝ) - 1) ≠ 0 := (mul_pos two_pos hn1).ne'
  rw [h2, Finset.sum_const, h, nsmul_eq_mul, mul_one_div, div_eq_iff h3] at h1
  push_cast at h1
  linarith only [h1]

/-- The uniform weight on the edges of the tree is `treeW`. -/
theorem reW_daryGraph (D : IsDaryTree b H root par ht) (hn : 2 ≤ n) [DecidableRel (daryGraph root par).Adj] :
    reW (daryGraph root par) = treeW root par := by
  funext e
  show (if (daryGraph root par).Adj e.1.1 e.1.2 then 1 / (2 * (reE (daryGraph root par) : ℝ)) else 0) =
    treeW root par e
  rw [reE_daryGraph D hn]
  unfold treeW
  exact if_congr (adj_iff e) rfl rfl

/-- `R` sweeps have at most `n R` gates. -/
theorem card_le (D : IsDaryTree b H root par ht) (hn : 2 ≤ n) {R M : ℕ} {S : Fin M → Edge n}
    (hS : Tiled R (FiresOnce (daryGraph root par)) (List.ofFn S)) : (M : ℝ) ≤ n * R := by
  classical
  have h : (M : ℝ) = (R : ℝ) * (reE (daryGraph root par) : ℝ) := by
    exact_mod_cast GraphTable.card_of_tiled hS
  rw [h, reE_daryGraph D hn]
  have h1 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  linarith only [h1]

/-- A sweep of the tree graph is a tree sweep. -/
theorem isTreeSweep_of_firesOnce (D : IsDaryTree b H root par ht) {B : List (Edge n)}
    (h : FiresOnce (daryGraph root par) B) : IsTreeSweep root par B := by
  refine ⟨h.2.2, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    rcases (adj_iff e).1 (h.1 e he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨e.1.1, h1, ?_⟩
      rw [h2]
    · refine ⟨e.1.2, h1, ?_⟩
      rw [h2]
      exact Sym2.eq_swap
  · rintro ⟨x, hx, rfl⟩
    exact h.2.1 x (par x) (daryGraph_adj_par D hx)

theorem log_two_bound : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]

theorem height_le (D : IsDaryTree b H root par ht) (hb : 2 ≤ b) : (H : ℝ) ≤ 2 * Real.log n := by
  have h1 := dary_height_le D hb
  have h2 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h3 := mul_le_mul_of_nonneg_left log_two_bound h2
  linarith only [h1, h2, h3]

theorem diam_le_log (D : IsDaryTree b H root par ht) (hb : 2 ≤ b) :
    ((daryGraph root par).diam : ℝ) ≤ 4 * Real.log n := by
  have h1 : ((daryGraph root par).diam : ℝ) ≤ 2 * H := by
    exact_mod_cast diam_le_two_mul (daryGraph_connected D) root (daryGraph_dist D)
  linarith only [h1, height_le D hb]

/-- A tree with at least two sites has height at least `1`. -/
theorem one_le_height (D : IsDaryTree b H root par ht) (hn : 2 ≤ n) : 1 ≤ H := by
  by_contra h
  have h0 : H = 0 := by omega
  have h1 := D.card_eq
  rw [h0] at h1
  simp at h1
  omega

theorem two_pow_le (D : IsDaryTree b H root par ht) (hb : 2 ≤ b) : 2 ^ H ≤ n := by
  have h : b ^ H ≤ ∑ i ∈ Finset.range (H + 1), b ^ i :=
    Finset.single_le_sum (f := fun i => b ^ i) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ H)
  rw [← D.card_eq] at h
  exact (Nat.pow_le_pow_left hb H).trans h

theorem log_le_height (D : IsDaryTree b H root par ht) (hb : 2 ≤ b) :
    Real.log n ≤ ((H : ℝ) + 1) * Real.log b := by
  have hnb : n < b ^ (H + 1) := by
    conv_lhs => rw [D.card_eq]
    exact Nat.geomSum_lt (by omega) fun i hi => Finset.mem_range.1 hi
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from root.pos)
  have h1 : (n : ℝ) ≤ (b : ℝ) ^ (H + 1) := by exact_mod_cast hnb.le
  have h2 := Real.log_le_log hn0 h1
  rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h2

end Tree

/-! ## Logarithms -/

section Logs

variable {n : ℕ} {ε : ℝ}

theorem log_le (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) : Real.log n ≤ Real.log ((n : ℝ) / ε) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Real.log_le_log hn0 (le_div_self hn0.le hε hε1)

theorem log_two_le (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log two_pos (by exact_mod_cast hn)

theorem log_split (hn : 2 ≤ n) (hε : 0 < ε) : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← Real.log_mul hn0 (one_div_pos.2 hε).ne', mul_one_div]

/-- Rounding up. -/
theorem exists_ceil {x : ℝ} (hx : 0 ≤ x) : ∃ R : ℕ, x ≤ R ∧ (R : ℝ) ≤ x + 1 :=
  ⟨⌈x⌉₊, Nat.le_ceil x, (Nat.ceil_lt_add_one hx).le⟩

/-- `2^(−m) ≤ δ` for `m ≥ 2 log (1/δ)`. -/
theorem half_pow_le {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 * Real.log (1 / δ) ≤ m) : (1 / 2 : ℝ) ^ m ≤ δ := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have h2 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith only [h2]
  calc (1 / 2 : ℝ) ^ m ≤ Real.exp (-(1 / 2)) ^ m := pow_le_pow_left₀ (by norm_num) h1 m
    _ = Real.exp (m * -(1 / 2)) := (Real.exp_nat_mul _ m).symm
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.2 (by linarith only [hm])
    _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.2 hδ), one_div, inv_inv]

end Logs

/-! ## Lower bounds for sweeps -/

section Lower

variable {n q k b H R M : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ} {S : Fin M → Edge n} {ε : ℝ}

theorem sweeps_lower (D : IsDaryTree b H root par ht) (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 2 ≤ k) (hε : ε ≤ 1 / 4)
    (hS : Tiled R (FiresOnce (daryGraph root par)) (List.ofFn S)) (h : IsWeakDesign (circuitLaw q S) k ε) :
    (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ R :=
  GraphTable.rate_lower (by omega) (GraphTable.gates_lower hq hk hε h) (card_le D hn hS)

theorem sweeps_lower_error (D : IsDaryTree b H root par ht) (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k) (hε : ε ≤ 1 / 4)
    (hS : Tiled R (FiresOnce (daryGraph root par)) (List.ofFn S)) (h : IsWeakDesign (circuitLaw q S) k ε) :
    (Real.log (n / ε) - 11) / (8 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ R := by
  have h1 : (n : ℝ) * (Real.log (n / ε) - 11) / (8 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ M := by
    refine gateCountErrorLower n q k M (RandomSchedule.fixed (List.ofFn S)) ε hq hn hk hε (fun _ _ => ?_) ?_
    · change (List.ofFn S).length ≤ M
      exact le_of_eq List.length_ofFn
    · rw [ApproxDesign.scheduleLaw_fixed]
      exact h
  exact GraphTable.rate_lower (by omega) h1 (card_le D (by omega) hS)

end Lower

/-! ## The count of sweeps for `b > q²` -/

section Count

variable {n q b H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ} {ε : ℝ}

theorem two_le_of_lt (hq : 2 ≤ q) (hb : q ^ 2 < b) : 2 ≤ b := by
  have h : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  omega

theorem pathAlpha_succ (q b : ℕ) : pathAlpha q (b + 1) = Real.logb b ((q : ℝ) ^ 2) := by
  unfold pathAlpha Real.logb
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem exponent_bounds (hq : 2 ≤ q) (hb : q ^ 2 < b) :
    0 < Real.logb b ((q : ℝ) ^ 2) ∧ Real.logb b ((q : ℝ) ^ 2) < 1 := by
  rw [← pathAlpha_succ]
  exact Diam.alpha_bounds hq (Nat.add_lt_add_right hb 1)

theorem treeCount_eq (q b : ℕ) (hn : 2 ≤ n) (ε : ℝ) : treeCount q b n ε =
    Real.log n ^ Real.logb b ((q : ℝ) ^ 2) * (n : ℝ) ^ (1 - Real.logb b ((q : ℝ) ^ 2)) + Real.log (n / ε) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 ≤ Real.log n := by linarith only [log_two_le hn, log_two_bound]
  unfold treeCount
  rw [Real.div_rpow hL hn0.le, Real.rpow_sub hn0, Real.rpow_one]
  ring

theorem log_le_treeCount (q b : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Real.log (n / ε) ≤ treeCount q b n ε := by
  have hL : 0 ≤ Real.log n := by linarith only [log_two_le hn, log_two_bound]
  have h1 : 0 ≤ (n : ℝ) * (Real.log n / n) ^ Real.logb b ((q : ℝ) ^ 2) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (div_nonneg hL (Nat.cast_nonneg n)) _)
  unfold treeCount
  linarith only [h1]

theorem treeCount_half (q b : ℕ) (hn : 2 ≤ n) (hε : 0 < ε) :
    treeCount q b n (ε / 2) = treeCount q b n ε + Real.log 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (n : ℝ) / (ε / 2) = n / ε * 2 := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  unfold treeCount
  rw [e, Real.log_mul (div_pos hn0 hε).ne' two_ne_zero, add_assoc]

/-- Diameter and error together, for `b ≥ 2`. -/
theorem diam_add_le (D : IsDaryTree b H root par ht) (hb : 2 ≤ b) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((daryGraph root par).diam : ℝ) + Real.log (1 / ε) ≤ 5 * Real.log ((n : ℝ) / ε) := by
  have h1 := diam_le_log D hb
  have h2 := log_le hn hε hε1
  have h3 := log_split hn hε
  have h4 := log_two_le hn
  linarith only [h1, h2, h3, h4, log_two_bound]

theorem diamSweepsC_nonneg (hq : 2 ≤ q) : 0 ≤ diamSweepsC q := by
  obtain ⟨h1, -, h3, h4⟩ := mcLm_facts hq
  have hΩ1 : 1 ≤ omegaDeg (mcLm q) (q ^ 2) := by
    rw [h4]
    linarith only [sq_nonneg (q : ℝ)]
  have hΔ : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q) 2
  have hρ : 0 < rhoW q (mcLm q) (q ^ 2) (omegaDeg (mcLm q) (q ^ 2)) := by
    have := cU_pos q (mcLm q) h3
    have := m0U_pos q (mcLm q) h3
    have : 0 < mcLm q := by linarith only [h1]
    have : 0 < omegaDeg (mcLm q) (q ^ 2) := by linarith only [hΩ1]
    unfold rhoW
    positivity
  have hl1 := Real.log_nonneg h1
  have hl2 := Real.log_nonneg hΩ1
  unfold diamSweepsC
  exact add_nonneg (div_nonneg (by linarith only [hl1, hl2, sq_nonneg (q : ℝ)]) hρ.le)
    (by linarith only [sq_nonneg (q : ℝ)])

/-- Every gate of a list of sweeps is on an edge of the graph. -/
theorem adj_of_tiled {G : SimpleGraph (Fin n)} {R M : ℕ} {S : Fin M → Edge n}
    (h : Tiled R (FiresOnce G) (List.ofFn S)) (i : Fin M) : G.Adj (S i).1.1 (S i).1.2 := by
  obtain ⟨Bw, hBw, hlist⟩ := h
  have h1 : S i ∈ (List.ofFn Bw).flatten := hlist ▸ List.mem_ofFn.2 ⟨i, rfl⟩
  obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 h1
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hl
  exact (hBw k).1 _ hil

/-- The count of sweeps from the diameter, on the tree. -/
theorem diamCount_le (D : IsDaryTree b H root par ht) (hq : 2 ≤ q) (hb : q ^ 2 < b) (hn : 2 ≤ n) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : diamCount q (b + 1) (daryGraph root par) ε ≤ 4 * treeCount q b n ε := by
  have hΔ : ¬ b + 1 ≤ q ^ 2 + 1 := not_le.2 (Nat.add_lt_add_right hb 1)
  obtain ⟨ha0, ha1⟩ := exponent_bounds hq hb
  have h3 : diamCount q (b + 1) (daryGraph root par) ε =
      ((daryGraph root par).diam : ℝ) ^ Real.logb b ((q : ℝ) ^ 2) * (n : ℝ) ^ (1 - Real.logb b ((q : ℝ) ^ 2)) +
        Real.log (n / ε) := by
    unfold diamCount diamAlpha
    rw [ite_eq_right hΔ, pathAlpha_succ]
  rw [h3, treeCount_eq q b hn ε]
  generalize Real.logb b ((q : ℝ) ^ 2) = a at ha0 ha1 ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 ≤ Real.log n := by linarith only [log_two_le hn, log_two_bound]
  have h1 : ((daryGraph root par).diam : ℝ) ^ a ≤ 4 * Real.log n ^ a := by
    calc ((daryGraph root par).diam : ℝ) ^ a ≤ (4 * Real.log n) ^ a :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (diam_le_log D (two_le_of_lt hq hb)) ha0.le
      _ = (4 : ℝ) ^ a * Real.log n ^ a := Real.mul_rpow (by norm_num) hL
      _ ≤ 4 * Real.log n ^ a := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL a)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1.le).trans_eq (Real.rpow_one 4)
  have h5 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le (1 - a))
  have h6 : 0 ≤ Real.log ((n : ℝ) / ε) := hL.trans (log_le hn hε hε1)
  linarith only [h5, h6]

end Count

/-! ## Random edges: blocks that contain every edge -/

section Blocks

variable {n q : ℕ}

/-- Comparison of two weighted sums over events. -/
theorem weight_le_of_imp {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {p p' : ι → Prop}
    {_ : DecidablePred p} {_ : DecidablePred p'} (h : ∀ i, w i ≠ 0 → p i → p' i) :
    ∑ i ∈ univ.filter p, w i ≤ ∑ i ∈ univ.filter p', w i := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · by_cases h0 : w i = 0
    · simp [h0]
    · exact le_of_eq ((ite_eq_left hp).trans (ite_eq_left (h i h0 hp)).symm)
  · rw [ite_eq_right hp]
    split_ifs
    · exact hw i
    · exact le_rfl

theorem sum_avoid (w : Edge n → ℝ) (hw : ∑ e, w e = 1) {j j' : Edge n} (h : j ≠ j') :
    ∑ e, w e * (if e = j ∨ e = j' then (0 : ℝ) else 1) = 1 - (w j + w j') := by
  have e1 : ∀ e, w e * (if e = j ∨ e = j' then (0 : ℝ) else 1) =
      w e - ((if e = j then w e else 0) + (if e = j' then w e else 0)) := fun e => by
    by_cases h1 : e = j
    · rw [h1]
      simp [h]
    · by_cases h2 : e = j'
      · rw [h2]
        simp [h.symm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hw]
  simp

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Among `τ ≥ E log (32 E)` random edges a given edge is missing with probability at most `1/(32 E)`. -/
theorem miss_edge (hn : 2 ≤ n) (hG : G.Connected) {τ : ℕ} (hτ : (reE G : ℝ) * Real.log (32 * reE G) ≤ τ)
    {j : Edge n} (hj : G.Adj j.1.1 j.1.2)
    [DecidablePred fun B : Fin τ → Edge n => ∀ t, ¬ (B t = j ∨ B t = edgeSwap j)] :
    ∑ B ∈ univ.filter (fun B : Fin τ → Edge n => ∀ t, ¬ (B t = j ∨ B t = edgeSwap j)), schedWeight (reW G) B ≤
      1 / (32 * reE G) := by
  obtain ⟨h0, h1, -⟩ := reW_isSampling hn hG
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hG
  have hsw : ∀ B : Fin τ → Edge n, 0 ≤ schedWeight (reW G) B := fun B => schedWeight_nonneg (reW G) h0 B
  have hjj : j ≠ edgeSwap j := fun h => j.2 (congrArg (fun e : Edge n => e.1.1) h)
  have hp := reW_add_swap hj
  have e1 : ∑ B ∈ univ.filter (fun B : Fin τ → Edge n => ∀ t, ¬ (B t = j ∨ B t = edgeSwap j)),
      schedWeight (reW G) B ≤ ∑ B : Fin τ → Edge n, schedWeight (reW G) B *
        ∏ t, (if B t = j ∨ B t = edgeSwap j then (0 : ℝ) else 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases h : ∀ t, ¬ (B t = j ∨ B t = edgeSwap j)
    · have hp1 : ∏ t, (if B t = j ∨ B t = edgeSwap j then (0 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun t _ => ite_eq_right (h t)
      refine le_of_eq ?_
      rw [ite_eq_left h, hp1, mul_one]
    · rw [ite_eq_right h]
      exact mul_nonneg (hsw B) (Finset.prod_nonneg fun t _ => by split_ifs <;> norm_num)
  have e2 : ∑ B : Fin τ → Edge n, schedWeight (reW G) B *
        ∏ t, (if B t = j ∨ B t = edgeSwap j then (0 : ℝ) else 1) =
      ∏ _t : Fin τ, ∑ e, reW G e * (if e = j ∨ e = edgeSwap j then (0 : ℝ) else 1) :=
    sum_schedWeight_mul_prod (reW G) fun _ e => if e = j ∨ e = edgeSwap j then (0 : ℝ) else 1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_avoid (reW G) h1 hjj] at e2
  have e3 : 0 ≤ 1 - (reW G j + reW G (edgeSwap j)) := by
    rw [← sum_avoid (reW G) h1 hjj]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (h0 e) (by split_ifs <;> norm_num)
  have e4 : 1 - (reW G j + reW G (edgeSwap j)) ≤ Real.exp (-(1 / (reE G : ℝ))) := by
    have h2 := Real.add_one_le_exp (-(1 / (reE G : ℝ)))
    linarith only [h2, hp]
  have e5 : Real.log (32 * reE G) ≤ τ * (1 / (reE G : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hE, mul_comm]
    exact hτ
  have e6 : (τ : ℝ) * -(1 / (reE G : ℝ)) ≤ -Real.log (32 * reE G) := by
    rw [mul_neg]
    exact neg_le_neg e5
  have hE32 : (0 : ℝ) < 32 * reE G := mul_pos (by norm_num) hE
  refine e1.trans ?_
  rw [e2]
  calc (1 - (reW G j + reW G (edgeSwap j))) ^ τ ≤ Real.exp (-(1 / (reE G : ℝ))) ^ τ := pow_le_pow_left₀ e3 e4 τ
    _ = Real.exp (τ * -(1 / (reE G : ℝ))) := (Real.exp_nat_mul _ τ).symm
    _ ≤ Real.exp (-Real.log (32 * reE G)) := Real.exp_le_exp.2 e6
    _ = 1 / (32 * reE G) := by rw [Real.exp_neg, Real.exp_log hE32, one_div]

/-- Among `τ ≥ E log (32 E)` random edges some edge of `G` is missing with probability at most `1/16`. -/
theorem miss_prob (hn : 2 ≤ n) (hG : G.Connected) {τ : ℕ} (hτ : (reE G : ℝ) * Real.log (32 * reE G) ≤ τ)
    [DecidablePred fun B : Fin τ → Edge n => ¬ CoversG G (List.ofFn B)] :
    ∑ B ∈ univ.filter (fun B : Fin τ → Edge n => ¬ CoversG G (List.ofFn B)), schedWeight (reW G) B ≤ 1 / 16 := by
  classical
  obtain ⟨h0, h1, -⟩ := reW_isSampling hn hG
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hG
  have hsw : ∀ B : Fin τ → Edge n, 0 ≤ schedWeight (reW G) B := fun B => schedWeight_nonneg (reW G) h0 B
  have hU := prob_exists_le (schedWeight (reW G)) hsw (univ.filter fun j : Edge n => G.Adj j.1.1 j.1.2)
    (fun (j : Edge n) (B : Fin τ → Edge n) => ∀ t, ¬ (B t = j ∨ B t = edgeSwap j))
  refine (weight_le_of_imp (schedWeight (reW G)) hsw ?_).trans (hU.trans ?_)
  · intro B _ hB
    by_contra hno
    refine hB fun x y hxy => ?_
    by_contra hne
    refine hno ⟨⟨(x, y), hxy.ne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩, fun t ht => ?_⟩
    refine hne ⟨B t, List.mem_ofFn.2 ⟨t, rfl⟩, ?_⟩
    rcases ht with h | h
    · exact (congrArg edgeSym h).trans rfl
    · exact (congrArg edgeSym h).trans (show s(y, x) = s(x, y) from Sym2.eq_swap)
  · have hone : ∀ j ∈ univ.filter (fun j : Edge n => G.Adj j.1.1 j.1.2),
        ∑ B ∈ univ.filter (fun B : Fin τ → Edge n => ∀ t, ¬ (B t = j ∨ B t = edgeSwap j)), schedWeight (reW G) B ≤
          1 / (32 * (reE G : ℝ)) := fun j hj => miss_edge hn hG hτ (Finset.mem_filter.1 hj).2
    refine (Finset.sum_le_sum (g := fun _ => 1 / (32 * (reE G : ℝ))) fun j hj => ?_).trans ?_
    · refine (weight_le_of_imp (schedWeight (reW G)) hsw ?_).trans (hone j hj)
      exact fun _ _ h => h
    have hE32 : (32 : ℝ) * reE G ≠ 0 := (mul_pos (by norm_num) hE).ne'
    rw [Finset.sum_const, reCard_filter_adj, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one_div]
    refine le_of_eq ?_
    rw [div_eq_div_iff hE32 (by norm_num)]
    ring

/-- **Random edges from sweeps.** Suppose that every circuit on the edges of a connected graph with `R` disjoint windows
that contain every edge is a strong design with error `δ`. Cut `T ≥ m τ` random edges into `m ≥ 2 R` blocks of length
`τ ≥ E log (32 E)`. Then the random circuit is a strong design with error `δ + 2^(−m)`. -/
theorem strong_of_windows (hn : 2 ≤ n) (hG : G.Connected) {k R m τ T : ℕ} {δ ε : ℝ} (hδ : 0 ≤ δ) (hRm : 2 * R ≤ m)
    (hτ : (reE G : ℝ) * Real.log (32 * reE G) ≤ τ) (hT : m * τ ≤ T) (hm : (1 / 2 : ℝ) ^ m ≤ ε - δ)
    (hD : ∀ S : Fin T → Edge n, (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) →
      IsStrongDesign (circuitLaw q S) k δ) :
    IsStrongDesign (randomEdgeLaw q (reW G) T) k ε := by
  classical
  obtain ⟨h0, h1, hadj⟩ := reW_isSampling hn hG
  have hsw : ∀ S : Fin T → Edge n, 0 ≤ schedWeight (reW G) S := fun S => schedWeight_nonneg (reW G) h0 S
  have hsw' : ∀ B : Fin (m * τ) → Edge n, 0 ≤ schedWeight (reW G) B := fun B => schedWeight_nonneg (reW G) h0 B
  have hsw'' : ∀ B : Fin τ → Edge n, 0 ≤ schedWeight (reW G) B := fun B => schedWeight_nonneg (reW G) h0 B
  have i1 : ∀ S : Fin T → Edge n, schedWeight (reW G) S ≠ 0 →
      ¬ ((∀ i, G.Adj (S i).1.1 (S i).1.2) ∧ HasWindows S R (CoversG G)) →
      ¬ HasWindowsL (((List.ofFn S).drop 0).take (m * τ)) R (CoversG G) := by
    intro S hne hgood hW
    refine hgood ⟨fun i => ?_, ?_⟩
    · have h2 : ∏ t, reW G (S t) ≠ 0 := hne
      exact hadj (S i) (Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i))
    · have h3 := hasWindowsL_append hW ((List.ofFn S).drop (m * τ))
      rw [List.drop_zero, List.take_append_drop] at h3
      exact h3
  have i2 : ∀ B : Fin (m * τ) → Edge n, schedWeight (reW G) B ≠ 0 → ¬ HasWindowsL (List.ofFn B) R (CoversG G) →
      ¬ HasWindows B R (CoversG G) := fun _ _ h => h
  have s2 := prob_drop_take (reW G) h1 0 (m * τ) (by omega : 0 + m * τ ≤ T)
    (fun l : List (Edge n) => ¬ HasWindowsL l R (CoversG G))
  have s4 := prob_not_hasWindows_le (reW G) h0 h1 (τ := τ) hRm (CoversG G) (by
    refine (weight_le_of_imp (schedWeight (reW G)) hsw'' ?_).trans (miss_prob hn hG hτ)
    exact fun _ _ h => h)
  have key := sErrLe_mix (q := q) (fun S : Fin T → Edge n => schedWeight (reW G) S) hsw (sum_schedWeight _ T h1)
    (fun S : Fin T → Edge n => (⟨T, S⟩ : Σ L, Fin L → Edge n))
    (fun S => (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧ HasWindows S R (CoversG G)) hδ
    (fun S hS => (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S k δ).1 (hD S hS.1 hS.2))
    ((weight_le_of_imp (schedWeight (reW G)) hsw i1).trans
      (s2.le.trans ((weight_le_of_imp (schedWeight (reW G)) hsw' i2).trans s4)))
  exact (ApproxDesign.isStrongDesign_reW_iff hn hG T k ε).2 (sErrLe_mono key (by linarith only [hm]))

end Blocks

/-! ## Random edges as a random schedule -/

section Schedule

variable {n q k T : ℕ} {w : Edge n → ℝ} {ε : ℝ}

theorem randLaw_randomEdges (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) :
    randLaw q (randomEdges w h0 h1 T) = iidLawW n q w T := by
  funext f
  show (RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))).mean (fun S => lawAvg (q := q) S.get f) = _
  rw [StrongDesign.Boundary.mean_concat_edgeBlock]
  simp only [lawAvg_get_ofFn]
  rfl

theorem weak_randomEdges (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (h : IsWeakDesign (randomEdgeLaw q w T) k ε) :
    IsWeakDesign (scheduleLaw q (randomEdges w h0 h1 T)) k ε := by
  rw [← ApproxDesign.scheduleLaw_iidSchedule w h0 h1 T, ApproxDesign.isWeakDesign_scheduleLaw_iff,
    randLaw_iidSchedule] at h
  rw [ApproxDesign.isWeakDesign_scheduleLaw_iff, randLaw_randomEdges]
  exact h

end Schedule

end TreeTable

/-! ## Proofs: sweeps -/

/-- **Sweeps of a tree, weak relative error.** -/
theorem treeSweepsRelative : TreeSweepsRelative := by
  intro n q b H R M root par ht S ε hq hn D hS hε hε1
  refine ⟨fun hR => GraphTable.relative_of_tiled hq hn (daryGraph_connected D) hε hε1 hS hR, fun k hk hε2 h => ?_⟩
  have hw := h.isWeakDesign
  have hε4 : ε / 2 ≤ 1 / 4 := by linarith only [hε2]
  refine ⟨TreeTable.sweeps_lower D hq hn hk hε4 hS hw, fun hn3 => ?_⟩
  have h1 := TreeTable.sweeps_lower_error D hq hn3 hk hε4 hS hw
  have e : (n : ℝ) / (ε / 2) = 2 * n / ε := by rw [div_div_eq_mul_div, mul_comm (n : ℝ) 2]
  rwa [e] at h1

/-- **Sweeps of a tree, `b ≤ q²`, strong additive error.** -/
theorem treeSweepsStrong : TreeSweepsStrong := by
  intro n q b H R M root par ht S ε hq hn hb hbq D hS hε hε1
  have : NeZero q := ⟨by omega⟩
  classical
  refine ⟨fun hR => ?_, fun hbq' hR => ?_, fun k hk hε4 h => TreeTable.sweeps_lower D hq hn hk hε4 hS h.isWeakDesign⟩
  · refine Diam.sweeps_below hq le_rfl hn (daryGraph_connected D)
      (fun v => (daryGraph_degree D v).trans (Nat.add_le_add_right hbq 1)) hε hε1 S hS ?_
    rw [Diam.diamCount_of_le le_rfl]
    have h1 := TreeTable.diam_le_log D hb
    have h2 := TreeTable.log_le hn hε hε1
    have h3 : ((daryGraph root par).diam : ℝ) + Real.log ((n : ℝ) / ε) ≤ 5 * Real.log ((n : ℝ) / ε) := by
      linarith only [h1, h2]
    have hC : 0 ≤ Diam.diamC q (q ^ 2 + 1) := le_trans (by norm_num) (Diam.diamC_bound hq (q ^ 2 + 1))
    have h4 := mul_le_mul_of_nonneg_left h3 hC
    linarith only [h4, hR]
  · refine twoDesignDiamSweeps n q (daryGraph root par) ε M R S hq hn (daryGraph_connected D)
      (fun v => (daryGraph_degree D v).trans (Nat.succ_le_of_lt hbq')) hε hε1 (TreeTable.adj_of_tiled hS)
      (GraphTable.windows_of_tiled hS) ?_
    have h4 := mul_le_mul_of_nonneg_left (TreeTable.diam_add_le D hb hn hε hε1) (TreeTable.diamSweepsC_nonneg hq)
    linarith only [h4, hR]

/-- **Sweeps of a tree, `b > q²`, strong additive error.** -/
theorem treeSweepsPower : TreeSweepsPower := by
  intro n q b H R M root par ht S ε hq hb hn D hS hε hε1 hR
  have : NeZero q := ⟨by omega⟩
  classical
  have hΔ : q ^ 2 + 1 < b + 1 := Nat.add_lt_add_right hb 1
  refine Diam.windows_above hq hΔ hn (daryGraph_connected D) (fun v => daryGraph_degree D v) hε hε1 S
    (TreeTable.adj_of_tiled hS) (GraphTable.windows_of_tiled hS) ?_
  have hC : 0 ≤ Diam.pathC q (b + 1) := le_trans (by norm_num) (Diam.pathC_ge hq hΔ)
  have h4 := mul_le_mul_of_nonneg_left (TreeTable.diamCount_le D hq hb hn hε hε1) hC
  linarith only [h4, hR]

/-! ## Proofs: random edges -/

/-- **Random edges of a tree, `b < q²`, strong additive error.** -/
theorem treeRandomEdges : TreeRandomEdges := by
  refine ⟨?_, ?_⟩
  · intro n q b H T root par ht ε hq hn hb hbq D hε hε1 hT
    have : NeZero q := ⟨by omega⟩
    classical
    rw [← TreeTable.reW_daryGraph D hn]
    refine twoDesignDiam n q (daryGraph root par) ε T hq hn (daryGraph_connected D)
      (fun v => (daryGraph_degree D v).trans (Nat.succ_le_of_lt hbq)) hε hε1 (le_trans ?_ hT)
    have hS : 1 ≤ mcS q := (mcS_facts hq).2
    have h1 : (reE (daryGraph root par) : ℝ) ≤ n := by
      rw [TreeTable.reE_daryGraph D hn]
      linarith only []
    have hL2 := TreeTable.log_two_le hn
    have hL := TreeTable.log_two_bound
    have hle := TreeTable.log_le hn hε hε1
    have hdiam := TreeTable.diam_le_log D hb
    have hsplit := TreeTable.log_split hn hε
    have hdiam0 : (0 : ℝ) ≤ (daryGraph root par).diam := Nat.cast_nonneg _
    have h2 : ((daryGraph root par).diam : ℝ) + Real.log (1 / ε) ≤ 5 * Real.log ((n : ℝ) / ε) := by
      linarith only [hL2, hL, hle, hdiam, hsplit]
    have h20 : 0 ≤ ((daryGraph root par).diam : ℝ) + Real.log (1 / ε) := by
      linarith only [hle, hsplit, hdiam0]
    have h3 : (reE (daryGraph root par) : ℝ) * (((daryGraph root par).diam : ℝ) + Real.log (1 / ε)) ≤
        n * (5 * Real.log ((n : ℝ) / ε)) := mul_le_mul h1 h2 h20 (Nat.cast_nonneg n)
    have h4 : 0 ≤ ((q : ℝ) ^ 2 + 1) * mcS q := mul_nonneg (by positivity) (zero_le_one.trans hS)
    calc ((q : ℝ) ^ 2 + 1) * mcS q *
          ((reE (daryGraph root par) : ℝ) * (((daryGraph root par).diam : ℝ) + Real.log (1 / ε)))
        ≤ ((q : ℝ) ^ 2 + 1) * mcS q * (n * (5 * Real.log ((n : ℝ) / ε))) := mul_le_mul_of_nonneg_left h3 h4
      _ = 5 * ((q : ℝ) ^ 2 + 1) * mcS q * (n * Real.log ((n : ℝ) / ε)) := by ring
  · intro q η ε hq hη hε
    obtain ⟨n₀, h₀⟩ := randomEdgeAdditiveLowerSharp q η ε hq hη hε
    refine ⟨n₀, fun n k b H T root par ht hn₀ hn hk D h => ?_⟩
    have w0 : ∀ e : Edge n, 0 ≤ treeW root par e := treeW_nonneg
    have w1 := D.sum_treeW hn
    exact h₀ n k T (treeW root par) w0 w1 hn₀ hk (TreeTable.weak_randomEdges w0 w1 h)

/-- **Random edges of a tree, `b > q²`, strong additive error.** -/
theorem treeRandomEdgesPower : TreeRandomEdgesPower := by
  intro n q b H T root par ht ε hq hb hn D hε hε1 hT
  have : NeZero q := ⟨by omega⟩
  classical
  have hΔ : q ^ 2 + 1 < b + 1 := Nat.add_lt_add_right hb 1
  obtain ⟨C₀, hCdef⟩ : ∃ C₀ : ℝ, C₀ = 3 * Diam.pathC q (b + 1) := ⟨_, rfl⟩
  have hC₀ : 0 < C₀ := by
    rw [hCdef]
    linarith only [Diam.pathC_ge hq hΔ]
  have hconst : 336 * Diam.pathC q (b + 1) + 49 = 7 * (16 * C₀ + 7) := by
    rw [hCdef]
    ring
  rw [hconst] at hT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have hL := TreeTable.log_two_bound
  have hL2 := TreeTable.log_two_le hn
  have hle := TreeTable.log_le hn hε hε1
  have hY := TreeTable.log_le_treeCount q b hn ε
  have hhalf := TreeTable.treeCount_half q b hn hε
  have hcount := TreeTable.diamCount_le D hq hb hn (half_pos hε) (by linarith only [hε, hε1])
  rw [hhalf] at hcount
  generalize treeCount q b n ε = Y at hT hY hcount
  have hY0 : 69 / 100 ≤ Y := by linarith only [hL, hL2, hle, hY]
  have hCY : 0 ≤ C₀ * Y := mul_nonneg hC₀.le (by linarith only [hY0])
  -- the number `R` of windows
  obtain ⟨R, hR1, hR2⟩ := TreeTable.exists_ceil (show 0 ≤ 8 * (C₀ * Y) by linarith only [hCY])
  -- the further blocks for the error
  have hlogε0 : 0 ≤ Real.log (2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    linarith only [hε1]
  have hlogε : Real.log (2 / ε) ≤ Y :=
    (Real.log_le_log (div_pos two_pos hε) (div_le_div_of_nonneg_right hn2 hε.le)).trans hY
  obtain ⟨r, hr1, hr2⟩ := TreeTable.exists_ceil (show 0 ≤ 2 * Real.log (2 / ε) by linarith only [hlogε0])
  -- the length `τ` of a block
  have hE : (reE (daryGraph root par) : ℝ) = (n : ℝ) - 1 := TreeTable.reE_daryGraph D hn
  have hE1 : (1 : ℝ) ≤ reE (daryGraph root par) := by
    rw [hE]
    linarith only [hn2]
  have hEn : (reE (daryGraph root par) : ℝ) ≤ n := by
    rw [hE]
    linarith only []
  have hlogE0 : 0 ≤ Real.log (32 * reE (daryGraph root par)) := Real.log_nonneg (by linarith only [hE1])
  obtain ⟨τ, hτ1, hτ2⟩ := TreeTable.exists_ceil
    (mul_nonneg (zero_le_one.trans hE1) hlogE0)
  have hlog32 : Real.log (32 * (n : ℝ)) = 5 * Real.log 2 + Real.log n := by
    rw [Real.log_mul (by norm_num) hn0.ne', show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow,
      Nat.cast_ofNat]
  have hlogE : Real.log (32 * reE (daryGraph root par)) ≤ 6 * Real.log n := by
    have h1 : Real.log (32 * reE (daryGraph root par)) ≤ Real.log (32 * (n : ℝ)) :=
      Real.log_le_log (by linarith only [hE1]) (by linarith only [hEn])
    linarith only [h1, hlog32, hL2]
  have hnL : 1 ≤ (n : ℝ) * Real.log n := by
    have h1 := mul_le_mul hn2 (hL.trans hL2) (by norm_num) hn0.le
    linarith only [h1]
  have hτn : (τ : ℝ) ≤ 7 * (n * Real.log n) := by
    have h1 := mul_le_mul hEn hlogE hlogE0 hn0.le
    linarith only [h1, hτ2, hnL]
  have hmY : ((2 * R + r : ℕ) : ℝ) ≤ (16 * C₀ + 7) * Y := by
    push_cast
    linarith only [hR2, hr2, hlogε, hY0]
  rw [← TreeTable.reW_daryGraph D hn]
  refine TreeTable.strong_of_windows (R := R) (m := 2 * R + r) (τ := τ) (δ := ε / 2) hn (daryGraph_connected D)
    (half_pos hε).le (Nat.le_add_right _ _) hτ1 ?_ ?_ ?_
  · have h1 : ((2 * R + r : ℕ) : ℝ) * (τ : ℝ) ≤ (16 * C₀ + 7) * Y * (7 * (n * Real.log n)) :=
      mul_le_mul hmY hτn (Nat.cast_nonneg τ) (mul_nonneg (by linarith only [hC₀]) (by linarith only [hY0]))
    have h2 : (16 * C₀ + 7) * Y * (7 * (n * Real.log n)) = 7 * (16 * C₀ + 7) * (n * Real.log n * Y) := by ring
    have h3 : ((2 * R + r : ℕ) : ℝ) * (τ : ℝ) ≤ T := (h1.trans_eq h2).trans hT
    exact_mod_cast h3
  · refine (TreeTable.half_pow_le (half_pos hε) ?_).trans (by linarith only [])
    rw [one_div_div]
    push_cast
    have h1 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    linarith only [h1, hr1]
  · intro S hadj hW
    refine Diam.windows_above hq hΔ hn (daryGraph_connected D) (fun v => daryGraph_degree D v)
      (half_pos hε) (by linarith only [hε, hε1]) S hadj hW ?_
    rw [← hCdef]
    have h1 : diamCount q (b + 1) (daryGraph root par) (ε / 2) ≤ 8 * Y := by
      linarith only [hcount, hL2, hle, hY]
    have h2 := mul_le_mul_of_nonneg_left h1 hC₀.le
    linarith only [h2, hR1]

/-- **Random edges of a tree, `b > q²`, as a power of `n`.** -/
theorem treeRandomEdgesPowerLog : TreeRandomEdgesPowerLog := by
  intro n q b H T root par ht ε hq hb hn D hε hε1 hT
  refine treeRandomEdgesPower n q b H T root par ht ε hq hb hn D hε hε1 (le_trans ?_ hT)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 336 * Diam.pathC q (b + 1) + 49 := ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    linarith only [Diam.pathC_ge hq (Nat.add_lt_add_right hb 1)]
  have hC3 : 1008 * Diam.pathC q (b + 1) + 147 = 3 * C := by
    rw [hCdef]
    ring
  rw [← hCdef, hC3]
  obtain ⟨ha0, ha1⟩ := TreeTable.exponent_bounds hq hb
  rw [TreeTable.treeCount_eq q b hn ε]
  generalize Real.logb b ((q : ℝ) ^ 2) = a at ha0 ha1 ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hL := TreeTable.log_two_bound
  have hL2 := TreeTable.log_two_le hn
  have hle := TreeTable.log_le hn hε hε1
  have hL0 : 0 ≤ Real.log n := by linarith only [hL, hL2]
  have hN : 1 ≤ (n : ℝ) ^ (1 - a) := Real.one_le_rpow hn1 (by linarith only [ha1])
  have hpow : (n : ℝ) ^ (2 - a) = n * (n : ℝ) ^ (1 - a) := by
    rw [show 2 - a = 1 + (1 - a) by ring, Real.rpow_add hn0, Real.rpow_one]
  rw [hpow]
  generalize (n : ℝ) ^ (1 - a) = N at hN ⊢
  generalize Real.log ((n : ℝ) / ε) = l at hle ⊢
  have hl0 : 0 ≤ l := hL0.trans hle
  have hLa : Real.log n ^ a ≤ 2 * l := by
    rcases le_total 1 (Real.log n) with h1 | h1
    · have h2 : Real.log n ^ a ≤ Real.log n :=
        (Real.rpow_le_rpow_of_exponent_le h1 ha1.le).trans_eq (Real.rpow_one _)
      linarith only [h2, hle, hl0]
    · have h2 : Real.log n ^ a ≤ 1 := Real.rpow_le_one hL0 h1 ha0.le
      linarith only [h2, hL, hL2, hle]
  have h1 : Real.log n ^ a * N + l ≤ 3 * (l * N) := by
    have h2 := mul_le_mul_of_nonneg_right hLa (zero_le_one.trans hN)
    have h3 := mul_le_mul_of_nonneg_left hN hl0
    linarith only [h2, h3]
  have h2 : 0 ≤ Real.log n ^ a * N + l :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hL0 a) (zero_le_one.trans hN)) hl0
  have h3 : (n : ℝ) * Real.log n ≤ n * l := mul_le_mul_of_nonneg_left hle hn0.le
  have h4 := mul_le_mul h3 h1 h2 (mul_nonneg hn0.le hl0)
  calc C * (n * Real.log n * (Real.log n ^ a * N + l)) ≤ C * (n * l * (3 * (l * N))) :=
        mul_le_mul_of_nonneg_left h4 hC.le
    _ = 3 * C * (n * N * l ^ 2) := by ring

/-- **Random edges of a tree of moderate degree.** -/
theorem treeRandomEdgesModerate : TreeRandomEdgesModerate := by
  intro q b hq hb hcase
  obtain ⟨C, hC, a, h⟩ := strongDesignTreeModerate q b hq hb hcase
  refine ⟨C * (2 * 4 ^ a), by positivity, a + 2, fun n H T root par ht ε hn D hε hε1 hT => ?_⟩
  have : NeZero q := ⟨by omega⟩
  refine h n H root par ht D (TreeTable.one_le_height D hn) ε hε hε1 T (le_trans ?_ hT)
  have hL := TreeTable.log_two_bound
  have hL2 := TreeTable.log_two_le hn
  have hle := TreeTable.log_le hn hε hε1
  have hHn := TreeTable.height_le D hb
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  generalize Real.log ((n : ℝ) / ε) = l at hle ⊢
  have hl0 : 0 ≤ l := by linarith only [hL, hL2, hle]
  have hHl : (H : ℝ) ≤ 2 * l := by linarith only [hHn, hle]
  have hlog0 : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg (by linarith only [hH0])
  have hlog : Real.log ((H : ℝ) + 2) ≤ 4 * l := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (H : ℝ) + 2 by linarith only [hH0])
    linarith only [h1, hHl, hL, hL2, hle]
  have h1 : Real.log ((H : ℝ) + 2) ^ a ≤ (4 * l) ^ a := pow_le_pow_left₀ hlog0 hlog a
  have h2 : (H : ℝ) * Real.log ((H : ℝ) + 2) ^ a ≤ 2 * l * (4 * l) ^ a :=
    mul_le_mul hHl h1 (pow_nonneg hlog0 a) (by linarith only [hl0])
  calc C * n * H * Real.log ((H : ℝ) + 2) ^ a * l = C * n * l * (H * Real.log ((H : ℝ) + 2) ^ a) := by ring
    _ ≤ C * n * l * (2 * l * (4 * l) ^ a) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg n)) hl0)
    _ = C * (2 * 4 ^ a) * (n * l ^ (a + 2)) := by
        rw [mul_pow]
        ring

/-- `n/(4 q²)` is at most the block length in `TreeDesignLower`. -/
private theorem floor_ge {n q : ℕ} (hq : 2 ≤ q) (hn : 16 * (q : ℝ) ^ 4 ≤ n) :
    (n : ℝ) / (4 * (q : ℝ) ^ 2) ≤ (⌊((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2)⌋₊ : ℝ) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqr]
  have e4 : (q : ℝ) ^ 4 = (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
  rw [e4] at hn
  unfold coefP
  generalize (q : ℝ) ^ 2 = Q at hQ hn ⊢
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hc0 : 0 < Q / (Q + 1) := div_pos hQ0 (by linarith only [hQ0])
  have hc1 : Q / (Q + 1) ≤ 1 := (div_le_one (by linarith only [hQ0])).2 (by linarith only [])
  have hd : 0 < 2 * (Q / (Q + 1)) * Q := mul_pos (mul_pos two_pos hc0) hQ0
  have hd1 : 2 * (Q / (Q + 1)) * Q ≤ 2 * Q := mul_le_mul_of_nonneg_right (by linarith only [hc1]) hQ0.le
  have hnQ : 64 * Q ≤ n := by
    have h1 := mul_le_mul_of_nonneg_right hQ hQ0.le
    linarith only [h1, hn]
  have hY0 : 0 ≤ (n : ℝ) / (4 * Q) + 1 := add_nonneg (div_nonneg (Nat.cast_nonneg n) (by linarith only [hQ0])) zero_le_one
  have h1 : (n : ℝ) / (4 * Q) + 1 ≤ ((n : ℝ) - 1) / (2 * (Q / (Q + 1)) * Q) := by
    rw [le_div_iff₀ hd]
    refine (mul_le_mul_of_nonneg_left hd1 hY0).trans ?_
    have e : (n : ℝ) / (4 * Q) * (4 * Q) = n := div_mul_cancel₀ _ (by linarith only [hQ0] : (0 : ℝ) < 4 * Q).ne'
    linarith only [e, hnQ, hQ]
  have h2 := Nat.sub_one_lt_floor (((n : ℝ) - 1) / (2 * (Q / (Q + 1)) * Q))
  linarith only [h1, h2]

/-- **Random edges of a tree of large degree are slow.** -/
theorem treeRandomEdgesSlow : TreeRandomEdgesSlow := by
  intro q b hq hb
  have : NeZero q := ⟨by omega⟩
  have hq4 : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
  have hb2 : 2 ≤ b := by omega
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsb : 0 < Real.sqrt (Real.log b) := Real.sqrt_pos.2 hlogb
  refine ⟨Real.log 2 / (4 * Real.sqrt (Real.log b)), div_pos hlog2 (mul_pos four_pos hsb), fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 - ε) / 2 by linarith only [hε])
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨max (4 * m + 8) ((16 * q ^ 4) * (16 * q ^ 4)), fun n H T root par ht D hH hT k hk hdes => ?_⟩
  have hH1 : 4 * m + 8 ≤ H := (le_max_left _ _).trans hH
  have hH2 : (16 * q ^ 4) * (16 * q ^ 4) ≤ H := (le_max_right _ _).trans hH
  obtain ⟨ℓ, hℓq, hℓ1, hℓ2⟩ : ∃ ℓ : ℕ, 16 * q ^ 4 ≤ ℓ ∧ ℓ * ℓ ≤ H ∧ H < (ℓ + 1) * (ℓ + 1) :=
    ⟨Nat.sqrt H, Nat.le_sqrt.2 hH2, Nat.sqrt_le H, Nat.lt_succ_sqrt H⟩
  have hℓ3 : 2 ≤ ℓ := by omega
  have hdepth : ℓ * (ℓ + 1) / 2 + (m + 1) ≤ H := by
    have h2 : 2 * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hℓ3
    have h3 : ℓ * (ℓ + 1) = ℓ * ℓ + ℓ := by ring
    rw [h3]
    generalize ℓ * ℓ = s at h2 hℓ1 ⊢
    omega
  have hn : 2 ≤ n := D.two_le_card hb2 (by omega)
  have hqn : 16 * q ^ 4 ≤ n := by
    have h1 : ℓ ≤ ℓ * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
    have h2 : H < 2 ^ H := Nat.lt_two_pow_self
    exact hℓq.trans (h1.trans (hℓ1.trans (h2.le.trans (TreeTable.two_pow_le D hb2))))
  have hF := floor_ge hq (show 16 * (q : ℝ) ^ 4 ≤ n by exact_mod_cast hqn)
  have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  -- the exponent
  have hsqrt : Real.sqrt (Real.log n) ≤ ((ℓ : ℝ) + 1) * Real.sqrt (Real.log b) := by
    have h1 : (H : ℝ) + 1 ≤ ((ℓ : ℝ) + 1) ^ 2 := by
      have h0 : H + 1 ≤ (ℓ + 1) * (ℓ + 1) := hℓ2
      rw [sq]
      exact_mod_cast h0
    have h2 : Real.log n ≤ ((ℓ : ℝ) + 1) ^ 2 * Real.log b :=
      (TreeTable.log_le_height D hb2).trans (mul_le_mul_of_nonneg_right h1 hlogb.le)
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hℓr])]
  have hexp : Real.log 2 / (4 * Real.sqrt (Real.log b)) * Real.sqrt (Real.log n) ≤ (ℓ : ℝ) / 2 * Real.log 2 := by
    refine (mul_le_mul_of_nonneg_left hsqrt (div_pos hlog2 (mul_pos four_pos hsb)).le).trans ?_
    have e : Real.log 2 / (4 * Real.sqrt (Real.log b)) * (((ℓ : ℝ) + 1) * Real.sqrt (Real.log b)) =
        ((ℓ : ℝ) + 1) / 4 * Real.log 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff (mul_pos four_pos hsb).ne']
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith only [hℓr]) hlog2.le
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp ((ℓ : ℝ) / 2 * Real.log 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hEE : E * E = 2 ^ ℓ := by
    rw [hE, ← Real.exp_add, show (ℓ : ℝ) / 2 * Real.log 2 + (ℓ : ℝ) / 2 * Real.log 2 = ℓ * Real.log 2 by ring,
      Real.exp_nat_mul, Real.exp_log two_pos]
  have hQE : 4 * (q : ℝ) ^ 2 ≤ E := by
    by_contra h
    have h1 := not_le.1 h
    have h2 : E * E < 4 * (q : ℝ) ^ 2 * (4 * (q : ℝ) ^ 2) :=
      (mul_lt_mul_of_pos_left h1 hE0).trans_le (mul_le_mul_of_nonneg_right h1.le (hE0.trans h1).le)
    have h3 : 16 * (q : ℝ) ^ 4 ≤ 2 ^ ℓ := by
      exact_mod_cast hℓq.trans (Nat.lt_two_pow_self : ℓ < 2 ^ ℓ).le
    have h4 : 4 * (q : ℝ) ^ 2 * (4 * (q : ℝ) ^ 2) = 16 * (q : ℝ) ^ 4 := by ring
    rw [hEE, h4] at h2
    exact absurd h3 (not_le.2 h2)
  have hTF : T ≤ 2 ^ ℓ * ⌊((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2)⌋₊ := by
    have hQ0 : (0 : ℝ) < 4 * (q : ℝ) ^ 2 := by positivity
    have h1 : (T : ℝ) ≤ n * E := by
      refine hT.trans (mul_le_mul_of_nonneg_left ?_ hn0.le)
      rw [hE]
      exact Real.exp_le_exp.2 hexp
    have h2 : (n : ℝ) * E = n / (4 * (q : ℝ) ^ 2) * (4 * (q : ℝ) ^ 2 * E) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hQ0.ne']
    have h3 : (n : ℝ) / (4 * (q : ℝ) ^ 2) * (4 * (q : ℝ) ^ 2 * E) ≤ n / (4 * (q : ℝ) ^ 2) * (E * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQE hE0.le) (div_pos hn0 hQ0).le
    have h4 := mul_le_mul_of_nonneg_right hF (mul_pos hE0 hE0).le
    have h5 := h1.trans (h2.le.trans (h3.trans h4))
    rw [hEE, mul_comm] at h5
    exact_mod_cast h5
  -- the experiment
  obtain ⟨x, hx⟩ := treeDesignLower n q b H root par ht D hq hb ℓ (m + 1) (by omega) hdepth T hTF
    Query.fwd Query.adj (by decide)
  have w0 : ∀ e : Edge n, 0 ≤ treeW root par e := treeW_nonneg
  have w1 := D.sum_treeW hn
  have hS := (ApproxDesign.isStrongDesign_randomEdgeLaw_iff w0 w1 T 2 ε).1 (hdes.of_le hk)
  have h2 := (sErrLe_iidLawW_two_iff w0 w1).1 hS Query.fwd Query.adj (Reg n q) x
  have h3 : 2 / (q : ℝ) ^ (2 * (m + 1)) ≤ 2 * (1 / 2) ^ m := by
    have h4 : (2 : ℝ) ^ m ≤ (q : ℝ) ^ (2 * (m + 1)) := by
      have h5 : 2 ^ m ≤ q ^ (2 * (m + 1)) :=
        (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hq _)
      exact_mod_cast h5
    have h6 : (0 : ℝ) < 2 ^ m := by positivity
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (h6.trans_le h4) h6]
    exact mul_le_mul_of_nonneg_left h4 two_pos.le
  linarith only [hx, h2, h3, hm]

/-! ## Proof: the two regimes -/

/-- **Two regimes of the branching number**, for qubits. -/
theorem treeTransition : TreeTransition := by
  refine ⟨?_, fun b hb => ?_, fun b hb hb2 => ?_, fun b hb => ?_⟩
  · have h18 : 18 ≤ Diam.diamC 2 (2 ^ 2 + 1) := Diam.diamC_bound le_rfl (2 ^ 2 + 1)
    refine ⟨15 * Diam.diamC 2 (2 ^ 2 + 1), mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) h18), ?_⟩
    intro n b H R M root par ht S ε hn hb hb4 D hS hε hε1 hR
    exact (treeSweepsStrong n 2 b H R M root par ht S ε le_rfl hn hb (hb4.trans (by norm_num)) D hS hε hε1).1 hR
  · obtain ⟨c, hc, h⟩ := TreeSlow.treeSlowDesign b hb
    refine ⟨c, hc, fun ε hε => ?_⟩
    obtain ⟨H₀, h₀⟩ := h ε hε
    refine ⟨H₀, fun n H root par ht D hH B hB N M S hS hN k hk => ?_⟩
    have hinf : List.ofFn S <:+: (List.replicate N B).flatten :=
      hS.subst (motive := fun l => List.ofFn S <:+: l) (List.infix_refl _)
    exact h₀ n H root par ht D hH B (TreeTable.isTreeSweep_of_firesOnce D hB) N M S hinf hN k hk
  · exact treeRandomEdgesModerate 2 b le_rfl hb (Or.inl ⟨rfl, hb2⟩)
  · exact treeRandomEdgesSlow 2 b le_rfl (le_trans (by norm_num) hb)

end StrongKDesign

end
