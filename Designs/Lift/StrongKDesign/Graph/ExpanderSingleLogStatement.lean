import StrongKDesign.Graph.ExpanderDefs
import StrongKDesign.Rows.Statement
import StrongKDesign.Middle.PathGap
import StrongKDesign.MiddleArbPinchStatement
import StrongKDesign.ArbStatement

/-!
# Single-log strong `k`-designs on bounded-degree expanders for graph-window schedules: constants

Notes: `Notes/wip/witness/single_log_expander.md` (with its referee report and `errata.md`), `mixed_constant.md`
(Theorem M and its lemmas) and `expander_theorem.md` (Theorem B); the Lean form of the argument is section 2 of
`Notes/wip/witness/expander_blueprint.md` ("The mathematics in the form the Lean files prove"). This file imports only
Mathlib (through the Statement files `StrongKDesign/ExpanderDefs.lean`, `StrongKDesign/Rows/Statement.lean`,
`StrongKDesign/Middle/PathGap.lean`, `StrongKDesign/MiddleArbPinchStatement.lean`, `StrongKDesign/ArbStatement.lean`
and those they import) and is part of the audit surface. It holds the definitions that the general cell machinery
(`StrongKDesign/Cells/`, `StrongKDesign/RandomEdgeExp/`) uses. The headline Props `MiddleGraphGapS`,
`ExpanderGraphKGapS`, `ExpanderGraphKGapAll` and their window counts `sleRstar`, `sleRmid` are in
`Architectures/Expander/ExpanderSingleLogStatement.lean`; the proofs are in
`Architectures/Expander/ExpanderSingleLogFree.lean`.

A *graph window* of a graph `G` (`GraphWin G g`) is a `g`-sweep (`IsGSweep g`) in which every edge of `G` is a gate,
in either orientation. A schedule is counted in disjoint consecutive graph windows (`HasWindows`), extra gates allowed
before, between and after them. Every gate is an independent Haar gate on `U(q²)`; errors are in the half norm
(`SErrLe`). The only non-arithmetic assumption is `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`).

## Constants

With `P = ⌊k²/4⌋` (`sleP`), the sites are cut into cells of `m₀` or `m₀ + 1` sites, `m₀ = sleM0 q k d` the least
`m` with the cell condition `SleCellCond q k d m` (`2 ≤ m`, `2k ≤ q^m`, `32 P (m+1) d ≤ q^{2m}`,
`(8 ((m+1)d)² P)^P ≤ q^{2m}`), capped at the explicit `sleM0Bound k d`, at which the condition holds. With
`m₁ = m₀ + 1`, `d_c = m₁ d`, `x̄ = 2P/q^{2m₀}`, `κ = x̄/(1 − x̄)`, `1/t = q^{2m₁}`, `ω = 2P q²`:
* `sleCM q k d h Δ`: the constant of the static inequality (Theorem M), depending on `q, k, d, h, Δ` only;
* `sleNstar n q k g d h Δ θ = ⌈(1 + 2g² sleCM) arbLam⌉₊ + ⌊k/2⌋ · lvlN (lvlAc q k g Δ) k θ`: graph windows of the
  middle, with `arbLam n q k θ = log (4 k n log q / tmin)`;
* `sleEta n q k d Δ θ = min (sleEtaM) (etaLvl k θ)`: seed accuracy of the middle;
* `SleLarge n q k d Δ θ`: the large-system condition `m₀² ≤ n`, `2 m₁ S★ ≤ n`, `lvlS · lvlM ≤ n`, with
  `S★ = O(log n)`; it holds for all large `n`;
* `sleNmid = if SleLarge then min sleNstar NarbR else NarbR` and the matching accuracy `sleEtaMid`, for every `n`.

## Main definitions

* `GraphWin G g`: a graph window; `sleWallH d h`: its wall expansion.
* `sleCM`, `sleNstar`, `sleEta`, `SleLarge`, `sleNmid`, `sleEtaMid` and the other `sle*` constants.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The number of pairs removed by the levels, `P = ⌊k²/4⌋`. -/
def sleP (k : ℕ) : ℕ := k ^ 2 / 4

/-- Cell condition: `2 ≤ m`, `2k ≤ q^m`, `32 P (m+1) d ≤ q^{2m}`, `(8 ((m+1)d)² P)^P ≤ q^{2m}`. -/
def SleCellCond (q k d m : ℕ) : Prop :=
  2 ≤ m ∧ 2 * k ≤ q ^ m ∧ 32 * sleP k * (m + 1) * d ≤ q ^ (2 * m) ∧
    (8 * ((m + 1) * d) ^ 2 * sleP k) ^ sleP k ≤ q ^ (2 * m)

/-- An explicit size at which the cell condition holds for every `q ≥ 2`. -/
def sleM0Bound (k d : ℕ) : ℕ := 2 ^ (Nat.clog 2 (32 * d ^ 2 * (sleP k + 1)) + 4 * sleP k + k + 6)

/-- Sites per cell: the least `m` with `SleCellCond`, or the explicit bound. -/
def sleM0 (q k d : ℕ) : ℕ := by
  classical
  exact Nat.find (p := fun m => SleCellCond q k d m ∨ sleM0Bound k d ≤ m) ⟨sleM0Bound k d, Or.inr le_rfl⟩

/-- The largest cell size, `m₁ = m₀ + 1`. -/
def sleM1 (q k d : ℕ) : ℕ := sleM0 q k d + 1

/-- Degree bound of the cell graph, `d_c = m₁ d`. -/
def sleDc (q k d : ℕ) : ℕ := sleM1 q k d * d

/-- Upper prior bound of a cell, `x̄ = 2P / q^{2m₀}`. -/
def sleXb (q k d : ℕ) : ℝ := 2 * (sleP k : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d)

/-- Contraction of the cell transport, `κ = x̄ / (1 − x̄)`. -/
def sleKappa (q k d : ℕ) : ℝ := sleXb q k d / (1 - sleXb q k d)

/-- Inverse lower prior bound of a cell, `1/t = q^{2m₁}`. -/
def sleTinv (q k d : ℕ) : ℝ := (q : ℝ) ^ (2 * sleM1 q k d)

/-- `ω = x̄ / t = 2P q²`. -/
def sleOmega (q k : ℕ) : ℝ := 2 * (sleP k : ℝ) * (q : ℝ) ^ 2

/-- Jensen–Shannon constant of a cell: `10 + 52/5 · log q^{4 k m₁}`. -/
def sleK3 (q k d : ℕ) : ℝ := 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * sleM1 q k d))

/-- Two-cell constant, `c_T2 = 2 (1 + 8ω) / t`. -/
def sleCT2 (q k d : ℕ) : ℝ := 2 * (1 + 8 * sleOmega q k) * sleTinv q k d

/-- `a₁ = 1 + κ K₃ + 2κ c_T2`. -/
def sleA1 (q k d : ℕ) : ℝ := 1 + sleKappa q k d * sleK3 q k d + 2 * sleKappa q k d * sleCT2 q k d

/-- `a₂ = 8 K₃ + 2 c_T2`. -/
def sleA2 (q k d : ℕ) : ℝ := 8 * sleK3 q k d + 2 * sleCT2 q k d

/-- Edge expansion of the cell graph, `h_c = h m₀ / (m₁ d)`. -/
def sleHc (q k d : ℕ) (h : ℝ) : ℝ := h * (sleM0 q k d : ℝ) / ((sleM1 q k d : ℝ) * d)

/-- Cluster-flow constant, `M_c = 2 (1/h_c + 2κ)`. -/
def sleMc (q k d : ℕ) (h : ℝ) : ℝ := 2 * (1 / sleHc q k d h + 2 * sleKappa q k d)

/-- Jensen–Shannon constant of one gate: `10 + 52/5 · log q^{4k}`. -/
def sleKJ (q k : ℕ) : ℝ := 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))

/-- Block constant of one cell: `(2 log 4 + 4 m₁ k log q)/Δ + 4/(m₀ − 1)`. -/
def sleKcell (q k d : ℕ) (Δ : ℝ) : ℝ :=
  (2 * Real.log 4 + 4 * ((sleM1 q k d * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((sleM0 q k d - 1 : ℕ) : ℝ)

/-- Block constant of two cells: `(2 log 4 + 8 m₁ k log q)/Δ + 4/(m₀ − 1)`. -/
def sleKblk (q k d : ℕ) (Δ : ℝ) : ℝ :=
  (2 * Real.log 4 + 8 * ((sleM1 q k d * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((sleM0 q k d - 1 : ℕ) : ℝ)

/-- Window length of the path factor, `max 5 ⌈log_q (896 k²)⌉`. -/
def sleW (q k : ℕ) : ℕ := max 5 (Nat.clog q (896 * k ^ 2))

/-- Same body as `pfCpath` (`RandomEdge/PathFactor.lean`). -/
def sleCpath (q k : ℕ) (Δ : ℝ) : ℝ :=
  ((32 * (k : ℝ) * ((8 * sleW q k : ℕ) : ℝ) * Real.log q + 8) / Δ + 4) * Real.exp (33 / 32)

/-- The constant of the static inequality (Theorem M). -/
def sleCM (q k d : ℕ) (h Δ : ℝ) : ℝ :=
  sleKJ q k * (66 * sleKcell q k d Δ + 132 * sleCpath q k Δ * sleA1 q k d * (sleM1 q k d + 1) * sleKblk q k d Δ +
    536 * sleCpath q k Δ * sleA2 q k d * (sleM1 q k d + 1) * sleMc q k d h * (1 + 32 * (sleM1 q k d : ℝ)) *
      (sleDc q k d : ℝ) * sleKblk q k d Δ)

/-- `b_L = 4 (k + 1) m₁ log q`. -/
def sleBL (q k d : ℕ) : ℝ := 4 * ((k : ℝ) + 1) * sleM1 q k d * Real.log q

/-- `B_n = 8 C_path n b_L d_c`. -/
def sleBn (n q k d : ℕ) (Δ : ℝ) : ℝ := 8 * sleCpath q k Δ * n * sleBL q k d * sleDc q k d

/-- Size of a bad cluster, `s' = ⌈log₄ (8 B_n / tmin)⌉₊`. -/
def sleSp (n q k d : ℕ) (Δ θ : ℝ) : ℕ := ⌈Real.logb 4 (8 * sleBn n q k d Δ / midTmin k θ)⌉₊

/-- `S★ = 4 d_c s' + 4`. -/
def sleSstar (n q k d : ℕ) (Δ θ : ℝ) : ℕ := 4 * sleDc q k d * sleSp n q k d Δ θ + 4

/-- Seed accuracy of the bad event, `η_M = tmin / (8 B_n (2P d_c²)^{s'})`. -/
def sleEtaM (n q k d : ℕ) (Δ θ : ℝ) : ℝ :=
  midTmin k θ / (8 * sleBn n q k d Δ * (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ)

/-- Seed accuracy of the middle, `min η_M etaLvl`. -/
def sleEta (n q k d : ℕ) (Δ θ : ℝ) : ℝ := min (sleEtaM n q k d Δ θ) (etaLvl k θ)

/-- Graph windows of the ordinary part of the middle, `⌈(1 + 2g² C_M) arbLam⌉₊`. -/
def sleNQ (n q k g d : ℕ) (h Δ θ : ℝ) : ℕ := ⌈(1 + 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ) * arbLam n q k θ⌉₊

/-- Graph windows of the middle: the ordinary part and `⌊k/2⌋` pinched levels. -/
def sleNstar (n q k g d : ℕ) (h Δ θ : ℝ) : ℕ := sleNQ n q k g d h Δ θ + midJ k * lvlN (lvlAc q k g Δ) k θ

/-- The large-system condition: `m₀² ≤ n`, `2 m₁ S★ ≤ n`, `lvlS · lvlM ≤ n`. -/
def SleLarge (n q k d : ℕ) (Δ θ : ℝ) : Prop :=
  sleM0 q k d ^ 2 ≤ n ∧ 2 * sleM1 q k d * sleSstar n q k d Δ θ ≤ n ∧ lvlS k θ * lvlM q k ≤ n

/-- A graph window: a `g`-sweep in which every edge of `G` is a gate, in either orientation. -/
def GraphWin {n : ℕ} (G : SimpleGraph (Fin n)) (g : ℕ) (B : List (Edge n)) : Prop :=
  IsGSweep g B ∧ ∀ u v, G.Adj u v → ∃ e ∈ B, edgeSym e = s(u, v)

/-- Wall expansion of a graph window, `h / (2 (2d − 1))`. -/
def sleWallH (d : ℕ) (h : ℝ) : ℝ := h / (2 * (2 * (d : ℝ) - 1))

/-- Graph windows of the middle for every `n`: `min sleNstar NarbR` under `SleLarge`, else `NarbR`. -/
def sleNmid (n q k g d : ℕ) (h Δ θ : ℝ) : ℕ := by
  classical
  exact if SleLarge n q k d Δ θ then min (sleNstar n q k g d h Δ θ) (NarbR n q k g Δ θ) else NarbR n q k g Δ θ

/-- Seed accuracy of the middle for every `n`, matching `sleNmid`. -/
def sleEtaMid (n q k d : ℕ) (Δ θ : ℝ) : ℝ := by
  classical
  exact if SleLarge n q k d Δ θ then min (sleEta n q k d Δ θ) (etaArb n q k θ) else etaArb n q k θ

end StrongKDesign

end
