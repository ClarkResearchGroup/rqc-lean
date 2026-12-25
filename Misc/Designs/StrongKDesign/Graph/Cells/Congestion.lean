import Misc.Designs.StrongKDesign.Graph.Cells.Route
import Misc.Designs.StrongKDesign.Graph.Cells.Expansion
import Misc.Designs.StrongKDesign.Graph.Cells.Defs
import Misc.Designs.StrongKDesign.Graph.Cells.Transport
import Misc.Designs.StrongKDesign.Graph.Cells.Witness

/-!
# Proposition S for the cells: the good routed quantities

For the single-log strong `k`-design theorem on bounded-degree expanders. Fix an order `v`, a cell size `m ≥ 2` with
`n % m ≤ n / m`, a sector `(r + 1, r' + 1)` with `2(r + r' + 2) ≤ q^m` and a state `ρ ≻ 0` of trace one, and let
`κ = x / (1 − x)`, `x = 2 (r + 1)(r' + 1) / q^{2m}`. Let `G` have maximum degree `d`, so that the cell graph has
maximum degree `(m + 1) d`, and let the cell graph have cluster expansion `h_c > 0` below `S`
(`Rqc.ClusterExpGe (cellGraph G v m) S h_c`). If `8 (m + 1) d κ ≤ 1`, then the routed quantities `jq v m ρ s c` of
the paired cells `c` whose cluster in the pattern `s` has fewer than `S` cells sum to at most
`2 (1 / h_c + 2κ) Σ_{(u, w) adjacent} D(ρ ‖ E_{cell u ∪ cell w} ρ)`.

## Main results

* `sum_good_jq_le`: Proposition S for the cells (M13).

The proof feeds the route inequality `jq_le_routeSum` (constant `3/2`) into the congestion bound
`Rqc.sum_good_le_congestion` (constant `4/3`), and bounds the charges of each adjacent pair by `sum_Yq_le`.
Since `sum_good_le_congestion` asks for nonnegative routed and witness quantities for every pattern, it is applied
to `max (jq …) 0` and `max (Yq …) 0`; on the charged pairs `Yq ≥ 0` (`transChain_jq_le` with the empty chain).

Auxiliary: `routeSum_mono`, `routeSum_nonneg` (the route sum is monotone in `Y` and nonnegative for `κ, Y ≥ 0`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The route sum is monotone -/

section Generic

variable {N : ℕ}

/-- The route sum is monotone in the witness quantity `Y`, for `κ ≥ 0`. -/
theorem routeSum_mono {κ : ℝ} (hκ : 0 ≤ κ) {Y Y' : (Fin N → Bool) → Fin N → ℝ} (h : ∀ s u, Y s u ≤ Y' s u)
    (s : Fin N → Bool) (π : List (Fin N)) : Rqc.routeSum κ Y s π ≤ Rqc.routeSum κ Y' s π := by
  have h2 : 0 ≤ 2 * κ := by linarith
  unfold Rqc.routeSum
  refine add_le_add (Finset.sum_le_sum fun L _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg h2 _))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg h2 _))
  · generalize π[π.length - 1 - L]? = o
    cases o with
    | none => exact le_refl _
    | some x => exact h _ x
  · generalize π[i]? = o
    cases o with
    | none => exact le_refl _
    | some x => exact h _ x

/-- The route sum is nonnegative for `κ ≥ 0` and `Y ≥ 0`. -/
theorem routeSum_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {Y : (Fin N → Bool) → Fin N → ℝ} (hY : ∀ s u, 0 ≤ Y s u)
    (s : Fin N → Bool) (π : List (Fin N)) : 0 ≤ Rqc.routeSum κ Y s π := by
  have h2 : 0 ≤ 2 * κ := by linarith
  unfold Rqc.routeSum
  refine add_nonneg (Finset.sum_nonneg fun L _ => mul_nonneg (pow_nonneg h2 _) ?_)
    (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg h2 _) ?_)
  · generalize π[π.length - 1 - L]? = o
    cases o with
    | none => exact le_refl _
    | some x => exact hY _ x
  · generalize π[i]? = o
    cases o with
    | none => exact le_refl _
    | some x => exact hY _ x

end Generic

/-! ## Proposition S -/

section Cell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The witness quantity is nonnegative at a paired cell. -/
theorem Yq_nonneg (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {u : Fin (n / m)} (hs : s u = false) : 0 ≤ Yq v m ρ s u := by
  have h := (transChain_jq_le hq v hm hr hα hρ [] s List.nodup_nil (by simp) (by simp) hs
    (Z := ∅) (by simp)).2
  rw [freeSet_empty] at h
  linarith [h.1, h.2]

/-- **Proposition S for the cells** (M13): the routed quantities of the paired cells whose cluster has fewer than
`S` cells sum to at most `2 (1 / h_c + 2κ) Σ_{(u, w) adjacent} D(ρ ‖ E_{cell u ∪ cell w} ρ)`. -/
theorem sum_good_jq_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : MaxDegLe G d) {S : ℕ} {hc : ℝ} (hhc : 0 < hc) (hexp : Rqc.ClusterExpGe (cellGraph G v m) S hc)
    (hκd : 8 * (((m + 1) * d : ℕ) : ℝ) *
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) ≤ 1)
    {ρ : LatW} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ s, ∑ c ∈ (Rqc.pairedSet s).filter
        (fun c => (Rqc.clusterOf (cellGraph G v m) {c} (Rqc.pairedSet s)).card < S), jq v m ρ s c ≤
      2 * (1 / hc + 2 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)))) *
        ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G v m).Adj uw.1 uw.2),
          Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v m uw.1 ∪ cellSites v m uw.2) ρ) := by
  have hκ := (kappa_mem (r := r) (r' := r') hq hα).1
  set κ := 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
    (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))
  set Y' : (Fin (n / m) → Bool) → Fin (n / m) → ℝ := fun s u => max (Yq v m ρ s u) 0
  set j' : (Fin (n / m) → Bool) → Fin (n / m) → ℝ := fun s c => max (jq v m ρ s c) 0
  have hY' : ∀ s u, 0 ≤ Y' s u := fun _ _ => le_max_right _ _
  have hroute : ∀ s c π w, Rqc.IsRoute (cellGraph G v m) s c π w →
      j' s c ≤ (3 / 2) * Rqc.routeSum κ Y' s π := by
    intro s c π w h
    have h1 := jq_le_routeSum hq v hm hr hα G hρ s c π w h
    have h2 : Rqc.routeSum κ (Yq v m ρ) s π ≤ Rqc.routeSum κ Y' s π :=
      routeSum_mono hκ (fun _ _ => le_max_left _ _) s π
    have h3 : 0 ≤ Rqc.routeSum κ Y' s π := routeSum_nonneg hκ hY' s π
    exact max_le (by linarith) (by linarith)
  have hmain := Rqc.sum_good_le_congestion (cellGraph G v m) (Δc := (m + 1) * d)
    (fun u => cellGraph_degree_le hdeg v hm hr u) hexp hhc hκ hκd (by norm_num : (0 : ℝ) ≤ 3 / 2) j' Y'
    (fun _ _ => le_max_right _ _) hY' hroute
  have hcoef : 0 ≤ 3 / 2 * (4 / 3) * (1 / hc + 2 * κ) := by
    have h1 : 0 ≤ 1 / hc := by positivity
    exact mul_nonneg (by norm_num) (add_nonneg h1 (by linarith))
  have hpair : ∀ uw ∈ Finset.univ.filter
      (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G v m).Adj uw.1 uw.2),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s uw.2 = true ∧ s uw.1 = false), Y' s uw.1 ≤
        Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v m uw.1 ∪ cellSites v m uw.2) ρ) := by
    intro uw huw
    rw [Finset.mem_filter] at huw
    have hsum : ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s uw.2 = true ∧ s uw.1 = false),
        Y' s uw.1 =
        ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s uw.2 = true ∧ s uw.1 = false),
          Yq v m ρ s uw.1 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_filter] at hs
      exact max_eq_left (Yq_nonneg hq v hm hr hα hρ s hs.2.2)
    rw [hsum]
    exact sum_Yq_le hq v hρ htr huw.2.ne
  calc ∑ s, ∑ c ∈ (Rqc.pairedSet s).filter
          (fun c => (Rqc.clusterOf (cellGraph G v m) {c} (Rqc.pairedSet s)).card < S), jq v m ρ s c
      ≤ ∑ s, ∑ c ∈ (Rqc.pairedSet s).filter
          (fun c => (Rqc.clusterOf (cellGraph G v m) {c} (Rqc.pairedSet s)).card < S), j' s c :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ => le_max_left _ _
    _ ≤ 3 / 2 * (4 / 3) * (1 / hc + 2 * κ) *
        ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G v m).Adj uw.1 uw.2),
          ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s uw.2 = true ∧ s uw.1 = false),
            Y' s uw.1 := hmain
    _ ≤ 3 / 2 * (4 / 3) * (1 / hc + 2 * κ) *
        ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G v m).Adj uw.1 uw.2),
          Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v m uw.1 ∪ cellSites v m uw.2) ρ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) hcoef
    _ = 2 * (1 / hc + 2 * κ) *
        ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G v m).Adj uw.1 uw.2),
          Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v m uw.1 ∪ cellSites v m uw.2) ρ) := by ring

end Cell

end StrongKDesign

end
