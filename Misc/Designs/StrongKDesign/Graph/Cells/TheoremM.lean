import Misc.Designs.StrongKDesign.Graph.Cells.LeafBound
import Misc.Designs.StrongKDesign.Graph.Cells.Congestion
import Misc.Designs.StrongKDesign.Graph.Cells.Expansion
import Misc.Designs.StrongKDesign.Graph.Cells.Gluing
import Misc.Designs.StrongKDesign.Graph.Cells.BlocksToGates
import Misc.Designs.StrongKDesign.Graph.Cells.BadWeight
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.Cells.Defs
import Misc.Designs.StrongKDesign.Graph.Cells.Witness
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# Theorem M: the static inequality on the cells of a bounded-degree expander

For a connected graph `G` of maximum degree `≤ d` and edge expansion `≥ h`, an order `v = VP.v` of the sites
(`VP : VPath (gEdges G).toList`), cells of `m₀ = sleM0 q k d` or `m₀ + 1` sites and the large-system condition
`SleLarge`, every positive definite state `ρ` of trace one in a sector `(r + 1, r' + 1)` with `r + r' + 2 ≤ k` satisfies

  `D(ρ‖Eρ) ≤ C_M Σ_{e ∈ G} JS(ρ, E_e ρ) + re tr(Bad ρ)`,  `Bad = 2 C_path b_L Σ_{j < n − 1} B⁺_j`,

with `C_M = sleCM q k d h Δ` and `B⁺_j` the bad patterns of the leaf `j` (cluster of at least `S★ = sleSstar` cells).
The proof (step M16 of `Notes/wip/witness/expander_blueprint.md`) chains the pinching and gluing bound
(`Drel_haarCE_le_cells_leaves`), the leaf bound (`Drel_leaf_le`, step M11), the congestion bound
(`sum_good_jq_le`, step M13, with the cluster expansion of `clusterExpGe_cellGraph`) and the block-to-gate bounds
(`sum_cells_Drel_le`, `sum_leaves_Drel_le`, `sum_adj_Drel_le`, step M15).

The leaf bound carries the coefficient `1 + 4κK₃ + 2κc_T2` (not `sleA1 = 1 + κK₃ + 2κc_T2`); the extra `3κK₃` is
absorbed by the slack of the `a₂` term of `sleCM` (`536` where `268` is needed).

## Main results

* `sleBadOp`: the operator `Bad` of the additive term.
* `staticM`: Theorem M.
* `re_trace_sleBadOp_le_tmin`: on the states reached from a `Q`-supported state through a seed with
  `MErrLe W η`, `η ≤ sleEtaM`, the additive term is at most `tmin / 4` (step M17).
* `re_trace_sleBadOp_le_bmax`: on every state the additive term is at most `2 C_path b_L n`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Arithmetic -/

/-- The arithmetic of Theorem M: the chain of the seven bounds and the comparison of constants. -/
theorem tm_combine {X Xc C D A1 κ K3 Xl A2 Jl b T w J Mc Xa KJ Kc Kb E t dc CM B : ℝ}
    (h1 : X ≤ Xc + 2 * C * D) (h2 : D ≤ (A1 + 3 * κ * K3) * Xl + A2 * Jl + b * T)
    (h3 : Jl ≤ w * J) (h4 : J ≤ Mc * Xa) (h5 : Xc ≤ 66 * KJ * Kc * E) (h6 : Xl ≤ 66 * w * KJ * Kb * E)
    (h7 : Xa ≤ 134 * t * dc * KJ * Kb * E) (hC : 0 ≤ C) (hA1 : 0 ≤ A1) (hκ : 0 ≤ κ) (hK3 : 0 ≤ K3)
    (hw : 0 ≤ w) (hMc : 4 * κ ≤ Mc) (hA2 : 8 * K3 ≤ A2) (hKJ : 0 ≤ KJ) (hKb : 0 ≤ Kb) (hE : 0 ≤ E)
    (ht : 1 ≤ t) (hdc : 1 ≤ dc)
    (hCM : KJ * (66 * Kc + 132 * C * A1 * w * Kb + 536 * C * A2 * w * Mc * t * dc * Kb) ≤ CM)
    (hB : 2 * C * b * T ≤ B) :
    X ≤ CM * E + B := by
  have hMc0 : 0 ≤ Mc := by linarith
  have hA20 : 0 ≤ A2 := by linarith
  have ha1 : 0 ≤ A1 + 3 * κ * K3 := add_nonneg hA1 (mul_nonneg (mul_nonneg (by norm_num) hκ) hK3)
  have hJ : J ≤ Mc * (134 * t * dc * KJ * Kb * E) := h4.trans (mul_le_mul_of_nonneg_left h7 hMc0)
  have hJl : Jl ≤ w * (Mc * (134 * t * dc * KJ * Kb * E)) := h3.trans (mul_le_mul_of_nonneg_left hJ hw)
  have e6 := mul_le_mul_of_nonneg_left h6 ha1
  have eJ := mul_le_mul_of_nonneg_left hJl hA20
  have hD : D ≤ (A1 + 3 * κ * K3) * (66 * w * KJ * Kb * E) +
      A2 * (w * (Mc * (134 * t * dc * KJ * Kb * E))) + b * T := by linarith
  have hD2 := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ 2 * C)
  have hZ : 0 ≤ C * w * KJ * Kb * E := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hw) hKJ) hKb) hE
  have hκK : 8 * K3 * (4 * κ) ≤ A2 * Mc := mul_le_mul hA2 hMc (by linarith) hA20
  have htd : 1 ≤ t * dc := one_le_mul_of_one_le_of_one_le ht hdc
  have hAM : 0 ≤ A2 * Mc := mul_nonneg hA20 hMc0
  have i1 : A2 * Mc ≤ A2 * Mc * (t * dc) := le_mul_of_one_le_right hAM htd
  have hκK3 : 0 ≤ κ * K3 := mul_nonneg hκ hK3
  have i2 : 396 * (κ * K3) ≤ 268 * (A2 * Mc * (t * dc)) := by linarith
  have i3 := mul_le_mul_of_nonneg_right i2 hZ
  have e7 := mul_le_mul_of_nonneg_right hCM hE
  linarith

/-- Summing a three-term bound over a finite set of indices. -/
theorem tm_sum_le {s : Finset ℕ} {D X J T : ℕ → ℝ} {a b c : ℝ}
    (h : ∀ j ∈ s, D j ≤ a * X j + b * J j + c * T j) :
    ∑ j ∈ s, D j ≤ a * ∑ j ∈ s, X j + b * ∑ j ∈ s, J j + c * ∑ j ∈ s, T j := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

/-- Every cell lies in at most `m + 2` leaves: `Σ_{j < n − 1} Σ_{i ∈ leaf j} f i ≤ (m + 2) Σ_i f i`. -/
theorem tm_sum_leafCells_le {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m) {f : Fin (n / m) → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    ∑ j ∈ Finset.range (n - 1), ∑ i ∈ leafCells n m j, f i ≤ ((m : ℝ) + 2) * ∑ i, f i := by
  calc ∑ j ∈ Finset.range (n - 1), ∑ i ∈ leafCells n m j, f i
      = ∑ j ∈ Finset.range (n - 1), ∑ i, (if i ∈ leafCells n m j then f i else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i, ∑ j ∈ Finset.range (n - 1), (if i ∈ leafCells n m j then f i else 0) := Finset.sum_comm
    _ ≤ ∑ i, ((m : ℝ) + 2) * f i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_leaves_mem_le hm hr i) (hf i)
    _ = ((m : ℝ) + 2) * ∑ i, f i := (Finset.mul_sum _ _ _).symm

/-- Exchange of the cell sum and the pattern sum of the good sources. -/
theorem tm_sum_swap {M : ℕ} (Gc : SimpleGraph (Fin M)) (S : ℕ) (g : (Fin M → Bool) → Fin M → ℝ) :
    ∑ i, ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool =>
        s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), g s i =
      ∑ s, ∑ c ∈ (pairedSet s).filter (fun c => (clusterOf Gc {c} (pairedSet s)).card < S), g s c := by
  calc ∑ i, ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool =>
          s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), g s i
      = ∑ i, ∑ s : Fin M → Bool,
          (if s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S then g s i else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    _ = ∑ s : Fin M → Bool, ∑ i,
          (if s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S then g s i else 0) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => by
        rw [Rqc.pairedSet, Finset.filter_filter, Finset.sum_filter]

/-- The sector contraction is at most `κ = sleKappa`. -/
theorem sector_kappa_le (hq : 2 ≤ q) {k d r r' : ℕ} (hrk : r + r' + 2 ≤ k) :
    2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d)) ≤ sleKappa q k d := by
  have hX := sleXb_pair_le (q := q) (d := d) hrk
  have hX8 := sleXb_le_eighth (k := k) (d := d) hq
  unfold sleKappa
  exact div_le_div₀ sleXb_nonneg hX (by linarith) (by linarith)

/-- The constants of the leaf bound at `m = m₀` against the named constants: `a₁ ≤ sleA1 + 3κK₃`,
`a₂ ≤ sleA2`, `b_L = sleBL`. -/
theorem sle_leaf_coeffs (hq : 2 ≤ q) {k d r r' : ℕ} (hrk : r + r' + 2 ≤ k) :
    (1 + 4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d))) *
          (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (sleM0 q k d + 1)))) +
        2 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d))) *
          (2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) *
            (q : ℝ) ^ (2 * (sleM0 q k d + 1)))) * (q : ℝ) ^ (2 * (sleM0 q k d + 1)))) ≤
        sleA1 q k d + 3 * sleKappa q k d * sleK3 q k d ∧
      (8 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (sleM0 q k d + 1)))) +
          2 * (2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) *
            (q : ℝ) ^ (2 * (sleM0 q k d + 1)))) * (q : ℝ) ^ (2 * (sleM0 q k d + 1)))) ≤ sleA2 q k d ∧
      Real.log ((q : ℝ) ^ (4 * k * (sleM0 q k d + 1))) + 4 * (sleM0 q k d + 1) * Real.log q =
        sleBL q k d := by
  have hX := sleXb_pair_le (q := q) (d := d) hrk
  have hX8 := sleXb_le_eighth (k := k) (d := d) hq
  have hK := sector_kappa_le (d := d) hq hrk
  have hx0 : 0 ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) := by positivity
  have hκ0 : 0 ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) /
      (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d)) :=
    div_nonneg hx0 (by linarith)
  have hK3 : (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (sleM0 q k d + 1)))) = sleK3 q k d := rfl
  have hT : (q : ℝ) ^ (2 * (sleM0 q k d + 1)) = sleTinv q k d := rfl
  have hT0 : 0 ≤ sleTinv q k d := sleTinv_nonneg
  have hω : 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) * sleTinv q k d ≤
      sleOmega q k := by
    rw [← sleXb_mul_sleTinv (d := d) hq]
    exact mul_le_mul_of_nonneg_right hX hT0
  have hxT : 0 ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) * sleTinv q k d :=
    mul_nonneg hx0 hT0
  have hc : 2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) *
      sleTinv q k d)) * sleTinv q k d ≤ sleCT2 q k d := by
    unfold sleCT2
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  have hc0 : 0 ≤ 2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) *
      sleTinv q k d)) * sleTinv q k d := mul_nonneg (by linarith) hT0
  have hK30 : 0 ≤ sleK3 q k d := by linarith [ten_le_sleK3 (q := q) (k := k) (d := d)]
  have hKap0 := sleKappa_nonneg (k := k) (d := d) hq
  rw [hK3, hT]
  refine ⟨?_, ?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_right hK hK30
    have e2 := mul_le_mul hK hc hc0 hKap0
    unfold sleA1
    linarith
  · unfold sleA2
    linarith
  · rw [Real.log_pow]
    unfold sleBL sleM1
    push_cast
    ring

/-! ## The operator of the additive term -/

/-- The operator of the additive term of Theorem M: `2 C_path b_L Σ_{j < n − 1} B⁺_j`, with `B⁺_j` the projection
on the patterns whose cluster through the leaf `j` has at least `S★` cells. -/
def sleBadOp (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n) (q k d : ℕ) (Δ θ : ℝ) (r r' : ℕ) (α : Type)
    [Fintype α] [DecidableEq α] :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  ((2 * sleCpath q k Δ * sleBL q k d : ℝ) : ℂ) • ∑ j ∈ Finset.range (n - 1),
    leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) (cellGraph G v (sleM0 q k d))
      (leafCells n (sleM0 q k d) j) (sleSstar n q k d Δ θ)

section Cell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The additive term as a sum over the leaves. -/
theorem re_trace_sleBadOp_mul (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n) (k d : ℕ) (Δ θ : ℝ) (σ : LatW) :
    (sleBadOp G v q k d Δ θ r r' α * σ).trace.re =
      2 * sleCpath q k Δ * sleBL q k d * ∑ j ∈ Finset.range (n - 1),
        (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) (cellGraph G v (sleM0 q k d))
          (leafCells n (sleM0 q k d) j) (sleSstar n q k d Δ θ) * σ).trace.re := by
  simp only [sleBadOp, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_sum]

/-- **The additive term on every state**: at most `b_max = 2 C_path b_L n`. -/
theorem re_trace_sleBadOp_le_bmax (hq : 2 ≤ q) {k d : ℕ} {Δ θ : ℝ} (hΔ : 0 ≤ Δ) (G : SimpleGraph (Fin n))
    (v : Fin n ≃ Fin n) {σ : LatW} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (sleBadOp G v q k d Δ θ r r' α * σ).trace.re ≤ 2 * sleCpath q k Δ * sleBL q k d * n := by
  rw [re_trace_sleBadOp_mul]
  have hC := sleCpath_pos (q := q) (k := k) hΔ
  have hbL := sleBL_pos (k := k) (d := d) hq
  have hc : 0 ≤ 2 * sleCpath q k Δ * sleBL q k d := mul_nonneg (mul_nonneg (by norm_num) hC.le) hbL.le
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)
  have hj : ∀ j ∈ Finset.range (n - 1),
      (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) (cellGraph G v (sleM0 q k d))
        (leafCells n (sleM0 q k d) j) (sleSstar n q k d Δ θ) * σ).trace.re ≤ 1 := by
    intro j _
    have h1 := Rqc.re_trace_mul_nonneg (one_sub_leafBadProj_posSemidef hQ (cellGraph G v (sleM0 q k d))
      (leafCells n (sleM0 q k d) j) (sleSstar n q k d Δ θ)) hσ.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hσ.2] at h1
    linarith
  refine (Finset.sum_le_sum hj).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.sub_le n 1

/-- **The bad event (M17)**: from a `Q`-supported state, after a seed `W` with `MErrLe W η`, `0 ≤ η ≤ sleEtaM`,
and any list `l`, the additive term is at most `tmin / 4`. -/
theorem re_trace_sleBadOp_le_tmin (hq : 2 ≤ q) {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) {Δ θ : ℝ} (hΔ : 0 < Δ)
    (hθ : 0 < θ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d)
    (hL : SleLarge n q k d Δ θ) (v : Fin n ≃ Fin n) (hrk : r + r' + 2 ≤ k) {b : ℕ} (W : Fin b → Edge n)
    {η : ℝ} (hW : MErrLe (q := q) W η) (hη0 : 0 ≤ η) (hη : η ≤ sleEtaM n q k d Δ θ) (l : List (Edge n))
    {ρ₀ : LatW} (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) :
    (sleBadOp G v q k d Δ θ r r' α * chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) ρ₀).trace.re ≤
      midTmin k θ / 4 := by
  obtain ⟨hr, hn2⟩ := sleLarge_cells hq hL
  have hn : 1 ≤ n := by omega
  have hm := two_le_sleM0 (k := k) (d := d) hq
  have hbud := bad_budget hq hk hn hd hΔ hθ hη
  have hC := sleCpath_pos (q := q) (k := k) hΔ.le
  have hbL := sleBL_pos (k := k) (d := d) hq
  have hc : 0 ≤ 2 * sleCpath q k Δ * sleBL q k d := mul_nonneg (mul_nonneg (by norm_num) hC.le) hbL.le
  have hdc : (1 : ℝ) ≤ (sleDc q k d : ℝ) := by exact_mod_cast one_le_sleDc (q := q) (k := k) hd
  have hX0 : 0 ≤ (1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
      (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hη0)
  rcases Nat.eq_zero_or_pos (sleSp n q k d Δ θ) with h0 | hpos
  · have hσ := mem_stateSet_chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) hρ₀
    have hb := re_trace_sleBadOp_le_bmax (k := k) (d := d) (θ := θ) hq hΔ.le G v hσ
    simp only [h0, pow_zero, one_mul] at hbud
    have hP : 0 ≤ sleCpath q k Δ * sleBL q k d * (n : ℝ) :=
      mul_nonneg (mul_nonneg hC.le hbL.le) (Nat.cast_nonneg n)
    have h2 : 1 ≤ (sleDc q k d : ℝ) * (1 + η) := one_le_mul_of_one_le_of_one_le hdc (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hP
    have h4 : 2 * sleCpath q k Δ * sleBL q k d * n ≤ sleBn n q k d Δ * (1 + η) := by
      unfold sleBn
      linarith
    linarith
  · rw [re_trace_sleBadOp_mul]
    have hj : ∀ j ∈ Finset.range (n - 1),
        (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) (cellGraph G v (sleM0 q k d))
          (leafCells n (sleM0 q k d) j) (sleSstar n q k d Δ θ) *
            chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) ρ₀).trace.re ≤
          4 * (sleDc q k d : ℝ) * ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
            (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) :=
      fun j _ => re_trace_leafBadProj_le hq hn v hm hr (k := k) hd hdeg
        (walk_cell_le_pow_sleM0 (k := k) (d := d) hq) (two_mul_le_pow_sleM0 (k := k) (d := d) hq) hrk
        (sleSstar n q k d Δ θ) (sleSp n q k d Δ θ) le_rfl (by omega) j W hη0 hW l hρ₀ hQ
    have hsum := Finset.sum_le_sum hj
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hn' : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hY0 : 0 ≤ 4 * (sleDc q k d : ℝ) * ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
        (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) :=
      mul_nonneg (by positivity) hX0
    have key := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hn' hY0)) hc
    have e : 2 * sleCpath q k Δ * sleBL q k d * ((n : ℝ) * (4 * (sleDc q k d : ℝ) *
        ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
          (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η))) =
        sleBn n q k d Δ * ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
          (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) := by
      unfold sleBn
      ring
    linarith

/-! ## The static inequality -/

/-- The leaf bound at `m = m₀` with the named constants. -/
theorem Drel_leaf_le_sle (hq : 2 ≤ q) {k d : ℕ} (hrk : r + r' + 2 ≤ k) (v : Fin n ≃ Fin n)
    (hr : n % sleM0 q k d ≤ n / sleM0 q k d) (Gc : SimpleGraph (Fin (n / sleM0 q k d))) (S j : ℕ)
    (hj : j + 1 < n) {ρ : LatW} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) ρ)
        (latIndepCE (r + 1) (r' + 1) α (leafSites v (sleM0 q k d) j)
          (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) ρ)) ≤
      (sleA1 q k d + 3 * sleKappa q k d * sleK3 q k d) *
          Drel ρ (regionCE (r + 1) (r' + 1) α (leafSites v (sleM0 q k d) j) ρ) +
        sleA2 q k d * ∑ i ∈ leafCells n (sleM0 q k d) j,
          ∑ s ∈ Finset.univ.filter (fun s : Fin (n / sleM0 q k d) → Bool =>
            s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), jq v (sleM0 q k d) ρ s i +
        sleBL q k d * (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) Gc
          (leafCells n (sleM0 q k d) j) S * ρ).trace.re := by
  have hm := two_le_sleM0 (k := k) (d := d) hq
  have hα := two_mul_sector_le_pow_sleM0 (d := d) hq hrk
  have hX : 0 ≤ Drel ρ (regionCE (r + 1) (r' + 1) α (leafSites v (sleM0 q k d) j) ρ) :=
    (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α _).Drel_nonneg_of_posDef hρ
  have hJ : 0 ≤ ∑ i ∈ leafCells n (sleM0 q k d) j,
      ∑ s ∈ Finset.univ.filter (fun s : Fin (n / sleM0 q k d) → Bool =>
        s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), jq v (sleM0 q k d) ρ s i :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s hs =>
      jq_nonneg hq v hm hr hα hρ s (Finset.mem_filter.1 hs).2.1
  have hT : 0 ≤ (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) Gc
      (leafCells n (sleM0 q k d) j) S * ρ).trace.re :=
    Rqc.re_trace_mul_nonneg (posSemidef_leafBadProj (isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v _) Gc _ S)
      hρ.posSemidef
  have hcoef := sle_leaf_coeffs (d := d) (r := r) (r' := r') hq hrk
  refine (Drel_leaf_le hq v hm hr hα (k := k) (by omega) Gc S j hj hρ htr).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcoef.1 hX)
    (mul_le_mul_of_nonneg_right hcoef.2.1 hJ)) (mul_le_mul_of_nonneg_right hcoef.2.2.le hT)

/-- The congestion bound at `m = m₀` with the named constants: the good sources are charged to the adjacent
cell pairs with factor `M_c = sleMc`. -/
theorem sum_good_jq_le_sle (hq : 2 ≤ q) {k d : ℕ} (hd : 1 ≤ d) {h Δ θ : ℝ} (hh : 0 < h)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h)
    (hL : SleLarge n q k d Δ θ) (v : Fin n ≃ Fin n) (hrk : r + r' + 2 ≤ k) {ρ : LatW} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i, ∑ s ∈ Finset.univ.filter (fun s : Fin (n / sleM0 q k d) → Bool =>
        s i = false ∧ (clusterOf (cellGraph G v (sleM0 q k d)) {i} (pairedSet s)).card < sleSstar n q k d Δ θ),
          jq v (sleM0 q k d) ρ s i ≤
      sleMc q k d h * ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / sleM0 q k d) × Fin (n / sleM0 q k d) =>
          (cellGraph G v (sleM0 q k d)).Adj uw.1 uw.2),
        Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v (sleM0 q k d) uw.1 ∪ cellSites v (sleM0 q k d) uw.2) ρ) := by
  obtain ⟨hr, -⟩ := sleLarge_cells hq hL
  have hm := two_le_sleM0 (k := k) (d := d) hq
  have hα := two_mul_sector_le_pow_sleM0 (d := d) hq hrk
  have hκ := sector_kappa_le (d := d) hq hrk
  have hexpc : Rqc.ClusterExpGe (cellGraph G v (sleM0 q k d)) (sleSstar n q k d Δ θ) (sleHc q k d h) := by
    have := clusterExpGe_cellGraph hd hdeg hh.le hexp v hm hr (S := sleSstar n q k d Δ θ) hL.2.1
    convert this using 1
    unfold sleHc sleM1
    push_cast
    ring
  have hκd : 8 * (((sleM0 q k d + 1) * d : ℕ) : ℝ) *
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d))) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hκ (by positivity)) (eight_dc_kappa_le_one (k := k) hq hd)
  have hXa : 0 ≤ ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / sleM0 q k d) × Fin (n / sleM0 q k d) =>
          (cellGraph G v (sleM0 q k d)).Adj uw.1 uw.2),
        Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v (sleM0 q k d) uw.1 ∪ cellSites v (sleM0 q k d) uw.2) ρ) :=
    Finset.sum_nonneg fun uw _ => (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α _).Drel_nonneg_of_posDef hρ
  have hCG := sum_good_jq_le hq v hm hr hα G hdeg (sleHc_pos (k := k) hq hd hh) hexpc hκd hρ htr
  refine le_trans (tm_sum_swap _ _ _).le ?_
  refine hCG.trans (mul_le_mul_of_nonneg_right ?_ hXa)
  unfold sleMc
  linarith

/-- **Theorem M (M16).** For a connected graph `G` of maximum degree `≤ d` and edge expansion `≥ h` under
`SleLarge`, every positive definite state of trace one in a sector with `r + r' + 2 ≤ k` satisfies
`D(ρ‖Eρ) ≤ C_M Σ_{e ∈ G} JS(ρ, E_e ρ) + re tr(Bad ρ)`. -/
theorem staticM (hq : 2 ≤ q) {k d : ℕ} (hd : 1 ≤ d) {h Δ θ : ℝ} (hh : 0 < h) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d)
    (hexp : EdgeExpansionGe G h) (hL : SleLarge n q k d Δ θ) (VP : VPath (gEdges G).toList)
    (hrk : r + r' + 2 ≤ k) {ρ : LatW} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE (r + 1) (r' + 1) α ρ) ≤
      sleCM q k d h Δ * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE (r + 1) (r' + 1) α e ρ) +
        (sleBadOp G VP.v q k d Δ θ r r' α * ρ).trace.re := by
  obtain ⟨hr, hn⟩ := sleLarge_cells hq hL
  have hm := two_le_sleM0 (k := k) (d := d) hq
  have hα := two_mul_sector_le_pow_sleM0 (d := d) hq hrk
  have hq1 : 1 ≤ q := by omega
  have hpr : 1 ≤ (r + 1) + (r' + 1) := by omega
  have hpk : (r + 1) + (r' + 1) ≤ k := by omega
  have h1 := Drel_haarCE_le_cells_leaves hq hΔ hgap hrk hn VP.v hm hr hρ htr
  have h2 := tm_sum_le (s := Finset.range (n - 1)) fun j hj =>
    Drel_leaf_le_sle (α := α) hq hrk VP.v hr (cellGraph G VP.v (sleM0 q k d)) (sleSstar n q k d Δ θ) j
      (by have := Finset.mem_range.1 hj; omega) hρ htr
  have h3 := tm_sum_leafCells_le hm hr
    (f := fun i => ∑ s ∈ Finset.univ.filter (fun s : Fin (n / sleM0 q k d) → Bool =>
        s i = false ∧ (clusterOf (cellGraph G VP.v (sleM0 q k d)) {i} (pairedSet s)).card <
          sleSstar n q k d Δ θ), jq VP.v (sleM0 q k d) ρ s i)
    (fun i => Finset.sum_nonneg fun s hs => jq_nonneg hq VP.v hm hr hα hρ s (Finset.mem_filter.1 hs).2.1)
  have h4 := sum_good_jq_le_sle (α := α) hq hd hh hdeg hexp hL VP.v hrk hρ htr
  have h5 := sum_cells_Drel_le (r + 1) (r' + 1) α hq1 hΔ hgap hpr hpk VP hm hr hρ htr
  have h6 := sum_leaves_Drel_le (r + 1) (r' + 1) α hq1 hΔ hgap hpr hpk VP hm hr hρ htr
  have h7 := sum_adj_Drel_le (r + 1) (r' + 1) α hq1 hΔ hgap hpr hpk VP hm hr hd hdeg hρ htr
  have e1 : ((sleM1 q k d : ℕ) : ℝ) = (sleM0 q k d : ℝ) + 1 := by
    unfold sleM1
    exact Nat.cast_succ _
  have hCMeq : sleCM q k d h Δ = sleKJ q k * (66 * sleKcell q k d Δ +
      132 * sleCpath q k Δ * sleA1 q k d * ((sleM0 q k d : ℝ) + 2) * sleKblk q k d Δ +
      536 * sleCpath q k Δ * sleA2 q k d * ((sleM0 q k d : ℝ) + 2) * sleMc q k d h *
        (1 + 32 * ((sleM0 q k d : ℝ) + 1)) * (sleDc q k d : ℝ) * sleKblk q k d Δ) := by
    unfold sleCM
    rw [e1]
    ring
  have hdc : 1 ≤ (sleM0 q k d + 1) * d := one_le_sleDc (q := q) (k := k) hd
  have hHc := sleHc_pos (k := k) hq hd hh
  refine tm_combine h1 h2 h3 h4 h5 h6 h7 (sleCpath_pos (q := q) (k := k) hΔ.le).le
    (by linarith [one_le_sleA1 (k := k) (d := d) hq]) (sleKappa_nonneg hq)
    (by linarith [ten_le_sleK3 (q := q) (k := k) (d := d)]) (by positivity) ?_ ?_
    (kJ_nonneg hq1 k) (sleKblk_nonneg (q := q) (k := k) (d := d) hΔ.le)
    (Finset.sum_nonneg fun e _ => qjs_gateCE_nonneg (r + 1) (r' + 1) α e hρ) ?_ (by exact_mod_cast hdc)
    hCMeq.ge (re_trace_sleBadOp_mul G VP.v k d Δ θ ρ).ge
  · have : 0 ≤ 1 / sleHc q k d h := one_div_nonneg.mpr hHc.le
    unfold sleMc
    linarith
  · unfold sleA2
    linarith [sleCT2_nonneg (q := q) (k := k) (d := d)]
  · have : (0 : ℝ) ≤ sleM0 q k d := Nat.cast_nonneg _
    linarith

end Cell

end StrongKDesign

end
