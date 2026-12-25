import Designs.Strong.Additive.HigherMoments.Criteria.WindowBounds
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessBlocks

/-!
# The cost of pinching by disjoint cells of a virtual order

For an order `v : Fin n ≃ Fin n` of the sites, the cells `witBlock v 0 m b` (the sites at the positions
`[b m, (b + 1) m)`, `b < s`, `s m ≤ n`) are pairwise disjoint path blocks. The pinching by the projector `Q_b`
("no pair on cell `b`") costs at most the mixed twirl of the cell, which Lemma 4.3 bounds by the virtual pairs
inside the cell with the exact block constant `K(m) = (2 log 4 + 4 m k log q)/Δ + 4/(m − 1)`. Since the cells are
disjoint, the virtual pairs inside all cells are at most all virtual pairs, and after a `g`-sweep these are bounded
by the routed comparison `vEdgeSum_chanList_le_route`.

## Main results

* `cellK_nonneg`: the constant `K(m)` is nonnegative.
* `Drel_regionCE_pathSitesV_le_K`: Lemma 4.3 on the positions `[a, c)` of `v` with the constant `K(c − a)`.
* `sum_cells_vEdgeDrel_le`: the virtual pairs inside the disjoint cells are at most `vEdgeSum`.
* **`sum_Drel_pinch_cells_le`**: `Σ_b D(ρ‖pinch Q_b ρ) ≤ K(m) · vEdgeSum v ρ`.
* `WinCell`, **`winCell_route`** (Lemma 9.2): after a `g`-sweep `B`, for the virtual order chosen by the routing,
  `Σ_b D(ρ'‖pinch Q_b ρ') ≤ 66 K(m) arbPsweep (S(ρ') − S(ρ))`, `ρ' = chanList B ρ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-- The block constant `K(m) = (2 log 4 + 4 m k log q)/Δ + 4/(m − 1)` is nonnegative. -/
theorem cellK_nonneg (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (m k : ℕ) :
    0 ≤ (2 * Real.log 4 + 4 * ((m * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ) := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnum : 0 ≤ 2 * Real.log 4 + 4 * ((m * k : ℕ) : ℝ) * Real.log q :=
    add_nonneg (mul_nonneg (by norm_num) hlog4) (mul_nonneg (by positivity) hlogq)
  exact add_nonneg (div_nonneg hnum hΔ.le) (by positivity)

section Cells

variable {k : ℕ} {Δ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Lemma 4.3 on the positions `[a, c)` of `v`** with the exact block constant `K(c − a)`:
`D(ρ‖E_{[a,c)} ρ) ≤ ((2 log 4 + 4 (c − a) k log q)/Δ + 4/(c − a − 1)) Σ_{a ≤ j < c − 1} D(ρ‖E_{vEdge v j} ρ)`. -/
theorem Drel_regionCE_pathSitesV_le_K (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {a c : ℕ} (h2 : a + 2 ≤ c) (hc : c ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v a c) ρ) ≤
      ((2 * Real.log 4 + 4 * (((c - a) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((c - a - 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ j := by
  have hab : a + (c - a) ≤ n := by omega
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ j :=
    Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α v hρ htr j
  have hsum : ∑ j ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ j =
      ∑ i : Fin (c - a - 1), Rqc.Drel ρ (gateCE p p' α (vEdge v (a + i) (by have := i.2; omega)) ρ) := by
    rw [Finset.sum_Ico_eq_sum_range, show c - 1 - a = c - a - 1 by omega, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vEdgeDrel, dite_eq_left (by have := i.2; omega)]
  rw [hsum] at hnn
  rw [regionCE_pathSitesV_eq_blockTwirl p p' α v (show a ≤ c by omega) hc, hsum]
  have h := Drel_blockTwirl_le (vInterval v a (c - a) hab) p p' α hq hΔ hgap hr hpk
    (show 2 ≤ c - a by omega)
    (fun i => (parRepA p p' α).comp (gateRep (vEdge v (a + i) (by have := i.2; omega))))
    (fun i u => by rw [blockEdge_vInterval]; rfl) hρ htr
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hcast : (((c - a) * (p + p') : ℕ) : ℝ) ≤ (((c - a) * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (c - a) hpk
  have hK : (2 * Real.log 4 + 4 * (((c - a) * (p + p') : ℕ) : ℝ) * Real.log q) / Δ +
        4 / ((c - a - 1 : ℕ) : ℝ) ≤
      (2 * Real.log 4 + 4 * (((c - a) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((c - a - 1 : ℕ) : ℝ) := by
    have hnum : 2 * Real.log 4 + 4 * (((c - a) * (p + p') : ℕ) : ℝ) * Real.log q ≤
        2 * Real.log 4 + 4 * (((c - a) * k : ℕ) : ℝ) * Real.log q := by
      linarith [mul_le_mul_of_nonneg_right hcast hlogq]
    linarith [div_le_div_of_nonneg_right hnum hΔ.le]
  exact h.trans (mul_le_mul_of_nonneg_right hK hnn)

/-- The virtual pairs inside the disjoint cells `[b m, (b + 1) m)`, `b < s`, `s m ≤ n`, are at most all virtual
pairs. -/
theorem sum_cells_vEdgeDrel_le (v : Fin n ≃ Fin n) {m s : ℕ} (hsm : s * m ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ b : Fin s, ∑ j ∈ Finset.Ico (0 + (b : ℕ) * m) (0 + ((b : ℕ) + 1) * m - 1), vEdgeDrel p p' α v ρ j ≤
      vEdgeSum p p' α v ρ := by
  have hdisj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
      (fun b : Fin s => Finset.Ico (0 + (b : ℕ) * m) (0 + ((b : ℕ) + 1) * m - 1)) := by
    intro b _ c _ hbc
    have hbc' : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
    refine Finset.disjoint_left.2 fun j hj1 hj2 => ?_
    simp only [Finset.mem_Ico] at hj1 hj2
    rcases Nat.lt_or_gt_of_ne hbc' with h | h
    · have hle : ((b : ℕ) + 1) * m ≤ (c : ℕ) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
      omega
    · have hle : ((c : ℕ) + 1) * m ≤ (b : ℕ) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
      omega
  have hsub : (Finset.univ : Finset (Fin s)).biUnion
      (fun b : Fin s => Finset.Ico (0 + (b : ℕ) * m) (0 + ((b : ℕ) + 1) * m - 1)) ⊆ Finset.range (n - 1) := by
    intro j hj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico] at hj
    obtain ⟨b, hj⟩ := hj
    rw [Finset.mem_range]
    have hle : ((b : ℕ) + 1) * m ≤ s * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.2)
    omega
  rw [vEdgeSum_eq_sum_range]
  calc _ = ∑ j ∈ (Finset.univ : Finset (Fin s)).biUnion
          (fun b : Fin s => Finset.Ico (0 + (b : ℕ) * m) (0 + ((b : ℕ) + 1) * m - 1)),
          vEdgeDrel p p' α v ρ j := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => vEdgeDrel_nonneg p p' α v hρ htr j

/-- **Cost of the cell pinchings (Lemma 9.2, static part).** For cells of `m ≥ 2` sites, `s m ≤ n`:
`Σ_b D(ρ‖pinch Q_b ρ) ≤ ((2 log 4 + 4 m k log q)/Δ + 4/(m − 1)) · vEdgeSum v ρ`. -/
theorem sum_Drel_pinch_cells_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {m s : ℕ} (hm : 2 ≤ m) (hsm : s * m ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ b : Fin s, Rqc.Drel ρ (Rqc.pinch (witQ p p' α v 0 m s b) ρ) ≤
      ((2 * Real.log 4 + 4 * ((m * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        vEdgeSum p p' α v ρ := by
  have hterm : ∀ b : Fin s, Rqc.Drel ρ (Rqc.pinch (witQ p p' α v 0 m s b) ρ) ≤
      ((2 * Real.log 4 + 4 * ((m * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Ico (0 + (b : ℕ) * m) (0 + ((b : ℕ) + 1) * m - 1), vEdgeDrel p p' α v ρ j := by
    intro b
    have hsucc : ((b : ℕ) + 1) * m = (b : ℕ) * m + m := Nat.succ_mul b m
    have hle : ((b : ℕ) + 1) * m ≤ s * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.2)
    refine (Drel_pinch_latQ_le_regionCE p p' α hq (Finset.Subset.refl (witBlock v 0 m b)) hρ htr).trans ?_
    have h := Drel_regionCE_pathSitesV_le_K p p' α hq hΔ hgap hr hpk v
      (show 0 + (b : ℕ) * m + 2 ≤ 0 + ((b : ℕ) + 1) * m by omega)
      (show 0 + ((b : ℕ) + 1) * m ≤ n by omega) hρ htr
    rw [show 0 + ((b : ℕ) + 1) * m - (0 + (b : ℕ) * m) = m by omega] at h
    exact h
  calc ∑ b : Fin s, Rqc.Drel ρ (Rqc.pinch (witQ p p' α v 0 m s b) ρ)
      ≤ ∑ b : Fin s, ((2 * Real.log 4 + 4 * ((m * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Ico (0 + (b : ℕ) * m) (0 + ((b : ℕ) + 1) * m - 1), vEdgeDrel p p' α v ρ j :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = ((2 * Real.log 4 + 4 * ((m * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
          ∑ b : Fin s, ∑ j ∈ Finset.Ico (0 + (b : ℕ) * m) (0 + ((b : ℕ) + 1) * m - 1),
            vEdgeDrel p p' α v ρ j := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_cells_vEdgeDrel_le p p' α v hsm hρ htr) (cellK_nonneg hq hΔ m k)

end Cells

/-! ## The per-window bound -/

section Window

variable {k g : ℕ} {Δ : ℝ}

/-- Per-window bound for the pinchings by the first `s` cells of `m` sites of some virtual order of `B`:
`Σ_b D(ρ'‖pinch Q_b ρ') ≤ c (S(ρ') − S(ρ))`, `ρ' = chanList B ρ`. -/
def WinCell (n q g p p' m s : ℕ) (c : ℝ) : Prop :=
  ∀ B : List (Edge n), IsGSweep g B → ∃ v : Fin n ≃ Fin n,
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      ∑ b : Fin s, Rqc.Drel (chanList p p' α B ρ) (Rqc.pinch (witQ p p' α v 0 m s b) (chanList p p' α B ρ)) ≤
        c * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)

/-- **Lemma 9.2.** For cells of `m ≥ 2` sites, `s m ≤ n`, after a `g`-sweep, with the virtual order chosen by the
routing: `Σ_b D(ρ'‖pinch Q_b ρ') ≤ 66 K(m) arbPsweep (S(ρ') − S(ρ))`. -/
theorem winCell_route (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B)) (hq : 1 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) {m s : ℕ} (hm : 2 ≤ m)
    (hsm : s * m ≤ n) :
    WinCell n q g p p' m s
      (66 * ((2 * Real.log 4 + 4 * ((m * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        arbPsweep q k g) := fun B hB =>
  ⟨(hVP B hB.1).some.v, fun α _ _ ρ hρ htr => by
    have hρ' := posDef_chanList p p' α B hρ
    have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
    have h1 := sum_Drel_pinch_cells_le p p' α hq hΔ hgap hr hpk (hVP B hB.1).some.v hm hsm hρ' htr'
    have h2 := vEdgeSum_chanList_le_route hVP hq hpk hB α hρ htr
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (cellK_nonneg hq hΔ m k)).trans (le_of_eq ?_))
    ring⟩

end Window

end StrongKDesign
