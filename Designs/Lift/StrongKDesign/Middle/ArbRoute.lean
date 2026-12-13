import StrongKDesign.Middle.RouteSwap
import StrongKDesign.Middle.ArbStatic
import StrongKDesign.MiddleArbRouteStatement

/-!
# Per-window bounds for arbitrary `g`-sweeps with the routed comparison

The virtual pairs of a window are compared with its gates without the path gap: by the routing bound
`qjs_gateCE_le_seg` (`JS(ρ, E_f ρ) ≤ 33 Σ_{e∈π(f)} JS(ρ, E_e ρ)`), the logarithmic comparison
`D ≤ (10 + (52/5) log q^{4k}) JS` for the two-site twirl of a virtual pair, congestion 2, and the Jensen–Shannon form
of Eisert Lemma 4.2 (`Σ_e JS(ρ', E_e ρ') ≤ 2 g² (S(ρ') − S(ρ))`):
`Σ_f D(ρ'‖E_f ρ') ≤ 2 · 33 · arbPsweep · (S(ρ') − S(ρ))`. The rest is as in `ArbStatic.lean` with
`a0 = arbA0R = 2 Kblk · 33 · Psweep` (`MiddleArbRouteStatement.lean`).

## Main results

* `sum_qjs_gateSweep_le_vnEntropy`: `Σ_{i<|B|} JS(ρ_B, E_{B_i} ρ_B) ≤ 2 g² (S(ρ_B) − S(ρ))` for a `g`-sweep `B`.
* `Drel_gateCE_le_qjs`: `D(ρ‖E_e ρ) ≤ (10 + (52/5) log q^{4k}) JS(ρ, E_e ρ)` for every edge.
* **`sum_Drel_vEdge_le_route`**: `vEdgeSum VP.v ρ ≤ 66 (10 + (52/5) log q^{4k}) Σ_m JS(ρ, E_{B_m} ρ)`.
* **`winBlk_arbR`**, **`winCoh_arbR`**, **`winBound_smallR`**, **`winBound_largeR`**: the per-window bounds with
  `arbA0R` in place of `arbA0`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ}

section Route

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Eisert Lemma 4.2 for a `g`-sweep of gates, Jensen–Shannon form.** For a `g`-sweep `B` and a positive definite
state `ρ`: `Σ_{i<|B|} JS(ρ_B, E_{B_i} ρ_B) ≤ 2 g² (S(ρ_B) − S(ρ))`, `ρ_B = chanList B ρ`. -/
theorem sum_qjs_gateSweep_le_vnEntropy {B : List (Edge n)} (hB : IsGSweep g B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range B.length, Rqc.qjs (chanList p p' α B ρ) (gateSeq p p' α B i (chanList p p' α B ρ)) ≤
      2 * (g : ℝ) ^ 2 * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  rw [← sweepState_gateSeq p p' α B ρ]
  exact sum_qjs_sweep_le_vnEntropy_of_overlap _ (fun j _ => isCondExp_gateSeq p p' α B j)
    (fun i hi => card_later_sweepNonComm_le p p' α hB hi) (fun j hj => card_earlier_sweepNonComm_le p p' α hB hj)
    hρ htr

/-- **The logarithmic comparison for a two-site twirl**: `D(ρ‖E_e ρ) ≤ (10 + (52/5) log q^{4k}) JS(ρ, E_e ρ)`. -/
theorem Drel_gateCE_le_qjs (hq : 1 ≤ q) (hpk : p + p' ≤ k) (e : Edge n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.Drel ρ (gateCE p p' α e ρ) ≤
      (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * Rqc.qjs ρ (gateCE p p' α e ρ) := by
  have hE := isCondExp_gateCE (q := q) p p' α e
  exact Rqc.Drel_le_log_mul_qjs hρ (hE.posDef hρ) (by rw [hE.trace]) (one_le_pow₀ (by exact_mod_cast hq))
    (posSemidef_smul_gateCE_sub p p' α hq hpk e hρ.posSemidef)

/-- **The virtual pairs of a window against its gates, routed (congestion 2).** For a virtual path `VP` of `B`:
`Σ_{j < n − 1} D(ρ‖E_{vEdge j} ρ) ≤ 66 (10 + (52/5) log q^{4k}) Σ_{m < |B|} JS(ρ, E_{B_m} ρ)`. -/
theorem sum_Drel_vEdge_le_route (hq : 1 ≤ q) (hpk : p + p' ≤ k) {B : List (Edge n)} (VP : VPath B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    vEdgeSum p p' α VP.v ρ ≤
      66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
        ∑ i ∈ Finset.range B.length, Rqc.qjs ρ (gateSeq p p' α B i ρ) := by
  set KD : ℝ := 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k)) with hKD
  have hKD0 : 0 ≤ KD := by
    have := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hq : (1 : ℝ) ≤ q) : (1 : ℝ) ≤ (q : ℝ) ^ (4 * k))
    rw [hKD]; positivity
  have hf : ∀ m : ℕ, 0 ≤ Rqc.qjs ρ (gateSeq p p' α B m ρ) := fun m => by
    have hG := isCondExp_gateSeq (q := q) p p' α B m
    exact Rqc.qjs_nonneg_of_trace_re_eq hρ (hG.posDef hρ) (by rw [hG.trace])
  have hgate : ∀ (j : Fin (n - 1)) (i : Fin (VP.len j - 1)),
      Rqc.qjs ρ (gateCE p p' α (blockEdge (VP.seg j) i) ρ) = Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) := by
    intro j i
    have h := gateCE_eq_of_edgeSym_eq (q := q) p p' α (VP.gate_sym j i)
    simp only [List.get_eq_getElem] at h
    rw [gateSeq_of_lt p p' α (VP.gate j i).2, h]
  have hj : ∀ j : Fin (n - 1),
      Rqc.Drel ρ (gateCE p p' α (vEdge VP.v j (by have := j.2; omega)) ρ) ≤
        KD * (33 * ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ)) := by
    intro j
    have h1 := Drel_gateCE_le_qjs p p' α hq hpk (vEdge VP.v j (by have := j.2; omega)) hρ
    have h2 := qjs_gateCE_le_seg p p' α (VP.seg j) (VP.len_le_four j)
      (vEdge VP.v j (by have := j.2; omega)) (VP.ends_mem j).1 (VP.ends_mem j).2 hρ
    rw [Finset.sum_congr rfl fun i _ => hgate j i] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hKD0)
  have hcount : ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) ≤
      2 * ∑ m : Fin B.length, Rqc.qjs ρ (gateSeq p p' α B m ρ) := by
    rw [show ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) =
        ∑ x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)), Rqc.qjs ρ (gateSeq p p' α B (VP.gate x.1 x.2) ρ) from
      (Fintype.sum_sigma (fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        Rqc.qjs ρ (gateSeq p p' α B (VP.gate x.1 x.2) ρ))).symm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Σ j : Fin (n - 1), Fin (VP.len j - 1)))
      (fun x => VP.gate x.1 x.2), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast VP.cong m) (hf m)
  calc vEdgeSum p p' α VP.v ρ
      ≤ ∑ j : Fin (n - 1), KD * (33 *
          ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ)) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = 33 * KD *
          ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 33 * KD * (2 * ∑ m : Fin B.length, Rqc.qjs ρ (gateSeq p p' α B m ρ)) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 66 * KD * ∑ i ∈ Finset.range B.length, Rqc.qjs ρ (gateSeq p p' α B i ρ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Rqc.qjs ρ (gateSeq p p' α B i ρ))]
        ring

end Route

section Window

/-- The virtual pairs after a `g`-sweep: `vEdgeSum ≤ 2 · 33 · arbPsweep · (S(ρ') − S(ρ))`. -/
theorem vEdgeSum_chanList_le_route (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 1 ≤ q) {p p' : ℕ} (hpk : p + p' ≤ k)
    {B : List (Edge n)} (hB : IsGSweep g B) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    vEdgeSum p p' α (hVP B hB.1).some.v (chanList p p' α B ρ) ≤
      2 * 33 * arbPsweep q k g * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  have hρ' := posDef_chanList p p' α B hρ
  have h1 := sum_Drel_vEdge_le_route p p' α hq hpk (hVP B hB.1).some hρ'
  have h2 := sum_qjs_gateSweep_le_vnEntropy p p' α hB hρ htr
  have hKD0 : 0 ≤ 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k)) := by
    have := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hq : (1 : ℝ) ≤ q) : (1 : ℝ) ≤ (q : ℝ) ^ (4 * k))
    positivity
  have hP : arbPsweep q k g = 2 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * (g : ℝ) ^ 2 := by
    rw [arbPsweep, Real.log_pow]
    push_cast
    ring
  calc _ ≤ _ := h1
    _ ≤ 66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
          (2 * (g : ℝ) ^ 2 * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [hP]; ring

/-- Blocks of the virtual order chosen by `hVP`, after a `g`-sweep, routed: `≤ 2 a0R (S(ρ') − S(ρ))`. -/
theorem sum_blocksV_chanList_le_route (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k) {B : List (Edge n)} (hB : IsGSweep g B)
    (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i : Fin (n / arbEll n q k θ - 1), Rqc.Drel (chanList p p' α B ρ)
        (regionCE p p' α (blockSitesV (hVP B hB.1).some.v (arbEll n q k θ) i) (chanList p p' α B ρ)) ≤
      2 * arbA0R n q k g Δ θ * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := sum_Drel_regionCE_blocksV_le p p' α hq hk hn2 hθ hθ2 hΔ hgap hpk (hVP B hB.1).some.v hρ' htr'
  have h2 := vEdgeSum_chanList_le_route hVP (by omega) hpk hB α hρ htr
  have hK : 0 ≤ 2 * arbKblk n q k Δ θ := by linarith [arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans (le_of_eq ?_))
  unfold arbA0R
  ring

/-- **Per-window block bound, routed**: `Σ_i D(ρ'‖E_{blockSitesV v ℓ i} ρ') ≤ 2 a0R (S(ρ') − S(ρ))`. -/
theorem winBlk_arbR (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k) :
    WinBlk n q g p p' (arbEll n q k θ) (2 * arbA0R n q k g Δ θ) := fun B hB =>
  ⟨(hVP B hB.1).some.v, fun α _ _ _ hρ htr =>
    sum_blocksV_chanList_le_route hVP hq hk hn2 hθ hθ2 hΔ hgap hpk hB α hρ htr⟩

/-- **Per-window single-region bound, routed**: `D(ρ'‖E_{pathSitesV v 0 b} ρ') ≤ a0R (S(ρ') − S(ρ))`. -/
theorem winCoh_arbR (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k) {b : ℕ} (hb : 2 ≤ b)
    (hbℓ : b ≤ 3 * arbEll n q k θ) (hbn : b ≤ n) :
    WinCoh n q g p p' b (arbA0R n q k g Δ θ) := fun B hB =>
  ⟨(hVP B hB.1).some.v, fun α _ _ ρ hρ htr => by
    have hρ' := posDef_chanList p p' α B hρ
    have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
    have h1 := Drel_pathSitesV_le p p' α hq hΔ hgap hpk (hVP B hB.1).some.v hb hbℓ hbn hρ' htr'
    have h2 := vEdgeSum_chanList_le_route hVP (by omega) hpk hB α hρ htr
    have hK : 0 ≤ arbKblk n q k Δ θ := le_trans (by norm_num) (arbKblk_ge_four hq hΔ)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans (le_of_eq ?_))
    unfold arbA0R
    ring⟩

/-- **Per-window bound on a small system, routed** (`n < 2ℓ`, every sector): `D(ρ'‖E ρ') ≤ a0R (S(ρ') − S(ρ))`. -/
theorem winBound_smallR (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hn2 : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : n < 2 * arbEll n q k θ)
    {p p' : ℕ} (hpk : p + p' ≤ k) :
    WinBound n q g p p' (arbA0R n q k g Δ θ) 0 := fun B hB α _ _ ρ hρ htr => by
  obtain ⟨v, hv⟩ := winCoh_arbR (g := g) (θ := θ) hVP hq hΔ hgap hpk (b := n) hn2 (by omega) le_rfl B hB
  rw [haarCE_eq_regionCE_univ, ← pathSitesV_zero_full v, add_zero]
  exact hv α ρ hρ htr

/-- **Per-window bound on a large system, routed** (`2ℓ ≤ n`), given the gluing bound `hglue` along every virtual
order: `D(ρ'‖E ρ') ≤ 2 a0R (S(ρ') − S(ρ)) + tmin/16`. -/
theorem winBound_largeR (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k)
    (hglue : ∀ (v : Fin n ≃ Fin n) (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel ρ (haarCE p p' α ρ) ≤ ∑ i : Fin (n / arbEll n q k θ - 1),
        Rqc.Drel ρ (regionCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 16) :
    WinBound n q g p p' (2 * arbA0R n q k g Δ θ) (midTmin k θ / 16) := fun B hB α _ _ ρ hρ htr => by
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := hglue (hVP B hB.1).some.v α (chanList p p' α B ρ) hρ' htr'
  have h2 := sum_blocksV_chanList_le_route hVP hq hk hn2 hθ hθ2 hΔ hgap hpk hB α hρ htr
  linarith

end Window

end StrongKDesign
