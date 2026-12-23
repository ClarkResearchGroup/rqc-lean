import StrongKDesign.SweepSharp.Local
import StrongKDesign.Middle.ArbRoute
import StrongKDesign.Tools.BellDefect.SweepWindow

/-!
# Block costs against the entropy production of one graph sweep

`B` is a graph sweep of `G` (`GraphWin G g B`), `ρ` the state before it, `σ = chanList B ρ` the state after it and
`S(σ) − S(ρ)` the entropy produced. A family of connected blocks `(Γ_b, U_b)` of edges of `G` has `|U_b| ≤ A` and
every edge of `G` in at most `ν` of the `Γ_b`.

## Main results

* `sum_edgeQJS_le_production`: `Σ_{z ∈ E(G)} qjs(σ, E_z σ) ≤ 2 g² (S(σ) − S(ρ))`;
* **`sum_blocks_Drel_regionCE_le`**: `Σ_b D(σ‖E_{U_b} σ) ≤ locC q γ · k · A · ν · 2 g² (S(σ) − S(ρ))`;
* **`sum_blocks_Drel_latIndepCE_le`**: the same for `D(σ‖F_{U_b} σ)`, up to `Σ_b D(E_{U_b} σ‖F_{U_b} σ)`
  (estimate (6.5));
* `edgeQJSF_prefix_le`, **`Drel_latIndepCE_prefix_le_source`**, `sum_srcL_le`: at any time inside the sweep,
  `D(ξ‖F_U ξ) ≤ locC q γ · k · |U| · Σ_{z ∈ Γ} srcL z` with weights `srcL` independent of `U` and of the time
  (estimate (6.6));
* `sum_edgeDF_le_sum_blocks`: `Σ_{z ∈ E(G)} D(ρ‖F_z ρ) ≤ (g + 1) · A · Σ_b D(ρ‖F_{U_b} ρ)` for blocks covering the
  edges.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q k g : ℕ} {γ : ℝ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

/-- **The edge terms in `qjs` form at the end of a graph sweep** are bounded by the entropy produced in it. -/
theorem sum_edgeQJS_le_production {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)}
    (hB : GraphWin G g B) {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ z ∈ G.edgeFinset, edgeQJS p p' α (chanList p p' α B ρ) z ≤
      2 * (g : ℝ) ^ 2 * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  classical
  have hpd := posDef_chanList p p' α B hρ
  refine le_trans ?_ (sum_qjs_gateSweep_le_vnEntropy p p' α hB.1 hρ htr)
  set σ := chanList p p' α B ρ
  have hex : ∀ z ∈ G.edgeFinset, ∃ i, ∃ hi : i < B.length, edgeSym (B[i]'hi) = z := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      obtain ⟨f, hf, hfe⟩ := hB.2 a b (by simpa using hz)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact ⟨i, hi, hfe⟩
  choose! idx hlt hsym using hex
  have hnn : ∀ i, 0 ≤ Rqc.qjs σ (gateSeq p p' α B i σ) := fun i => by
    have hE := isCondExp_gateSeq (q := q) p p' α B i
    exact Rqc.qjs_nonneg_of_trace_re_eq hpd (hE.posDef hpd) (by rw [hE.trace])
  calc ∑ z ∈ G.edgeFinset, edgeQJS p p' α σ z
      = ∑ z ∈ G.edgeFinset, Rqc.qjs σ (gateSeq p p' α B (idx z) σ) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        unfold edgeQJS
        rw [gateSeq_of_lt p p' α (hlt z hz), ← edgeCE_edgeSym, hsym z hz]
    _ = ∑ i ∈ G.edgeFinset.image idx, Rqc.qjs σ (gateSeq p p' α B i σ) := by
        rw [Finset.sum_image fun z hz z' hz' h => by
          have h1 := hsym z hz
          have h2 := hsym z' hz'
          rw [← h1, ← h2]
          simp only [h]]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (hlt z hz)) fun i _ _ => hnn i

/-- A family of edge sets inside `E` with every edge used at most `ν` times. -/
theorem sum_sum_le_of_overlap {β V : Type*} [DecidableEq V] (s : Finset β) (Γ : β → Finset V) (E : Finset V)
    {ν : ℕ} (hsub : ∀ b ∈ s, Γ b ⊆ E) (hov : ∀ z ∈ E, (s.filter fun b => z ∈ Γ b).card ≤ ν) {f : V → ℝ}
    (hf : ∀ z, 0 ≤ f z) : ∑ b ∈ s, ∑ z ∈ Γ b, f z ≤ ν * ∑ z ∈ E, f z := by
  have h : ∑ b ∈ s, ∑ z ∈ Γ b, f z = ∑ z ∈ E, ∑ _b ∈ s.filter fun b => z ∈ Γ b, f z := by
    refine Finset.sum_comm' fun b z => ?_
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, hsub b h.1 h.2⟩, fun h => h.1⟩
  rw [h, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hov z hz) (hf z)

section Blocks

variable {β : Type*} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} {s : Finset β}
  {Γ : β → Finset (Sym2 (Fin n))} {U : β → Finset (Fin n)} {A ν : ℕ}

/-- **Block costs against the production of one sweep, shared twirl.** -/
theorem sum_blocks_Drel_regionCE_le (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : GraphWin G g B) (hU : ∀ b ∈ s, ConnOn (Γ b) (U b)) (hΓ : ∀ b ∈ s, (Γ b).Nonempty)
    (hsub : ∀ b ∈ s, Γ b ⊆ G.edgeFinset) (hA : ∀ b ∈ s, (U b).card ≤ A)
    (hov : ∀ z ∈ G.edgeFinset, (s.filter fun b => z ∈ Γ b).card ≤ ν)
    {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ b ∈ s, Rqc.Drel (chanList p p' α B ρ) (regionCE p p' α (U b) (chanList p p' α B ρ)) ≤
      locC q γ * k * A * ν * (2 * (g : ℝ) ^ 2 *
        (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)) := by
  have hpd := posDef_chanList p p' α B hρ
  have hprod := sum_edgeQJS_le_production (p := p) (p' := p') (α := α) hB hρ htr
  set σ := chanList p p' α B ρ
  have hnn := edgeQJS_nonneg p p' α hpd
  have hK : 0 ≤ locC q γ * k * A := by
    have := locC_nonneg hq γ
    positivity
  have h1 : ∑ b ∈ s, Rqc.Drel σ (regionCE p p' α (U b) σ) ≤
      ∑ b ∈ s, locC q γ * k * A * ∑ z ∈ Γ b, edgeQJS p p' α σ z := by
    refine Finset.sum_le_sum fun b hb => ?_
    refine (Drel_regionCE_le_sum_qjs p p' α hq hγ hgap hr hpk (hU b hb) (hΓ b hb) hpd).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun z _ => hnn z))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA b hb) (by have := locC_nonneg hq γ; positivity)
  refine h1.trans ?_
  rw [← Finset.mul_sum, mul_assoc (locC q γ * k * A) (ν : ℝ)]
  refine mul_le_mul_of_nonneg_left ((sum_sum_le_of_overlap s Γ G.edgeFinset hsub hov hnn).trans ?_) hK
  exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)

/-- `D(ρ‖F_U ρ) = D(ρ‖E_U ρ) + D(E_U ρ‖F_U ρ)`. -/
theorem Drel_latIndepCE_eq_add (U : Finset (Fin n)) (ρ : LatM) :
    Rqc.Drel ρ (latIndepCE p p' α U ρ) = Rqc.Drel ρ (regionCE p p' α U ρ) +
      Rqc.Drel (regionCE p p' α U ρ) (latIndepCE p p' α U ρ) := by
  have h := (isCondExp_regionCE (q := q) p p' α U).Drel_chain' ρ (latIndepCE p p' α U ρ)
  rwa [regionCE_latIndepCE] at h

/-- **Block costs against the production of one sweep, independent twirl** (estimate (6.5)). -/
theorem sum_blocks_Drel_latIndepCE_le (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : GraphWin G g B) (hU : ∀ b ∈ s, ConnOn (Γ b) (U b)) (hΓ : ∀ b ∈ s, (Γ b).Nonempty)
    (hsub : ∀ b ∈ s, Γ b ⊆ G.edgeFinset) (hA : ∀ b ∈ s, (U b).card ≤ A)
    (hov : ∀ z ∈ G.edgeFinset, (s.filter fun b => z ∈ Γ b).card ≤ ν)
    {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ b ∈ s, Rqc.Drel (chanList p p' α B ρ) (latIndepCE p p' α (U b) (chanList p p' α B ρ)) ≤
      locC q γ * k * A * ν * (2 * (g : ℝ) ^ 2 *
          (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)) +
        ∑ b ∈ s, Rqc.Drel (regionCE p p' α (U b) (chanList p p' α B ρ))
          (latIndepCE p p' α (U b) (chanList p p' α B ρ)) := by
  rw [Finset.sum_congr rfl fun b _ => Drel_latIndepCE_eq_add (p := p) (p' := p') (α := α) (U b) _,
    Finset.sum_add_distrib]
  exact add_le_add (sum_blocks_Drel_regionCE_le hq hγ hgap hr hpk hB hU hΓ hsub hA hov hρ htr) le_rfl

/-- **Edge independent terms against the block terms**, for blocks covering the edges of `G`. -/
theorem sum_edgeDF_le_sum_blocks (hq : 1 ≤ q) (hB : GraphWin G g B) (hU : ∀ b ∈ s, ConnOn (Γ b) (U b))
    (hsub : ∀ b ∈ s, Γ b ⊆ G.edgeFinset) (hcov : ∀ z ∈ G.edgeFinset, ∃ b ∈ s, z ∈ Γ b)
    (hA : ∀ b ∈ s, (U b).card ≤ A) {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ z ∈ G.edgeFinset, edgeDF p p' α ρ z ≤
      ((g : ℝ) + 1) * A * ∑ b ∈ s, Rqc.Drel ρ (latIndepCE p p' α (U b) ρ) := by
  classical
  have hnn := edgeDF_nonneg p p' α hρ htr
  have h1 : ∑ z ∈ G.edgeFinset, edgeDF p p' α ρ z ≤ ∑ b ∈ s, ∑ z ∈ Γ b, edgeDF p p' α ρ z := by
    have h : ∑ b ∈ s, ∑ z ∈ Γ b, edgeDF p p' α ρ z =
        ∑ z ∈ G.edgeFinset, ∑ _b ∈ s.filter fun b => z ∈ Γ b, edgeDF p p' α ρ z := by
      refine Finset.sum_comm' fun b z => ?_
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2⟩, hsub b h.1 h.2⟩, fun h => h.1⟩
    rw [h]
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨b, hb, hzb⟩ := hcov z hz
    exact Finset.single_le_sum (f := fun _ => edgeDF p p' α ρ z) (fun _ _ => hnn z)
      (Finset.mem_filter.2 ⟨hb, hzb⟩)
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hD : 0 ≤ Rqc.Drel ρ (latIndepCE p p' α (U b) ρ) := by
    have hE := isCondExp_latIndepCE (q := q) p p' α (U b)
    exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)
  have hz : ∀ z ∈ Γ b, edgeDF p p' α ρ z ≤ Rqc.Drel ρ (latIndepCE p p' α (U b) ρ) := fun z hz =>
    Drel_latIndepCE_mono p p' α hq
      (fun x hx => ((hU b hb).2.1 x).2 ⟨z, hz, Sym2.mem_toFinset.1 hx⟩) hρ htr
  have hcard : (Γ b).card ≤ (g + 1) * A := by
    have hc : Γ b ⊆ (U b).biUnion fun v => G.edgeFinset.filter fun z => v ∈ z := by
      intro z hz'
      obtain ⟨v, hv⟩ : ∃ v, v ∈ z := ⟨_, Sym2.out_fst_mem z⟩
      exact Finset.mem_biUnion.2 ⟨v, ((hU b hb).2.1 v).2 ⟨z, hz', hv⟩,
        Finset.mem_filter.2 ⟨hsub b hb hz', hv⟩⟩
    refine (Finset.card_le_card hc).trans ?_
    refine (Finset.card_biUnion_le_card_mul _ _ (g + 1) fun v _ => card_inc_le hB v).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (hA b hb)
  refine (Finset.sum_le_sum hz).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD

end Blocks

/-! ## Source weights inside a sweep -/

variable (p p' α) in
/-- The weight of the edge `z` in the sweep `B` started at `ρ`:
`D(ρ‖F_z ρ) + 8 (g + 1) Σ_{gates j touching z} D(ρ_j‖E_j ρ_j)`. -/
def srcL (g : ℕ) (B : List (Edge n)) (ρ : LatM) (z : Sym2 (Fin n)) : ℝ :=
  edgeDF p p' α ρ z + 8 * ((g : ℝ) + 1) * ∑ j ∈ touchIdx B z,
    Rqc.Drel (sweepState (gateSeq p p' α B) ρ j)
      (gateSeq p p' α B j (sweepState (gateSeq p p' α B) ρ j))

/-- The independent twirl of the edge `z` at any time inside the sweep, in `qjs` form (no factor `k`). -/
theorem edgeQJSF_prefix_le {B : List (Edge n)} (hB : IsGSweep g B) {ρ : LatM} (hρ : ρ.PosDef) {i : ℕ}
    (hi : i ≤ B.length) (z : Sym2 (Fin n)) :
    edgeQJSF p p' α (sweepState (gateSeq p p' α B) ρ i) z ≤ srcL p p' α g B ρ z := by
  have hF : ∀ j < B.length, IsCondExp (gateSeq (q := q) p p' α B j) :=
    fun j _ => isCondExp_gateSeq _ _ α B j
  have hE := isCondExp_latIndepCE (q := q) p p' α z.toFinset
  have hst := sweepState_posDef_trace _ hF hρ
  have hcomm : ∀ j < B.length, j ∉ touchIdx B z → ∀ X : LatM,
      latIndepCE p p' α z.toFinset (gateSeq p p' α B j X) =
        gateSeq p p' α B j (latIndepCE p p' α z.toFinset X) := by
    intro j hj hjz X
    rw [gateSeq_of_lt _ _ α hj]
    refine (gateCE_latIndepCE_comm p p' α B[j] ?_ X).symm
    rw [Finset.disjoint_left]
    intro v hv hvz
    refine hjz (Finset.mem_biUnion.2 ⟨v, hvz, mem_siteIdx.2 ⟨hj, ?_⟩⟩)
    simpa using hv
  have h1 := qjs_prefix_le _ hF hE (touchIdx B z) (fun j hj => lt_of_mem_touchIdx hj) hcomm hρ hi
  have hS0 : 0 ≤ ∑ j ∈ touchIdx B z, Rqc.Drel (sweepState (gateSeq p p' α B) ρ j)
      (gateSeq p p' α B j (sweepState (gateSeq p p' α B) ρ j)) :=
    Finset.sum_nonneg fun j hj => by
      have hj' := lt_of_mem_touchIdx hj
      exact (hF j hj').Drel_nonneg_of_posDef (hst j hj'.le).1
  have hcard : ((touchIdx B z).card : ℝ) ≤ 2 * ((g : ℝ) + 1) := by exact_mod_cast card_touchIdx_le hB z
  unfold edgeQJSF srcL edgeDF
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_right hcard hS0
  linarith

/-- **The source bound** (estimate (6.6)): the independent twirl on any connected set at any time inside the sweep. -/
theorem Drel_latIndepCE_prefix_le_source (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hp : 1 ≤ p)
    (hp' : 1 ≤ p') (hpk : p + p' ≤ k) {B : List (Edge n)} (hB : IsGSweep g B) {Γ : Finset (Sym2 (Fin n))}
    {U : Finset (Fin n)} (hU : ConnOn Γ U) (hΓ : Γ.Nonempty) {ρ : LatM} (hρ : ρ.PosDef) {i : ℕ}
    (hi : i ≤ B.length) :
    Rqc.Drel (sweepState (gateSeq p p' α B) ρ i)
        (latIndepCE p p' α U (sweepState (gateSeq p p' α B) ρ i)) ≤
      locC q γ * k * U.card * ∑ z ∈ Γ, srcL p p' α g B ρ z := by
  have hF : ∀ j < B.length, IsCondExp (gateSeq (q := q) p p' α B j) :=
    fun j _ => isCondExp_gateSeq _ _ α B j
  have hst := (sweepState_posDef_trace _ hF hρ i hi).1
  refine (Drel_latIndepCE_le_sum_qjs p p' α hq hγ hgap hp hp' hpk hU hΓ hst).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => edgeQJSF_prefix_le hB hρ hi z) ?_)
  have := locC_nonneg hq γ
  positivity

/-- The source weights summed over the edges: the edge terms at the start plus the production of the sweep. -/
theorem sum_srcL_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ z ∈ G.edgeFinset, srcL p p' α g B ρ z ≤ ∑ z ∈ G.edgeFinset, edgeDF p p' α ρ z +
      16 * ((g : ℝ) + 1) ^ 2 * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  have hF : ∀ j < B.length, IsCondExp (gateSeq (q := q) p p' α B j) :=
    fun j _ => isCondExp_gateSeq _ _ α B j
  have hst := sweepState_posDef_trace _ hF hρ
  have h1 := sum_edge_touch_le (G := G) hB
    (l := fun j => Rqc.Drel (sweepState (gateSeq p p' α B) ρ j)
      (gateSeq p p' α B j (sweepState (gateSeq p p' α B) ρ j)))
    (fun j hj => (hF j hj).Drel_nonneg_of_posDef (hst j hj.le).1)
  rw [sum_Drel_sweepState_eq_vnEntropy_sub _ hF hρ htr, sweepState_gateSeq] at h1
  unfold srcL
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * ((g : ℝ) + 1) by positivity)
  refine add_le_add le_rfl (h2.trans (le_of_eq ?_))
  ring

end StrongKDesign

end
