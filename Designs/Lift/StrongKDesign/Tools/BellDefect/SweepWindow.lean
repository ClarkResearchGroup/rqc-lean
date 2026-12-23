import StrongKDesign.Graph.Cells.GraphWindow
import StrongKDesign.SweepStatement
import StrongKDesign.Tools.BellDefect.SingleStatic
import StrongKDesign.Tools.SweepPrefix

/-!
# Edge terms along one graph sweep

For a graph sweep `B` of `G` (`GraphSweep G g B`) every site lies in at most `g + 1` gates (`card_siteIdx_le`), and
the degree of `G` is at most `g + 1`. This file bounds the edge terms at the end of the sweep and at every time inside
it by the entropy produced in the sweep (estimates (26), (27) of `Notes/strong_designs_unified.pdf`).

## Main results

* `card_siteIdx_le`, `card_inc_le`: gates and edges at a site;
* `edgeDF_prefix_le`: the independent twirl of one edge at a time inside the sweep;
* `sum_edge_touch_le`: the production of the gates near an edge, summed over the edges;
* `sum_edgeDE_le_production`: the edge terms `D(ρ‖E_z ρ)` at the end of the sweep.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n g : ℕ}

/-! ## Gates at a site -/

/-- The gates `i < |B|` that act on the site `v`. -/
def siteIdx (B : List (Edge n)) (v : Fin n) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin B.length => v = (B.get i).1.1 ∨ v = (B.get i).1.2).map Fin.valEmbedding

theorem mem_siteIdx {B : List (Edge n)} {v : Fin n} {i : ℕ} :
    i ∈ siteIdx B v ↔ ∃ h : i < B.length, v = (B[i]'h).1.1 ∨ v = (B[i]'h).1.2 := by
  simp only [siteIdx, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨j, h, rfl⟩
    exact ⟨j.2, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨i, h⟩, h', rfl⟩

/-- Every site lies in at most `g + 1` gates of a `g`-sweep. -/
theorem card_siteIdx_le {B : List (Edge n)} (hB : IsGSweep g B) (v : Fin n) : (siteIdx B v).card ≤ g + 1 := by
  rw [siteIdx, Finset.card_map]
  set I := Finset.univ.filter fun i : Fin B.length => v = (B.get i).1.1 ∨ v = (B.get i).1.2 with hI
  rcases I.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · have hm := Finset.min'_mem I h
    set m := I.min' h
    have hsub : I ⊆ insert m (Finset.univ.filter fun j : Fin B.length => m < j ∧ Touches (B.get m) (B.get j)) := by
      intro j hj
      rcases (Finset.min'_le I j hj).eq_or_lt with h1 | h1
      · rw [← h1]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩)
        have h2 := (Finset.mem_filter.1 hm).2
        have h3 := (Finset.mem_filter.1 hj).2
        unfold Touches
        rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [← h2, ← h3] <;> tauto
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.add_le_add_right (hB.2 m).1 1

/-- The gates that share a site with the pair `z`. -/
def touchIdx (B : List (Edge n)) (z : Sym2 (Fin n)) : Finset ℕ := z.toFinset.biUnion (siteIdx B)

theorem card_toFinset_le_two (z : Sym2 (Fin n)) : z.toFinset.card ≤ 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    refine (Finset.card_le_card (t := {a, b}) fun x hx => ?_).trans Finset.card_le_two
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    simpa using hx

theorem card_touchIdx_le {B : List (Edge n)} (hB : IsGSweep g B) (z : Sym2 (Fin n)) :
    (touchIdx B z).card ≤ 2 * (g + 1) := by
  refine (Finset.card_biUnion_le_card_mul _ _ (g + 1) fun v _ => card_siteIdx_le hB v).trans ?_
  exact Nat.mul_le_mul_right _ (card_toFinset_le_two z)

theorem lt_of_mem_touchIdx {B : List (Edge n)} {z : Sym2 (Fin n)} {i : ℕ} (h : i ∈ touchIdx B z) :
    i < B.length := by
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 h
  exact (mem_siteIdx.1 hv).1

/-- The edges of `G` at the site `v`. -/
theorem card_inc_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    (v : Fin n) : (G.edgeFinset.filter fun z => v ∈ z).card ≤ g + 1 := by
  classical
  refine le_trans ?_ (card_siteIdx_le hB.1 v)
  have hsub : (G.edgeFinset.filter fun z => v ∈ z) ⊆
      (siteIdx B v).image fun i => if h : i < B.length then edgeSym (B[i]'h) else s(v, v) := by
    intro z hz
    obtain ⟨hzE, hvz⟩ := Finset.mem_filter.1 hz
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hvz
    have hadj : G.Adj v w := by simpa using hzE
    obtain ⟨e, he, hes⟩ := hB.2 v w hadj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    refine Finset.mem_image.2 ⟨i, mem_siteIdx.2 ⟨hi, ?_⟩, by simp only [hi, ↓reduceDIte]; exact hes⟩
    have h1 : v ∈ edgeSym B[i] := by rw [hes]; exact Sym2.mem_mk_left _ _
    exact Sym2.mem_iff.1 h1
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The terms of the gates near an edge, summed over the edges of `G`. -/
theorem sum_edge_touch_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    {l : ℕ → ℝ} (hl : ∀ j < B.length, 0 ≤ l j) :
    ∑ z ∈ G.edgeFinset, ∑ j ∈ touchIdx B z, l j ≤ 2 * ((g : ℝ) + 1) * ∑ j ∈ Finset.range B.length, l j := by
  classical
  have h1 : ∑ z ∈ G.edgeFinset, ∑ j ∈ touchIdx B z, l j =
      ∑ j ∈ Finset.range B.length, ∑ z ∈ G.edgeFinset.filter fun z => j ∈ touchIdx B z, l j := by
    refine Finset.sum_comm' fun z j => ?_
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, lt_of_mem_touchIdx h.2⟩, fun h => h.1⟩
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hl j hj')
  have hsub : (G.edgeFinset.filter fun z => j ∈ touchIdx B z) ⊆
      (G.edgeFinset.filter fun z => (B[j]'hj').1.1 ∈ z) ∪ G.edgeFinset.filter fun z => (B[j]'hj').1.2 ∈ z := by
    intro z hz
    obtain ⟨hzE, h⟩ := Finset.mem_filter.1 hz
    obtain ⟨v, hv, hjv⟩ := Finset.mem_biUnion.1 h
    rw [Sym2.mem_toFinset] at hv
    obtain ⟨_, h2⟩ := mem_siteIdx.1 hjv
    rcases h2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hzE, h2 ▸ hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hzE, h2 ▸ hv⟩)
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h3 := card_inc_le hB (B[j]'hj').1.1
  have h4 := card_inc_le hB (B[j]'hj').1.2
  have h5 : (G.edgeFinset.filter fun z => j ∈ touchIdx B z).card ≤ 2 * (g + 1) := by omega
  exact_mod_cast h5

/-! ## Edge terms inside a sweep -/

/-- The comparison constant `10 + (208/5) k log q` of the independent twirl on two sites. -/
def swK (q k : ℕ) : ℝ := 10 + 208 / 5 * k * Real.log q

theorem swK_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) : 0 ≤ swK q k := by
  unfold swK
  have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  positivity

section Prefix

variable {q r r' k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **Estimate (27)**: the independent twirl of the edge `z` at time `i` inside the sweep. -/
theorem edgeDF_prefix_le (hq : 1 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) {B : List (Edge n)} (hB : IsGSweep g B)
    {ρ : LatM} (hρ : ρ.PosDef) {i : ℕ} (hi : i ≤ B.length) (z : Sym2 (Fin n)) :
    edgeDF (r + 1) (r' + 1) α (sweepState (gateSeq (r + 1) (r' + 1) α B) ρ i) z ≤
      swK q k * (edgeDF (r + 1) (r' + 1) α ρ z + 8 * ((g : ℝ) + 1) * ∑ j ∈ touchIdx B z,
        Rqc.Drel (sweepState (gateSeq (r + 1) (r' + 1) α B) ρ j)
          (gateSeq (r + 1) (r' + 1) α B j (sweepState (gateSeq (r + 1) (r' + 1) α B) ρ j))) := by
  have hF : ∀ j < B.length, IsCondExp (gateSeq (q := q) (r + 1) (r' + 1) α B j) :=
    fun j _ => isCondExp_gateSeq _ _ α B j
  have hE := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α z.toFinset
  have hst := sweepState_posDef_trace _ hF hρ
  set R := sweepState (gateSeq (r + 1) (r' + 1) α B) ρ with hR
  have hcomm : ∀ j < B.length, j ∉ touchIdx B z → ∀ X : LatM,
      latIndepCE (r + 1) (r' + 1) α z.toFinset (gateSeq (r + 1) (r' + 1) α B j X) =
        gateSeq (r + 1) (r' + 1) α B j (latIndepCE (r + 1) (r' + 1) α z.toFinset X) := by
    intro j hj hjz X
    rw [gateSeq_of_lt _ _ α hj]
    refine (gateCE_latIndepCE_comm (r + 1) (r' + 1) α B[j] ?_ X).symm
    rw [Finset.disjoint_left]
    intro v hv hvz
    refine hjz (Finset.mem_biUnion.2 ⟨v, hvz, mem_siteIdx.2 ⟨hj, ?_⟩⟩)
    simpa using hv
  have h1 := qjs_prefix_le _ hF hE (touchIdx B z) (fun j hj => lt_of_mem_touchIdx hj) hcomm hρ hi
  rw [← hR] at h1
  have hS0 : 0 ≤ ∑ j ∈ touchIdx B z, Rqc.Drel (R j) (gateSeq (r + 1) (r' + 1) α B j (R j)) :=
    Finset.sum_nonneg fun j hj => by
      have hj' := lt_of_mem_touchIdx hj
      exact (hF j hj').Drel_nonneg_of_posDef (hst j hj'.le).1
  have hcard : ((touchIdx B z).card : ℝ) ≤ 2 * ((g : ℝ) + 1) := by exact_mod_cast card_touchIdx_le hB z
  have h2 : Rqc.qjs (R i) (latIndepCE (r + 1) (r' + 1) α z.toFinset (R i)) ≤
      edgeDF (r + 1) (r' + 1) α ρ z + 8 * ((g : ℝ) + 1) * ∑ j ∈ touchIdx B z,
        Rqc.Drel (R j) (gateSeq (r + 1) (r' + 1) α B j (R j)) := by
    refine h1.trans ?_
    unfold edgeDF
    have := mul_le_mul_of_nonneg_right hcard hS0
    linarith
  -- the comparison of the two divergences
  have hRi := (hst i hi).1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog := Real.log_nonneg hq1
  have hc1 : (1 : ℝ) ≤ ((q : ℝ) ^ z.toFinset.card) ^ (2 * ((r + 1) + (r' + 1))) := one_le_pow₀ (one_le_pow₀ hq1)
  have h3 := Rqc.Drel_le_log_mul_qjs hRi (hE.posDef hRi) (by rw [hE.trace]) hc1
    (posSemidef_smul_latIndepCE_sub' z.toFinset hRi.posSemidef)
  have hJ0 : 0 ≤ Rqc.qjs (R i) (latIndepCE (r + 1) (r' + 1) α z.toFinset (R i)) :=
    Rqc.qjs_nonneg_of_trace_re_eq hRi (hE.posDef hRi) (by rw [hE.trace])
  have hKc : 10 + 52 / 5 * Real.log (((q : ℝ) ^ z.toFinset.card) ^ (2 * ((r + 1) + (r' + 1)))) ≤ swK q k := by
    rw [Real.log_pow, Real.log_pow]
    unfold swK
    have h4 : ((2 * ((r + 1) + (r' + 1)) : ℕ) : ℝ) * (z.toFinset.card : ℝ) ≤ 4 * k := by
      have : 2 * ((r + 1) + (r' + 1)) * z.toFinset.card ≤ 2 * k * 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrk) (card_toFinset_le_two z)
      have h5 : ((2 * ((r + 1) + (r' + 1)) * z.toFinset.card : ℕ) : ℝ) ≤ ((2 * k * 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h5 ⊢
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hlog
    linarith
  calc edgeDF (r + 1) (r' + 1) α (R i) z
      ≤ _ := h3
    _ ≤ swK q k * Rqc.qjs (R i) (latIndepCE (r + 1) (r' + 1) α z.toFinset (R i)) :=
        mul_le_mul_of_nonneg_right hKc hJ0
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (swK_nonneg hq k)

end Prefix

/-! ## Edge terms at the end of a sweep -/

/-- **Estimate (26)**: the edge terms at the end of a graph sweep are bounded by the entropy produced in it. -/
theorem sum_edgeDE_le_production {q k p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (hq : 1 ≤ q)
    (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ z ∈ G.edgeFinset, edgeDE p p' α (chanList p p' α B ρ) z ≤
      arbPsweep q k g * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  classical
  have hpd := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := sum_Drel_gateSweep_le_vnEntropy p p' α hq hpk hB.1 hρ htr
  rw [sweepConstJSLog_pow] at h1
  refine le_trans ?_ h1
  set σ := chanList p p' α B ρ
  have hex : ∀ z ∈ G.edgeFinset, ∃ i, ∃ hi : i < B.length, edgeSym (B[i]'hi) = z := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      obtain ⟨f, hf, hfe⟩ := hB.2 a b (by simpa using hz)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact ⟨i, hi, hfe⟩
  choose! idx hlt hsym using hex
  have hnn : ∀ i, 0 ≤ Rqc.Drel σ (gateSeq p p' α B i σ) := fun i =>
    (isCondExp_gateSeq p p' α B i).Drel_nonneg_of_posDef hpd
  calc ∑ z ∈ G.edgeFinset, edgeDE p p' α σ z
      = ∑ z ∈ G.edgeFinset, Rqc.Drel σ (gateSeq p p' α B (idx z) σ) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [gateSeq_of_lt p p' α (hlt z hz), ← edgeDE_edgeSym, hsym z hz]
    _ = ∑ i ∈ G.edgeFinset.image idx, Rqc.Drel σ (gateSeq p p' α B i σ) := by
        rw [Finset.sum_image fun z hz z' hz' h => by
          have h1 := hsym z hz
          have h2 := hsym z' hz'
          rw [← h1, ← h2]
          simp only [h]]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (hlt z hz)) fun i _ _ => hnn i

end StrongKDesign

end
