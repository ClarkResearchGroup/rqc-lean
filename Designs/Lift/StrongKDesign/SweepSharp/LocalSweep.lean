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

end Blocks

end StrongKDesign

end
