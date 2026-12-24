import StrongKDesign.Middle.SweepBrickwork
import RqcLean.Channel.TwirlCommute
import StrongKDesign.Tools.SweepProductionJS
import StrongKDesign.Middle.LawCE
import StrongKDesign.Brickwork.Middle.Snake
import Misc.StrongKDesign.Brickwork.Middle.Snake
import Misc.StrongKDesign.Tools.SweepProductionJS

/-!
# Entropy produced by a brickwork sweep (Eisert Lemma 4.2 on brickwork, Jensen–Shannon route): superseded part

Declarations moved from `Designs/Lift/StrongKDesign/Middle/SweepBrickwork.lean`; what the main line still uses is there.

## Main declarations

* `sum_Drel_gateSweep_le_vnEntropy`: for a `g`-sweep `B`, `p + p' ≤ k`, `q ≥ 1` and a positive definite state `ρ`,
  `Σ_{i<|B|} D(ρ_B‖E_{B_i} ρ_B) ≤ 4 (5 + (104/5) k log q) g² (S(ρ_B) − S(ρ))`, with `ρ_B = chanList p p' α B ρ`
  (the constant is `sweepConstJSLog g (q^{4k})`, `sweepConstJSLog_pow`);
  `sum_Drel_gateSweep_le` is the form with `Σ_j D(ρ_j‖E_{B_j} ρ_j)` on the right.
* `psweepJS D q k = 4 (5 + (104/5) k log q) (4D − 2)²`: the constant `Psweep` of roadmap §2,
  `4 (5 + (104/5) k log q) g²` at the brickwork overlap `g = 4D − 2` (`psweepJS_eq`).
* `sum_Drel_snakeEdge_brickworkSweep_le_vnEntropy`: the same bound for the twirls of the `L^D − 1` snake edges,
  `Σ_j D(ρ_B‖E_{snake edge j} ρ_B) ≤ psweepJS D q k · (S(ρ_B) − S(ρ))` for `B = period L D σ s`, through
  `sum_Drel_snakeEdge_le` (each snake edge is fired by the sweep, distinct snake edges by distinct gates) and
  `gateCE_revEdge` (the gate twirl does not depend on the orientation of the edge).
* `sum_Drel_brickworkSweep_le_vnEntropy`: every brickwork sweep (`period L D σ s`, which fires every snake edge,
  `period_isGSweep_snake`) satisfies the bound with constant `psweepJS D q k`.
* `sum_Drel_gateSweep_le`
* `psweepJS_eq`
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick StrongDesign.GridD

variable {n q : ℕ}

/-! ## The gate CEs of an edge list as a sweep -/

section Sweep

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Eisert Lemma 4.2 for a `g`-sweep of gates, sum form (Jensen–Shannon route).** For a `g`-sweep `B`, `p + p' ≤ k`,
`q ≥ 1` and `ρ ≻ 0`, with `ρ_j = sweepState (gateSeq B) ρ j` (so `ρ_{|B|} = chanList B ρ`):
`Σ_{i<|B|} D(ρ_{|B|}‖E_{B_i} ρ_{|B|}) ≤ 4 (5 + (26/5) log q^{4k}) g² Σ_{j<|B|} D(ρ_j‖E_{B_j} ρ_j)`, and
`4 (5 + (26/5) log q^{4k}) g² = 4 (5 + (104/5) k log q) g²` (`sweepConstJSLog_pow`). -/
theorem sum_Drel_gateSweep_le {g k : ℕ} (hq : 1 ≤ q) (hk : p + p' ≤ k) {B : List (Edge n)} (hB : IsGSweep g B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range B.length, Rqc.Drel (chanList p p' α B ρ) (gateSeq p p' α B i (chanList p p' α B ρ)) ≤
      sweepConstJSLog g ((q : ℝ) ^ (4 * k)) * ∑ j ∈ Finset.range B.length,
        Rqc.Drel (sweepState (gateSeq p p' α B) ρ j)
          (gateSeq p p' α B j (sweepState (gateSeq p p' α B) ρ j)) := by
  rw [← sweepState_gateSeq p p' α B ρ]
  refine sum_Drel_sweep_le_of_overlap_js_log _ (fun j _ => isCondExp_gateSeq p p' α B j)
    (one_le_pow₀ (by exact_mod_cast hq)) (fun j hj X hX => ?_) (fun i hi => card_later_sweepNonComm_le p p' α hB hi)
    (fun j hj => card_earlier_sweepNonComm_le p p' α hB hj) hρ
  rw [gateSeq_of_lt p p' α hj]
  exact posSemidef_smul_gateCE_sub p p' α hq hk _ hX

/-- **Eisert Lemma 4.2 (4.11) for a `g`-sweep of gates (Jensen–Shannon route).** For a `g`-sweep `B`,
`p + p' ≤ k`, `q ≥ 1` and a positive definite state `ρ`, with `ρ_B = chanList p p' α B ρ`:
`Σ_{i<|B|} D(ρ_B‖E_{B_i} ρ_B) ≤ 4 (5 + (26/5) log q^{4k}) g² (S(ρ_B) − S(ρ))`, and
`4 (5 + (26/5) log q^{4k}) g² = 4 (5 + (104/5) k log q) g²` (`sweepConstJSLog_pow`). -/
theorem sum_Drel_gateSweep_le_vnEntropy {g k : ℕ} (hq : 1 ≤ q) (hk : p + p' ≤ k) {B : List (Edge n)}
    (hB : IsGSweep g B) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range B.length, Rqc.Drel (chanList p p' α B ρ) (gateSeq p p' α B i (chanList p p' α B ρ)) ≤
      sweepConstJSLog g ((q : ℝ) ^ (4 * k)) * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  rw [← sweepState_gateSeq p p' α B ρ]
  refine sum_Drel_sweep_le_vnEntropy_of_overlap_js_log _ (fun j _ => isCondExp_gateSeq p p' α B j)
    (one_le_pow₀ (by exact_mod_cast hq)) (fun j hj X hX => ?_) (fun i hi => card_later_sweepNonComm_le p p' α hB hi)
    (fun j hj => card_earlier_sweepNonComm_le p p' α hB hj) hρ htr
  rw [gateSeq_of_lt p p' α hj]
  exact posSemidef_smul_gateCE_sub p p' α hq hk _ hX

end Sweep

/-! ## Brickwork -/

/-- **The logarithmic sweep constant at the index constant `c = q^{4k}`**: `sweepConstJSLog g (q^{4k}) =
4 (5 + (104/5) k log q) g²`, since `log q^{4k} = 4 k log q`. -/
theorem sweepConstJSLog_pow (g q k : ℕ) :
    sweepConstJSLog g ((q : ℝ) ^ (4 * k)) = 4 * (5 + 104 / 5 * (k : ℝ) * Real.log q) * (g : ℝ) ^ 2 := by
  unfold sweepConstJSLog
  rw [Real.log_pow]
  push_cast
  ring

/-- **The sweep constant of brickwork** (roadmap §2 `Psweep`): `4 (5 + (104/5) k log q) g²` at the
brickwork overlap `g = 4D − 2`, in the form `sweepConstJSLog (4D − 2) (q^{4k})`. -/
def psweepJS (D q k : ℕ) : ℝ := sweepConstJSLog (4 * D - 2) ((q : ℝ) ^ (4 * k))

theorem psweepJS_eq (D q k : ℕ) :
    psweepJS D q k = 4 * (5 + 104 / 5 * (k : ℝ) * Real.log q) * ((4 * D - 2 : ℕ) : ℝ) ^ 2 :=
  sweepConstJSLog_pow (4 * D - 2) q k

/-- **Eisert Lemma 4.2 on brickwork (Jensen–Shannon route).** Every brickwork sweep `period L D σ s` (a `(4D − 2)`-sweep
that fires every snake edge, `period_isGSweep_snake`) produces entropy at the rate `psweepJS D q k`: for
`p + p' ≤ k`, `q ≥ 1` and a positive definite state `ρ` on the parallel register of the `L^D` sites, with
`B = period L D σ s` and `ρ_B = chanList p p' α B ρ`,
`Σ_{i<|B|} D(ρ_B‖E_{B_i} ρ_B) ≤ psweepJS D q k · (S(ρ_B) − S(ρ))`. -/
theorem sum_Drel_brickworkSweep_le_vnEntropy {L D q k : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) (hq : 1 ≤ q) (hk : p + p' ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range (period L D σ s).length,
        Rqc.Drel (chanList p p' α (period L D σ s) ρ)
          (gateSeq p p' α (period L D σ s) i (chanList p p' α (period L D σ s) ρ)) ≤
      psweepJS D q k * (Rqc.vnEntropy (chanList p p' α (period L D σ s) ρ) - Rqc.vnEntropy ρ) :=
  sum_Drel_gateSweep_le_vnEntropy p p' α hq hk (period_isGSweep_snake hL hσ s).1 hρ htr

/-! ## Orientation of an edge, and the snake edges of a brickwork sweep -/

section Snake

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Distinct snake edges have distinct pairs of sites. -/
theorem snakeEdge_edgeSym_inj {L D j j' : ℕ} (hj : j + 1 < L ^ D) (hj' : j' + 1 < L ^ D)
    (h : edgeSym (snakeEdge L D j hj) = edgeSym (snakeEdge L D j' hj')) : j = j' := by
  have h' : s(snake L D ⟨j, by omega⟩, snake L D ⟨j + 1, hj⟩) = s(snake L D ⟨j', by omega⟩, snake L D ⟨j' + 1, hj'⟩) :=
    h
  rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Fin.mk.inj ((snake L D).injective h1)
  · have e1 := Fin.mk.inj ((snake L D).injective h1)
    have e2 := Fin.mk.inj ((snake L D).injective h2)
    omega

/-- **The snake edges of a brickwork sweep.** For a positive definite state `ρ'`, the relative entropies to the
twirls of the `L^D − 1` snake edges are bounded by those to the gate twirls of any brickwork sweep: every snake edge
is fired by the sweep (`snakeEdge_mem_period`), distinct snake edges by distinct gates, and the orientation of an
edge does not matter (`gateCE_eq_of_edgeSym_eq`). -/
theorem sum_Drel_snakeEdge_le {L D q : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ)
    {ρ' : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ' : ρ'.PosDef)
    (htr : ρ'.trace.re = 1) :
    ∑ j : Fin (L ^ D - 1), Rqc.Drel ρ' (gateCE p p' α (snakeEdge L D j (by omega)) ρ') ≤
      ∑ i ∈ Finset.range (period L D σ s).length, Rqc.Drel ρ' (gateSeq p p' α (period L D σ s) i ρ') := by
  have hex : ∀ j : Fin (L ^ D - 1), ∃ i, ∃ hi : i < (period L D σ s).length,
      edgeSym (period L D σ s)[i] = edgeSym (snakeEdge L D j (by omega)) := fun j => by
    obtain ⟨e, he, hsym⟩ := snakeEdge_mem_period hσ s (L := L) (j := j) (by omega)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    exact ⟨i, hi, hsym⟩
  choose idx hidx hsym using hex
  have hinj : Function.Injective idx := fun j j' hjj' => by
    have h := hsym j
    simp only [hjj'] at h
    exact Fin.ext (snakeEdge_edgeSym_inj _ _ (h.symm.trans (hsym j')))
  have hnn : ∀ i, 0 ≤ Rqc.Drel ρ' (gateSeq p p' α (period L D σ s) i ρ') := fun i =>
    Rqc.Drel_nonneg hρ'.posSemidef ((isCondExp_gateSeq p p' α _ i).posDef hρ')
      htr (by rw [(isCondExp_gateSeq p p' α _ i).trace]; exact htr)
  calc ∑ j : Fin (L ^ D - 1), Rqc.Drel ρ' (gateCE p p' α (snakeEdge L D j (by omega)) ρ')
      = ∑ j : Fin (L ^ D - 1), Rqc.Drel ρ' (gateSeq p p' α (period L D σ s) (idx j) ρ') := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [gateSeq_of_lt p p' α (hidx j), gateCE_eq_of_edgeSym_eq p p' α (hsym j)]
    _ = ∑ i ∈ Finset.univ.image idx, Rqc.Drel ρ' (gateSeq p p' α (period L D σ s) i ρ') :=
        (Finset.sum_image (f := fun i => Rqc.Drel ρ' (gateSeq p p' α (period L D σ s) i ρ'))
          fun j _ j' _ h => hinj h).symm
    _ ≤ ∑ i ∈ Finset.range (period L D σ s).length, Rqc.Drel ρ' (gateSeq p p' α (period L D σ s) i ρ') := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => Rqc.Drel ρ' (gateSeq p p' α (period L D σ s) i ρ')) (fun i hi => ?_) fun i _ _ => hnn i
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (hidx j)

/-- **Eisert Lemma 4.2 on brickwork along the snake path (Jensen–Shannon route).** For every brickwork sweep
`B = period L D σ s`, `p + p' ≤ k`, `q ≥ 1` and a positive definite state `ρ` on the parallel register of the `L^D`
sites, with `ρ_B = chanList p p' α B ρ`, the relative entropies to the twirls of the `L^D − 1` snake edges satisfy
`Σ_j D(ρ_B‖E_{snake edge j} ρ_B) ≤ psweepJS D q k · (S(ρ_B) − S(ρ))`,
`psweepJS D q k = 4 (5 + (104/5) k log q) (4D − 2)²`. -/
theorem sum_Drel_snakeEdge_brickworkSweep_le_vnEntropy {L D q k : ℕ} (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (s : ℕ) (hq : 1 ≤ q) (hk : p + p' ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ j : Fin (L ^ D - 1), Rqc.Drel (chanList p p' α (period L D σ s) ρ)
        (gateCE p p' α (snakeEdge L D j (by omega)) (chanList p p' α (period L D σ s) ρ)) ≤
      psweepJS D q k * (Rqc.vnEntropy (chanList p p' α (period L D σ s) ρ) - Rqc.vnEntropy ρ) :=
  (sum_Drel_snakeEdge_le p p' α hσ s (posDef_chanList p p' α _ hρ) (by rw [trace_chanList]; exact htr)).trans
    (sum_Drel_brickworkSweep_le_vnEntropy p p' α hL hσ s hq hk hρ htr)

end Snake

end StrongKDesign

end
