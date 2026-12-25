import Designs.Graphs.SweepIndex
import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.KCopies.Averages.IndependentRules
import RqcLean.Entropy.Pinching.BlockCE

/-!
# The independent twirl of one edge inside a sweep

`B` is a `g`-sweep. At every time inside the sweep, the relative entropy of the state to the independent twirl of one
edge `z` is bounded by its value at the start of the sweep and by the entropy that the gates near `z` produce
(estimate (27) of `Notes/strong_designs_unified.pdf`).

## Main definitions

* `swK q k = 10 + (208/5) k log q`: the constant between the relative entropy and the Jensen–Shannon divergence.

## Main results

* `edgeDF_prefix_le`: this bound.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n g : ℕ}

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

end StrongKDesign

end
