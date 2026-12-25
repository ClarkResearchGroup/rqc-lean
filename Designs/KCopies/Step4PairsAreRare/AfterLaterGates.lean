import Designs.Graphs.VirtualPath
import Designs.KCopies.Step4PairsAreRare.TwoDesign
import Designs.Strong.Additive.HigherMoments.Criteria.StartValues
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.Growth
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.RemainderTerms
import Designs.Graphs.PackingFamily
import Designs.KCopies.Step7CloseRecursion.SweepConstants

/-!
# Tools for the `Q` sectors along consecutive windows

The decay of the `Q` sectors along consecutive sweeps of a connected graph is proved in
`Designs/KCopies/Step7CloseRecursion/Decay.lean`. This file has the cap on the Bell
weights that comes from the seed (after a seed of small `(1,1)` error and any later gates, a pair of a `Q`-supported
state has weight at most `q^{−2|S|} + η` on a set `S`).

## Main results

* **`bellK_cap_of_seed`**: the cap on the Bell weights on sets of at most `L` sites after a seed of `(1,1)` error
  `q^{−2L}`.

The index bound that starts the decay, `Drel_latIndepCE_le_index`, is in
`Designs/KCopies/Averages/IndependentRules.lean`, and the state after consecutive windows as the state after one
gate list in `Designs/KCopies/Step1EntropyGrows/GateSequence.lean`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k g : ℕ} {Δ θ : ℝ}

/-! ## The seed -/

/-- After a seed of `(1,1)` error `q^{−2L}` and any later gates, the Bell weights of a mixture of a `Q`-supported
state and the maximally mixed state are capped on sets of at most `L` sites. -/
theorem bellK_cap_of_seed (hq : 2 ≤ q) (hn : 1 ≤ n) {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    {b : ℕ} (W : Fin b → Edge n) (hW : MErrLe (q := q) W (1 / (q : ℝ) ^ (2 * L))) (l : List (Edge n))
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (q : ℝ) ^ (2 * L)) (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (bellK α S * chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) (Rqc.mixId δ ρ₀)).trace.re ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hu : bellU q S = 1 / (q : ℝ) ^ (2 * S.card) := by
    unfold bellU
    rw [one_div, ← pow_mul, mul_comm]
  have huL : 1 / (q : ℝ) ^ (2 * L) ≤ bellU q S := by
    rw [hu]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hqR (by omega))
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  have e : List.ofFn W ++ l = List.ofFn (cat W l.get) := by rw [List.ofFn_fin_append, List.ofFn_get]
  have h1 := latPair_weight_le_of_Q hq hn S i j (cat W l.get) (mErrLe_cat_right W l.get hW).1 hρ₀ hQ
  rw [← e] at h1
  have h1' : 1 / ((q : ℝ) ^ S.card) ^ 2 = bellU q S := by rw [hu, ← pow_mul, mul_comm]
  rw [h1'] at h1
  set σ₁ := Rqc.mixId 1 ρ₀ with hσ₁def
  have hσ₁ : σ₁ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := Rqc.mixId_mem_stateSet hρ₀ one_pos le_rfl
  have hmix : Rqc.mixId δ ρ₀ = (1 - δ) • ρ₀ + δ • σ₁ := by
    rw [hσ₁def, Rqc.mixId, Rqc.mixId, sub_self, zero_smul, zero_add, smul_smul, mul_one_div]
  have h2 := re_trace_latPair_le_one hq1 (mem_stateSet_chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) hσ₁) S i j
  have hu0 := win_bellU_pos hq1 S
  rw [hmix, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul,
    smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - δ)
  have h4 := mul_le_mul_of_nonneg_left h2 hδ0.le
  have h5 : (1 - δ) * (bellU q S + 1 / (q : ℝ) ^ (2 * L)) ≤ bellU q S + 1 / (q : ℝ) ^ (2 * L) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

end StrongKDesign

end
