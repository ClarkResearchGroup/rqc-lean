import StrongKDesign.Middle.ArbBase
import StrongKDesign.Middle.Lemma52
import StrongKDesign.Middle.MixedDischarge
import StrongKDesign.RandomEdge.MatchedLog.Growth
import StrongKDesign.RandomEdge.MatchedLog.SingleQSector
import StrongKDesign.Tools.BellDefect.PackFamily
import StrongKDesign.Tools.BellDefect.SweepConst

/-!
# Tools for the `Q` sectors along consecutive windows

The decay of the `Q` sectors along consecutive sweeps of a connected graph is proved in
`StrongKDesign/SweepSharp/QDecay.lean`. This file has the index bound that starts the decay, the cap on the Bell
weights that comes from the seed (after a seed of small `(1,1)` error and any later gates, a pair of a `Q`-supported
state has weight at most `q^{−2|S|} + η` on a set `S`), and the state after consecutive windows as the state after one
gate list.

## Main results

* `Drel_latIndepCE_le_index`: `D(ρ‖F_A ρ) ≤ 2 (p + p') |A| log q`;
* **`bellK_cap_of_seed`**: the cap on the Bell weights on sets of at most `L` sites after a seed of `(1,1)` error
  `q^{−2L}`;
* `winList`, `winState_eq_chanList`, `sweepState_gateSeq_take`: consecutive windows as one gate list.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k g : ℕ} {Δ θ : ℝ}

/-! ## The index bound of the independent twirl -/

/-- **Index bound of the independent twirl**: `D(ρ‖F_A ρ) ≤ 2 (p + p') |A| log q`. -/
theorem Drel_latIndepCE_le_index (hq : 1 ≤ q) {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α A ρ) ≤ 2 * ((p + p' : ℕ) : ℝ) * (A.card : ℝ) * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h := posSemidef_smul_latIndepCE_sub (q := q) (p := p) (p' := p') (α := α) A hρ.posSemidef
  have hc : (0 : ℝ) < ((q ^ A.card : ℕ) : ℝ) ^ (2 * (p + p')) := by positivity
  refine (Rqc.Drel_le_log_of_posSemidef hρ.posSemidef htr
    ((isCondExp_latIndepCE (q := q) p p' α A).posDef hρ) hc h).trans (le_of_eq ?_)
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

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

/-- The windows of a gapless sequence as one gate list. -/
def winList (Bs : ℕ → List (Edge n)) : ℕ → List (Edge n)
  | 0 => []
  | t + 1 => winList Bs t ++ Bs t

theorem winState_eq_chanList {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (Bs : ℕ → List (Edge n))
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (t : ℕ) :
    winState p p' α Bs ρ t = chanList p p' α (winList Bs t) ρ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [winList, chanList_append, ← ih]; rfl

/-- The state before gate `i` of the list `B` is the state after the first `i` gates. -/
theorem sweepState_gateSeq_take {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (B : List (Edge n))
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) {i : ℕ} (hi : i ≤ B.length) :
    sweepState (gateSeq p p' α B) ρ i = chanList p p' α (B.take i) ρ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < B.length := hi
    rw [List.take_succ_eq_append_getElem h, chanList_append, ← ih h.le]
    show gateSeq p p' α B i _ = _
    rw [gateSeq_of_lt p p' α h]
    rfl

end StrongKDesign

end
