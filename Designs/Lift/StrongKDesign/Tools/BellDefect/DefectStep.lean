import StrongKDesign.Tools.BellDefect.DefectConvex
import StrongKDesign.Tools.BellDefect.DefectStepArith
import StrongKDesign.Tools.BellDefect.CrossEstimate
import StrongKDesign.Tools.BellDefect.Boundary
import StrongKDesign.RandomEdge.Exp.Graph
import StrongKDesign.RandomEdge.Chan
import RqcLean.Graph.EdgeBoundary
import RqcLean.Entropy.Pinching.BlockCE

/-!
# The step inequality of the Bell-weighted defect under the random-edge channel

Sector `(r + 1, r' + 1)`, `K0 = (r + 1) + (r' + 1)`, a graph `G` on `Fin n` with `E = reE G` edges, one step
`Φ = avgGateCEw (r + 1) (r' + 1) α (reW G)` (`Φ ρ = Σ_e reW G e · E_e ρ`, weight `1/(2E)` on each orientation of an
edge of `G`). For `β : ℕ → ℝ`:
`𝔥_A(ρ) = h_A(ρ) + β(|A|) g_A(ρ)` (`bellHG`), `H_A(ρ) = q^{|A|} 𝔥_A(ρ)` (`bellHq`), `D_S(ρ) = D(ρ‖F_S ρ)`.

## Main results

* (b) `bellHq_avgGateCEw_le`: for `ρ ≻ 0` and the two coefficient conditions on `β(|A| ∓ 1)`,
  `H_A(Φρ) ≤ (1 − |∂A|/E) H_A(ρ) + λ/(2E) Σ_{p ∈ ∂A} (H_{A∖p.1}(ρ) + H_{A∪p.2}(ρ)) + κ/E Σ_{p ∈ ∂A} D_{A∪p.2}(ρ)`,
  `λ = stepLam q δ`, `κ = stepKappa ..`, `∂A = SetChain.bd G A`;
* (d) `bellHq_annChanW_step`: the time-indexed form for `ρ_s = Φ^s ρ_0`, `β = stepBeta B0 N`, with `κ` replaced by
  `cS = stepCS ..`; `bellHq_hstep` is it in the exact shape of the hypothesis `hstep` of
  `StrongKDesign.SetChain.weighted_count_cut`; `bellHq_annChanW_empty`, `bellHq_annChanW_nonneg`,
  `Drel_annChanW_nonneg`: `H_s(∅) = 0`, `0 ≤ H_s(A)`, `0 ≤ D_s(S)`; `reE_eq_card_edgeFinset`: `E = |G.edgeFinset|`;
* (e) `bellHq_le_boundary`: if `tr ρ = 1` and `re tr(K_A ρ) ≤ 3 u_A`, then
  `H_A(ρ) ≤ (3(2K0 + 2) a log q + 2 + 2 R K0 a log q + 8 β(a)) / q^a`, `a = |A|`.

On the way: `sum_edge_cross`, `sum_edge_cross'`, `sum_adj_const`, `sum_edge_bound` (sums over ordered edges),
`avgGateCEw_eq_sum_smul`, `crossLam_insert`, `crossB` (the bound of one crossing gate) with `crossB_scale`, and the
per-edge bound `bellHG_gateCE_le_edge`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

section Graph

variable {n : ℕ}

/-- Ordered edges `e` with `e.1.1 ∈ A`, `e.1.2 ∉ A`, adjacent in `G`, are the crossing pairs `bd G A`. -/
theorem sum_edge_cross (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (F : Fin n × Fin n → ℝ) :
    ∑ e : Edge n, (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then F e.1 else 0) =
      ∑ p ∈ SetChain.bd G A, F p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact SetChain.mem_bd.2 he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro p hp
    have hp' := SetChain.mem_bd.1 hp
    have hne : p.1 ≠ p.2 := fun h => hp'.2.1 (h ▸ hp'.1)
    refine ⟨⟨p, hne⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp'
  · intro e _
    rfl

/-- The other orientation: ordered edges with `e.1.2 ∈ A`, `e.1.1 ∉ A` are the reversed crossing pairs. -/
theorem sum_edge_cross' (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (F : Fin n × Fin n → ℝ) :
    ∑ e : Edge n, (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then F (e.1.2, e.1.1) else 0) =
      ∑ p ∈ SetChain.bd G A, F p := by
  rw [← sum_edge_cross G A F]
  refine Fintype.sum_equiv edgeSwapEquiv _ _ fun e => ?_
  show _ = (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.2 e.1.1 then F (e.1.2, e.1.1) else 0)
  simp only [G.adj_comm e.1.2 e.1.1]

theorem sum_adj_const (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : ℝ) :
    ∑ e : Edge n, (if G.Adj e.1.1 e.1.2 then X else 0) = 2 * (reE G : ℝ) * X := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, reCard_filter_adj]
  push_cast
  ring

/-- The sum over ordered edges of the per-edge bounds. -/
theorem sum_edge_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (X : ℝ)
    (F : Fin n × Fin n → ℝ) :
    ∑ e : Edge n, 1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then X else 0) +
      (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then F e.1 - X else 0) +
      (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then F (e.1.2, e.1.1) - X else 0)) =
    1 / (2 * (reE G : ℝ)) * (2 * (reE G : ℝ) * X + 2 * ∑ p ∈ SetChain.bd G A, (F p - X)) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_adj_const,
    sum_edge_cross G A (fun p => F p - X), sum_edge_cross' G A (fun p => F p - X)]
  ring

/-- `E = reE G` is the number of edges of `G`. -/
theorem reE_eq_card_edgeFinset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    reE G = G.edgeFinset.card := by
  rw [reE_eq]
  refine Finset.card_bij (fun e _ => s(e.1.1, e.1.2)) ?_ ?_ ?_
  · intro e he
    rw [mem_gEdges] at he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact he.2
  · intro e₁ h₁ e₂ h₂ h
    rw [mem_gEdges] at h₁ h₂
    rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Subtype.ext (Prod.ext ha hb)
    · exfalso
      have h3 : e₂.1.2 < e₂.1.1 := by rw [← ha, ← hb]; exact h₁.1
      exact lt_asymm h₂.1 h3
  · intro z hz
    induction z using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
      rcases lt_or_gt_of_ne (G.ne_of_adj hz) with h | h
      · exact ⟨⟨(u, v), G.ne_of_adj hz⟩, mem_gEdges.2 ⟨h, hz⟩, rfl⟩
      · exact ⟨⟨(v, u), (G.ne_of_adj hz).symm⟩, mem_gEdges.2 ⟨h, hz.symm⟩, Sym2.eq_swap⟩

end Graph

/-- The one-step channel as a sum with real weights. -/
theorem avgGateCEw_eq_sum_smul {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (w : Edge n → ℝ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    avgGateCEw p p' α w X = ∑ e : Edge n, w e • gateCE p p' α e X := by
  rw [avgGateCEw_apply]
  exact Finset.sum_congr rfl fun e _ => (real_smul_eq _ _).symm

theorem crossLam_insert {n q r r' : ℕ} {A : Finset (Fin n)} {y : Fin n} (hy : y ∉ A) :
    crossLam q r r' (insert y A) = stepLog q r r' A.card := by
  rw [crossLam_eq, Finset.card_insert_of_notMem hy]
  rfl

section Step

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

variable (α) in
/-- `H_A(ρ) = q^{|A|} (h_A(ρ) + β(|A|) g_A(ρ))`. -/
def bellHq (R : ℝ) (β : ℕ → ℝ) (A : Finset (Fin n)) (ρ : LatM) : ℝ :=
  (q : ℝ) ^ A.card * bellHG α R (β A.card) A ρ

theorem bellHq_eq (R : ℝ) (β : ℕ → ℝ) (A : Finset (Fin n)) (ρ : LatM) :
    bellHq α R β A ρ = (q : ℝ) ^ A.card * (bellH α R A ρ + β A.card * bellG α A ρ) := rfl

variable (α) in
/-- The bound of `𝔥_A(E_e ρ)` for a gate `e` on the crossing pair `p = (x, y)`, `x ∈ A`, `y ∉ A`. -/
def crossB (R δ t : ℝ) (β : ℕ → ℝ) (A : Finset (Fin n)) (ρ : LatM) (p : Fin n × Fin n) : ℝ :=
  (1 + δ) * (((q : ℝ) ^ 2 + 1)⁻¹ * bellHG α R (β (A.card - 1)) (A.erase p.1) ρ +
      (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellHG α R (β (A.card + 1)) (insert p.2 A) ρ) +
    ((1 + R) * (6 + 2 * stepLog q r r' A.card) + β A.card * (1 + 1 / t) * (2 + t)) * bellU q A *
      Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ)

/-- `q^{|A|} · crossB = (λ/2) (H_{A∖x} + H_{A∪y}) + κ D_{A∪y}`. -/
theorem crossB_scale (hq : 1 ≤ q) {R δ t : ℝ} {β : ℕ → ℝ} {A : Finset (Fin n)} {ρ : LatM}
    {p : Fin n × Fin n} (hp1 : p.1 ∈ A) (hp2 : p.2 ∉ A) :
    (q : ℝ) ^ A.card * crossB α R δ t β A ρ p =
      stepLam q δ / 2 * (bellHq α R β (A.erase p.1) ρ + bellHq α R β (insert p.2 A) ρ) +
        stepKappa q r r' R t β A.card * Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨_, hp1⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card = k + 1 := ⟨A.card - 1, by omega⟩
  have hcM : (A.erase p.1).card = k := by rw [Finset.card_erase_of_mem hp1]; omega
  have hcP : (insert p.2 A).card = k + 1 + 1 := by rw [Finset.card_insert_of_notMem hp2]; omega
  unfold crossB bellHq stepLam stepKappa bellU
  rw [hcM, hcP, hk, Nat.add_sub_cancel]
  generalize bellHG α R (β k) (A.erase p.1) ρ = hM
  generalize bellHG α R (β (k + 1 + 1)) (insert p.2 A) ρ = hP
  generalize Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ) = D
  have h1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h2 : (q : ℝ) ≠ 0 := hq0.ne'
  field_simp
  ring

/-- **The per-edge bound**: `reW G e · 𝔥_A(E_e ρ)` is at most `1/(2E)` times `𝔥_A(ρ)` for a non-crossing adjacent
pair, `crossB` of the crossing pair for a crossing one, and `0` for a non-adjacent pair. -/
theorem bellHG_gateCE_le_edge (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) {t : ℝ} (ht : 0 < t) {δ : ℝ} (hδ : 12 / (m : ℝ) ≤ δ)
    {β : ℕ → ℝ} {A : Finset (Fin n)} (hβ : 0 ≤ β A.card)
    (hβM : 2 * stepLog q r r' A.card + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card - 1))
    (hβP : 2 * stepLog q r r' A.card + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card + 1))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ρ : LatM} (hρ : ρ.PosDef) (e : Edge n) :
    reW G e * bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then bellHG α R (β A.card) A ρ else 0) +
        (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          crossB α R δ t β A ρ e.1 - bellHG α R (β A.card) A ρ else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          crossB α R δ t β A ρ (e.1.2, e.1.1) - bellHG α R (β A.card) A ρ else 0)) := by
  have hw : (0 : ℝ) ≤ 1 / (2 * (reE G : ℝ)) := by positivity
  by_cases hadj : G.Adj e.1.1 e.1.2
  swap
  · have h0 : reW G e = 0 := by simp only [reW, ite_eq_right hadj]
    rw [h0, zero_mul, ite_eq_right hadj, ite_eq_right (fun h => hadj h.2.2), ite_eq_right (fun h => hadj h.2.2)]
    simp
  have h0 : reW G e = 1 / (2 * (reE G : ℝ)) := by simp only [reW, ite_eq_left hadj]
  rw [h0, ite_eq_left hadj]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have hnc : ((e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) →
      bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤ bellHG α R (β A.card) A ρ := fun h => by
    unfold bellHG
    have h1 := bellH_gateCE_le hq hR e h hρ
    have h3 := mul_le_mul_of_nonneg_left (bellG_gateCE_le hq e h hρ) hβ
    linarith
  by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A
  · rw [ite_eq_right (fun h => h.2.1 h2), ite_eq_right (fun h => h.2.1 h1)]
    have := hnc (Or.inl ⟨h1, h2⟩)
    linarith
  · rw [ite_eq_left ⟨h1, h2, hadj⟩, ite_eq_right (fun h => h2 h.1)]
    have hM : 2 * crossLam q r r' (insert e.1.2 A) + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card - 1) := by
      rw [crossLam_insert h2]; exact hβM
    have hP : 2 * crossLam q r r' (insert e.1.2 A) + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card + 1) := by
      rw [crossLam_insert h2]; exact hβP
    have hc := bellHG_gateCE_cross_estimate hq hR e h1 h2 hρ hm1 hmR ht hβ hδ hM hP
    rw [crossLam_insert h2] at hc
    have : bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤ crossB α R δ t β A ρ e.1 := hc
    linarith
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_left ⟨h2, h1, hadj⟩]
    have hM : 2 * crossLam q r r' (insert e.1.1 A) + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card - 1) := by
      rw [crossLam_insert h1]; exact hβM
    have hP : 2 * crossLam q r r' (insert e.1.1 A) + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card + 1) := by
      rw [crossLam_insert h1]; exact hβP
    have hc := bellHG_gateCE_cross_estimate' hq hR e h2 h1 hρ hm1 hmR ht hβ hδ hM hP
    rw [crossLam_insert h1] at hc
    have : bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        crossB α R δ t β A ρ (e.1.2, e.1.1) := hc
    linarith
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)]
    have := hnc (Or.inr ⟨h1, h2⟩)
    linarith

/-- **(b) One step of the random-edge channel, graph form.** -/
theorem bellHq_avgGateCEw_le (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) {t : ℝ} (ht : 0 < t) {δ : ℝ} (hδ : 12 / (m : ℝ) ≤ δ)
    {β : ℕ → ℝ} {A : Finset (Fin n)} (hβ : 0 ≤ β A.card)
    (hβM : 2 * stepLog q r r' A.card + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card - 1))
    (hβP : 2 * stepLog q r r' A.card + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card + 1))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {ρ : LatM} (hρ : ρ.PosDef) :
    bellHq α R β A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHq α R β A ρ
        + stepLam q δ / (2 * (reE G : ℝ)) *
          ∑ p ∈ SetChain.bd G A, (bellHq α R β (A.erase p.1) ρ + bellHq α R β (insert p.2 A) ρ)
        + stepKappa q r r' R t β A.card / (reE G : ℝ) *
          ∑ p ∈ SetChain.bd G A, Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  have h1 : bellHG α R (β A.card) A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      ∑ e, reW G e * bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) := by
    rw [avgGateCEw_eq_sum_smul]
    exact bellHG_sum_smul_le hq1 hR A hβ Finset.univ (reW G) _ (fun e _ => reW_nonneg G e) (sum_reW hE)
      (fun e _ => (isCondExp_gateCE (r + 1) (r' + 1) α e).posDef hρ)
  have h2 := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Edge n))) =>
    bellHG_gateCE_le_edge hq hR hm1 hmR ht hδ hβ hβM hβP G hρ e
  rw [sum_edge_bound, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have e1 : 1 / (2 * (reE G : ℝ)) * (2 * (reE G : ℝ) * bellHG α R (β A.card) A ρ +
      2 * (∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p -
        ((SetChain.bd G A).card : ℝ) * bellHG α R (β A.card) A ρ)) =
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHG α R (β A.card) A ρ +
        1 / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p := by
    field_simp
    ring
  have h3 : bellHG α R (β A.card) A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHG α R (β A.card) A ρ +
        1 / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p := by
    linarith
  have hsum : ∑ p ∈ SetChain.bd G A, (q : ℝ) ^ A.card * crossB α R δ t β A ρ p =
      ∑ p ∈ SetChain.bd G A, (stepLam q δ / 2 * (bellHq α R β (A.erase p.1) ρ + bellHq α R β (insert p.2 A) ρ) +
        stepKappa q r r' R t β A.card * Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ)) :=
    Finset.sum_congr rfl fun p hp => by
      have hp' := SetChain.mem_bd.1 hp
      exact crossB_scale hq1 hp'.1 hp'.2.1
  have hQ : (0 : ℝ) ≤ (q : ℝ) ^ A.card := by positivity
  calc bellHq α R β A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ)
      = (q : ℝ) ^ A.card * bellHG α R (β A.card) A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) := rfl
    _ ≤ (q : ℝ) ^ A.card * ((1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHG α R (β A.card) A ρ +
        1 / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p) :=
        mul_le_mul_of_nonneg_left h3 hQ
    _ = (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHq α R β A ρ +
        1 / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, (q : ℝ) ^ A.card * crossB α R δ t β A ρ p := by
        rw [← Finset.mul_sum, bellHq]
        ring
    _ = _ := by
        rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-! ## The time-indexed form -/

theorem bellHq_empty (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (β : ℕ → ℝ) {ρ : LatM} (hρ : ρ.PosDef) :
    bellHq α R β (∅ : Finset (Fin n)) ρ = 0 := by
  rw [bellHq_eq, bellH_empty hq hR hρ, bellG_empty]
  simp

theorem bellHq_nonneg (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {β : ℕ → ℝ} {A : Finset (Fin n)}
    (hβ : 0 ≤ β A.card) {ρ : LatM} (hρ : ρ.PosDef) : 0 ≤ bellHq α R β A ρ := by
  rw [bellHq_eq]
  have := bellH_nonneg hq hR A hρ
  have := mul_nonneg hβ (bellG_nonneg hq A ρ)
  positivity

theorem Drel_latIndepCE_nonneg (S : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    0 ≤ Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ) :=
  (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α S).Drel_nonneg_of_posDef hρ

/-- **(d) The step inequality, time-indexed form**: `ρ_s = Φ^s ρ_0`, `H s A = H_A(ρ_s)`, `D s S = D_S(ρ_s)`,
`β = stepBeta B0 N`. -/
theorem bellHq_annChanW_step (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) {t δ B0 N : ℝ} (ht : 0 < t) (hδ0 : 0 < δ) (hδ : 12 / (m : ℝ) ≤ δ)
    (htδ : (1 + t) ^ 2 ≤ 1 + δ / 4) (hN1 : 1 ≤ N) (hN : 4 * (1 + δ) ≤ δ * N)
    (hB0 : 16 * bellK0 r r' * Real.log q ≤ δ * B0)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {ρ0 : LatM} (hρ0 : ρ0.PosDef)
    (H D : ℕ → Finset (Fin n) → ℝ)
    (hH : ∀ s A, H s A = bellHq α R (stepBeta B0 N) A (annChanW (r + 1) (r' + 1) α (reW G) s ρ0))
    (hD : ∀ s S, D s S = Drel (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)
      (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)))
    (s : ℕ) (A : Finset (Fin n)) (hA : 1 ≤ A.card) :
    H (s + 1) A ≤ (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * H s A
      + stepLam q δ / (2 * (reE G : ℝ)) * ∑ p ∈ SetChain.bd G A, (H s (A.erase p.1) + H s (insert p.2 A))
      + stepCS q r r' R B0 N t / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, D s (insert p.2 A) := by
  have hB0pos := stepB0_nonneg hq hδ0 hB0
  have hρ : (annChanW (r + 1) (r' + 1) α (reW G) s ρ0).PosDef :=
    posDef_annChanW (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) s hρ0
  obtain ⟨hM, hP⟩ := stepBeta_cond (r := r) (r' := r') hq hδ0 hN1 hN htδ hB0 hA
  have hb := bellHq_avgGateCEw_le hq hR hm1 hmR ht hδ (stepBeta_nonneg hB0pos (by linarith) A.card) hM hP G hE hρ
  rw [← annChanW_succ] at hb
  have hκ := stepKappa_le (r := r) (r' := r') hq hR ht hB0pos hN1 hA
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hDs : 0 ≤ ∑ p ∈ SetChain.bd G A, Drel (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)
      (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)) :=
    Finset.sum_nonneg fun p _ => Drel_latIndepCE_nonneg _ hρ
  have hk := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ hEpos.le) hDs
  simp only [hH, hD]
  linarith

/-- **(d) in the shape of the hypothesis `hstep` of `StrongKDesign.SetChain.weighted_count_cut`** (with `V := Fin n`,
`E := reE G`, `lam := stepLam q δ`, `cS := stepCS q r r' R B0 N t`). -/
theorem bellHq_hstep (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) {t δ B0 N : ℝ} (ht : 0 < t) (hδ0 : 0 < δ) (hδ : 12 / (m : ℝ) ≤ δ)
    (htδ : (1 + t) ^ 2 ≤ 1 + δ / 4) (hN1 : 1 ≤ N) (hN : 4 * (1 + δ) ≤ δ * N)
    (hB0 : 16 * bellK0 r r' * Real.log q ≤ δ * B0)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {ρ0 : LatM} (hρ0 : ρ0.PosDef)
    (H D : ℕ → Finset (Fin n) → ℝ)
    (hH : ∀ s A, H s A = bellHq α R (stepBeta B0 N) A (annChanW (r + 1) (r' + 1) α (reW G) s ρ0))
    (hD : ∀ s S, D s S = Drel (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)
      (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)))
    (L : ℕ) :
    ∀ s A, 1 ≤ A.card → A.card < L →
      H (s + 1) A ≤ (1 - (SetChain.bd G A).card / (reE G : ℝ)) * H s A
        + stepLam q δ / (2 * (reE G : ℝ)) * ∑ p ∈ SetChain.bd G A, (H s (A.erase p.1) + H s (insert p.2 A))
        + stepCS q r r' R B0 N t / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, D s (insert p.2 A) :=
  fun s A hA _ => bellHq_annChanW_step hq hR hm1 hmR ht hδ0 hδ htδ hN1 hN hB0 G hE hρ0 H D hH hD s A hA

theorem bellHq_annChanW_empty (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (β : ℕ → ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hE : 0 < reE G) {ρ0 : LatM} (hρ0 : ρ0.PosDef) (s : ℕ) :
    bellHq α R β (∅ : Finset (Fin n)) (annChanW (r + 1) (r' + 1) α (reW G) s ρ0) = 0 :=
  bellHq_empty hq hR β (posDef_annChanW (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) s hρ0)

theorem bellHq_annChanW_nonneg (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {B0 N : ℝ} (hB0 : 0 ≤ B0) (hN : 0 ≤ N)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {ρ0 : LatM} (hρ0 : ρ0.PosDef) (s : ℕ)
    (A : Finset (Fin n)) :
    0 ≤ bellHq α R (stepBeta B0 N) A (annChanW (r + 1) (r' + 1) α (reW G) s ρ0) :=
  bellHq_nonneg hq hR (stepBeta_nonneg hB0 hN A.card)
    (posDef_annChanW (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) s hρ0)

theorem Drel_annChanW_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {ρ0 : LatM}
    (hρ0 : ρ0.PosDef) (s : ℕ) (S : Finset (Fin n)) :
    0 ≤ Drel (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)
      (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) s ρ0)) :=
  Drel_latIndepCE_nonneg S (posDef_annChanW (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) s hρ0)

/-! ## (e) Boundary values -/

/-- **(e) Boundary value of `H_A`**: if `tr ρ = 1` and `re tr(K_A ρ) ≤ 3 u_A`, then
`H_A(ρ) ≤ (3(2K0 + 2) a log q + 2 + 2 R K0 a log q + 8 β(a)) / q^a`, `a = |A|`. -/
theorem bellHq_le_boundary (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {β : ℕ → ℝ} (A : Finset (Fin n))
    (hβ : 0 ≤ β A.card) {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hK : (bellK α A * ρ).trace.re ≤ 3 * bellU q A) :
    bellHq α R β A ρ ≤ (3 * (2 * bellK0 r r' + 2) * A.card * Real.log q + 2 +
      2 * R * bellK0 r r' * A.card * Real.log q + 8 * β A.card) / (q : ℝ) ^ A.card := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hu := bellU_pos hq A
  have hQ : (0 : ℝ) < (q : ℝ) ^ A.card := pow_pos hq0 _
  have hK0 := bellK0_pos r r'
  have hlogc : Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) =
      2 * bellK0 r r' * A.card * Real.log q := by
    rw [Real.log_pow, Real.log_pow]
    unfold bellK0
    push_cast
    ring
  have hlogcu : Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q A) =
      (2 * bellK0 r r' + 2) * A.card * Real.log q := by
    rw [Real.log_div (pow_pos hQ _).ne' hu.ne', hlogc]
    unfold bellU
    rw [Real.log_inv, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hH := bellH_le_boundary hq hR A hρ htr
  rw [hlogcu, hlogc] at hH
  have hG := whell_le_boundary hq A hρ htr
  have hGb : bellG α A ρ ≤ 8 * bellU q A := by
    unfold bellG
    linarith
  have hc1 : 0 ≤ (2 * bellK0 r r' + 2) * A.card * Real.log q :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hL
  have hmC := mul_le_mul_of_nonneg_right hK hc1
  have hβG := mul_le_mul_of_nonneg_left hGb hβ
  have hsum : bellH α R A ρ + β A.card * bellG α A ρ ≤ bellU q A * (3 * (2 * bellK0 r r' + 2) * A.card *
      Real.log q + 2 + 2 * R * bellK0 r r' * A.card * Real.log q + 8 * β A.card) := by
    linarith
  have hQQ : (q : ℝ) ^ A.card * (q : ℝ) ^ A.card * bellU q A = 1 := by
    unfold bellU
    rw [← sq]
    exact mul_inv_cancel₀ (pow_pos hQ 2).ne'
  rw [le_div_iff₀ hQ, bellHq_eq]
  calc (q : ℝ) ^ A.card * (bellH α R A ρ + β A.card * bellG α A ρ) * (q : ℝ) ^ A.card
      = (q : ℝ) ^ A.card * (q : ℝ) ^ A.card * (bellH α R A ρ + β A.card * bellG α A ρ) := by ring
    _ ≤ (q : ℝ) ^ A.card * (q : ℝ) ^ A.card * (bellU q A * (3 * (2 * bellK0 r r' + 2) * A.card *
        Real.log q + 2 + 2 * R * bellK0 r r' * A.card * Real.log q + 8 * β A.card)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [← mul_assoc, hQQ, one_mul]

end Step

end StrongKDesign

end
