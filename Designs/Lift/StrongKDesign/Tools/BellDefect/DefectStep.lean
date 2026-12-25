import StrongKDesign.Tools.BellDefect.DefectConvex
import StrongKDesign.Tools.BellDefect.DefectStepArith
import StrongKDesign.Tools.BellDefect.CrossEstimate
import StrongKDesign.Tools.BellDefect.Boundary
import StrongKDesign.RandomEdge.Exp.Graph
import StrongKDesign.RandomEdge.Chan
import RqcLean.Graph.EdgeBoundary
import RqcLean.Entropy.Pinching.BlockCE
import StrongKDesign.KCopies.Step3RegionsToAll.IndependentConnected

/-!
# The scaled pair defect of a set of sites

Sector `(r + 1, r' + 1)`, `K0 = (r + 1) + (r' + 1)`. For `β : ℕ → ℝ`:
`𝔥_A(ρ) = h_A(ρ) + β(|A|) g_A(ρ)` (`bellHG`), `H_A(ρ) = q^{|A|} 𝔥_A(ρ)` (`bellHq`). The inequality for one random gate
is in `StrongKDesign/RandomEdges/Step7SetProcess/OneGate.lean`.

## Main results

* `crossB`: the bound of one crossing gate, with `crossB_scale`; `bellHG_gateCE_le_edge`: the bound for a gate on any
  edge;
* `bellHq_empty`, `bellHq_nonneg`: `H_∅ = 0` and `0 ≤ H_A`;
* `bellHq_le_boundary`: if `tr ρ = 1` and `re tr(K_A ρ) ≤ 3 u_A`, then
  `H_A(ρ) ≤ (3(2K0 + 2) a log q + 2 + 2 R K0 a log q + 8 β(a)) / q^a`, `a = |A|`;
* `sum_bellH_le_bellHq`: for sets `A_i` with weights `w_i`, `Σ_i w_i h_{A_i} ≤ q^{-a_min} Σ_i w_i H_{A_i}`;
* `Drel_latIndepCE_le_good`: the bound `Drel_latIndepCE_le_connOn` for the independent twirl of a subset of a connected
  set of edges of a graph `G`, with the edge terms restricted to `E(G)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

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

/-! ## The empty set and the sign -/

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

/-! ## Boundary values -/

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

/-! ## Sums over a family of sets -/

section Sums

variable {n q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **S4**: `h_A ≤ H_A / q^{|A|} ≤ H_A / q^{a_min}`, summed with weights. -/
theorem sum_bellH_le_bellHq {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hw : ∀ i, 0 ≤ w i)
    {amin : ℕ} (hmin : ∀ i, amin ≤ (A i).card) {β : ℕ → ℝ} (hβ : ∀ a, 0 ≤ β a) (hq : 1 ≤ q) {R : ℝ}
    (hR : 0 ≤ R) {σ : LatM} (hσ : σ.PosDef) :
    ∑ i, w i * bellH α R (A i) σ ≤ (1 / (q : ℝ) ^ amin) * ∑ i, w i * bellHq α R β (A i) σ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hpa : (q : ℝ) ^ amin ≤ (q : ℝ) ^ (A i).card := pow_le_pow_right₀ (by exact_mod_cast hq) (hmin i)
  have hpos : 0 < (q : ℝ) ^ amin := pow_pos hq0 _
  have hH := bellH_nonneg hq hR (A i) hσ
  have hG := mul_nonneg (hβ (A i).card) (bellG_nonneg hq (A i) σ)
  rw [bellHq_eq]
  have h1 : bellH α R (A i) σ ≤ 1 / (q : ℝ) ^ amin *
      ((q : ℝ) ^ (A i).card * (bellH α R (A i) σ + β (A i).card * bellG α (A i) σ)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hpos]
    have h2 := mul_le_mul_of_nonneg_left hpa hH
    have h3 : 0 ≤ (q : ℝ) ^ (A i).card * (β (A i).card * bellG α (A i) σ) :=
      mul_nonneg (pow_nonneg hq0.le _) hG
    linarith
  calc _ ≤ w i * (1 / (q : ℝ) ^ amin *
        ((q : ℝ) ^ (A i).card * (bellH α R (A i) σ + β (A i).card * bellG α (A i) σ))) :=
        mul_le_mul_of_nonneg_left h1 (hw i)
    _ = _ := by ring

/-- **S5**: T3 on a connected edge set `Γ₁ ⊆ E(G)`, with the edge terms written over `E(G)`. -/
theorem Drel_latIndepCE_le_good (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 2 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hpk : (r + 1) + (r' + 1) ≤ k) {Γ₁ : Finset (Sym2 (Fin n))} {U S : Finset (Fin n)}
    (hsub : (↑Γ₁ : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (hU : ConnOn Γ₁ U) (hΓ : Γ₁.Nonempty) (hS : S ⊆ U)
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α S σ) ≤
      lcF q k Δ * ∑ z ∈ Γ₁, (if z ∈ G.edgeSet then edgeDF (r + 1) (r' + 1) α σ z else 0) := by
  refine (Drel_latIndepCE_le_connOn (r + 1) (r' + 1) α hq hΔ hgap (by omega) (by omega) hpk hU hΓ hS hσ
    htr).trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun z hz => by simp [hsub hz]

end Sums

end StrongKDesign

end
