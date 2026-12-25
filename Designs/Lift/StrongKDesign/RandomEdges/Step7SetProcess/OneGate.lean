import StrongKDesign.Tools.BellDefect.DefectStep

/-!
# The scaled pair defect after one random gate

Sector `(r + 1, r' + 1)`, a graph `G` on `Fin n` with `E = reE G` edges, `Φ = avgGateCEw (r + 1) (r' + 1) α (reW G)`
the averaged channel of one gate on a uniformly random edge, `H_A = bellHq` the scaled defect of a set `A`
(`StrongKDesign/Tools/BellDefect/DefectStep.lean`) and `D_S(ρ) = D(ρ‖F_S ρ)`.

## Main results

* `bellHq_avgGateCEw_le`: for `ρ ≻ 0` and two conditions on the coefficients `β(|A| ∓ 1)`,
  `H_A(Φρ) ≤ (1 − |∂A|/E) H_A(ρ) + λ/(2E) Σ_{p ∈ ∂A} (H_{A∖p.1}(ρ) + H_{A∪p.2}(ρ)) + κ/E Σ_{p ∈ ∂A} D_{A∪p.2}(ρ)`,
  `λ = stepLam q δ`, `κ = stepKappa ..`, `∂A = SetChain.bd G A`.
* `bellHq_annChanW_step`: the same along `ρ_s = Φ^s ρ_0`, with `β = stepBeta B0 N` and `κ` replaced by
  `cS = stepCS ..`; `bellHq_hstep`: in the form of the hypothesis `hstep` of
  `StrongKDesign.SetChain.weighted_count_cut`.
* `bellHq_annChanW_empty`, `bellHq_annChanW_nonneg`, `Drel_annChanW_nonneg`: `H_s(∅) = 0`, `0 ≤ H_s(A)`, `0 ≤ D_s(S)`.
* `avgGateCEw_eq_sum_smul`: `Φ ρ = Σ_e reW G e · E_e ρ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-- The one-step channel as a sum with real weights. -/
theorem avgGateCEw_eq_sum_smul {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (w : Edge n → ℝ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    avgGateCEw p p' α w X = ∑ e : Edge n, w e • gateCE p p' α e X := by
  rw [avgGateCEw_apply]
  exact Finset.sum_congr rfl fun e _ => (real_smul_eq _ _).symm

section Step

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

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

end Step

end StrongKDesign

end
