import Misc.Designs.Sharpenings.GridWeakThird.Clusters
import Misc.Designs.Sharpenings.GridWeakThird.Dilution
import Misc.Designs.Sharpenings.GridWeakThird.Jump
import Misc.Designs.Sharpenings.GridWeakThird.Params
import Misc.Designs.Sharpenings.GridWeakThird.Reading

/-!
# One half of the circuit

`half_le`: after `log n / (2 log ((q² + 1)/(2q)))` layers, up to terms of order `log (1/ε) + log log (n/ε)`, the squared norm of
every positive semidefinite matrix is at most `1 + ε` times its value after the global Haar twirl. The word is read from its
end: the first phase (`dilution_le`), the jump (`jump_le`), the last phase (`rest_le`). The bad cells that the jump does not
remove are rare (`sum_wild_le`).
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (slab)

/-- **One half.** `a` is the number of periods. -/
theorem half_le (q D k : ℕ) (hq : 2 ≤ q) (hD : 2 ≤ D) (hk : 1 ≤ k) (hqk : 3 ≤ q ∨ q = 2 ∧ k ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L a : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 0 < ε → ε ≤ 1 → IsBrickOrder D σ →
      (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) → C * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L →
      Real.log ((L : ℝ) ^ D) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) +
          C * (1 + Real.log (1 / ε) + Real.log (1 + Real.log ((L : ℝ) ^ D / ε))) ≤ 2 * D * a →
        ∀ t ≤ k, ∀ Y : Matrix (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q))
          (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q)) ℂ, Y.PosSemidef →
          hsN (chanList t 0 _ (slab L D σ 0 (2 * D * a)) Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  obtain ⟨Λ, hΛ1, hΛ⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ (34 + 4 * (Real.log q / Real.log 2)) * (k * Real.log (2 * k)) ≤ Λ :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, hC, hpar⟩ := exists_params q D Λ hq hD hΛ1
  refine ⟨C, hC, fun L a σ ε hε hε1 hσ hpair hL ha t ht Y hY => ?_⟩
  obtain ⟨p, hp⟩ := hpar L a ε hε hε1 hL ha
  have hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3 := hqk.imp_right fun h => ⟨h.1, ht.trans h.2⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith only [hq2]
  have hr0 : 0 ≤ eta q ^ p.v := pow_nonneg (zero_lt_eta hq1).le _
  have hr1 : eta q ^ p.v ≤ 1 := pow_le_one₀ (zero_lt_eta hq1).le (eta_le_one hq1)
  -- the three phases
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp.depth
  have ha1 : 1 ≤ a := by omega
  have hsplit : slab L D σ 0 (2 * D * a) = ((slab L D σ 0 (2 * D * r) ++ slab L D σ (2 * D * r) (2 * D * (2 * p.N))) ++
      slab L D σ (2 * D * (r + 2 * p.N)) (2 * D * (p.P + 1))) ++
      slab L D σ (2 * D * (r + 2 * p.N + (p.P + 1))) (2 * D * (4 ^ D * p.v)) := by
    rw [show a = r + 2 * p.N + (p.P + 1) + 4 ^ D * p.v by omega, slab_zero_add, slab_zero_add, slab_zero_add]
  obtain ⟨H, hH⟩ : ∃ H, H = hsN (haarCE t 0 (Fin t → Reg (L ^ D) q) Y) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ hsN_nonneg _
  obtain ⟨y, hy⟩ : ∃ y, y = restLoss D Λ p.N (2 * D * (p.P + 1)) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact restLoss_nonneg D hΛ1 _ _
  have hrest : ∀ Cs : List (List (Edge (L ^ D))), (∀ c ∈ Cs, IsLayer c) → Cs.length = 2 * D * (p.P + 1) →
      ∀ (P : List (Finset (Fin (L ^ D)))) (J : Finset (Fin (L ^ D))), ValidP P → FlatOff P J →
        procK t _ Y ((slab L D σ 0 (2 * D * r) ++ slab L D σ (2 * D * r) (2 * D * (2 * p.N))) ++ Cs.flatten) P ≤
          H * Real.exp (y * J.card) := fun Cs hC hlen P J hP hJ => by
    rw [hH, hy, ← hlen]
    exact rest_le hq hk hp.side hσ ht hY hΛ1 hΛ _ _ _ hC hP hJ
  have hjump := fun (B : Finset (Fin (L ^ D))) (P : List (Finset (Fin (L ^ D)))) (hP : ValidP P)
      (hJ : FlatOff P (thick B p.ℓ)) =>
    jump_le t _ hq hqt hD hσ hpair Y _ (r + 2 * p.N) (m := 2 * p.h) hp.width_jump hp.room hH0 hy0
      (by have h := hp.rest_jump; rw [← hy] at h; push_cast at h ⊢; exact h) hrest hP hJ
  have hdil := dilution_le t _ hq hσ Y _ (r + 2 * p.N + (p.P + 1)) hp.cell
    (fun B _ P hP hJ => hjump B P hP hJ) (validP_singlesP (L ^ D))
  rw [← hsplit] at hdil
  have hfin : procK t (Fin t → Reg (L ^ D) q) Y (slab L D σ 0 (2 * D * a)) (singlesP (L ^ D)) =
      hsN (chanList t 0 _ (slab L D σ 0 (2 * D * a)) Y) := by
    unfold procK
    rw [partCE_chanList_singlesP t _ (slab_touches (by omega) hp.side hσ ha1)]
  rw [hfin] at hdil
  -- the sum over the bad cells
  have hw := sum_wild_le hr0 hr1 hy0 (centres L D p.ℓ) hp.rings hp.width_cell (by rw [hy]; exact hp.rest_cell)
  have hw' := hw.trans (Real.exp_le_exp.2 hp.cluster)
  rw [← hH]
  refine hdil.trans ?_
  have hterm : ∀ B ∈ (centres L D p.ℓ).powerset, cellWeight (eta q ^ p.v) (centres L D p.ℓ) B *
      (H * Real.exp (y * (wild (thick B p.ℓ) (2 * p.h) p.w).card +
        ∑ x : Fin (L ^ D), siteLoss q D p.P (2 * p.h * p.w + 2 * (2 * D * (p.P + 1))) x)) ≤
      H * Real.exp (ε / 8) * (cellWeight (eta q ^ p.v) (centres L D p.ℓ) B *
        Real.exp (y * (wild (thick B p.ℓ) (2 * p.h) p.w).card)) := fun B _ => by
    rw [Real.exp_add]
    have h1 := Real.exp_le_exp.2 hp.jump
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (cellWeight_nonneg hr0 hr1 (centres L D p.ℓ) B) hH0)
      (Real.exp_pos (y * (wild (thick B p.ℓ) (2 * p.h) p.w).card)).le)
    linarith only [h2]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hw' (mul_nonneg hH0 (Real.exp_pos _).le)).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hH0
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε / 8 + ε / 8) (by
    rw [abs_of_nonneg (by linarith only [hε])]; linarith only [hε1]))).2
  have h2 := mul_le_mul_of_nonneg_left hε1 hε.le
  linarith only [h1, h2, hε]

end StrongKDesign.GridK

end
