import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Relative.MatchingDesign
import Designs.Strong.Relative.Matchings.LayerInvariance

/-!
# From the contraction of random matching layers to relative error

Let `Φ_T` be the averaged channel of `T` random matching layers and `E` the global twirl, in the sector `(p, p')` with
`K = p + p'` copies. If `‖Φ_T X − E X‖ ≤ δ ‖X‖` for all `X`, then `Φ_{T+2}` is within a factor `1 ± δ C` of `E` on positive
matrices, where `C = q^(nK) · M`, and `M` is the average of `|tr V|^K` over the unitaries `V` of one matching layer.

## Proof

`Φ_{T+2} = Φ_1 Φ_T Φ_1` with the self-adjoint `Φ_1`, so
`⟨Z, Φ_{T+2} Y⟩ − ⟨E Z, E Y⟩ = ⟨Φ_1 Z, (Φ_T − E) Φ_1 Y⟩ ≤ δ ‖Φ_1 Z‖ ‖Φ_1 Y‖`. For positive semidefinite `Y` every matching
layer satisfies `‖P_σ Y‖² ≤ C ‖E Y‖²` (`hsN_chanList_ofFn_le_haarCE`), so `‖Φ_1 Y‖² ≤ C ‖E Y‖²`. The general lemma
`relSandwich_of_hsRe` then gives the bound in the order of positive matrices.

## Main results

* `layerBound_le`: `C ≤ q^(nk) · q^k · m_k^(n/2)` for `K ≤ k`, `k ≥ 2`, where `m_k = ∫ |tr u|^k du` over `U(q²)`;
* `hsN_matchOut_one_le`: `‖Φ_1 Y‖² ≤ C ‖E Y‖²`;
* **`matchOut_sandwich_two`**: the conversion.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe hsRe_symm hsRe_sub_right hsRe_condExp vecE norm_sq_vecE)

variable {n q : ℕ}

/-- For `n / 2` disjoint gates and `K ≤ k` copies, `k ≥ 2`: the constant of `hsN_chanList_ofFn_le_haarCE` is at most
`q^(nk) q^k m_k^(n/2)`. -/
theorem layerBound_le (hq : 1 ≤ q) {p p' k : ℕ} (hpk : p + p' ≤ k) (hk : 2 ≤ k) (S : Fin (n / 2) → Edge n)
    (hS : ∀ i j, i ≠ j → ¬ Touches (S i) (S j)) :
    (∫ g, ‖(layerRep p p' S hS g : Matrix (PReg n q p p') (PReg n q p p') ℂ).trace‖ ∂gateMeasure q (n / 2)) *
        Fintype.card (PReg n q p p') ≤
      (q : ℝ) ^ (k * n) * ((q : ℝ) ^ k * (∫ u : UG (Fin q × Fin q),
        ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ k ∂haar (Fin q × Fin q)) ^ (n / 2)) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq1]
  have h1 := integral_norm_trace_layer p p' hq S hS
  have hm := integral_norm_trace_pow_mono (Fin q × Fin q) hpk hk
  have hm0 : 0 ≤ ∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ (p + p')
      ∂haar (Fin q × Fin q) := integral_nonneg fun u => pow_nonneg (norm_nonneg _) _
  generalize (∫ g, ‖(layerRep p p' S hS g : Matrix (PReg n q p p') (PReg n q p p') ℂ).trace‖ ∂gateMeasure q (n / 2)) = M
    at h1 ⊢
  generalize (∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ (p + p')
    ∂haar (Fin q × Fin q)) = a at h1 hm hm0
  generalize (∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ k
    ∂haar (Fin q × Fin q)) = b at hm ⊢
  have hQ : (0 : ℝ) < (((q : ℝ) ^ 2) ^ (n / 2)) ^ (p + p') := by positivity
  -- at most one site is idle
  have h2 : ((q : ℝ) ^ n) ^ (p + p') ≤ (((q : ℝ) ^ 2) ^ (n / 2)) ^ (p + p') * (q : ℝ) ^ k := by
    have e : (q : ℝ) ^ n ≤ ((q : ℝ) ^ 2) ^ (n / 2) * q := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ hq1 (by omega)
    calc ((q : ℝ) ^ n) ^ (p + p') ≤ (((q : ℝ) ^ 2) ^ (n / 2) * q) ^ (p + p') := pow_le_pow_left₀ (by positivity) e _
      _ = (((q : ℝ) ^ 2) ^ (n / 2)) ^ (p + p') * (q : ℝ) ^ (p + p') := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hpk) hQ.le
  have hab : a ^ (n / 2) ≤ b ^ (n / 2) := pow_le_pow_left₀ hm0 hm _
  have hM : M ≤ (q : ℝ) ^ k * b ^ (n / 2) := by
    refine le_of_mul_le_mul_left ?_ hQ
    rw [h1, ← mul_assoc]
    exact mul_le_mul h2 hab (pow_nonneg hm0 _) (by positivity)
  have hcard : (Fintype.card (PReg n q p p') : ℝ) ≤ (q : ℝ) ^ (k * n) := card_preg_le hq hpk
  rw [mul_comm]
  have hb0 : 0 ≤ (q : ℝ) ^ k * b ^ (n / 2) := mul_nonneg (by positivity) (pow_nonneg (hm0.trans hm) _)
  exact mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _) |>.trans (mul_le_mul_of_nonneg_right hcard hb0)

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- One layer of random matchings on a positive semidefinite matrix. -/
theorem hsN_matchOut_one_le {C : ℝ} (hC : 0 ≤ C) {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (h : ∀ σ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer σ) Y) ≤ C * hsN (haarCE p p' α Y)) :
    hsNorm (matchOut p p' α n 1 Y) ≤ √C * hsNorm (haarCE p p' α Y) := by
  have hnorm : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, hsNorm X = ‖vecE X‖ := fun X => by
    rw [hsNorm, show hsN X = ‖vecE X‖ ^ 2 from (norm_sq_vecE X).symm, Real.sqrt_sq (norm_nonneg _)]
  have h1 : ∀ σ : Equiv.Perm (Fin n), ‖vecE (chanList p p' α (matchLayer σ) Y)‖ ≤ √C * hsNorm (haarCE p p' α Y) :=
    fun σ => by
      rw [← hnorm, hsNorm, hsNorm, ← Real.sqrt_mul hC]
      exact Real.sqrt_le_sqrt (h σ)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [matchOut_succ, matchOut_zero, hnorm]
  show ‖vecE ((n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), chanList p p' α (matchLayer σ) Y)‖ ≤ _
  rw [map_smul, map_sum, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hfac]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun σ _ => h1 σ).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- One averaged layer is self-adjoint. -/
theorem hsRe_matchOut_one (Y Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsRe Y (matchOut p p' α n 1 Z) = hsRe (matchOut p p' α n 1 Y) Z := by
  rw [hsRe_symm (matchOut p p' α n 1 Y) Z, matchOut_succ, matchOut_succ, matchOut_zero, matchOut_zero]
  show (Yᴴ * layerAvg p p' α Z).trace.re = (Zᴴ * layerAvg p p' α Y).trace.re
  rw [re_trace_mul_layerAvg, re_trace_mul_layerAvg]
  exact congrArg _ (sum_congr rfl fun σ _ => hsRe_symm _ _)

/-- **From a Hilbert–Schmidt contraction of `T` layers to relative error for `T + 2` layers.** -/
theorem matchOut_sandwich_two {T : ℕ} {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsN (matchOut p p' α n T X - haarCE p p' α X) ≤ δ ^ 2 * hsN X)
    (hlayer : ∀ Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, Y.PosSemidef → ∀ σ : Equiv.Perm (Fin n),
      hsN (chanList p p' α (matchLayer σ) Y) ≤ C * hsN (haarCE p p' α Y))
    {Ω : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hΩ : Ω.PosSemidef) :
    (matchOut p p' α n (1 + T + 1) Ω - ((1 - δ * C : ℝ) : ℂ) • haarCE p p' α Ω).PosSemidef ∧
      (((1 + δ * C : ℝ) : ℂ) • haarCE p p' α Ω - matchOut p p' α n (1 + T + 1) Ω).PosSemidef := by
  have hF := isCondExp_haarCE (n := n) (q := q) p p' α
  refine relSandwich_of_hsRe (M := matchOut p p' α n (1 + T + 1)) hF
    (fun _ hX => posSemidef_matchOut p p' α _ hX) (matchOut_haarCE p p' α _)
    (fun _ _ X hA hB => matchOut_mul_mul_of_haarCE_fixed p p' α _ hA hB X) (fun Y Z hY hZ => ?_) hΩ
  have e0 := hsRe_condExp hF (matchOut p p' α n 1 Z) (haarCE p p' α Y)
  rw [haarCE_matchOut, hF.idem] at e0
  have e1 : hsRe Z (matchOut p p' α n (1 + T + 1) Y) - hsRe (haarCE p p' α Z) (haarCE p p' α Y) =
      hsRe (matchOut p p' α n 1 Z)
        (matchOut p p' α n T (matchOut p p' α n 1 Y) - haarCE p p' α (matchOut p p' α n 1 Y)) := by
    rw [matchOut_add p p' α (1 + T) 1, matchOut_add p p' α 1 T, hsRe_matchOut_one, hsRe_sub_right, haarCE_matchOut, e0]
  have h1 : hsNorm (matchOut p p' α n T (matchOut p p' α n 1 Y) - haarCE p p' α (matchOut p p' α n 1 Y)) ≤
      δ * hsNorm (matchOut p p' α n 1 Y) := by
    rw [hsNorm]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hδ (hsNorm_nonneg _), ?_⟩
    rw [mul_pow, hsNorm_sq]
    exact h _
  have hYn := hsN_matchOut_one_le p p' α hC (hlayer Y hY)
  have hZn := hsN_matchOut_one_le p p' α hC (hlayer Z hZ)
  rw [e1]
  calc _ ≤ hsNorm (matchOut p p' α n 1 Z) *
        hsNorm (matchOut p p' α n T (matchOut p p' α n 1 Y) - haarCE p p' α (matchOut p p' α n 1 Y)) :=
        abs_re_trace_le _ _
    _ ≤ (√C * hsNorm (haarCE p p' α Z)) * (δ * (√C * hsNorm (haarCE p p' α Y))) :=
        mul_le_mul hZn (h1.trans (mul_le_mul_of_nonneg_left hYn hδ)) (hsNorm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))
    _ = δ * (√C * √C) * (hsNorm (haarCE p p' α Z) * hsNorm (haarCE p p' α Y)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hC]

end StrongKDesign

end
