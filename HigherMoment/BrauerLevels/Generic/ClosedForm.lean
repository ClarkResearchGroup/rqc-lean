import Mathlib
import BrauerLevels.Generic.Dual
import BrickworkGap.Coderanged.GramFormula
import BrickworkGap.Coderanged.Product

/-!
# Theorem 4.1 (c): the closed form of the stratified duals (note §4, L241–244, L258)

Proofs for `BrauerLevels/Generic/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.

Main results:

* `genericGramOne : GenericGramOne`: `gram1 Q t σ τ = Q^{cyc(σ⁻¹τ)} / Q^t` for every `Q` (no positivity),
  so `gram1` is multiplicative in `Q` (`prod_gram1`).
* `genericBlockCfg : GenericBlockCfg`: `ρ ↦ c_ρ` is a bijection `S_t^π ≅ 𝒞(π)`.
* `genericGramBlock : GenericGramBlock` (L242): `G_t(c_ρ, c_ρ') = ∏_B gram1 (Q_B) t (ρ_B, ρ'_B)`.
* `genericClosedForm : GenericClosedForm`, `genericClosedFormBeta : GenericClosedFormBeta` (L243): the
  candidate vector lies in `𝒮_π` and is dual to `[c_ρ']` on `𝒞(π)` (the sum over `S_t^π` factorizes over
  the blocks, `Fintype.prod_sum`), so it is `P_π c*` by the uniqueness part of (b). Each `gram1 (Q_B) t` is
  invertible because `t ≤ Q_B` ((F2) at dimension `Q_B`, `BrickworkGap.isUnit_gram1`).
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ}

/-! ### The single-site Gram matrix -/

theorem gram1_eq_pow (Q t : ℕ) (σ τ : Perm (Fin t)) :
    gram1 Q t σ τ = (Q : ℂ) ^ cyc (σ⁻¹ * τ) / (Q : ℂ) ^ t := by
  rw [GramAux.gram1_eq_card, card_fun_comp_perm_eq, GramAux.sqrt_inv_pow_sq, div_eq_mul_inv]
  simp [cyc]

theorem genericGramOne : GenericGramOne := gram1_eq_pow

/-- `gram1` is multiplicative in the dimension: `∏_{x ∈ s} gram1 (qₓ) t = gram1 (∏_{x ∈ s} qₓ) t`. -/
theorem prod_gram1 {ι : Type*} (s : Finset ι) (Q : ι → ℕ) (σ τ : Perm (Fin t)) :
    ∏ x ∈ s, gram1 (Q x) t σ τ = gram1 (∏ x ∈ s, Q x) t σ τ := by
  simp only [gram1_eq_pow, Nat.cast_prod]
  rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_pow]

/-! ### Block configurations -/

theorem blockCfg_mem_cfgOf (π : Setoid (Fin N)) (ρ : Quotient π → Perm (Fin t)) :
    blockCfg π ρ ∈ cfgOf t π := fun x y hxy => by
  simp only [blockCfg]
  rw [Quotient.sound hxy]

theorem blockCfg_injective (π : Setoid (Fin N)) : Function.Injective (blockCfg (t := t) π) := by
  intro ρ ρ' h
  funext B
  induction B using Quotient.inductionOn with
  | h x => exact congrFun h x

theorem genericBlockCfg : GenericBlockCfg (N := N) := by
  intro t π
  refine ⟨blockCfg_injective π, Set.Subset.antisymm ?_ fun c hc => ?_⟩
  · rintro _ ⟨ρ, rfl⟩
    exact blockCfg_mem_cfgOf π ρ
  · exact ⟨Quotient.lift c hc, rfl⟩

open Classical in
theorem genericGramBlock : GenericGramBlock (N := N) := by
  intro q t π ρ ρ'
  rw [genGram, gram_permStateN, piKron_apply]
  rw [← Finset.prod_fiberwise Finset.univ (Quotient.mk π)]
  refine Finset.prod_congr rfl fun B _ => ?_
  rw [blockDim, ← prod_gram1]
  refine Finset.prod_congr rfl fun x hx => ?_
  show gram1 (q x) t (ρ (Quotient.mk π x)) (ρ' (Quotient.mk π x)) = _
  rw [(Finset.mem_filter.1 hx).2]

theorem le_blockDim (ht : ∀ x, t ≤ q x) (π : Setoid (Fin N)) (B : Quotient π) :
    t ≤ blockDim q π B := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact Nat.zero_le _
  induction B using Quotient.inductionOn with
  | h x0 =>
    have hmem : x0 ∈ Finset.univ.filter (fun x => Quotient.mk π x = Quotient.mk π x0) := by simp
    have hpos : 0 < blockDim q π (Quotient.mk π x0) := by
      rw [blockDim]
      exact Finset.prod_pos fun x _ => lt_of_lt_of_le htpos (ht x)
    refine (ht x0).trans (Nat.le_of_dvd hpos ?_)
    rw [blockDim]
    convert Finset.dvd_prod_of_mem q hmem

/-! ### The closed form -/

open Classical in
theorem genericClosedForm : GenericClosedForm (N := N) := by
  intro q t ht π σ
  have hinv : ∀ B, (gram1 (blockDim q π B) t)⁻¹ * gram1 (blockDim q π B) t = 1 := fun B =>
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram1 (le_blockDim ht π B)))
  have hsymm : ∀ B a b, gram1 (blockDim q π B) t a b = gram1 (blockDim q π B) t b a := fun B a b =>
    (congrFun (congrFun (gram1_transpose (blockDim q π B) t) a) b).symm
  symm
  refine eq_P_cstar_of_inner ht ?_ fun c' hc' => ?_
  · exact Submodule.sum_mem _ fun ρ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, blockCfg_mem_cfgOf π ρ, rfl⟩)
  · obtain ⟨ρ', rfl⟩ : c' ∈ Set.range (blockCfg π) := by
      rw [(genericBlockCfg t π).2]; exact hc'
    have hG : ∀ ρ, inner ℂ (permStateN q t (blockCfg π ρ')) (permStateN q t (blockCfg π ρ)) =
        ∏ B, gram1 (blockDim q π B) t (ρ' B) (ρ B) := fun ρ => genericGramBlock q t π ρ' ρ
    simp only [inner_sum, inner_smul_right, hG]
    have h1 : ∀ ρ : Quotient π → Perm (Fin t), (∏ B, (gram1 (blockDim q π B) t)⁻¹ (σ B) (ρ B)) *
        ∏ B, gram1 (blockDim q π B) t (ρ' B) (ρ B) =
        ∏ B, (gram1 (blockDim q π B) t)⁻¹ (σ B) (ρ B) * gram1 (blockDim q π B) t (ρ B) (ρ' B) := fun ρ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun B _ => by rw [hsymm B (ρ' B)]
    simp only [h1]
    rw [← Fintype.prod_sum (fun B τ =>
      (gram1 (blockDim q π B) t)⁻¹ (σ B) τ * gram1 (blockDim q π B) t τ (ρ' B))]
    have h2 : ∀ B, ∑ τ, (gram1 (blockDim q π B) t)⁻¹ (σ B) τ * gram1 (blockDim q π B) t τ (ρ' B) =
        if σ B = ρ' B then 1 else 0 := fun B => by
      rw [← Matrix.mul_apply, hinv B, Matrix.one_apply]
    simp only [h2]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    by_cases h : ρ' = σ
    · subst h
      simp
    · have ha : ¬ ∀ B, σ B = ρ' B := fun h' => h (funext fun B => (h' B).symm)
      have hb : ¬ blockCfg π ρ' = blockCfg π σ := fun h' => h (blockCfg_injective π h')
      simp only [ha, hb, ↓reduceIte]

theorem genericClosedFormBeta : GenericClosedFormBeta (N := N) := by
  intro q t ht c
  exact genericClosedForm q t ht (coinc c) (Setoid.kerLift c)

end BrauerLevels
