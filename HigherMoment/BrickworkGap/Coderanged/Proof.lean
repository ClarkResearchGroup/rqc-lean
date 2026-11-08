import BrickworkGap.Coderanged.Abstract
import BrickworkGap.Coderanged.Product
import BrickworkGap.Coderanged.LinIndep
import BrickworkGap.Coderanged.Weingarten
import BrickworkGap.Coderanged.GramFormula
import BrickworkGap.Coderanged.Labels

/-!
# Theorem 34 of arXiv 2411.13739 and its companions: proofs

Proves the Props of `BrickworkGap/Coderanged/Statement.lean`. The abstract statements of
`Abstract.lean` (any family `b`, any `M` with `G M G = G`) are applied to `b = permStateN q t` and
`M = ⊗ᵢ (Wᵢ)ᵀ`; `Product.lean` identifies the abstract co-basis, embedding and `X` with the
concrete ones.
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ} {W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ}

theorem abstract_cob_eq :
    Abstract.cob (permStateN q t) (piKron fun i => (W i)ᵀ) = cobasisN q t W :=
  funext fun σ => (cobasisN_eq σ).symm

theorem abstract_emb_eq :
    Abstract.emb (permStateN q t) (piKron fun i => (W i)ᵀ) = embedding q t W := by
  unfold Abstract.emb embedding
  rw [abstract_cob_eq]

theorem abstract_X_eq :
    Abstract.X (permStateN q t) (piKron fun i => (W i)ᵀ) = XmatN q t W :=
  XmatN_eq_gram_mul.symm

/-- **Theorem 34.** -/
theorem theorem34 : Theorem34 := by
  intro N t q W hW
  have h := Abstract.main (permStateN q t) (piKron fun i => (W i)ᵀ)
    (gram_mul_piKron_mul_gram hW) (nonDeranged N t)
  rw [abstract_X_eq, abstract_emb_eq] at h
  exact h

/-- **Lemma 59**, claims 1–3. -/
theorem lemma59 : Lemma59 := by
  intro N t q W hW
  have hM := gram_mul_piKron_mul_gram hW
  refine ⟨XmatN_mul_self hW, XmatN_conjTranspose hW, fun v => ?_, fun v => ?_⟩
  · have h := Abstract.emb_X _ _ hM v
    rwa [abstract_X_eq, abstract_emb_eq] at h
  · have h := Abstract.emb_eq_zero_iff _ _ hM v
    rwa [abstract_X_eq, abstract_emb_eq] at h

/-- **Corollary 33.** -/
theorem corollary33 : Corollary33 := by
  intro N t q W hW
  constructor
  · have h := Abstract.perp_le_span_cob _ _ (gram_mul_piKron_mul_gram hW) (nonDeranged N t)
    rw [abstract_cob_eq, ← completeDerangement_eq_compl] at h
    exact h
  · intro ht
    have hW' : W = fun i => (gram1 (q i) t)⁻¹ :=
      funext fun i => (isWeingarten_iff_of_isUnit (isUnit_gram1 (ht i)) (W i)).1 (hW i)
    subst hW'
    have hX : Abstract.X (permStateN q t) (piKron fun i => ((gram1 (q i) t)⁻¹)ᵀ) = 1 := by
      rw [abstract_X_eq, XmatN_eq_piKron]
      simp_rw [Xmat1_eq_one_of_inv (isUnit_gram1 (ht _))]
      exact piKron_one
    have h := Abstract.perp_eq_span_cob_of_X_eq_one _ _ hX (nonDeranged N t)
    rw [abstract_cob_eq, ← completeDerangement_eq_compl] at h
    exact h

/-- **Lemma 28.** -/
theorem lemma28 : Lemma28 := fun _ t q ht =>
  lemma28_of_linearIndependent q (permStateN_linearIndependent q t ht)

theorem weingartenInv : WeingartenInv := fun _ _ h =>
  ⟨isUnit_gram1 h, isWeingarten_iff_of_isUnit (isUnit_gram1 h)⟩

end BrickworkGap
