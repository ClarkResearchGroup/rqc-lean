import RqcLean.Channel.Choi
import RqcLean.Entropy.Factorization.GapFactor

/-!
# Hilbert–Schmidt contraction from the CP order

A completely positive map `Φ` with `Φ 1 = s 1` and `tr Φ X = s tr X` satisfies `‖Φ X‖ ≤ s ‖X‖` in
Hilbert–Schmidt norm. This turns a lower bound in the CP order into a Hilbert–Schmidt bound: if `E₁, E₂` and `G` are
conditional expectations, `E₁ ∘ G = G = E₂ ∘ G`, and `p G ≤_CP E₂ ∘ E₁`, then `‖(E₂ E₁ − G) X‖ ≤ (1 − p) ‖X‖`.

## Main results

* `IsCP.hsRe_map_le`: `‖Φ X‖² ≤ s² ‖X‖²`.
* `hsRe_comp_sub_le_of_cpLe`: `‖(E₂ E₁ − G) X‖² ≤ (1 − p)² ‖X‖²`.
-/

noncomputable section

namespace Rqc

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **Hilbert–Schmidt contraction.** A completely positive map with `Φ 1 = s 1` and `tr Φ X = s tr X` satisfies
`‖Φ X‖² ≤ s² ‖X‖²`. -/
theorem IsCP.hsRe_map_le {Φ : Mat →ₗ[ℂ] Mat} (hΦ : IsCP Φ) {s : ℝ} (h1 : Φ 1 = (s : ℂ) • 1)
    (htr : ∀ X, (Φ X).trace = (s : ℂ) * X.trace) (X : Mat) :
    hsRe (Φ X) (Φ X) ≤ s ^ 2 * hsRe X X := by
  obtain ⟨m, K, hK⟩ := hΦ.exists_krausL
  have hKK : ∑ c, K c * (K c)ᴴ = (s : ℂ) • (1 : Mat) := by
    rw [← h1, hK, krausL_apply]
    simp only [Matrix.mul_one]
  have hKK' : ∑ c, (K c)ᴴ * K c = (s : ℂ) • (1 : Mat) := by
    rw [Matrix.ext_iff_trace_mul_right]
    intro Z
    rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, ← htr Z, hK, krausL_apply, Finset.sum_mul,
      trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  -- `∑ ‖K† Z‖² = s ‖Z‖²`, `∑ ‖Z K†‖² = s ‖Z‖²`, `∑ ⟨K† Y, X K†⟩ = ⟨Y, Φ X⟩`
  have hA : ∀ Z : Mat, ∑ c, hsRe ((K c)ᴴ * Z) ((K c)ᴴ * Z) = s * hsRe Z Z := fun Z => by
    rw [← hsRe_smul_right]
    unfold hsRe
    rw [← Complex.re_sum, ← trace_sum]
    congr 2
    calc ∑ c, ((K c)ᴴ * Z)ᴴ * ((K c)ᴴ * Z) = Zᴴ * (∑ c, K c * (K c)ᴴ) * Z := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = Zᴴ * ((s : ℂ) • Z) := by
          rw [hKK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  have hB : ∀ Z : Mat, ∑ c, hsRe (Z * (K c)ᴴ) (Z * (K c)ᴴ) = s * hsRe Z Z := fun Z => by
    rw [← hsRe_smul_right]
    unfold hsRe
    rw [← Complex.re_sum]
    congr 1
    calc ∑ c, ((Z * (K c)ᴴ)ᴴ * (Z * (K c)ᴴ)).trace = ∑ c, (Zᴴ * Z * ((K c)ᴴ * K c)).trace := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (Zᴴ * Z * ∑ c, (K c)ᴴ * K c).trace := by rw [Finset.mul_sum, trace_sum]
      _ = (Zᴴ * ((s : ℂ) • Z)).trace := by
          rw [hKK', Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  have hC : ∑ c, hsRe ((K c)ᴴ * Φ X) (X * (K c)ᴴ) = hsRe (Φ X) (Φ X) := by
    unfold hsRe
    rw [← Complex.re_sum, ← trace_sum]
    congr 2
    conv_rhs => rw [show Φ X = ∑ c, K c * X * (K c)ᴴ by rw [hK, krausL_apply]]
    rw [Finset.mul_sum, ← krausL_apply, ← hK]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hq : ∀ t : ℝ, 0 ≤ s * hsRe (Φ X) (Φ X) - 2 * t * hsRe (Φ X) (Φ X) + t ^ 2 * (s * hsRe X X) := fun t => by
    have h0 : 0 ≤ ∑ c, hsRe ((K c)ᴴ * Φ X - (t : ℂ) • (X * (K c)ᴴ)) ((K c)ᴴ * Φ X - (t : ℂ) • (X * (K c)ᴴ)) :=
      Finset.sum_nonneg fun c _ => hsRe_self_nonneg _
    have e : ∀ c, hsRe ((K c)ᴴ * Φ X - (t : ℂ) • (X * (K c)ᴴ)) ((K c)ᴴ * Φ X - (t : ℂ) • (X * (K c)ᴴ)) =
        hsRe ((K c)ᴴ * Φ X) ((K c)ᴴ * Φ X) - 2 * t * hsRe ((K c)ᴴ * Φ X) (X * (K c)ᴴ) +
          t ^ 2 * hsRe (X * (K c)ᴴ) (X * (K c)ᴴ) := fun c => by
      rw [hsRe_sub_left, hsRe_sub_right, hsRe_sub_right, hsRe_smul_left, hsRe_smul_left, hsRe_smul_right,
        hsRe_smul_right, hsRe_symm (X * (K c)ᴴ) ((K c)ᴴ * Φ X)]
      ring
    simp only [e] at h0
    rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA, hB, hC] at h0
  have hx := hsRe_self_nonneg X
  have hy := hsRe_self_nonneg (Φ X)
  have hsx : 0 ≤ s * hsRe X X := by
    rw [← hA X]
    exact Finset.sum_nonneg fun c _ => hsRe_self_nonneg _
  have hsy : 0 ≤ s * hsRe (Φ X) (Φ X) := by
    rw [← hA (Φ X)]
    exact Finset.sum_nonneg fun c _ => hsRe_self_nonneg _
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have : hsRe (Φ X) (Φ X) ≤ 0 := nonpos_of_mul_nonneg_right hsy hs
    exact this.trans (mul_nonneg (sq_nonneg s) hx)
  · have h := hq 1
    rw [hs] at h ⊢
    linarith
  · have h := hq s
    refine le_of_mul_le_mul_left ?_ hs
    linarith

/-- **From a lower bound in the CP order to the Hilbert–Schmidt distance**: if `p G ≤_CP E₂ ∘ E₁` for conditional
expectations with `E₁ ∘ G = G` and `E₂ ∘ G = G`, then `‖(E₂ E₁ − G) X‖² ≤ (1 − p)² ‖X‖²`. -/
theorem hsRe_comp_sub_le_of_cpLe {E₁ E₂ G : Mat →ₗ[ℂ] Mat} (h₁ : IsCondExp E₁) (h₂ : IsCondExp E₂)
    (hG : IsCondExp G) (h₁G : ∀ X, E₁ (G X) = G X) (h₂G : ∀ X, E₂ (G X) = G X) {p : ℝ}
    (hle : CPLe ((p : ℂ) • G) (E₂ ∘ₗ E₁)) (X : Mat) :
    hsRe (E₂ (E₁ X) - G X) (E₂ (E₁ X) - G X) ≤ (1 - p) ^ 2 * hsRe X X := by
  have happ : ∀ Y, (E₂ ∘ₗ E₁ - (p : ℂ) • G) Y = E₂ (E₁ Y) - (p : ℂ) • G Y := fun _ => rfl
  have h := IsCP.hsRe_map_le (Φ := E₂ ∘ₗ E₁ - (p : ℂ) • G) hle (s := 1 - p)
    (by
      rw [happ, h₁.map_one, h₂.map_one, hG.map_one, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul])
    (fun Y => by
      rw [happ, trace_sub, trace_smul, h₂.trace, h₁.trace, hG.trace, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_one, sub_mul, one_mul]) (X - G X)
  have e : (E₂ ∘ₗ E₁ - (p : ℂ) • G) (X - G X) = E₂ (E₁ X) - G X := by
    rw [happ, map_sub, map_sub, map_sub, h₁G, h₂G, hG.idem, sub_self, smul_zero, sub_zero]
  rw [e] at h
  have h' : hsRe (X - G X) (X - G X) ≤ hsRe X X := by
    have := hG.re_trace_sub_map_sq_le X
    rwa [one_mul] at this
  exact h.trans (mul_le_mul_of_nonneg_left h' (sq_nonneg _))

end Rqc

end
