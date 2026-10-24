import EntropyRates.Coefficient.ThirdOrderIdent

/-!
# Rate note 2, Lemma 4.4: the seven third-order bounds

`o3_of` is the consequence part of Lemma 4.4 (l. 390): from the identity `(e^ξ−1)^k(F−P) = h`
(`ThirdOrderIdent`), the kernel-checked computation (`ThirdOrderData.check_*`), `ExpPoly.check_spec` and
`ExpPoly.abs_eval_le` (Lemma 4.3, `ρ = 3/16 ≥ ξ + ι` on `𝖡 = (0, 1/8] × (0, 1/16]`), and `e^ξ − 1 ≥ ξ`:
`|F − P| ≤ C_F (ξ + ι)³`. The seven instances `o3_VB … o3_E1` are the table of Lemma 4.4.
All proofs here are glue; the inputs `ExpPoly.check_spec` and `ExpPoly.abs_eval_le` (`Coefficient/ExpPoly.lean`) and the
`ThirdOrderData.check_*` computations are proved, so nothing in this file is open.
-/

open Real

noncomputable section

namespace Coefficient.ThirdOrder

open Coefficient.ExpPoly

/-- **Lemma 4.4, consequence** (generic in the piece) -/
theorem o3_of {F P : ℝ → ℝ → ℝ} {l : List Term} {k : ℕ} (hk : k ≤ 1) {Cf : ℚ}
    (hcheck : check k 8 30 (3 / 16) Cf l = true)
    (hid : ∀ ξ ι : ℝ, 0 < ξ → 0 < ι → (exp ξ - 1) ^ k * (F ξ ι - P ξ ι) = eval l ξ ι)
    {ξ ι : ℝ} (hξ : 0 < ξ) (hξ8 : ξ ≤ 1 / 8) (hι : 0 < ι) (hι16 : ι ≤ 1 / 16) :
    |F ξ ι - P ξ ι| ≤ (Cf : ℝ) * (ξ + ι) ^ 3 := by
  obtain ⟨hv, hr, hC⟩ := check_spec hk hcheck
  have hs : ξ + ι ≤ ((3 / 16 : ℚ) : ℝ) := by push_cast; linarith
  have hb := abs_eval_le 8 30 (by norm_num) hv hr hξ.le hι.le hs
  rw [← hid ξ ι hξ hι] at hb
  have hC' : (const k 8 30 (3 / 16) l : ℝ) ≤ (Cf : ℝ) := by exact_mod_cast hC
  have hpos : 0 < (ξ + ι) ^ 3 := by positivity
  have hex : ξ ≤ exp ξ - 1 := by linarith [Real.add_one_le_exp ξ]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [pow_zero, one_mul, mul_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hC' hpos.le)
  · simp only [pow_one] at hb
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < exp ξ - 1)] at hb
    have h1 : ξ * |F ξ ι - P ξ ι| ≤ (exp ξ - 1) * |F ξ ι - P ξ ι| :=
      mul_le_mul_of_nonneg_right hex (abs_nonneg _)
    have h2 : (const 1 8 30 (3 / 16) l : ℝ) * ξ * (ξ + ι) ^ 3 ≤ (Cf : ℝ) * ξ * (ξ + ι) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hC' (by positivity : (0 : ℝ) ≤ ξ * (ξ + ι) ^ 3)
      linarith
    have h3 : ξ * |F ξ ι - P ξ ι| ≤ ξ * ((Cf : ℝ) * (ξ + ι) ^ 3) := by nlinarith
    exact le_of_mul_le_mul_left h3 hξ

section pieces

variable {ξ ι : ℝ} (hξ : 0 < ξ) (hξ8 : ξ ≤ 1 / 8) (hι : 0 < ι) (hι16 : ι ≤ 1 / 16)
include hξ hξ8 hι hι16

theorem o3_VB : |FVB ξ ι - ξ ^ 2 / 2| ≤ 0.168 * (ξ + ι) ^ 3 := by
  have h := o3_of (F := FVB) (P := fun ξ _ => ξ ^ 2 / 2) (by norm_num) check_VB
    (fun ξ ι _ hι => by simpa using id_VB ξ ι hι) hξ hξ8 hι hι16
  norm_num at h ⊢; exact h

theorem o3_K : |FK ξ ι - -(ξ ^ 2 / 2)| ≤ 0.168 * (ξ + ι) ^ 3 := by
  have h := o3_of (F := FK) (P := fun ξ _ => -(ξ ^ 2 / 2)) (by norm_num) check_K
    (fun ξ ι _ hι => by simpa using id_K ξ ι hι) hξ hξ8 hι hι16
  norm_num at h ⊢; exact h

theorem o3_E0c : |FE0c ξ ι - (ξ ^ 2 / 4 + ξ * ι - ι ^ 2 / 2)| ≤ 0.982 * (ξ + ι) ^ 3 := by
  have h := o3_of (F := FE0c) (P := fun ξ ι => ξ ^ 2 / 4 + ξ * ι - ι ^ 2 / 2) (by norm_num)
    check_E0c (fun ξ ι hξ hι => by simpa using id_E0c ξ ι hξ hι) hξ hξ8 hι hι16
  norm_num at h ⊢; exact h

theorem o3_E1c : |FE1c ξ ι - (ι ^ 2 - ξ * ι) / 2| ≤ 0.332 * (ξ + ι) ^ 3 := by
  have h := o3_of (F := FE1c) (P := fun ξ ι => (ι ^ 2 - ξ * ι) / 2) (by norm_num)
    check_E1c (fun ξ ι hξ hι => by simpa using id_E1c ξ ι hξ hι) hξ hξ8 hι hι16
  norm_num at h ⊢; exact h

theorem o3_K2 : |FK2 ξ ι - -(ξ ^ 2 / 2)| ≤ 0.467 * (ξ + ι) ^ 3 := by
  have h := o3_of (F := FK2) (P := fun ξ _ => -(ξ ^ 2 / 2)) (by norm_num) check_K2
    (fun ξ ι _ hι => by simpa using id_K2 ξ ι hι) hξ hξ8 hι hι16
  norm_num at h ⊢; exact h

theorem o3_E0 : |FE0 ξ ι - (ξ * ι - ξ ^ 2) / 2| ≤ 1.856 * (ξ + ι) ^ 3 := by
  have h := o3_of (F := FE0) (P := fun ξ ι => (ξ * ι - ξ ^ 2) / 2) (by norm_num) check_E0
    (fun ξ ι hξ hι => by simpa using id_E0 ξ ι hξ hι) hξ hξ8 hι hι16
  norm_num at h ⊢; exact h

theorem o3_E1 : |FE1 ξ ι - -(ξ * ι / 2)| ≤ 0.670 * (ξ + ι) ^ 3 := by
  have h := o3_of (F := FE1) (P := fun ξ ι => -(ξ * ι / 2)) (by norm_num) check_E1
    (fun ξ ι hξ hι => by simpa using id_E1 ξ ι hξ hι) hξ hξ8 hι hι16
  norm_num at h ⊢; exact h

end pieces

end Coefficient.ThirdOrder
