import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsDefs

/-!
# No single gate raises the potential

The potentials of `Misc/Designs/Sharpenings/PairsRelative` decrease in the mean after a gate on a uniformly random pair.
For a random pair whose law is only close to the uniform one we also need that no gate, on any fixed pair, raises them.

## Main results

* `gateMean_fac_le`: for the product `∏ (h + θ ψ)` over the parts, from the field `gain_nonpos` of `PartWeight`.
* `gateMean_powParts_le`: for `powParts q a`.
* `gateMean_cutPot_le`: for the potential `cutPot`, which has a crude bound for many parts.
* `powParts_nonneg`, `powParts_mono_left`, `powParts_le_pow`: bounds on `powParts`.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q : ℝ}

/-! ## One gate is linear -/

/-- The mean after one gate is linear in the function of the state. -/
theorem gateMean_add_mul (q c d : ℝ) (G G' : SLab n → ℝ) (e : Edge n) (X : SLab n) :
    gateMean q (fun Y => c * G Y + d * G' Y) e X = c * gateMean q G e X + d * gateMean q G' e X := by
  unfold gateMean
  split_ifs <;> ring

/-! ## Bounds on `powParts` -/

theorem powParts_nonneg (hq : 2 ≤ q) {a : ℝ} (ha : 0 ≤ a) (X : SLab n) : 0 ≤ powParts q a X :=
  mul_nonneg (pow_nonneg (by linarith only [ha]) _) (X.h_nonneg (by linarith only [hq]))

theorem powParts_mono_left (hq : 2 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (X : SLab n) :
    powParts q a X ≤ powParts q b X :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [ha]) (by linarith only [hab]) _)
    (X.h_nonneg (by linarith only [hq]))

theorem parts_le_sites (X : SLab n) : X.parts ≤ n := by
  simpa [SLab.parts] using card_image_le (s := (univ : Finset (Fin n))) (f := X.l)

theorem powParts_le_pow (hq : 2 ≤ q) {a : ℝ} (ha : 0 ≤ a) (X : SLab n) : powParts q a X ≤ (1 + a) ^ n * X.h q :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [ha]) ((Nat.sub_le _ _).trans (parts_le_sites X)))
    (X.h_nonneg (by linarith only [hq]))

/-! ## No gate raises the potentials -/

/-- **No gate raises the product of the factors `h + θ ψ`.** -/
theorem gateMean_fac_le {κ θ : ℝ} (hq : 2 ≤ q) (P : PartWeight q κ) (hθ : 0 ≤ θ) (e : Edge n) (X : SLab n) :
    gateMean q (partProd (P.fac θ)) e X ≤ partProd (P.fac θ) X := by
  have hfac : ∀ a t, 1 ≤ a → 0 < P.fac θ a t := P.fac_pos hq hθ
  have hW : 0 ≤ partProd (P.fac θ) X :=
    prod_nonneg fun k _ => (partH_nonneg hq _ _).trans (P.partH_le_fac hq hθ _ _)
  have h : (if X.l e.1.1 = X.l e.1.2 then (0 : ℝ) else
      gainRatio q (P.fac θ) X (X.l e.1.1) (X.l e.1.2)) ≤ 0 := by
    split_ifs
    · exact le_rfl
    · have ha : 1 ≤ (X.fib (X.l e.1.1)).card := card_pos.2 ⟨_, SLab.mem_fib.2 rfl⟩
      have hb : 1 ≤ (X.fib (X.l e.1.2)).card := card_pos.2 ⟨_, SLab.mem_fib.2 rfl⟩
      have h1 := P.gain_nonpos θ hθ (X.fib (X.l e.1.1)).card (X.t (X.l e.1.1)) (X.fib (X.l e.1.2)).card
        (X.t (X.l e.1.2)) ha hb
      have h2 := mul_pos (hfac _ (X.t (X.l e.1.1)) ha) (hfac _ (X.t (X.l e.1.2)) hb)
      unfold gainRatio
      exact div_nonpos_of_nonpos_of_nonneg h1 h2.le
  rw [gateMean_partProd q (P.fac_zero_true θ) hfac]
  have h1 := mul_le_mul_of_nonneg_left h hW
  linarith only [h1]

/-- **No gate raises `(1 + a)^(parts - 1) h`.** -/
theorem gateMean_powParts_le (hn : 1 ≤ n) (hq : 2 ≤ q) {a : ℝ} (ha : 0 ≤ a) (e : Edge n) (X : SLab n) :
    gateMean q (powParts q a) e X ≤ powParts q a X := by
  refine (gateMean_powParts_le_sub hn hq ha X e).trans ?_
  have h1 : 0 ≤ pPrime q * a / (1 + a) := by
    unfold pPrime
    positivity
  have h2 : (0 : ℝ) ≤ if X.l e.1.1 = X.l e.1.2 then 0 else 1 := by split_ifs <;> norm_num
  exact mul_le_of_le_one_right (powParts_nonneg hq ha X) (sub_le_self _ (mul_nonneg h1 h2))

/-- **No gate raises the potential with a cut-off.** -/
theorem gateMean_cutPot_le {κ η₁ θ : ℝ} (hq : 2 ≤ q) (P : PartWeight q κ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (e : Edge n)
    (X : SLab n) : gateMean q (cutPot P η₁ θ) e X ≤ cutPot P η₁ θ X := by
  have hq1 : 1 < q := by linarith only [hq]
  by_cases hX : (X.parts : ℝ) ≤ η₁ * n
  · have h2 : gateMean q (cutPot P η₁ θ) e X ≤
        gateMean q (fun Z => 1 / (1 + θ) * partProd (P.fac θ) Z + 0 * Z.h q) e X := by
      refine gateMean_mono_parts hq (fun Z hZ => ?_) e
      change cutPot P η₁ θ Z ≤ 1 / (1 + θ) * partProd (P.fac θ) Z + 0 * Z.h q
      have hZ' : (Z.parts : ℝ) ≤ η₁ * n := (Nat.cast_le.2 hZ).trans hX
      rw [cutPot_of_le P hZ']
      exact le_of_eq (by ring)
    rw [gateMean_add_mul q (1 / (1 + θ)) 0 (partProd (P.fac θ)) (SLab.h q) e X] at h2
    have h3 : 0 ≤ 1 / (1 + θ) := one_div_nonneg.2 (by linarith only [h0])
    have h4 := mul_le_mul_of_nonneg_left (gateMean_fac_le hq P h0 e X) h3
    rw [cutPot_of_le P hX, div_eq_mul_one_div]
    linarith only [h2, h4]
  · have h2 : gateMean q (cutPot P η₁ θ) e X ≤
        gateMean q (fun Z => (1 + 2 * P.B) ^ X.parts * Z.h q + 0 * Z.h q) e X := by
      refine gateMean_mono_parts hq (fun Z hZ => ?_) e
      change cutPot P η₁ θ Z ≤ (1 + 2 * P.B) ^ X.parts * Z.h q + 0 * Z.h q
      have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_cutBase P) hZ) (Z.h_nonneg hq1)
      have h4 := cutPot_le hq P η₁ h0 h1 Z
      linarith only [h3, h4]
    rw [gateMean_add_mul q ((1 + 2 * P.B) ^ X.parts) 0 (SLab.h q) (SLab.h q) e X, gateMean_h hq] at h2
    rw [cutPot_of_not_le P hX]
    linarith only [h2]

end StrongDesign.WeakPairs

end
