import Misc.PcgLean.ThmDefs
import Misc.PcgLean.RingMain
import Misc.PcgLean.TBoundSigned
import Misc.PcgLean.OperatorBound
import Misc.PcgLean.BaseCase

/-!
# Theorem 1.1 (Conjecture A) as stated in `pcg_conjA_proof`: for every even `ℓ = 2k ≥ 2`,
`‖A_ℓ‖_{L^p(π_ℓ) → L²(π_ℓ)} ≤ B`, assuming (J1), (J2).
-/

open Real

noncomputable section

namespace PCG

theorem thm11 {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀) (hκ₀ : 0 ≤ κ₀) (hκC : κ₀ ≤ C₁)
    (hη : η₀ + C₀ * κ₀ < 1) (hCb : 0 < η₀ + C₀ * C₁)
    (hJ1 : J1 q η₀ C₀) (hJ2 : J2 q κ₀ C₁) (h : Cfg k → ℝ) :
    let η := η₀ + C₀ * κ₀
    let C := 1 + (η₀ + C₀ * C₁) / (1 - η)
    let p := 2 - 1 / C
    let Δ := (2 * Lbeta q / (1 - η)) / (2 * C - 1)
    let B := max (exp Δ) (min (xs q) (1 - xs q) ^ (-(2 - p) / p))
    lpN (piRing q k) 2 (Aop q k h) ≤ B * lpN (piRing q k) p h := by
  intro η C p Δ B
  have h1η : 0 < 1 - η := by simp only [η]; linarith
  have hC1 : 1 < C := by
    have : 0 < (η₀ + C₀ * C₁) / (1 - η) := div_pos hCb h1η
    simp only [C]; linarith
  have hp1 : 1 < p := by
    have : 1 / C < 1 := by rw [div_lt_one (by linarith)]; exact hC1
    simp only [p]; linarith
  have hp2 : p ≤ 2 := by
    have : 0 < 1 / C := by positivity
    simp only [p]; linarith
  have hnorm : 0 ≤ lpN (piRing q k) p h := by
    unfold lpN
    apply Real.rpow_nonneg
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg ((ring_setup' hq (k := k)).law.1 x) (Real.rpow_nonneg (abs_nonneg _) _)
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · calc lpN (piRing q 1) 2 (Aop q 1 h)
        ≤ min (xs q) (1 - xs q) ^ (-(2 - p) / p) * lpN (piRing q 1) p h :=
          base_case hq hp1.le hp2 h
      _ ≤ B * lpN (piRing q 1) p h :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnorm
  · have hS := ring_setup hq (k := k)
    have hAT := approx_tensor hS hη
      (fun ν hν => jsdpi_W' hq hk2 hη₀ hC₀ hκ₀ hκC hJ1 hJ2 ν hν)
      (fun ν hν => jsdpi_W hq hk2 hη₀ hC₀ hκ₀ hκC hJ1 hJ2 ν hν)
    have h2f := fun f g hf hg => two_function hS hC1.le hAT f g hf hg
    have hT := T_bound_all hS hp1 hp2 h2f
    have hA := bT hS hp1.le hT h
    calc lpN (piRing q k) 2 (Aop q k h) ≤ exp Δ * lpN (piRing q k) p h := hA
      _ ≤ B * lpN (piRing q k) p h :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnorm

end PCG
