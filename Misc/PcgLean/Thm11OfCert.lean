import Misc.PcgLean.TwoBitReduction
import Misc.PcgLean.RingMain
import Misc.PcgLean.Thm11

/-!
# Top-level statement: certificate claims ⇒ Thm 1.1 operator bound on the ring (`ℓ = 2k ≥ 4`, `g > 0`)

The only unverified inputs are the two `hG` hypotheses: the claims `G ≥ 0` on `[0,1]²` that
a computer-assisted certificate establishes for the (J1) and (J2) cases.
-/

open Real Set

noncomputable section

namespace PCG

theorem conjA_ring_of_cert {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k)
    (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀) (hκ₀ : 0 ≤ κ₀) (hκC : κ₀ ≤ C₁)
    (hη : η₀ + C₀ * κ₀ < 1) (hCb : 0 < η₀ + C₀ * C₁)
    (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1,
      0 ≤ G2 η₀ C₀ (xs q) (xs q) (1 - xs q) (beta q) s p)
    (hG2 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1,
      0 ≤ G2 κ₀ C₁ (beta q) (rr q) (1 / 2) (xs q) s p)
    (g : (Fin k → Bool) → ℝ) (hg : ∀ w, 0 < g w) :
    let η := η₀ + C₀ * κ₀
    let C := 1 + (η₀ + C₀ * C₁) / (1 - η)
    let Δ := (2 * Lbeta q / (1 - η)) / (2 * C - 1)
    lpNorm (rhoW q k) 2 (Top (piRing q k) (rhoW q k) wallW wallW' g)
      ≤ exp Δ * lpNorm (rhoW q k) (2 - 1 / C) g :=
  conjA_ring hq hk hη₀ hC₀ hκ₀ hκC hη hCb (J1_of_G2 hq hC₀ hG1)
    (J2_of_G2 hq (le_trans hκ₀ hκC) hG2) g hg

/-- Theorem 1.1 as stated (all even `ℓ = 2k ≥ 2`, all `h`), from the certificate's claims. -/
theorem thm11_of_cert {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀) (hκ₀ : 0 ≤ κ₀) (hκC : κ₀ ≤ C₁)
    (hη : η₀ + C₀ * κ₀ < 1) (hCb : 0 < η₀ + C₀ * C₁)
    (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1,
      0 ≤ G2 η₀ C₀ (xs q) (xs q) (1 - xs q) (beta q) s p)
    (hG2 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1,
      0 ≤ G2 κ₀ C₁ (beta q) (rr q) (1 / 2) (xs q) s p)
    (h : Cfg k → ℝ) :
    let η := η₀ + C₀ * κ₀
    let C := 1 + (η₀ + C₀ * C₁) / (1 - η)
    let p := 2 - 1 / C
    let Δ := (2 * Lbeta q / (1 - η)) / (2 * C - 1)
    let B := max (exp Δ) (min (xs q) (1 - xs q) ^ (-(2 - p) / p))
    lpN (piRing q k) 2 (Aop q k h) ≤ B * lpN (piRing q k) p h :=
  thm11 hq hk hη₀ hC₀ hκ₀ hκC hη hCb (J1_of_G2 hq hC₀ hG1)
    (J2_of_G2 hq (le_trans hκ₀ hκC) hG2) h

end PCG
