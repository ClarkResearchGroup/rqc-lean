import RqcLean.Haar.Basic
import RqcLean.Matrix.Frobenius

/-!
# The Poincaré inequality on `U(d)`: statement

`Rqc.PoincareU d` is the Poincaré inequality for the Haar measure `Rqc.haarU` on `Rqc.UG d = unitaryGroup (Fin d) ℂ`,
in upper-gradient form with the chordal Hilbert–Schmidt distance; `Rqc.PoincareU_lip` is its corollary for globally
Lipschitz functions.  It is proved for every `d` as `Rqc.poincareU` (`RqcLean.Haar.Poincare.Main`).  The body of
`PoincareU` is the one the Statement layer compares with `ExactEntropyStatement.PoincareU'` by `Iff.rfl`
(`ExactEntropyStatement.PoincareU'_iff`, `ExactEntropy/VarianceProof.lean`): do not change it.

`PoincareU d`: for continuous `g Γ : UG d → ℝ` with `g` invariant under multiplication by scalars
(`v = z • u → g v = g u`) and `Γ` an upper gradient in the chordal Hilbert–Schmidt distance
(`|g v − g u| ≤ (Γ u + δ) hs(v − u)` for `v` near `u`, every `δ > 0`),
`Var_haar g ≤ (2/d) ∫ Γ² dhaar`.

Justification (Meckes, *The random matrix theory of the classical compact groups*, Ch. 5):
* the chordal distance `hs(v − u)` is at most the geodesic distance of the bi-invariant metric
  `⟨iH, iH'⟩ = tr HH'` (`‖e^{isH} − I‖₂ ≤ s ‖H‖₂`), so the hypotheses make `g` locally Lipschitz
  with local constant `≤ Γ(u)` for the geodesic distance, hence Lipschitz and (Rademacher)
  `|∇g| ≤ Γ` a.e.;
* on `SU(d)` with this metric `Ric = d/2` (for `Re tr(X†Y)`), so Bakry–Émery/Lichnerowicz gives
  `Var ≤ (2/d) ∫ |∇g|²` for Lipschitz `g`;
* `U(d) → SU(d)`: `g` is phase invariant, so for each phase `φ` the function `V ↦ g(e^{iφ}V)`
  on `SU(d)` equals `g` there, with gradient `≤ Γ(e^{iφ}V)`; averaging over `φ` gives the `U(d)`
  statement (`Γ` need not be phase invariant).
For `d = 0, 1` it is trivial.  (The proof in `RqcLean.Haar.Poincare.*` does not use this route: it is a geodesic
coupling that needs only the degree-two twirl formula.)

`PoincareU_lip` is the special case `Γ ≡ L` (global Lipschitz constant in `hs`).
-/

open MeasureTheory Matrix

namespace Rqc

/-- Poincaré inequality on `U(d)` (Haar measure of the walk), upper-gradient form, chordal HS
distance, phase-invariant `g`. -/
def PoincareU (d : ℕ) : Prop :=
  ∀ (g Γ : Rqc.UG d → ℝ), Continuous g → Continuous Γ →
    (∀ (u v : Rqc.UG d) (z : ℂ),
      (v : Matrix (Fin d) (Fin d) ℂ) = z • (u : Matrix (Fin d) (Fin d) ℂ) → g v = g u) →
    (∀ u : Rqc.UG d, ∀ δ > 0, ∀ᶠ v in nhds u,
      |g v - g u| ≤ (Γ u + δ) * hs ((v : Matrix (Fin d) (Fin d) ℂ) - (u : Matrix (Fin d) (Fin d) ℂ))) →
    ∫ u, (g u - ∫ w, g w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU
      ≤ 2 / (d : ℝ) * ∫ u, Γ u ^ 2 ∂Rqc.haarU

/-- Globally `L`-Lipschitz (in `hs`), phase-invariant, continuous `g` has `Var ≤ (2/d) L²`. -/
theorem PoincareU_lip {d : ℕ} (hP : PoincareU d) (g : Rqc.UG d → ℝ) (L : ℝ)
    (hg : Continuous g)
    (hph : ∀ (u v : Rqc.UG d) (z : ℂ),
      (v : Matrix (Fin d) (Fin d) ℂ) = z • (u : Matrix (Fin d) (Fin d) ℂ) → g v = g u)
    (hL : ∀ u v : Rqc.UG d,
      |g u - g v| ≤ L * hs ((u : Matrix (Fin d) (Fin d) ℂ) - (v : Matrix (Fin d) (Fin d) ℂ))) :
    ∫ u, (g u - ∫ w, g w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU ≤ 2 / (d : ℝ) * L ^ 2 := by
  have h := hP g (fun _ => L) hg continuous_const hph (by
    intro u δ hδ
    refine Filter.Eventually.of_forall fun v => ?_
    have h1 := hL v u
    have h2 : 0 ≤ hs ((v : Matrix (Fin d) (Fin d) ℂ) - (u : Matrix (Fin d) (Fin d) ℂ)) := hs_nonneg _
    nlinarith)
  simpa using h

end Rqc
