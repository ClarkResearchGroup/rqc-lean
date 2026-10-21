import ExactEntropy.FluctSimple
import ExactEntropy.EulerMaclaurin
import RqcLean.Spectral.PowerSums
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# Rate note: scalar definitions (`notes/rate_note/rate_note.tex`, §1)

The explicit functions of `τ`, `d`, `ε` used by the rate note's remaining (non-superseded) lemmas.
No lemmas here; everything is a definition so that the other `Rate/*` files can state their results
without importing each other.

* `Ub d τ ε` — eq. (U), bound for `E ζ⁴` (`ℳ = FluctSimple.Mb d τ ε`);
* `cb d`, `h4 d c` — Lemma diag4 (`c_b` and the sphere moment `h₄ = E C̃₁₁⁴`);
* `yP` — `y` of §3; `r1`, `r2` — the relative errors of Lemmas P1, P2.
-/

open Real

noncomputable section

namespace Rate

/-- eq. (U): `U = (3.25 τ + 12.3 ε √τ)² ℳ / d⁴`, `ℳ = FluctSimple.Mb d τ ε` -/
def Ub (d τ ε : ℝ) : ℝ := (3.25 * τ + 12.3 * ε * √τ) ^ 2 * FluctSimple.Mb d τ ε / d ^ 4

/-- Lemma diag4: `c_b = 3(d² − 3d + 3)/((d−2)(d−3))` -/
def cb (d : ℝ) : ℝ := 3 * (d ^ 2 - 3 * d + 3) / ((d - 2) * (d - 3))

/-- Lemma diag4: `h₄ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` (the value of `E C̃₁₁⁴` for `tr C = 0`) -/
def h4 (d : ℕ) (c : Fin d → ℝ) : ℝ :=
  (3 * Rqc.PowerSums.p c 2 ^ 2 + 6 * Rqc.PowerSums.p c 4) / ((d : ℝ) * (d + 1) * (d + 2) * (d + 3))

/-- `y = κ(d−1)/d² = p₂/(d(d+1))` (so `ζ_{(2)} = 1 + y`, `E u² = y`) -/
def yP (d : ℕ) (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) + 1))

/-- Lemma P1: `r₁ = 2q/(3(d+2)) + ε²/(12(1−ε)²)` -/
def r1 (d q ε : ℝ) : ℝ := 2 * q / (3 * (d + 2)) + ε ^ 2 / (12 * (1 - ε) ^ 2)

/-- Lemma P2: `r₂ = 3.41 ε² + 1.4 q/d` -/
def r2 (d q ε : ℝ) : ℝ := 3.41 * ε ^ 2 + 1.4 * q / d

end Rate
