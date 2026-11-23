import ExactEntropy.FluctSimple
import ExactEntropy.EulerMaclaurin
import RqcLean.Spectral.PowerSums
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# Rate note: scalar definitions (`notes/rate_note/rate_note.tex`, §1)

The explicit functions of `τ`, `d`, `ε` used by the rate note's remaining (non-superseded) lemmas.
No lemmas here; everything is a definition so that the other `Covariance/*` files can state their results
without importing each other.

* `Ub d τ ε` — eq. (U), bound for `E ζ⁴` (`ℳ = FluctSimple.Mb d τ ε`);
* `r1`, `r2` — the relative errors of Lemmas P1, P2.

`fourthMomentConst d` (`c_b` of Lemma diag4), `h4 d c` (the sphere moment `h₄ = E C̃₁₁⁴`) and `yP d c` (`y` of §3, `E u² = y`) are in
`RqcLean/Haar/DiagMoments.lean` (`Rqc.DiagMoments.fourthMomentConst`, `h4`, `yP`).
-/

open Real

noncomputable section

namespace Covariance

/-- eq. (U): `U = (3.25 τ + 12.3 ε √τ)² ℳ / d⁴`, `ℳ = FluctSimple.Mb d τ ε` -/
def Ub (d τ ε : ℝ) : ℝ := (3.25 * τ + 12.3 * ε * √τ) ^ 2 * FluctSimple.Mb d τ ε / d ^ 4

/-- Lemma P1: `r₁ = 2q/(3(d+2)) + ε²/(12(1−ε)²)` -/
def r1 (d q ε : ℝ) : ℝ := 2 * q / (3 * (d + 2)) + ε ^ 2 / (12 * (1 - ε) ^ 2)

/-- Lemma P2: `r₂ = 3.41 ε² + 1.4 q/d` -/
def r2 (d q ε : ℝ) : ℝ := 3.41 * ε ^ 2 + 1.4 * q / d

end Covariance
