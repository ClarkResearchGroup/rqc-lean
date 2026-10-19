import ExactEntropy.HaarTwirl
import ExactEntropy.CChannel.Basic

/-!
# The pivot formula (classical input replacing AX1, AX3 and the tail numerics)

For `M ≻ 0` let `π_k(M) = Δ_{k+1}(M)/Δ_k(M)` be its `(k+1)`-th Cholesky pivot (0-indexed `k`), written here in
Schur-complement form `π_k(M) = M_kk − b† (M_[k])⁻¹ b`, with `M_[k]` the top-left `k × k` block and `b` the part of
column `k` above the diagonal.

**Pivot formula** (Gelfand–Naimark; Harish-Chandra's integral formula for `GL(d,ℂ)/U(d)`; proof in
`claude/exact_entropy_pivot.tex`, Theorem `pivot`: highest-weight vector + Schur's lemma at dominant integer labels,
then Carlson one coordinate at a time): for all `A ≻ 0` and labels `α`,
`ψ_α(A) = ∫_{U(d)} ∏_i π_i(U A U†)^{α_i − δ_i} dU`.

`PivotFacts d` states it only where it is used: single-column labels `δ + n e_m` (`emLabel d n m`, `m` 1-indexed),
`0 < n < 2`, spectra within `1/3` of `1`, distinct eigenvalues (Lean's `psi` is `0` at repeated spectra and
labels, where the true identity holds only as a limit). Coordinate `m` of the label pairs with the `m`-th pivot
from the top-left (0-indexed `m − 1`). Numerically verified by Monte Carlo (`d = 4, 5, 6`; reversed pairing fails
by > 150 standard errors).
-/

open Matrix MeasureTheory Spherical

namespace CChannel

/-- top-left `k × k` block `M_[k]` -/
def topLeft {d : ℕ} (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => M (Fin.castLE hk i) (Fin.castLE hk j)

/-- the part of column `k` above the diagonal, `b = (M_ik)_{i<k}` -/
def colAbove {d : ℕ} (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) : Fin k → ℂ :=
  fun i => M (Fin.castLE hk.le i) ⟨k, hk⟩

/-- the `(k+1)`-th Cholesky pivot (0-indexed `k`): `M_kk − b† (M_[k])⁻¹ b` (`= Δ_{k+1}/Δ_k` for `M ≻ 0`) -/
noncomputable def schurPivot {d : ℕ} (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (M ⟨k, hk⟩ ⟨k, hk⟩ - star (colAbove k hk M) ⬝ᵥ ((topLeft k hk.le M)⁻¹ *ᵥ colAbove k hk M)).re

/-- The pivot formula at the labels `δ + n e_m`. -/
structure PivotFacts (d : ℕ) : Prop where
  psi_emLabel : ∀ (y : Fin d → ℝ), (∀ i, |y i - 1| ≤ 1 / 3) → Function.Injective y →
    ∀ (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) (n : ℝ), 0 < n → n < 2 →
      Function.Injective (emLabel d n m) →
      psi (emLabel d n m) y
        = ∫ U, schurPivot (m - 1) (by omega)
            (HaarTwirl.cj U (Matrix.diagonal fun i => (y i : ℂ))) ^ n ∂HaarTwirl.haarU

end CChannel
