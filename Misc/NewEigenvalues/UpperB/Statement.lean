import Mathlib

/-!
# Analytic lemmas of the proof of Theorem U(b) (note §5.5): statements

Note: `NewEigenvalues/note/main.tex`, proof of Theorem U (5.8)(b), steps 1 and 5(i). The note gives
Theorem U(b) as a proof sketch with computer-assisted arithmetic; only the self-contained lemmas of
the sketch are stated here. This file imports only Mathlib and is the audit surface. Proofs are in
`Misc/NewEigenvalues/UpperB/Proof.lean`.

## Main statements

* `AbsorptionSup`: `sup_{u ≥ 0} e^{-au}(1+u)^p = e^{a-p}(p/a)^p` for `0 < a ≤ p`.
* `AbsorptionStep` (step 1): `e^{-κkθ}(max(X-θ,0)+ε)^{-p} ≤ C(κ)(X+ε)^{-p}`, `ε = c_ε/k`,
  `C(κ) = max((1-γ)^{-p}, E(κc_εγ))`.
* `HDerivRatio`, `QuasiConvexH` (step 5(i)): `h(t) = t^{1-p}(t+c)^p` has `h'/h = (t-(p-1)c)/(t(t+c))`,
  so its maximum on an interval is at an endpoint.
* `AssemblyPiece` (step 5(i)): `k^{1-p} min(1, t₁/t)(t+c)^p ≤ max((1/2+c)^p, (2t₁)^{1-p}(t₁+c)^p)`
  for `k ≥ max(1, 2t)`.
-/

open Real

noncomputable section

namespace NewEigenvalues

/-- `E(a) = sup_{u ≥ 0} e^{-au}(1+u)^p` is attained at `u = p/a - 1` with value `e^{a-p}(p/a)^p`. -/
def AbsorptionSup : Prop :=
  ∀ a p : ℝ, 0 < a → a ≤ p →
    IsGreatest ((fun u => exp (-a * u) * (1 + u) ^ p) '' Set.Ici 0) (exp (a - p) * (p / a) ^ p)

/-- Step 1 of Theorem U(b) (absorption). -/
def AbsorptionStep : Prop :=
  ∀ X θ κ k cε γ p : ℝ, 0 ≤ X → 0 ≤ θ → 0 < κ → 0 < k → 0 < cε → 0 < γ → γ < 1 → 0 < p →
    κ * cε * γ ≤ p →
      exp (-κ * k * θ) * (max (X - θ) 0 + cε / k) ^ (-p) ≤
        max ((1 - γ) ^ (-p)) (exp (κ * cε * γ - p) * (p / (κ * cε * γ)) ^ p) * (X + cε / k) ^ (-p)

/-- `h(t) = t^{1-p}(t+c)^p`. -/
def hQC (p c t : ℝ) : ℝ := t ^ (1 - p) * (t + c) ^ p

/-- `h'(t) = h(t)(t - (p-1)c)/(t(t+c))` for `t > 0`. -/
def HDerivRatio : Prop :=
  ∀ p c t : ℝ, 0 < c → 0 < t →
    HasDerivAt (hQC p c) (hQC p c t * ((t - (p - 1) * c) / (t * (t + c)))) t

/-- `h` is quasi-convex: on `[a, b] ⊂ (0, ∞)` it is at most its larger endpoint value. -/
def QuasiConvexH : Prop :=
  ∀ p c a b : ℝ, 1 < p → 0 < c → 0 < a → a ≤ b → ∀ t ∈ Set.Icc a b,
    hQC p c t ≤ max (hQC p c a) (hQC p c b)

/-- Step 5(i) of Theorem U(b). -/
def AssemblyPiece : Prop :=
  ∀ p c t₁ t k : ℝ, 1 < p → 0 < c → 0 < t₁ → 0 ≤ t → 1 ≤ k → 2 * t ≤ k →
    k ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p ≤
      max ((1 / 2 + c) ^ p) ((2 * t₁) ^ (1 - p) * (t₁ + c) ^ p)

end NewEigenvalues
