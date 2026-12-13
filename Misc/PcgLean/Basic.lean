import Misc.PcgLean.Imports

/-!
# Basic definitions (trust base — read these)

* `klb s t` : Bernoulli relative entropy D(s‖t) = s log(s/t) + (1-s) log((1-s)/(1-t)),
  natural log. Mathlib's `Real.log 0 = 0` gives the convention `0 · log 0 = 0`.
* `tilt a p` : the exponential tilt t_a(p) = a p / (a p + (1-a)(1-p)).
* `xs q, beta q, rr q` : x_* = (q-1)/(2q), β = 2x_*(1-x_*), r = 1/2 - q/(q²+1).
* `J1 q η₀ C₀`, `J2 q κ₀ C₁` : the two-bit inequalities of `pcg_conjA_proof` §2.
-/

open Real

noncomputable section

namespace PCG

/-- Bernoulli relative entropy `D(s‖t)` (natural log, `0 log 0 = 0`). -/
def klb (s t : ℝ) : ℝ := s * log (s / t) + (1 - s) * log ((1 - s) / (1 - t))

/-- Exponential tilt `t_a(p) = a p / (a p + (1-a)(1-p))`. -/
def tilt (a p : ℝ) : ℝ := a * p / (a * p + (1 - a) * (1 - p))

/-- `x_* = (q-1)/(2q)`. -/
def xs (q : ℝ) : ℝ := (q - 1) / (2 * q)

/-- `β = 2 x_* (1 - x_*)`. -/
def beta (q : ℝ) : ℝ := 2 * xs q * (1 - xs q)

/-- `r = 1/2 - q/(q²+1)`. -/
def rr (q : ℝ) : ℝ := 1 / 2 - q / (q ^ 2 + 1)

/-- (J1), the XOR channel: for all `(s,t₀,t₁) ∈ [0,1]³`,
`D((1-s)t₀ + s(1-t₁) ‖ β) ≤ η₀ D(s‖x_*) + C₀[(1-s)D(t₀‖x_*) + s D(t₁‖x_*)]`. -/
def J1 (q η₀ C₀ : ℝ) : Prop :=
  ∀ s t₀ t₁ : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t₀ ∈ Set.Icc (0:ℝ) 1 → t₁ ∈ Set.Icc (0:ℝ) 1 →
    klb ((1 - s) * t₀ + s * (1 - t₁)) (beta q)
      ≤ η₀ * klb s (xs q) + C₀ * ((1 - s) * klb t₀ (xs q) + s * klb t₁ (xs q))

/-- (J2), the gate channel: for all `(s,t₀,t₁) ∈ [0,1]³`,
`D((1-s)t₀ + s t₁ ‖ x_*) ≤ κ₀ D(s‖β) + C₁[(1-s)D(t₀‖r) + s D(t₁‖1/2)]`. -/
def J2 (q κ₀ C₁ : ℝ) : Prop :=
  ∀ s t₀ t₁ : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t₀ ∈ Set.Icc (0:ℝ) 1 → t₁ ∈ Set.Icc (0:ℝ) 1 →
    klb ((1 - s) * t₀ + s * t₁) (xs q)
      ≤ κ₀ * klb s (beta q) + C₁ * ((1 - s) * klb t₀ (rr q) + s * klb t₁ (1 / 2))

/-- Unified three-variable functional
`F = θ D(s‖a_s) + C[(1-s)D(t₀‖a₀) + s D(t₁‖a₁)] - D((1-s)t₀ + s t₁ ‖ a_σ)`. -/
def F3 (θ C a_s a₀ a₁ a_σ s t₀ t₁ : ℝ) : ℝ :=
  θ * klb s a_s + C * ((1 - s) * klb t₀ a₀ + s * klb t₁ a₁)
    - klb ((1 - s) * t₀ + s * t₁) a_σ

/-- The two-variable functional `G(s,p) = F(s, t_{a₀}(p), t_{a₁}(p))` that
`twobit_certificate_v2.py` certifies to be `≥ 0` on `[0,1]²`
(its docstring line 6 and `Case(...)` construction). -/
def G2 (θ C a_s a₀ a₁ a_σ s p : ℝ) : ℝ :=
  F3 θ C a_s a₀ a₁ a_σ s (tilt a₀ p) (tilt a₁ p)

end PCG
