import Misc.PcgLean.RingDefs

/-!
# Definitions for Thm 1.1 as stated (trust base — read these)

* `lpN μ p h = (Σ μ |h|^p)^{1/p}` : the `L^p(μ)` norm of an arbitrary real function.
* `condE P W h` : the conditional expectation `E_P[h | W]`, as a function on `Ω`:
  `(condE P W h)(ω) = Σ_{y : W y = W ω} P y h y / P(W = W ω)`.
* `Aop q k = P_M P_{M'}` with `P_M = E_π[· | W]`, `P_{M'} = E_π[· | W']` on the ring.
-/

open Real

noncomputable section

namespace PCG

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

/-- `‖h‖_{L^p(μ)} = (Σ μ |h|^p)^{1/p}`. -/
def lpN {α : Type*} [Fintype α] (μ : α → ℝ) (p : ℝ) (h : α → ℝ) : ℝ :=
  (∑ x, μ x * |h x| ^ p) ^ (1 / p)

/-- Conditional expectation `E_P[h | W]` as a function on `Ω`. -/
def condE (P : Ω → ℝ) (W : Ω → X) (h : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ y, if W y = W ω then P y * h y else 0) / push W P (W ω)

/-- `A_ℓ = P_M P_{M'}` on the ring of `ℓ = 2k` sites. -/
def Aop (q : ℝ) (k : ℕ) (h : Cfg k → ℝ) : Cfg k → ℝ :=
  condE (piRing q k) wallW (condE (piRing q k) wallW' h)

end PCG
