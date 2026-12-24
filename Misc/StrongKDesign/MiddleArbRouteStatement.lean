import StrongKDesign.MiddleArbRouteStatement
import StrongKDesign.MiddleArbConstStatement

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps, routed comparison: the count `NarbR`

The part of `Designs/Lift/StrongKDesign/MiddleArbRouteStatement.lean` that the main line does not use.

## Main definitions

* `arbNqR = ⌈(1 + arbA0R) arbLam⌉₊`: windows per pair-removal level;
* **`NarbR n q k g Δ θ = arbNordR + midJ k · arbNqR`**.
-/

noncomputable section

namespace StrongKDesign

/-- Sweeps per pair-removal level: `⌈(1 + a0) Λ⌉₊`. -/
def arbNqR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbA0R n q k g Δ θ) * arbLam n q k θ⌉₊

/-- The number of sweeps `N(θ)` with the routed comparison: `arbNordR + (k/2) arbNqR`. -/
def NarbR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNordR n q k g Δ θ + midJ k * arbNqR n q k g Δ θ

end StrongKDesign
