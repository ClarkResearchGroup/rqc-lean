import StrongKDesign.MiddleArbRouteStatement
import StrongKDesign.MiddleArbConstStatement

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps, routed comparison: definitions: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/MiddleArbRouteStatement.lean`; what the main line still uses is there.

## Main declarations

* **`NarbR n q k g Δ θ = arbNordR + midJ k · arbNqR`**.
-/

noncomputable section

namespace StrongKDesign

/-- Sweeps per pair-removal level: `⌈(1 + a0) Λ⌉₊`. -/
def arbNqR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbA0R n q k g Δ θ) * arbLam n q k θ⌉₊

/-- The number of sweeps `N(θ)` with the routed comparison: `arbNordR + (k/2) arbNqR`. -/
def NarbR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNordR n q k g Δ θ + midJ k * arbNqR n q k g Δ θ

end StrongKDesign
