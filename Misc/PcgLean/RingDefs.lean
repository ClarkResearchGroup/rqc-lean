import Misc.PcgLean.Local
import Misc.PcgLean.Duality

/-!
# The ring of `2k` sites (trust base — read these)

* `Cfg k = Fin (2k) → Bool` : configurations `x₀,…,x_{2k-1}` (`true` = 1).
* `piRing q k` : `π = Bern(x_*)^{⊗2k}`.
* `rhoW q k` : `Bern(β)^{⊗k}` on wall configurations `Fin k → Bool`.
* `wallW x i = x_{2i} ⊕ x_{2i+1}` (the `M`-walls), `wallW' x i = x_{2i+1} ⊕ x_{2i+2 mod 2k}`
  (the `M'`-walls).
* `Lbeta q = log (1 / min(β, 1-β))`.
-/

open Real

noncomputable section

namespace PCG

/-- Configurations on the ring of `2k` sites. -/
abbrev Cfg (k : ℕ) := Fin (2 * k) → Bool

/-- Bernoulli mass function: `bern p true = p`, `bern p false = 1 - p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Reference law `π = Bern(x_*)^{⊗2k}` on the ring. -/
def piRing (q : ℝ) (k : ℕ) (x : Cfg k) : ℝ := ∏ j, bern (xs q) (x j)

/-- `Bern(β)^{⊗k}` on wall configurations. -/
def rhoW (q : ℝ) (k : ℕ) (w : Fin k → Bool) : ℝ := ∏ i, bern (beta q) (w i)

/-- `M`-walls: `W_i = x_{2i} ⊕ x_{2i+1}`. -/
def wallW {k : ℕ} (x : Cfg k) (i : Fin k) : Bool :=
  xor (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩)

/-- `M'`-walls: `W'_i = x_{2i+1} ⊕ x_{(2i+2) mod 2k}`. -/
def wallW' {k : ℕ} (x : Cfg k) (i : Fin k) : Bool :=
  xor (x ⟨2 * i.val + 1, by omega⟩) (x ⟨(2 * i.val + 2) % (2 * k), Nat.mod_lt _ (by have := i.isLt; omega)⟩)

/-- `L_β = log (1 / min(β, 1-β))`. -/
def Lbeta (q : ℝ) : ℝ := log (1 / min (beta q) (1 - beta q))

end PCG
